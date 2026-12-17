/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Implementation of counterexample-guided quantifier instantiation strategies.
 */
#include <tuple>

#include "expr/node_algorithm.h"
#include "expr/skolem_manager.h"
#include "options/base_options.h"
#include "options/quantifiers_options.h"
#include "theory/arith/arith_msum.h"
#include "theory/quantifiers/cegqi/inst_strategy_cegqi.h"
#include "theory/quantifiers/first_order_model.h"
#include "theory/quantifiers/instantiate.h"
#include "theory/quantifiers/quantifiers_attributes.h"
#include "theory/quantifiers/quantifiers_rewriter.h"
#include "theory/quantifiers/term_database.h"
#include "theory/quantifiers/term_registry.h"
#include "theory/quantifiers/term_util.h"
#include "theory/rewriter.h"
#include "theory/smt_engine_subsolver.h"
#include "util/rational.h"
#include "util/resource_manager.h"

using namespace std;
using namespace cvc5::internal::kind;
using namespace cvc5::context;

namespace cvc5::internal {
namespace theory {
namespace quantifiers {

namespace {

/**
 * An LRA strategy for either player. For each existential, search
 * for a constant plus a linear combination of the positive and negative
 * parts of the universal variables in its scope. These are the only inputs
 * the witness may observe. Use a separate QF check on the concrete strategy
 * before marking any quantifier satisfied. Failure is inconclusive.
 */
class LraStrategy
{
 public:
  explicit LraStrategy(Env& env)
      : d_env(env),
        d_nm(env.getNodeManager()),
        d_zero(d_nm->mkConstReal(Rational(0))),
        d_one(d_nm->mkConstReal(Rational(1))),
        d_basis{d_one}
  {
  }

  // Delay registering the counterexample lemma until this quantifier
  // actually occurs positively in the current SAT assignment.
  static bool eligible(Env& env, Node q)
  {
    const LogicInfo& logic = env.getLogicInfo();
    const Options& opts = env.getOptions();
    if (opts.base.incrementalSolving || opts.quantifiers.cegqiNestedQE
        || opts.quantifiers.cegqiNestedQEWasSetByUser
        || !logic.isPure(THEORY_ARITH) || !logic.isLinear()
        || logic.areIntegersUsed() || !logic.areRealsUsed()
        || q.getNumChildren() != 2)
    {
      return false;
    }
    std::unordered_set<Node> symbols;
    expr::getSymbols(q, symbols);
    bool hasSkolem = false;
    for (const Node& v : symbols)
    {
      // A real parameter (including a Skolem from an earlier instance) is
      // universally quantified for synthesis. Do not consider internal
      // counterexample variables or symbols of any other theory.
      if (!v.getType().isReal()) return false;
      if (v.getKind() == Kind::VARIABLE) continue;
      if (v.getKind() != Kind::SKOLEM
          || env.getNodeManager()->getSkolemManager()->getId(v)
                 != SkolemId::QUANTIFIERS_SKOLEMIZE)
      {
        return false;
      }
      hasSkolem = true;
    }
    // The last universal block may still depend on an earlier Skolem.
    return hasSkolem || NestedQe::hasNestedQuantification(q);
  }

  /** A positive result here validates the whole formula for all parameters.
   * In the other direction only suggest terms for a standard instantiation.
   * Never use the result of a strategy search alone to refute q.
   */
  bool check(Node q, bool positive, std::vector<Node>& moves)
  {
    d_timer.set(s_probeMs);
    std::unordered_set<Node> syms;
    expr::getSymbols(q, syms);
    std::vector<Node> params(syms.begin(), syms.end());
    std::sort(params.begin(), params.end());
    std::vector<Node> inputs, values;
    for (const Node& v : params)
    {
      if (!bind(v, true)) return false;
      if (!positive)
      {
        Node nonneg = d_nm->mkNode(Kind::GEQ, v, d_zero);
        inputs.push_back(d_basis[d_basis.size() - 2]);
        inputs.push_back(d_basis.back());
        // Use p = v + m so an affine move needs no sign split.
        // Later active formulas may contain the same negative part.
        Node m = d_env.getRewriter()->rewrite(d_nm->mkNode(
            Kind::ITE, nonneg, d_zero, d_nm->mkNode(Kind::NEG, v)));
        values.push_back(d_nm->mkNode(Kind::ADD, v, m));
        values.push_back(m);
        d_rows[m].emplace_back(d_basis.size() - 1, d_one);
      }
    }
    Node search, matrix;
    if (!build(q, positive, search, matrix) || d_coeffs.empty())
    {
      return false;
    }
    std::unique_ptr<SolverEngine> finder;
    initializeSubsolver(finder, d_env, true, s_probeMs);
    finder->setOption("produce-models", "true");
    finder->assertFormula(search);
    Result r = finder->checkSat();
    Trace("cegqi-quant") << "Active LRA search " << positive << ": " << r
                         << std::endl;
    if (r.getStatus() != Result::SAT)
    {
      return false;
    }
    // Keep the model values live for the shared substitution cache.
    std::vector<Node> model;
    std::unordered_map<TNode, TNode> subst;
    for (const Node& c : d_coeffs)
    {
      Node v = finder->getValue(c);
      if (!v.isConst() || !v.getType().isRealOrInt())
      {
        return false;
      }
      model.push_back(v);
      subst.emplace(c, v);
    }
    if (!positive)
    {
      // Only instantiate the leading universal block. Its terms can
      // mention earlier parameters but no later variable. The normal
      // instantiation proof justifies the lemma even for a bad strategy.
      for (size_t i = 0; i < inputs.size(); ++i)
      {
        subst.emplace(inputs[i], values[i]);
      }
      for (size_t i = 0; i < q[0].getNumChildren(); ++i)
      {
        Node t = d_terms[params.size() + i].substitute(subst);
        moves.push_back(d_env.getRewriter()->rewrite(t));
      }
      return true;
    }
    std::vector<Node> terms;
    for (const Node& t : d_terms)
    {
      terms.push_back(t.substitute(subst));
    }
    // Check the original matrix with the concrete strategy. Each universal
    // is p - m, with fresh p,m >= 0. Checking every decomposition covers
    // p = max(x,0), m = max(-x,0), without any sign case splits.
    Node falsified =
        matrix
            .substitute(
                d_vars.begin(), d_vars.end(), terms.begin(), terms.end())
            .negate();
    d_domain.push_back(falsified);
    Node bad = d_nm->mkAnd(d_domain);
    if (expr::hasBoundVar(bad))
    {
      return false;
    }
    bad = d_env.getRewriter()->rewrite(bad);
    Result checked =
        checkWithSubsolver(bad, SubsolverSetupInfo(d_env), true, s_probeMs);
    Trace("cegqi-quant") << "Active LRA counterexample: " << checked
                         << std::endl;
    return checked.getStatus() == Result::UNSAT;
  }

 private:
  Node sum(const std::vector<Node>& ts)
  {
    if (ts.empty()) return d_zero;
    return ts.size() == 1 ? ts[0] : d_nm->mkNode(Kind::ADD, ts);
  }

  bool bind(Node x, bool universal)
  {
    if (d_timer.expired() || !x.getType().isReal() || !d_seen.insert(x).second)
    {
      return false;
    }
    d_vars.push_back(x);
    auto& row = d_rows[x];
    if (universal)
    {
      Node p = NodeManager::mkDummySkolem("p", x.getType());
      Node m = NodeManager::mkDummySkolem("m", x.getType());
      d_domain.push_back(d_nm->mkNode(Kind::GEQ, p, d_zero));
      d_domain.push_back(d_nm->mkNode(Kind::GEQ, m, d_zero));
      d_terms.push_back(d_nm->mkNode(Kind::SUB, p, m));
      row.emplace_back(d_basis.size(), d_one);
      row.emplace_back(d_basis.size() + 1, d_nm->mkConstReal(Rational(-1)));
      d_basis.push_back(p);
      d_basis.push_back(m);
    }
    else
    {
      std::vector<Node> ts;
      for (const Node& b : d_basis)
      {
        if (d_timer.expired()) return false;
        Node c = NodeManager::mkDummySkolem("c", x.getType());
        d_coeffs.push_back(c);
        row.emplace_back(ts.size(), c);
        ts.push_back(b == d_one ? c : d_nm->mkNode(Kind::MULT, c, b));
      }
      d_terms.push_back(sum(ts));
    }
    return true;
  }

  // Postorder over the Boolean DAG. The scope and polarity determine
  // which basis is available and which inequalities must hold. Each
  // quantified node introduces its own scope. Reject reused binders.
  bool build(Node q, bool positive, Node& search, Node& matrix)
  {
    struct Visit
    {
      Node node;
      bool pol;
      Node scope;
      bool finish = false;
      size_t saved = 0;
    };
    using Key = std::tuple<Node, bool, Node>;
    std::map<Key, std::pair<Node, Node>> cache;
    std::vector<Visit> todo{{q, positive, Node::null()}};
    while (!todo.empty())
    {
      if (d_timer.expired() || d_env.getResourceManager()->out()) return false;
      Visit visit = todo.back();
      todo.pop_back();
      Node n = visit.node;
      bool pol = visit.pol;
      Node scope = visit.scope;
      Key key{n, pol, scope};
      if (cache.count(key)) continue;
      Kind k = n.getKind();
      if (!visit.finish)
      {
        if (k == Kind::FORALL && n.getNumChildren() == 2)
        {
          visit.saved = d_basis.size();
          for (const Node& x : n[0])
          {
            if (!bind(x, pol)) return false;
          }
          visit.finish = true;
          todo.push_back(visit);
          todo.push_back({n[1], pol, n});
        }
        else if (k == Kind::NOT || k == Kind::AND || k == Kind::OR)
        {
          visit.finish = true;
          todo.push_back(visit);
          for (size_t i = n.getNumChildren(); i > 0; --i)
          {
            todo.push_back({n[i - 1], k == Kind::NOT ? !pol : pol, scope});
          }
        }
        else
        {
          Node test;
          if (!literal(n, pol, test)) return false;
          cache[key] = {test, n};
        }
        continue;
      }
      if (k == Kind::FORALL)
      {
        cache[key] = cache.at({n[1], pol, n});
        d_basis.resize(visit.saved);
        for (const Node& x : n[0]) d_rows.erase(x);
      }
      else if (k == Kind::NOT)
      {
        auto child = cache.at({n[0], !pol, scope});
        cache[key] = {child.first, child.second.negate()};
      }
      else
      {
        std::vector<Node> tests, children;
        for (const Node& c : n)
        {
          const auto& child = cache.at({c, pol, scope});
          tests.push_back(child.first);
          children.push_back(child.second);
        }
        Node test =
            (k == Kind::AND) == pol ? d_nm->mkAnd(tests) : d_nm->mkOr(tests);
        cache[key] = {test, d_nm->mkNode(k, children)};
      }
    }
    std::tie(search, matrix) = cache.at({q, positive, Node::null()});
    return true;
  }

  bool literal(Node n, bool pol, Node& test)
  {
    // For a non-negative linear form require a non-negative intercept and
    // slopes. For a strict negative form only the intercept must be strict.
    std::map<Node, Node> msum;
    if (n.getKind() != Kind::GEQ || !ArithMSum::getMonomialSumLit(n, msum))
    {
      return false;
    }
    std::vector<std::vector<Node>> cols(d_basis.size());
    for (const auto& [v, c] : msum)
    {
      if (v.isNull())
      {
        cols[0].push_back(c);
        continue;
      }
      auto it = d_rows.find(v);
      if (it == d_rows.end()) return false;
      for (const auto& [i, coeff] : it->second)
      {
        cols[i].push_back(ArithMSum::mkCoeffTerm(c, coeff));
      }
    }
    std::vector<Node> checks;
    for (size_t i = 0; i < cols.size(); ++i)
    {
      if (i > 0 && cols[i].empty()) continue;
      Kind rel = pol ? Kind::GEQ : (i == 0 ? Kind::LT : Kind::LEQ);
      checks.push_back(d_nm->mkNode(rel, sum(cols[i]), d_zero));
    }
    test = d_nm->mkAnd(checks);
    return true;
  }

  Env& d_env;
  NodeManager* d_nm;
  Node d_zero, d_one;
  std::vector<Node> d_basis, d_coeffs, d_vars, d_terms, d_domain;
  std::map<Node, std::vector<std::pair<size_t, Node>>> d_rows;
  std::unordered_set<Node> d_seen;
  // Reuse the witness prototype's per-query time allowance for construction.
  // Parent resource limits apply to both independent QF calls as well.
  static constexpr uint64_t s_probeMs = 80;
  WallClockTimer d_timer;
};

}  // namespace

InstRewriterCegqi::InstRewriterCegqi(InstStrategyCegqi* p)
    : InstantiationRewriter(), d_parent(p)
{
}

TrustNode InstRewriterCegqi::rewriteInstantiation(
    CVC5_UNUSED Node q,
    CVC5_UNUSED const std::vector<Node>& terms,
    Node inst,
    bool doVts)
{
  return d_parent->rewriteInstantiation(inst, doVts);
}

InstStrategyCegqi::InstStrategyCegqi(Env& env,
                                     QuantifiersState& qs,
                                     QuantifiersInferenceManager& qim,
                                     QuantifiersRegistry& qr,
                                     TermRegistry& tr)
    : QuantifiersModule(env, qs, qim, qr, tr),
      d_irew(new InstRewriterCegqi(this)),
      d_cbqi_set_quant_inactive(false),
      d_incomplete_check(false),
      d_added_cbqi_lemma(userContext()),
      d_small_const_multiplier(
          nodeManager()->mkConstReal(Rational(1) / Rational(1000000))),
      d_small_const(d_small_const_multiplier),
      d_freeDeltaLb(userContext(), false)
{
  d_check_vts_lemma_lc = false;
  if (options().quantifiers.cegqiNestedQE)
  {
    // initialize the trust proof generator if necessary
    if (d_env.isTheoryProofProducing())
    {
      d_nqetpg.reset(new TrustProofGenerator(
          env, TrustId::QUANTIFIERS_NESTED_QE_LEMMA, {}));
    }
    d_nestedQe.reset(new NestedQe(d_env));
  }
}

InstStrategyCegqi::~InstStrategyCegqi() {}

bool InstStrategyCegqi::needsCheck(Theory::Effort e)
{
  return e >= Theory::EFFORT_LAST_CALL;
}

QuantifiersModule::QEffort InstStrategyCegqi::needsModel(
    CVC5_UNUSED Theory::Effort e)
{
  size_t nquant = d_treg.getModel()->getNumAssertedQuantifiers();
  for (size_t i = 0; i < nquant; i++)
  {
    Node q = d_treg.getModel()->getAssertedQuantifier(i);
    if (doCbqi(q))
    {
      return QEFFORT_STANDARD;
    }
  }
  return QEFFORT_NONE;
}

bool InstStrategyCegqi::registerCbqiLemma(Node q)
{
  if (!hasAddedCbqiLemma(q))
  {
    NodeManager* nm = nodeManager();
    d_added_cbqi_lemma.insert(q);
    Trace("cegqi-debug") << "Do cbqi for " << q << std::endl;
    // add cbqi lemma
    // get the counterexample literal
    Node ceLit = getCounterexampleLiteral(q);
    Node ceBody = d_qreg.getInstConstantBody(q);
    if (!ceBody.isNull())
    {
      // add counterexample lemma
      Node lem =
          nodeManager()->mkNode(Kind::OR, {ceLit.negate(), ceBody.negate()});
      // require any decision on cel to be phase=true
      d_qim.addPendingPhaseRequirement(ceLit, true);
      Trace("cegqi-debug") << "Require phase " << ceLit << " = true."
                           << std::endl;
      // add counterexample lemma
      lem = rewrite(lem);
      Trace("cegqi-lemma") << "Counterexample lemma : " << lem << std::endl;
      registerCounterexampleLemma(q, lem);

      // compute dependencies between quantified formulas
      std::unordered_set<Node> ics;
      expr::getSubtermsKind(Kind::INST_CONSTANT, q, ics);
      d_parent_quant[q].clear();
      d_children_quant[q].clear();
      std::vector<Node> dep;
      for (const Node& ic : ics)
      {
        Node qi = ic.getAttribute(InstConstantAttribute());
        if (std::find(d_parent_quant[q].begin(), d_parent_quant[q].end(), qi)
            == d_parent_quant[q].end())
        {
          d_parent_quant[q].push_back(qi);
          d_children_quant[qi].push_back(q);
          // may not have added the CEX lemma, but the literal is created by
          // the following call regardless. One rare case where this can happen
          // is if both sygus-inst and CEGQI are being run in parallel, and
          // a parent quantified formula is not handled by CEGQI, but a child
          // is.
          Node qicel = getCounterexampleLiteral(qi);
          dep.push_back(qi);
          dep.push_back(qicel);
        }
      }
      if (!dep.empty())
      {
        // This lemma states that if the child is active, then the parent must
        // be asserted, in particular G => Q where G is the CEX literal for the
        // child and Q is the parent.
        Node dep_lemma =
            nm->mkNode(Kind::IMPLIES, ceLit, nm->mkNode(Kind::AND, dep));
        Trace("cegqi-lemma")
            << "Counterexample dependency lemma : " << dep_lemma << std::endl;
        d_qim.lemma(dep_lemma, InferenceId::QUANTIFIERS_CEGQI_CEX_DEP);
      }

      // must register all sub-quantifiers of counterexample lemma, register
      // their lemmas
      std::unordered_set<Node> quants;
      // do not get nested quantified formulas
      expr::getSubtermsKind(Kind::FORALL, lem, quants, false);
      for (const Node& ql : quants)
      {
        if (doCbqi(ql))
        {
          registerCbqiLemma(ql);
        }
      }
    }
    // The decision strategy for this quantified formula ensures that its
    // counterexample literal is decided on first. It is user-context dependent.
    std::map<Node, std::unique_ptr<DecisionStrategy>>::iterator itds =
        d_dstrat.find(q);
    DecisionStrategy* dlds = nullptr;
    if (itds == d_dstrat.end())
    {
      d_dstrat[q].reset(new DecisionStrategySingleton(
          d_env, "CexLiteral", ceLit, d_qstate.getValuation()));
      dlds = d_dstrat[q].get();
    }
    else
    {
      dlds = itds->second.get();
    }
    // it is appended to the list of strategies
    d_qim.getDecisionManager()->registerStrategy(
        DecisionManager::STRAT_QUANT_CEGQI_FEASIBLE, dlds);
    return true;
  }
  else
  {
    return false;
  }
}

void InstStrategyCegqi::reset_round(Theory::Effort effort)
{
  d_cbqi_set_quant_inactive = false;
  d_incomplete_check = false;
  d_active_quant.clear();
  // If a new strategy instance advances search, give its descendants
  // a chance before installing the ordinary counterexample lemmas.
  std::vector<Node> deferred;
  bool advanced = false;
  // check if any cbqi lemma has not been added yet
  FirstOrderModel* fm = d_treg.getModel();
  size_t nquant = fm->getNumAssertedQuantifiers();
  for (size_t i = 0; i < nquant; i++)
  {
    Node q = fm->getAssertedQuantifier(i);
    if (d_validated.find(q) != d_validated.end())
    {
      fm->setQuantifierActive(q, false);
      continue;
    }
    if (!doCbqi(q) || !fm->isQuantifierActive(q))
    {
      continue;
    }
    if (!hasAddedCbqiLemma(q) && LraStrategy::eligible(d_env, q))
    {
      if (effort != Theory::EFFORT_LAST_CALL) continue;
      if (!d_qstate.isInConflict() && d_triedStrategy.insert(q).second)
      {
        std::vector<Node> moves;
        if (NestedQe::hasNestedQuantification(q)
            && LraStrategy(d_env).check(q, true, moves))
        {
          Trace("cegqi-quant") << "Active LRA validated: " << q << std::endl;
          d_validated.insert(q);
          fm->setQuantifierActive(q, false);
          continue;
        }
        if (!d_qreg.getQuantAttributes().isQuantElimPartial(q)
            && LraStrategy(d_env).check(q, false, moves)
            && d_qim.getInstantiate()->addInstantiation(
                q, moves, InferenceId::QUANTIFIERS_INST_CEGQI))
        {
          Trace("cegqi-quant") << "Active LRA instance: " << q << std::endl;
          advanced = true;
        }
      }
      d_incomplete_check = true;
      deferred.push_back(q);
      continue;
    }
    d_active_quant[q] = true;
    Trace("cegqi-debug") << "Check quantified formula " << q << "..."
                         << std::endl;
    Node cel = getCounterexampleLiteral(q);
    bool value;
    if (d_qstate.getValuation().hasSatValue(cel, value))
    {
      Trace("cegqi-debug") << "...CE Literal has value " << value << std::endl;
      if (!value)
      {
        if (d_qstate.getValuation().isDecision(cel))
        {
          Trace("cegqi-warn")
              << "CBQI WARNING: Bad decision on CE Literal." << std::endl;
        }
        else
        {
          Trace("cegqi") << "Inactive : " << q << std::endl;
          fm->setQuantifierActive(q, false);
          d_cbqi_set_quant_inactive = true;
          d_active_quant.erase(q);
        }
      }
    }
    else
    {
      Trace("cegqi-debug") << "...CE Literal does not have value " << std::endl;
    }
  }

  // A suggested instance is never grounds for declaring a formula
  // satisfied. Fall back for every unresolved formula when search stalls.
  if (!advanced && !d_qstate.isInConflict())
  {
    for (Node q : deferred)
    {
      registerCbqiLemma(q);
    }
  }

  // refinement: only consider innermost active quantified formulas
  if (options().quantifiers.cegqiInnermost)
  {
    if (!d_children_quant.empty() && !d_active_quant.empty())
    {
      Trace("cegqi-debug") << "Find non-innermost quantifiers..." << std::endl;
      std::vector<Node> ninner;
      for (std::map<Node, bool>::iterator it = d_active_quant.begin();
           it != d_active_quant.end();
           ++it)
      {
        std::map<Node, std::vector<Node>>::iterator itc =
            d_children_quant.find(it->first);
        if (itc != d_children_quant.end())
        {
          for (unsigned j = 0; j < itc->second.size(); j++)
          {
            if (d_active_quant.find(itc->second[j]) != d_active_quant.end())
            {
              Trace("cegqi-debug") << "Do not consider " << it->first
                                   << " since it is not innermost ("
                                   << itc->second[j] << std::endl;
              ninner.push_back(it->first);
              break;
            }
          }
        }
      }
      Trace("cegqi-debug") << "Found " << ninner.size() << " non-innermost."
                           << std::endl;
      for (unsigned i = 0; i < ninner.size(); i++)
      {
        Assert(d_active_quant.find(ninner[i]) != d_active_quant.end());
        d_active_quant.erase(ninner[i]);
      }
      Assert(!d_active_quant.empty());
      Trace("cegqi-debug") << "...done removing." << std::endl;
    }
  }
  d_check_vts_lemma_lc = false;
}

void InstStrategyCegqi::check(CVC5_UNUSED Theory::Effort e, QEffort quant_e)
{
  if (quant_e == QEFFORT_STANDARD)
  {
    Assert(!d_qstate.isInConflict());
    if (d_active_quant.empty())
    {
      return;
    }
    beginCallDebug();
    size_t lastWaiting = d_qim.numPendingLemmas();
    for (int ee = 0; ee <= 1; ee++)
    {
      // for( unsigned i=0;
      // i<d_quantEngine->getModel()->getNumAssertedQuantifiers(); i++ ){
      //   Node q = d_quantEngine->getModel()->getAssertedQuantifier( i );
      //   if( doCbqi( q ) && d_quantEngine->getModel()->isQuantifierActive( q )
      //   ){
      for (std::map<Node, bool>::iterator it = d_active_quant.begin();
           it != d_active_quant.end();
           ++it)
      {
        Node q = it->first;
        Trace("cegqi") << "CEGQI : Process quantifier " << q[0] << " at effort "
                       << ee << std::endl;
        if (d_qreg.getQuantAttributes().isQuantElimPartial(q))
        {
          d_cbqi_set_quant_inactive = true;
          d_incomplete_check = true;
        }
        process(q, ee);
        if (d_qstate.isInConflict())
        {
          break;
        }
      }
      if (d_qstate.isInConflict() || d_qim.numPendingLemmas() > lastWaiting)
      {
        break;
      }
    }
    endCallDebug();
  }
}

bool InstStrategyCegqi::checkComplete(IncompleteId& incId)
{
  if (d_incomplete_check)
  {
    incId = IncompleteId::QUANTIFIERS_CEGQI;
    return false;
  }
  else
  {
    return true;
  }
}

bool InstStrategyCegqi::checkCompleteFor(Node q)
{
  std::map<Node, CegHandledStatus>::iterator it = d_do_cbqi.find(q);
  if (it != d_do_cbqi.end())
  {
    return it->second != CEG_UNHANDLED;
  }
  else
  {
    return false;
  }
}

void InstStrategyCegqi::checkOwnership(Node q)
{
  if (d_qreg.getOwner(q) == nullptr && doCbqi(q))
  {
    if (d_do_cbqi[q] == CEG_HANDLED)
    {
      // take full ownership of the quantified formula
      d_qreg.setOwner(q, this);
    }
  }
}

std::string InstStrategyCegqi::identify() const { return "cegqi"; }

void InstStrategyCegqi::preRegisterQuantifier(Node q)
{
  if (doCbqi(q))
  {
    if (processNestedQe(q, true))
    {
      // will process using nested quantifier elimination
      return;
    }
    if (LraStrategy::eligible(d_env, q))
    {
      return;
    }
    // register the cbqi lemma
    if (registerCbqiLemma(q))
    {
      Trace("cegqi") << "Registered cbqi lemma for quantifier : " << q
                     << std::endl;
    }
  }
}
TrustNode InstStrategyCegqi::rewriteInstantiation(Node inst, bool doVts)
{
  Node prevInst = inst;
  if (doVts)
  {
    // do virtual term substitution
    inst = rewrite(inst);
    Trace("quant-vts-debug") << "Rewrite vts symbols in " << inst << std::endl;
    VtsTermCache* vtc = d_treg.getVtsTermCache();
    inst = vtc->rewriteVtsSymbols(inst);
    Trace("quant-vts-debug") << "...got " << inst << std::endl;
  }
  if (prevInst != inst)
  {
    // not proof producing yet
    return TrustNode::mkTrustRewrite(prevInst, inst, nullptr);
  }
  return TrustNode::null();
}

InstantiationRewriter* InstStrategyCegqi::getInstRewriter() const
{
  return d_irew.get();
}

void InstStrategyCegqi::registerCounterexampleLemma(Node q, Node lem)
{
  // must register with the instantiator
  // must explicitly remove ITEs so that we record dependencies
  std::vector<Node> ce_vars;
  for (size_t i = 0, nics = d_qreg.getNumInstantiationConstants(q); i < nics;
       i++)
  {
    ce_vars.push_back(d_qreg.getInstantiationConstant(q, i));
  }
  // send the lemma
  d_qim.lemma(lem, InferenceId::QUANTIFIERS_CEGQI_CEX);
  // get the preprocessed form of the lemma we just sent
  std::vector<Node> skolems;
  std::vector<Node> skAsserts;
  Node ppLem =
      d_qstate.getValuation().getPreprocessedTerm(lem, skAsserts, skolems);
  std::vector<Node> lemp{ppLem};
  lemp.insert(lemp.end(), skAsserts.begin(), skAsserts.end());
  ppLem = nodeManager()->mkAnd(lemp);
  Trace("cegqi-debug") << "Counterexample lemma (post-preprocess): " << ppLem
                       << std::endl;
  std::vector<Node> auxLems;
  CegInstantiator* cinst = getInstantiator(q);
  cinst->registerCounterexampleLemma(ppLem, ce_vars, auxLems);
  for (size_t i = 0, size = auxLems.size(); i < size; i++)
  {
    Trace("cegqi-debug") << "Auxiliary CE lemma " << i << " : " << auxLems[i]
                         << std::endl;
    d_qim.addPendingLemma(auxLems[i], InferenceId::QUANTIFIERS_CEGQI_CEX_AUX);
  }
}

bool InstStrategyCegqi::doCbqi(Node q)
{
  std::map<Node, CegHandledStatus>::iterator it = d_do_cbqi.find(q);
  if (it == d_do_cbqi.end())
  {
    CegHandledStatus ret =
        CegInstantiator::isCbqiQuant(q, options().quantifiers.cegqiAll);
    Trace("cegqi-quant") << "doCbqi " << q << " returned " << ret << std::endl;
    d_do_cbqi[q] = ret;
    return ret != CEG_UNHANDLED;
  }
  return it->second != CEG_UNHANDLED;
}

void InstStrategyCegqi::process(Node q, int e)
{
  // If we are doing nested quantifier elimination, check if q was already
  // processed.
  if (processNestedQe(q, false))
  {
    // don't need to process this, since it has been reduced
    return;
  }
  // run the check
  if (e == 0)
  {
    CegInstantiator* cinst = getInstantiator(q);
    Trace("inst-alg") << "-> Run cegqi for " << q << std::endl;
    d_curr_quant = q;
    if (!cinst->check())
    {
      d_incomplete_check = true;
    }
    d_curr_quant = Node::null();
  }

  // now, process the bounding lemmas for virtual terms
  NodeManager* nm = nodeManager();
  VtsTermCache* vtc = d_treg.getVtsTermCache();
  if (e == 0)
  {
    // if the check was incomplete, process bounds at next effort level
    d_check_vts_lemma_lc = d_incomplete_check;
    // process the lower bound for free delta immediately
    Node delta = vtc->getVtsDelta(true, false);
    if (!delta.isNull())
    {
      if (!d_freeDeltaLb.get())
      {
        d_freeDeltaLb = true;
        Node zero = nm->mkConstReal(Rational(0));
        Node delta_lem = nm->mkNode(Kind::GT, delta, zero);
        d_qim.lemma(delta_lem, InferenceId::QUANTIFIERS_CEGQI_VTS_LB_DELTA);
      }
    }
  }
  else if (e == 1)
  {
    // minimize the free delta heuristically on demand
    if (d_check_vts_lemma_lc)
    {
      Trace("inst-alg") << "-> Minimize delta heuristic, for " << q
                        << std::endl;
      d_check_vts_lemma_lc = false;
      d_small_const =
          nm->mkNode(Kind::MULT, d_small_const, d_small_const_multiplier);
      d_small_const = rewrite(d_small_const);
      // heuristic for now, until we know how to do nested quantification
      Node delta = vtc->getVtsDelta(true, false);
      if (!delta.isNull())
      {
        Trace("quant-vts-debug")
            << "Delta lemma for " << d_small_const << std::endl;
        Node delta_lem_ub = nm->mkNode(Kind::LT, delta, d_small_const);
        d_qim.lemma(delta_lem_ub, InferenceId::QUANTIFIERS_CEGQI_VTS_UB_DELTA);
      }
      std::vector<Node> inf;
      vtc->getVtsTerms(inf, true, false, false);
      for (const Node& i : inf)
      {
        Trace("quant-vts-debug")
            << "Infinity lemma for " << i << " " << d_small_const << std::endl;
        Node inf_lem_lb = nm->mkNode(
            Kind::GT,
            i,
            nm->mkConstReal(Rational(1) / d_small_const.getConst<Rational>()));
        d_qim.lemma(inf_lem_lb, InferenceId::QUANTIFIERS_CEGQI_VTS_LB_INF);
      }
    }
  }
}

Node InstStrategyCegqi::getCounterexampleLiteral(Node q)
{
  std::map<Node, Node>::iterator it = d_ce_lit.find(q);
  if (it != d_ce_lit.end())
  {
    return it->second;
  }
  NodeManager* nm = nodeManager();
  Node g = NodeManager::mkDummySkolem("g", nm->booleanType());
  // ensure that it is a SAT literal
  Node ceLit = d_qstate.getValuation().ensureLiteral(g);
  d_ce_lit[q] = ceLit;
  return ceLit;
}

CegInstantiator* InstStrategyCegqi::getInstantiator(Node q)
{
  std::map<Node, std::unique_ptr<CegInstantiator>>::iterator it =
      d_cinst.find(q);
  if (it == d_cinst.end())
  {
    d_cinst[q].reset(
        new CegInstantiator(d_env, q, d_qstate, d_qim, d_qreg, d_treg));
    return d_cinst[q].get();
  }
  return it->second.get();
}

bool InstStrategyCegqi::processNestedQe(Node q, bool isPreregister)
{
  if (d_nestedQe != nullptr)
  {
    if (isPreregister)
    {
      // If at preregister, we are done if we have nested quantification.
      // We will process nested quantification.
      return NestedQe::hasNestedQuantification(q);
    }
    // if not a preregister, we process, which may trigger quantifier
    // elimination in subsolvers.
    std::vector<Node> lems;
    if (d_nestedQe->process(q, lems))
    {
      // add lemmas to process
      for (const Node& lem : lems)
      {
        d_qim.addPendingLemma(lem,
                              InferenceId::QUANTIFIERS_CEGQI_NESTED_QE,
                              LemmaProperty::NONE,
                              d_nqetpg.get());
      }
      // don't need to process this, since it has been reduced
      return true;
    }
  }
  return false;
}

}  // namespace quantifiers
}  // namespace theory
}  // namespace cvc5::internal
