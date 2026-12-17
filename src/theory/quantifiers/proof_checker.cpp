/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Implementation of quantifiers proof checker.
 */

#include "theory/quantifiers/proof_checker.h"

#include "expr/node_algorithm.h"
#include "expr/skolem_manager.h"
#include "proof/valid_witness_proof_generator.h"
#include "theory/builtin/proof_checker.h"
#include "theory/quantifiers/skolemize.h"

using namespace cvc5::internal::kind;

namespace cvc5::internal {
namespace theory {
namespace quantifiers {

namespace {

/**
 * Helper for isCaptureAvoiding below, where scope is the set of variables
 * bound by the binders of the original term that n occurs in.
 */
bool isCaptureAvoidingRec(
    TNode n,
    const std::unordered_map<TNode, std::unordered_set<Node>>& fvs,
    std::unordered_set<TNode>& scope)
{
  std::unordered_set<TNode> visited;
  std::vector<TNode> visit{n};
  while (!visit.empty())
  {
    TNode cur = visit.back();
    visit.pop_back();
    if (!expr::hasBoundVar(cur) || !visited.insert(cur).second)
    {
      continue;
    }
    if (cur.getKind() == Kind::BOUND_VARIABLE)
    {
      auto it = fvs.find(cur);
      if (it != fvs.end())
      {
        for (const Node& v : it->second)
        {
          if (scope.find(v) != scope.end())
          {
            // a free variable of the term substituted for cur is captured
            return false;
          }
        }
      }
    }
    else if (cur.isClosure())
    {
      std::vector<TNode> added;
      for (const TNode& v : cur[0])
      {
        if (fvs.find(v) != fvs.end())
        {
          // The binder shadows a substituted variable. A substitution that
          // ignores binders would replace v in the binder and its scope.
          return false;
        }
        if (scope.insert(v).second)
        {
          added.push_back(v);
        }
      }
      bool ret = true;
      for (size_t i = 1, nchild = cur.getNumChildren(); i < nchild && ret; i++)
      {
        ret = isCaptureAvoidingRec(cur[i], fvs, scope);
      }
      for (const TNode& v : added)
      {
        scope.erase(v);
      }
      if (!ret)
      {
        return false;
      }
    }
    else
    {
      if (cur.hasOperator())
      {
        visit.push_back(cur.getOperator());
      }
      visit.insert(visit.end(), cur.begin(), cur.end());
    }
  }
  return true;
}

/**
 * Returns true if substituting each variable x in the domain of fvs in n by a
 * term whose free variables are among fvs[x], as Node::substitute does, is
 * capture-avoiding. This is the case if no binder in n binds a variable in the
 * domain of fvs, and no binder in n binds a free variable of the term
 * substituted for an occurrence of a variable in its scope.
 */
bool isCaptureAvoiding(
    TNode n, const std::unordered_map<TNode, std::unordered_set<Node>>& fvs)
{
  if (fvs.empty())
  {
    return true;
  }
  std::unordered_set<TNode> scope;
  return isCaptureAvoidingRec(n, fvs, scope);
}

/**
 * Helper for isAlphaRenaming below, where scope maps each variable that is
 * bound at n after renaming to the variable of the original term it renames.
 */
bool isAlphaRenamingRec(TNode n,
                        const std::unordered_map<TNode, TNode>& renaming,
                        std::unordered_map<TNode, TNode>& scope)
{
  std::unordered_set<TNode> visited;
  std::vector<TNode> visit{n};
  while (!visit.empty())
  {
    TNode cur = visit.back();
    visit.pop_back();
    if (!expr::hasBoundVar(cur) || !visited.insert(cur).second)
    {
      continue;
    }
    if (cur.getKind() == Kind::BOUND_VARIABLE)
    {
      auto itr = renaming.find(cur);
      TNode rcur = itr == renaming.end() ? cur : itr->second;
      // After renaming, this occurrence must be bound by the binder that binds
      // it in the original term. If it is free, it must remain unchanged.
      auto its = scope.find(rcur);
      if (its == scope.end() ? rcur != cur : its->second != cur)
      {
        return false;
      }
    }
    else if (cur.isClosure())
    {
      // the renamed variables of this binder, mapped to their original
      std::unordered_map<TNode, TNode> bound;
      // the previous entries in scope that this binder overrides
      std::vector<std::pair<TNode, TNode>> prev;
      for (const TNode& v : cur[0])
      {
        auto itr = renaming.find(v);
        TNode rv = itr == renaming.end() ? v : itr->second;
        auto itb = bound.find(rv);
        if (itb != bound.end())
        {
          if (itb->second != v)
          {
            // two variables of the binder are renamed to the same variable
            return false;
          }
          continue;
        }
        bound[rv] = v;
        auto its = scope.find(rv);
        prev.emplace_back(rv, its == scope.end() ? TNode::null() : its->second);
        scope[rv] = v;
      }
      bool ret = true;
      for (size_t i = 1, nchild = cur.getNumChildren(); i < nchild && ret; i++)
      {
        ret = isAlphaRenamingRec(cur[i], renaming, scope);
      }
      for (const std::pair<TNode, TNode>& p : prev)
      {
        if (p.second.isNull())
        {
          scope.erase(p.first);
        }
        else
        {
          scope[p.first] = p.second;
        }
      }
      if (!ret)
      {
        return false;
      }
    }
    else
    {
      if (cur.hasOperator())
      {
        visit.push_back(cur.getOperator());
      }
      visit.insert(visit.end(), cur.begin(), cur.end());
    }
  }
  return true;
}

/**
 * Returns true if renaming each variable x in the domain of renaming to
 * renaming[x] in n, including in the variable lists of binders, as
 * Node::substitute does, results in a term that is alpha-equivalent to n.
 * This is the case if every bound occurrence of a variable in n is bound by
 * the same binder after renaming, and every free occurrence of a variable in n
 * is unchanged and remains free.
 */
bool isAlphaRenaming(TNode n, const std::unordered_map<TNode, TNode>& renaming)
{
  if (renaming.empty())
  {
    return true;
  }
  std::unordered_map<TNode, TNode> scope;
  return isAlphaRenamingRec(n, renaming, scope);
}

}  // namespace

QuantifiersProofRuleChecker::QuantifiersProofRuleChecker(NodeManager* nm)
    : ProofRuleChecker(nm)
{
}

void QuantifiersProofRuleChecker::registerTo(ProofChecker* pc)
{
  // add checkers
  pc->registerChecker(ProofRule::SKOLEM_INTRO, this);
  pc->registerChecker(ProofRule::SKOLEMIZE, this);
  pc->registerChecker(ProofRule::INSTANTIATE, this);
  pc->registerChecker(ProofRule::ALPHA_EQUIV, this);
  pc->registerChecker(ProofRule::QUANT_VAR_REORDERING, this);
  pc->registerChecker(ProofRule::EXISTS_STRING_LENGTH, this);
}

Node QuantifiersProofRuleChecker::checkInternal(
    ProofRule id,
    const std::vector<Node>& children,
    const std::vector<Node>& args)
{
  if (id == ProofRule::SKOLEM_INTRO)
  {
    Assert(children.empty());
    Assert(args.size() == 1);
    Node t = SkolemManager::getUnpurifiedForm(args[0]);
    return args[0].eqNode(t);
  }
  else if (id == ProofRule::SKOLEMIZE)
  {
    Assert(children.size() == 1);
    Assert(args.empty());
    // must use negated FORALL
    if (children[0].getKind() != Kind::NOT
        || children[0][0].getKind() != Kind::FORALL)
    {
      return Node::null();
    }
    Node q = children[0][0];
    std::vector<Node> vars(q[0].begin(), q[0].end());
    std::vector<Node> skolems = Skolemize::getSkolemConstants(q);
    Node res = q[1].substitute(
        vars.begin(), vars.end(), skolems.begin(), skolems.end());
    res = res.notNode();
    return res;
  }
  else if (id == ProofRule::INSTANTIATE)
  {
    Assert(children.size() == 1);
    // note we may have more arguments than just the term vector
    if (children[0].getKind() != Kind::FORALL || args.empty())
    {
      return Node::null();
    }
    if (args[0].getKind() != Kind::SEXPR
        || args[0].getNumChildren() != children[0][0].getNumChildren())
    {
      return Node::null();
    }
    Node body = children[0][1];
    std::vector<Node> vars;
    std::vector<Node> subs;
    for (size_t i = 0, nc = children[0][0].getNumChildren(); i < nc; i++)
    {
      // the terms must have the types of the variables
      if (args[0][i].getType() != children[0][0][i].getType())
      {
        return Node::null();
      }
      vars.push_back(children[0][0][i]);
      subs.push_back(args[0][i]);
    }
    // The substitution below ignores binders, so it must not cross a binder of
    // body that shadows a variable or captures a free variable of a term.
    if (expr::hasClosure(body))
    {
      std::unordered_map<TNode, std::unordered_set<Node>> fvs;
      for (size_t i = 0, nvars = vars.size(); i < nvars; i++)
      {
        if (vars[i] != subs[i])
        {
          expr::getFreeVariables(subs[i], fvs[vars[i]]);
        }
      }
      if (!isCaptureAvoiding(body, fvs))
      {
        return Node::null();
      }
    }
    Node inst =
        body.substitute(vars.begin(), vars.end(), subs.begin(), subs.end());
    return inst;
  }
  else if (id == ProofRule::ALPHA_EQUIV)
  {
    Assert(children.empty());
    Assert(args.size() == 3);
    // must be lists of the same length
    if (args[1].getKind() != Kind::SEXPR || args[2].getKind() != Kind::SEXPR
        || args[1].getNumChildren() != args[2].getNumChildren())
    {
      return Node::null();
    }
    // arguments must be lists of bound variables that are pairwise unique
    std::unordered_set<Node> allVars[2];
    std::vector<Node> vars;
    std::vector<Node> newVars;
    std::unordered_map<TNode, TNode> renaming;
    for (size_t i = 0, nargs = args[1].getNumChildren(); i < nargs; i++)
    {
      for (size_t j = 1; j <= 2; j++)
      {
        Node v = args[j][i];
        std::unordered_set<Node>& av = allVars[j - 1];
        if (v.getKind() != Kind::BOUND_VARIABLE || av.find(v) != av.end())
        {
          return Node::null();
        }
        av.insert(v);
      }
      // a variable must be renamed to a variable of the same type
      if (args[1][i].getType() != args[2][i].getType())
      {
        return Node::null();
      }
      vars.push_back(args[1][i]);
      newVars.push_back(args[2][i]);
      if (args[1][i] != args[2][i])
      {
        renaming[args[1][i]] = args[2][i];
      }
    }
    // the renaming must preserve the binding structure of args[0]
    if (!isAlphaRenaming(args[0], renaming))
    {
      return Node::null();
    }
    Node renamedBody = args[0].substitute(
        vars.begin(), vars.end(), newVars.begin(), newVars.end());
    return args[0].eqNode(renamedBody);
  }
  else if (id == ProofRule::QUANT_VAR_REORDERING)
  {
    Assert(children.empty());
    Assert(args.size() == 1);
    Node eq = args[0];
    if (eq.getKind() != Kind::EQUAL || eq[0].getKind() != Kind::FORALL
        || eq[1].getKind() != Kind::FORALL || eq[0][1] != eq[1][1])
    {
      return Node::null();
    }
    std::unordered_set<Node> varSet1(eq[0][0].begin(), eq[0][0].end());
    std::unordered_set<Node> varSet2(eq[1][0].begin(), eq[1][0].end());
    // cannot have repetition
    if (varSet1.size() != eq[0][0].getNumChildren()
        || varSet2.size() != eq[1][0].getNumChildren())
    {
      return Node::null();
    }
    if (varSet1 != varSet2)
    {
      return Node::null();
    }
    return eq;
  }
  else if (id == ProofRule::EXISTS_STRING_LENGTH)
  {
    Node k = ValidWitnessProofGenerator::mkSkolem(nodeManager(), id, args);
    Node exists =
        ValidWitnessProofGenerator::mkAxiom(nodeManager(), k, id, args);
    return exists;
  }

  // no rule
  return Node::null();
}

}  // namespace quantifiers
}  // namespace theory
}  // namespace cvc5::internal
