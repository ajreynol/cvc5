/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Unit tests for the proofs produced by the proof equality engine and by the
 * conversion of equality engine proofs.
 */

#include <algorithm>
#include <memory>

#include "proof/proof.h"
#include "proof/proof_node.h"
#include "proof/proof_node_algorithm.h"
#include "proof/proof_step_buffer.h"
#include "proof/trust_id.h"
#include "proof/trust_node.h"
#include "smt/env.h"
#include "test_smt.h"
#include "theory/uf/eq_proof.h"
#include "theory/uf/equality_engine.h"
#include "theory/uf/proof_equality_engine.h"
#include "util/rational.h"

namespace cvc5::internal {

using namespace theory::eq;

namespace test {

class TestTheoryBlackUfProofEqualityEngine : public TestSmtNoFinishInit
{
 protected:
  void SetUp() override
  {
    TestSmtNoFinishInit::SetUp();
    d_slvEngine->setOption("produce-proofs", "true");
    d_slvEngine->setOption("proof-check", "eager");
    d_slvEngine->finishInit();
    TypeNode u = d_nodeManager->mkSort("U");
    d_a = d_nodeManager->mkDummySkolem("a", u);
    d_b = d_nodeManager->mkDummySkolem("b", u);
    d_c = d_nodeManager->mkDummySkolem("c", u);
    d_d = d_nodeManager->mkDummySkolem("d", u);
    d_e = d_nodeManager->mkDummySkolem("e", u);
    d_f =
        d_nodeManager->mkDummySkolem("f", d_nodeManager->mkFunctionType(u, u));
    d_p = d_nodeManager->mkDummySkolem("p", d_nodeManager->booleanType());
    d_false = d_nodeManager->mkConst(false);
    d_true = d_nodeManager->mkConst(true);
    d_trustArg = mkTrustId(d_nodeManager.get(), TrustId::THEORY_LEMMA);
    Env& env = d_slvEngine->getEnv();
    d_ee = std::make_unique<EqualityEngine>(
        env, env.getContext(), "testProofEqEngine", false);
    d_ee->addFunctionKind(Kind::APPLY_UF);
    d_pfee = std::make_unique<ProofEqEngine>(env, *d_ee);
  }

  /** The application of f to t. */
  Node apply(Node f, Node t)
  {
    return d_nodeManager->mkNode(Kind::APPLY_UF, f, t);
  }

  /** An equality engine proof step with the given rule and conclusion. */
  std::shared_ptr<EqProof> mkEqProof(
      MergeReasonType id,
      Node n,
      const std::vector<std::shared_ptr<EqProof>>& children = {})
  {
    std::shared_ptr<EqProof> pf = std::make_shared<EqProof>();
    pf->d_id = id;
    pf->d_node = n;
    pf->d_children = children;
    return pf;
  }

  /** An equality engine proof of the assumption n. */
  std::shared_ptr<EqProof> mkEqAssumption(Node n)
  {
    return mkEqProof(MERGED_THROUGH_EQUALITY, n);
  }

  /**
   * Check that pf proves exactly conc and that its free assumptions are
   * exactly assumps.
   */
  void checkProof(std::shared_ptr<ProofNode> pf,
                  Node conc,
                  const std::vector<Node>& assumps)
  {
    ASSERT_NE(pf, nullptr);
    ASSERT_EQ(pf->getResult(), conc);
    std::vector<Node> fassumps;
    expr::getFreeAssumptions(pf.get(), fassumps);
    std::sort(fassumps.begin(), fassumps.end());
    fassumps.erase(std::unique(fassumps.begin(), fassumps.end()),
                   fassumps.end());
    std::vector<Node> expected(assumps.begin(), assumps.end());
    std::sort(expected.begin(), expected.end());
    ASSERT_EQ(fassumps, expected);
  }

  /**
   * Check that the conversion of eqp concludes exactly conc, from exactly the
   * free assumptions assumps.
   */
  void checkEqProof(const EqProof& eqp,
                    Node conc,
                    const std::vector<Node>& assumps)
  {
    CDProof cdp(d_slvEngine->getEnv());
    Node res = eqp.addToProof(&cdp);
    ASSERT_EQ(res, conc);
    checkProof(cdp.getProofFor(res), conc, assumps);
  }

  /**
   * Check that trn has kind tnk, that it proves exactly proven, and that its
   * proof concludes proven and is closed.
   */
  void checkTrustNode(TrustNode trn, TrustNodeKind tnk, Node proven)
  {
    ASSERT_FALSE(trn.isNull());
    ASSERT_EQ(trn.getKind(), tnk);
    ASSERT_EQ(trn.getProven(), proven);
    checkProof(trn.toProofNode(), proven, {});
  }

  Node d_a, d_b, d_c, d_d, d_e, d_f, d_p;
  Node d_false, d_true;
  /** The trust identifier argument of TRUST steps */
  Node d_trustArg;
  std::unique_ptr<EqualityEngine> d_ee;
  std::unique_ptr<ProofEqEngine> d_pfee;
};

TEST_F(TestTheoryBlackUfProofEqualityEngine, theory_diseq_false_on_left)
{
  // (= false (= x y)) from (= x 1) and (= y 2)
  TypeNode intType = d_nodeManager->integerType();
  Node x = d_nodeManager->mkDummySkolem("x", intType);
  Node y = d_nodeManager->mkDummySkolem("y", intType);
  Node xeq = x.eqNode(d_nodeManager->mkConstInt(Rational(1)));
  Node yeq = y.eqNode(d_nodeManager->mkConstInt(Rational(2)));
  std::shared_ptr<EqProof> eqp =
      mkEqProof(MERGED_THROUGH_TRANS,
                d_false.eqNode(x.eqNode(y)),
                {mkEqAssumption(xeq), mkEqAssumption(yeq)});
  checkEqProof(*eqp, x.eqNode(y).notNode(), {xeq, yeq});
}

TEST_F(TestTheoryBlackUfProofEqualityEngine, diseq_reversed_substitution)
{
  // (not (= d c)) from (not (= a b)), (= a e), (= e c) and (= b d), where the
  // substitution turns (= a b) into (= c d)
  Node deqab = d_a.eqNode(d_b).notNode();
  Node ae = d_a.eqNode(d_e);
  Node ec = d_e.eqNode(d_c);
  Node bd = d_b.eqNode(d_d);
  Node conc = d_d.eqNode(d_c).notNode();
  std::shared_ptr<EqProof> eqp = mkEqProof(MERGED_THROUGH_TRANS,
                                           conc,
                                           {mkEqAssumption(deqab),
                                            mkEqAssumption(ae),
                                            mkEqAssumption(ec),
                                            mkEqAssumption(bd)});
  checkEqProof(*eqp, conc, {deqab, ae, ec, bd});
}

TEST_F(TestTheoryBlackUfProofEqualityEngine, buffered_fact_helper_step)
{
  // (= (f (f a)) (f (f b))) from (= a b), via the helper step
  // (= (f a) (f b))
  Node fa = apply(d_f, d_a);
  Node fb = apply(d_f, d_b);
  Node ffa = apply(d_f, fa);
  Node ffb = apply(d_f, fb);
  Node ab = d_a.eqNode(d_b);
  Node fab = fa.eqNode(fb);
  Node ffab = ffa.eqNode(ffb);
  std::vector<Node> cargs;
  ProofRule cr = expr::getCongRule(fa, cargs);
  ProofStepBuffer psb;
  psb.addStep(cr, {ab}, cargs, fab);
  psb.addStep(cr, {fab}, cargs, ffab);
  d_pfee->assertFact(ffab, ab, psb);
  TrustNode trn = d_pfee->explain(ffab);
  checkTrustNode(trn,
                 TrustNodeKind::PROP_EXP,
                 d_nodeManager->mkNode(Kind::IMPLIES, ab, ffab));
}

TEST_F(TestTheoryBlackUfProofEqualityEngine, unconditional_conflict)
{
  // a conflict whose proof of false has no premises
  TrustNode trn =
      d_pfee->assertConflict(ProofRule::TRUST, {}, {d_trustArg, d_false});
  checkTrustNode(trn, TrustNodeKind::CONFLICT, d_true.notNode());
}

TEST_F(TestTheoryBlackUfProofEqualityEngine, refuting_lemma)
{
  // a lemma concluding false from the unexplained premise (not p)
  Node np = d_p.notNode();
  TrustNode trn = d_pfee->assertLemma(
      d_false, ProofRule::TRUST, {np}, {np}, {d_trustArg, d_false});
  checkTrustNode(trn, TrustNodeKind::LEMMA, np.notNode());
}

TEST_F(TestTheoryBlackUfProofEqualityEngine, reflexive_fact)
{
  // (= b b) asserted with the premise (not p) while b is not yet a term of
  // the equality engine
  Node bb = d_b.eqNode(d_b);
  Node np = d_p.notNode();
  ASSERT_FALSE(d_ee->hasTerm(d_b));
  d_pfee->assertFact(bb, ProofRule::TRUST, {np}, {d_trustArg, bb});
  TrustNode trn = d_pfee->explain(bb);
  checkTrustNode(trn,
                 TrustNodeKind::PROP_EXP,
                 d_nodeManager->mkNode(Kind::IMPLIES, d_true, bb));
}

}  // namespace test
}  // namespace cvc5::internal
