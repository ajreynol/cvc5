/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Unit tests for the internal proof rule checkers.
 */

#include "proof/proof_checker.h"
#include "proof/proof_node_manager.h"
#include "smt/env.h"
#include "test_smt.h"
#include "util/rational.h"

namespace cvc5::internal {
namespace test {

class TestProofBlackRuleChecker : public TestSmtNoFinishInit
{
 protected:
  void SetUp() override
  {
    TestSmtNoFinishInit::SetUp();
    d_slvEngine->setOption("produce-proofs", "true");
    d_slvEngine->finishInit();
    d_checker = d_slvEngine->getEnv().getProofNodeManager()->getChecker();
    NodeManager* nm = d_nodeManager.get();
    TypeNode it = nm->integerType();
    TypeNode bt = nm->booleanType();
    d_true = nm->mkConst(true);
    d_false = nm->mkConst(false);
    d_zero = nm->mkConstInt(Rational(0));
    d_one = nm->mkConstInt(Rational(1));
    d_a = NodeManager::mkDummySkolem("a", it);
    d_A = NodeManager::mkDummySkolem("A", bt);
    d_B = NodeManager::mkDummySkolem("B", bt);
    d_C = NodeManager::mkDummySkolem("C", bt);
  }

  Node check(ProofRule id,
             const std::vector<Node>& children,
             const std::vector<Node>& args)
  {
    return d_checker->checkDebug(id, children, args);
  }

  Node mkAdd(const Node& s, const Node& t)
  {
    return d_nodeManager->mkNode(Kind::ADD, s, t);
  }

  ProofChecker* d_checker;
  Node d_true, d_false, d_zero, d_one;
  /** Free constants */
  Node d_a, d_A, d_B, d_C;
};

TEST_F(TestProofBlackRuleChecker, scope)
{
  NodeManager* nm = d_nodeManager.get();
  Node ab = nm->mkNode(Kind::AND, d_A, d_B);
  ASSERT_EQ(check(ProofRule::SCOPE, {d_C}, {}), d_C);
  ASSERT_EQ(check(ProofRule::SCOPE, {d_C}, {d_A, d_B}),
            nm->mkNode(Kind::IMPLIES, ab, d_C));
  ASSERT_EQ(check(ProofRule::SCOPE, {d_false}, {d_A, d_B}), ab.notNode());
  ASSERT_EQ(check(ProofRule::SCOPE, {d_true}, {d_A}),
            nm->mkNode(Kind::IMPLIES, d_A, d_true));
  // the premise and the assumptions must be formulas
  for (const Node& t : {d_zero, d_one, mkAdd(d_one, d_one)})
  {
    ASSERT_TRUE(check(ProofRule::SCOPE, {t}, {}).isNull()) << t;
    ASSERT_TRUE(check(ProofRule::SCOPE, {t}, {d_A}).isNull()) << t;
    ASSERT_TRUE(check(ProofRule::SCOPE, {d_C}, {d_A, t}).isNull()) << t;
  }
}

TEST_F(TestProofBlackRuleChecker, macro_sr_pred_intro)
{
  NodeManager* nm = d_nodeManager.get();
  Node two = nm->mkConstInt(Rational(2));
  Node three = nm->mkConstInt(Rational(3));
  Node eq = mkAdd(d_one, two).eqNode(three);
  ASSERT_EQ(check(ProofRule::MACRO_SR_PRED_INTRO, {}, {eq}), eq);
  // with a substitution a -> 1
  Node eqa = mkAdd(d_a, two).eqNode(three);
  ASSERT_EQ(check(ProofRule::MACRO_SR_PRED_INTRO, {d_a.eqNode(d_one)}, {eqa}),
            eqa);
  ASSERT_TRUE(check(ProofRule::MACRO_SR_PRED_INTRO, {}, {eqa}).isNull());
  ASSERT_TRUE(check(ProofRule::MACRO_SR_PRED_INTRO,
                    {},
                    {mkAdd(d_one, d_one).eqNode(three)})
                  .isNull());
  // terms that rewrite to a constant that is not a Boolean are not proven
  for (const Node& t :
       {mkAdd(d_one, two), mkAdd(d_zero, d_zero), d_one, d_zero})
  {
    ASSERT_TRUE(check(ProofRule::MACRO_SR_PRED_INTRO, {}, {t}).isNull()) << t;
  }
}

}  // namespace test
}  // namespace cvc5::internal
