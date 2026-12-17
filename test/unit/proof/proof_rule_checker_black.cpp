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
    d_P = NodeManager::mkDummySkolem("P", nm->mkFunctionType(it, bt));
    d_R = NodeManager::mkDummySkolem("R", nm->mkFunctionType({it, it}, bt));
    d_g = NodeManager::mkDummySkolem("g", nm->mkFunctionType(it, it));
    d_x = NodeManager::mkBoundVar("x", it);
    d_y = NodeManager::mkBoundVar("y", it);
    d_z = NodeManager::mkBoundVar("z", it);
    d_u = NodeManager::mkBoundVar("u", it);
    d_v = NodeManager::mkBoundVar("v", it);
    d_w = NodeManager::mkBoundVar("w", bt);
  }

  Node check(ProofRule id,
             const std::vector<Node>& children,
             const std::vector<Node>& args)
  {
    return d_checker->checkDebug(id, children, args);
  }

  Node mkBinder(Kind k, const std::vector<Node>& vars, const Node& body)
  {
    return d_nodeManager->mkNode(
        k, d_nodeManager->mkNode(Kind::BOUND_VAR_LIST, vars), body);
  }

  Node mkForall(const std::vector<Node>& vars, const Node& body)
  {
    return mkBinder(Kind::FORALL, vars, body);
  }

  Node mkExists(const std::vector<Node>& vars, const Node& body)
  {
    return mkBinder(Kind::EXISTS, vars, body);
  }

  Node mkSexpr(const std::vector<Node>& ts)
  {
    return d_nodeManager->mkNode(Kind::SEXPR, ts);
  }

  Node mkP(const Node& t)
  {
    return d_nodeManager->mkNode(Kind::APPLY_UF, d_P, t);
  }

  Node mkR(const Node& s, const Node& t)
  {
    return d_nodeManager->mkNode(Kind::APPLY_UF, d_R, s, t);
  }

  Node mkAdd(const Node& s, const Node& t)
  {
    return d_nodeManager->mkNode(Kind::ADD, s, t);
  }

  ProofChecker* d_checker;
  Node d_true, d_false, d_zero, d_one;
  /** Free constants */
  Node d_a, d_A, d_B, d_C, d_P, d_R, d_g;
  /** Bound variables, all of integer type except d_w */
  Node d_x, d_y, d_z, d_u, d_v, d_w;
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

TEST_F(TestProofBlackRuleChecker, instantiate)
{
  NodeManager* nm = d_nodeManager.get();
  // forall x. exists y. x != y
  Node q = mkForall({d_x}, mkExists({d_y}, d_x.eqNode(d_y).notNode()));
  ASSERT_EQ(check(ProofRule::INSTANTIATE, {q}, {mkSexpr({d_a})}),
            mkExists({d_y}, d_a.eqNode(d_y).notNode()));
  // the free variable z is not captured
  ASSERT_EQ(check(ProofRule::INSTANTIATE, {q}, {mkSexpr({d_z})}),
            mkExists({d_y}, d_z.eqNode(d_y).notNode()));
  // the free variable y is captured by the inner binder
  ASSERT_TRUE(check(ProofRule::INSTANTIATE, {q}, {mkSexpr({d_y})}).isNull());
  ASSERT_TRUE(check(ProofRule::INSTANTIATE, {q}, {mkSexpr({mkAdd(d_y, d_one)})})
                  .isNull());
  // the term must have the sort of the variable
  ASSERT_TRUE(check(ProofRule::INSTANTIATE, {q}, {mkSexpr({d_true})}).isNull());
  ASSERT_TRUE(check(ProofRule::INSTANTIATE, {q}, {mkSexpr({d_w})}).isNull());

  // nested binders: forall x. exists y. forall z. (R x y) or (P z)
  Node body2 = nm->mkNode(Kind::OR, mkR(d_x, d_y), mkP(d_z));
  Node q2 = mkForall({d_x}, mkExists({d_y}, mkForall({d_z}, body2)));
  Node t = mkAdd(d_u, d_a);
  ASSERT_EQ(
      check(ProofRule::INSTANTIATE, {q2}, {mkSexpr({t})}),
      mkExists({d_y},
               mkForall({d_z}, nm->mkNode(Kind::OR, mkR(t, d_y), mkP(d_z)))));
  ASSERT_TRUE(check(ProofRule::INSTANTIATE, {q2}, {mkSexpr({d_z})}).isNull());
  ASSERT_TRUE(check(ProofRule::INSTANTIATE, {q2}, {mkSexpr({d_y})}).isNull());

  // forall x y. (R x y) and (exists z. P z): z is bound where neither x nor
  // y occurs, so it is not captured
  Node ez = mkExists({d_z}, mkP(d_z));
  Node q3 = mkForall({d_x, d_y}, nm->mkNode(Kind::AND, mkR(d_x, d_y), ez));
  ASSERT_EQ(check(ProofRule::INSTANTIATE, {q3}, {mkSexpr({d_z, d_y})}),
            nm->mkNode(Kind::AND, mkR(d_z, d_y), ez));
  // simultaneous substitution of x and y
  ASSERT_EQ(check(ProofRule::INSTANTIATE, {q3}, {mkSexpr({d_y, d_x})}),
            nm->mkNode(Kind::AND, mkR(d_y, d_x), ez));
  ASSERT_TRUE(
      check(ProofRule::INSTANTIATE, {q3}, {mkSexpr({d_a, d_w})}).isNull());

  // forall x. (P x) and (exists x. P x): the inner binder shadows x
  Node q4 = mkForall(
      {d_x}, nm->mkNode(Kind::AND, mkP(d_x), mkExists({d_x}, mkP(d_x))));
  ASSERT_TRUE(check(ProofRule::INSTANTIATE, {q4}, {mkSexpr({d_a})}).isNull());

  // forall x. (lambda y. x + y) = g: the lambda binder captures y
  Node lam = mkBinder(Kind::LAMBDA, {d_y}, mkAdd(d_x, d_y));
  Node q5 = mkForall({d_x}, lam.eqNode(d_g));
  ASSERT_EQ(check(ProofRule::INSTANTIATE, {q5}, {mkSexpr({d_z})}),
            mkBinder(Kind::LAMBDA, {d_y}, mkAdd(d_z, d_y)).eqNode(d_g));
  ASSERT_TRUE(check(ProofRule::INSTANTIATE, {q5}, {mkSexpr({d_y})}).isNull());
}

TEST_F(TestProofBlackRuleChecker, alpha_equiv)
{
  NodeManager* nm = d_nodeManager.get();
  // forall x. exists y. R x y
  Node f1 = mkForall({d_x}, mkExists({d_y}, mkR(d_x, d_y)));
  ASSERT_EQ(check(ProofRule::ALPHA_EQUIV,
                  {},
                  {f1, mkSexpr({d_x, d_y}), mkSexpr({d_u, d_v})}),
            f1.eqNode(mkForall({d_u}, mkExists({d_v}, mkR(d_u, d_v)))));
  // swapping the names of x and y
  ASSERT_EQ(check(ProofRule::ALPHA_EQUIV,
                  {},
                  {f1, mkSexpr({d_x, d_y}), mkSexpr({d_y, d_x})}),
            f1.eqNode(mkForall({d_y}, mkExists({d_x}, mkR(d_y, d_x)))));
  // x renamed to y is captured by the inner binder
  ASSERT_TRUE(
      check(ProofRule::ALPHA_EQUIV, {}, {f1, mkSexpr({d_x}), mkSexpr({d_y})})
          .isNull());
  // the new variable must have the same sort
  ASSERT_TRUE(
      check(ProofRule::ALPHA_EQUIV, {}, {f1, mkSexpr({d_x}), mkSexpr({d_w})})
          .isNull());

  // forall x. x = y, where y is free
  Node f2 = mkForall({d_x}, d_x.eqNode(d_y));
  ASSERT_EQ(
      check(ProofRule::ALPHA_EQUIV, {}, {f2, mkSexpr({d_x}), mkSexpr({d_z})}),
      f2.eqNode(mkForall({d_z}, d_z.eqNode(d_y))));
  // renaming x to y captures the free variable y
  ASSERT_TRUE(
      check(ProofRule::ALPHA_EQUIV, {}, {f2, mkSexpr({d_x}), mkSexpr({d_y})})
          .isNull());
  // free variables cannot be renamed
  ASSERT_TRUE(
      check(ProofRule::ALPHA_EQUIV, {}, {f2, mkSexpr({d_y}), mkSexpr({d_z})})
          .isNull());
  ASSERT_TRUE(check(ProofRule::ALPHA_EQUIV,
                    {},
                    {f2, mkSexpr({d_x, d_y}), mkSexpr({d_y, d_x})})
                  .isNull());

  // (forall x. P x) and (forall y. P y): x and y are bound in disjoint scopes
  Node f3 = nm->mkNode(
      Kind::AND, mkForall({d_x}, mkP(d_x)), mkForall({d_y}, mkP(d_y)));
  Node py = mkForall({d_y}, mkP(d_y));
  ASSERT_EQ(
      check(ProofRule::ALPHA_EQUIV, {}, {f3, mkSexpr({d_x}), mkSexpr({d_y})}),
      f3.eqNode(nm->mkNode(Kind::AND, py, py)));

  // forall x y. R x y: renaming x to y merges two variables
  Node f4 = mkForall({d_x, d_y}, mkR(d_x, d_y));
  ASSERT_TRUE(
      check(ProofRule::ALPHA_EQUIV, {}, {f4, mkSexpr({d_x}), mkSexpr({d_y})})
          .isNull());
  Node f4z = f4.eqNode(mkForall({d_z, d_y}, mkR(d_z, d_y)));
  ASSERT_EQ(
      check(ProofRule::ALPHA_EQUIV, {}, {f4, mkSexpr({d_x}), mkSexpr({d_z})}),
      f4z);
  // a variable may be renamed to itself
  ASSERT_EQ(check(ProofRule::ALPHA_EQUIV,
                  {},
                  {f4, mkSexpr({d_x, d_y}), mkSexpr({d_z, d_y})}),
            f4z);
}

}  // namespace test
}  // namespace cvc5::internal
