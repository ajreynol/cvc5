/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * White box testing of the final proof callback, in particular its check of
 * the eigenvariable condition for congruence over binders.
 */

#include <memory>
#include <vector>

#include "options/proof_options.h"
#include "options/smt_options.h"
#include "proof/proof_node.h"
#include "proof/proof_node_manager.h"
#include "smt/env.h"
#include "smt/proof_final_callback.h"
#include "smt/proof_manager.h"
#include "test_smt.h"
#include "theory/builtin/proof_checker.h"
#include "theory/uf/proof_checker.h"
#include "util/rational.h"

namespace cvc5::internal {

using namespace theory;

namespace test {

class TestProofWhiteFinalCallback : public TestSmt
{
 protected:
  void SetUp() override
  {
    TestSmt::SetUp();
    d_opts.write_smt().proofMode = options::ProofMode::FULL;
    d_opts.write_smt().produceProofs = true;
    d_env = std::make_unique<Env>(d_nodeManager.get(), &d_opts);
    d_pfm = std::make_unique<smt::PfManager>(*d_env);
    d_env->finishInit(d_pfm.get());
    NodeManager* nm = d_nodeManager.get();
    d_btchecker = std::make_unique<builtin::BuiltinProofRuleChecker>(
        nm, d_env->getRewriter(), *d_env);
    d_btchecker->registerTo(d_env->getProofNodeManager()->getChecker());
    d_ufchecker = std::make_unique<uf::UfProofRuleChecker>(nm);
    d_ufchecker->registerTo(d_env->getProofNodeManager()->getChecker());
    d_x = nm->mkBoundVar("x", nm->integerType());
    d_y = nm->mkBoundVar("y", nm->integerType());
    d_zero = nm->mkConstInt(Rational(0));
  }

  void TearDown() override
  {
    d_ufchecker.reset();
    d_btchecker.reset();
    d_pfm.reset();
    d_env.reset();
    TestSmt::TearDown();
  }

  /** Make (forall ((v Int)) body) */
  Node mkForall(const Node& v, const Node& body)
  {
    NodeManager* nm = d_nodeManager.get();
    return nm->mkNode(Kind::FORALL, nm->mkNode(Kind::BOUND_VAR_LIST, v), body);
  }

  /**
   * Make a congruence step over (forall ((v Int)) body), where body is the
   * left hand side of the equality proven by pbody.
   */
  std::shared_ptr<ProofNode> mkForallCong(const Node& v,
                                          std::shared_ptr<ProofNode> pbody)
  {
    ProofNodeManager* pnm = d_env->getProofNodeManager();
    Node q = mkForall(v, pbody->getResult()[0]);
    std::shared_ptr<ProofNode> pcong =
        pnm->mkNode(ProofRule::CONG, {pbody}, {q});
    EXPECT_TRUE(pcong != nullptr);
    return pcong;
  }

  /** Run the final callback on pn. */
  void finalize(std::shared_ptr<ProofNode> pn)
  {
    smt::ProofFinalCallback cb(*d_env);
    cb.initializeUpdate();
    cb.finalize(pn);
  }

  Options d_opts;
  std::unique_ptr<Env> d_env;
  std::unique_ptr<smt::PfManager> d_pfm;
  std::unique_ptr<builtin::BuiltinProofRuleChecker> d_btchecker;
  std::unique_ptr<uf::UfProofRuleChecker> d_ufchecker;
  Node d_x;
  Node d_y;
  Node d_zero;
};

TEST_F(TestProofWhiteFinalCallback, eigenvariable_violation)
{
  ProofNodeManager* pnm = d_env->getProofNodeManager();
  // (= x 0) |- (= (= x 0) true), lifted over (forall ((x Int)) (= x 0)),
  // which would wrongly conclude
  // (= (forall ((x Int)) (= x 0)) (forall ((x Int)) true)).
  Node a = d_x.eqNode(d_zero);
  std::shared_ptr<ProofNode> pa = pnm->mkAssume(a);
  std::shared_ptr<ProofNode> pt = pnm->mkNode(ProofRule::TRUE_INTRO, {pa}, {});
  std::shared_ptr<ProofNode> pcong = mkForallCong(d_x, pt);
  ASSERT_DEATH(finalize(pcong), "eigenvariable condition");
}

TEST_F(TestProofWhiteFinalCallback, eigenvariable_discharged)
{
  ProofNodeManager* pnm = d_env->getProofNodeManager();
  // The assumption (= x 0) is discharged by SCOPE before the congruence, so
  // the body equality holds for all x.
  Node a = d_x.eqNode(d_zero);
  std::shared_ptr<ProofNode> pa = pnm->mkAssume(a);
  std::shared_ptr<ProofNode> pt = pnm->mkNode(ProofRule::TRUE_INTRO, {pa}, {});
  std::vector<Node> assumps{a};
  std::shared_ptr<ProofNode> ps = pnm->mkScope(pt, assumps);
  std::shared_ptr<ProofNode> pst = pnm->mkNode(ProofRule::TRUE_INTRO, {ps}, {});
  std::shared_ptr<ProofNode> pcong = mkForallCong(d_x, pst);
  finalize(pcong);
}

TEST_F(TestProofWhiteFinalCallback, eigenvariable_other_var)
{
  ProofNodeManager* pnm = d_env->getProofNodeManager();
  // The open assumption (= y 0) does not mention the variable x bound by the
  // congruence.
  Node a = d_y.eqNode(d_zero);
  std::shared_ptr<ProofNode> pa = pnm->mkAssume(a);
  std::shared_ptr<ProofNode> pt = pnm->mkNode(ProofRule::TRUE_INTRO, {pa}, {});
  std::shared_ptr<ProofNode> pcong = mkForallCong(d_x, pt);
  finalize(pcong);
}

TEST_F(TestProofWhiteFinalCallback, eigenvariable_bound_in_assumption)
{
  ProofNodeManager* pnm = d_env->getProofNodeManager();
  // The open assumption (forall ((x Int)) (= x 0)) mentions x only as a bound
  // variable.
  Node a = mkForall(d_x, d_x.eqNode(d_zero));
  std::shared_ptr<ProofNode> pa = pnm->mkAssume(a);
  std::shared_ptr<ProofNode> pt = pnm->mkNode(ProofRule::TRUE_INTRO, {pa}, {});
  std::shared_ptr<ProofNode> pcong = mkForallCong(d_x, pt);
  finalize(pcong);
}

}  // namespace test
}  // namespace cvc5::internal
