/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Black box testing of the utilities for resolution proofs.
 */

#include <algorithm>

#include "proof/proof.h"
#include "proof/proof_checker.h"
#include "proof/proof_node.h"
#include "proof/proof_node_algorithm.h"
#include "proof/proof_node_manager.h"
#include "proof/resolution_proofs_util.h"
#include "test_smt.h"

namespace cvc5::internal {
namespace test {

class TestProofBlackResolutionProofsUtil : public TestSmtNoFinishInit
{
 protected:
  void SetUp() override
  {
    TestSmtNoFinishInit::SetUp();
    d_slvEngine->setOption("produce-proofs", "true");
    d_slvEngine->setOption("proof-check", "eager");
    d_slvEngine->finishInit();
    d_pnm = d_slvEngine->getEnv().getProofNodeManager();
    TypeNode bt = d_nodeManager->booleanType();
    d_l0 = d_skolemManager->mkDummySkolem("l0", bt);
    d_l1 = d_skolemManager->mkDummySkolem("l1", bt);
    d_l2 = d_skolemManager->mkDummySkolem("l2", bt);
    d_l3 = d_skolemManager->mkDummySkolem("l3", bt);
    d_true = d_nodeManager->mkConst(true);
  }

  /**
   * Eliminate the crowding literals of the CHAIN_M_RESOLUTION step with the
   * given children and arguments, whose conclusion is args[0] with the
   * literals targetLits. Return the proof of the result from the steps added
   * by proof::eliminateCrowdingLits, which must be closed with respect to the
   * children.
   */
  std::shared_ptr<ProofNode> eliminate(bool reorder,
                                       const std::vector<Node>& children,
                                       const std::vector<Node>& args,
                                       const std::vector<Node>& targetLits)
  {
    // the arguments of the CHAIN_RESOLUTION step with the same premises
    std::vector<Node> pols;
    std::vector<Node> pivots;
    for (size_t i = 1, nargs = args.size(); i < nargs; i += 2)
    {
      pols.push_back(args[i]);
      pivots.push_back(args[i + 1]);
    }
    NodeManager* nm = d_nodeManager.get();
    Node chain = d_pnm->getChecker()->checkDebug(
        ProofRule::CHAIN_RESOLUTION,
        children,
        {nm->mkNode(Kind::SEXPR, pols), nm->mkNode(Kind::SEXPR, pivots)});
    EXPECT_EQ(chain.getKind(), Kind::OR);
    std::vector<Node> clauseLits(chain.begin(), chain.end());
    CDProof cdp(d_slvEngine->getEnv());
    Node res = proof::eliminateCrowdingLits(
        nm, reorder, clauseLits, targetLits, children, args, &cdp, d_pnm);
    EXPECT_EQ(res, args[0]);
    std::shared_ptr<ProofNode> pf = cdp.getProofFor(res);
    std::vector<Node> assumptions;
    expr::getFreeAssumptions(pf.get(), assumptions);
    for (const Node& a : assumptions)
    {
      EXPECT_NE(std::find(children.begin(), children.end(), a), children.end())
          << a;
    }
    return pf;
  }

  ProofNodeManager* d_pnm;
  Node d_l0;
  Node d_l1;
  Node d_l2;
  Node d_l3;
  Node d_true;
};

TEST_F(TestProofBlackResolutionProofsUtil, eliminate_crowding_lits)
{
  // The example of the documentation of eliminateCrowdingLits:
  //
  //  (or l0 l0 l0 l1 l2)  (or (not l0) l1)  (not l1)
  //  ----------------------------------------------- CHAIN_M_RESOLUTION
  //                        l2
  //
  // The crowding literal l0 is eliminated by the second premise, so the
  // first premise is factored directly, without a resolution before it.
  NodeManager* nm = d_nodeManager.get();
  std::vector<Node> children{
      nm->mkNode(Kind::OR, {d_l0, d_l0, d_l0, d_l1, d_l2}),
      nm->mkNode(Kind::OR, d_l0.notNode(), d_l1),
      d_l1.notNode()};
  std::vector<Node> args{d_l2, d_true, d_l0, d_true, d_l1};
  // reordering does not move the eliminator of l0, which brings in l1
  for (bool reorder : {false, true})
  {
    std::shared_ptr<ProofNode> pf = eliminate(reorder, children, args, {d_l2});
    // the steps of the documentation:
    //   (CHAIN_RESOLUTION
    //     (FACTORING (CHAIN_RESOLUTION (FACTORING c0) c1)) c2)
    ASSERT_EQ(pf->getRule(), ProofRule::CHAIN_RESOLUTION);
    ASSERT_EQ(pf->getChildren().size(), 2u);
    ASSERT_EQ(pf->getChildren()[1]->getResult(), children[2]);
    std::shared_ptr<ProofNode> fact = pf->getChildren()[0];
    ASSERT_EQ(fact->getRule(), ProofRule::FACTORING);
    ASSERT_EQ(fact->getResult(), nm->mkNode(Kind::OR, d_l1, d_l2));
    std::shared_ptr<ProofNode> res1 = fact->getChildren()[0];
    ASSERT_EQ(res1->getRule(), ProofRule::CHAIN_RESOLUTION);
    ASSERT_EQ(res1->getChildren().size(), 2u);
    ASSERT_EQ(res1->getChildren()[1]->getResult(), children[1]);
    std::shared_ptr<ProofNode> fact0 = res1->getChildren()[0];
    ASSERT_EQ(fact0->getRule(), ProofRule::FACTORING);
    ASSERT_EQ(fact0->getResult(), nm->mkNode(Kind::OR, d_l0, d_l1, d_l2));
    ASSERT_EQ(fact0->getChildren()[0]->getResult(), children[0]);
  }
}

TEST_F(TestProofBlackResolutionProofsUtil, eliminate_crowding_lits_move)
{
  //  (or l0 l0 l1 l2)  (or (not l0) l3)  (not l1)
  //  -------------------------------------------- CHAIN_M_RESOLUTION
  //                    (or l2 l3)
  //
  // The crowding literal l0 is eliminated by the second premise, whose other
  // literal is in the conclusion, so that reordering moves it to the end.
  NodeManager* nm = d_nodeManager.get();
  std::vector<Node> children{nm->mkNode(Kind::OR, {d_l0, d_l0, d_l1, d_l2}),
                             nm->mkNode(Kind::OR, d_l0.notNode(), d_l3),
                             d_l1.notNode()};
  Node conc = nm->mkNode(Kind::OR, d_l2, d_l3);
  std::vector<Node> args{conc, d_true, d_l0, d_true, d_l1};
  // Without reordering, the first premise is factored directly:
  //   (CHAIN_RESOLUTION (FACTORING c0) c1 c2)
  std::shared_ptr<ProofNode> pf =
      eliminate(false, children, args, {d_l2, d_l3});
  ASSERT_EQ(pf->getRule(), ProofRule::CHAIN_RESOLUTION);
  ASSERT_EQ(pf->getChildren().size(), 3u);
  ASSERT_EQ(pf->getChildren()[0]->getRule(), ProofRule::FACTORING);
  ASSERT_EQ(pf->getChildren()[0]->getResult(),
            nm->mkNode(Kind::OR, d_l0, d_l1, d_l2));
  // With reordering:
  //   (CHAIN_RESOLUTION (FACTORING (CHAIN_RESOLUTION c0 c2)) c1)
  pf = eliminate(true, children, args, {d_l2, d_l3});
  ASSERT_EQ(pf->getRule(), ProofRule::CHAIN_RESOLUTION);
  ASSERT_EQ(pf->getChildren().size(), 2u);
  ASSERT_EQ(pf->getChildren()[1]->getResult(), children[1]);
  std::shared_ptr<ProofNode> fact = pf->getChildren()[0];
  ASSERT_EQ(fact->getRule(), ProofRule::FACTORING);
  ASSERT_EQ(fact->getResult(), nm->mkNode(Kind::OR, d_l0, d_l2));
  std::shared_ptr<ProofNode> res1 = fact->getChildren()[0];
  ASSERT_EQ(res1->getRule(), ProofRule::CHAIN_RESOLUTION);
  ASSERT_EQ(res1->getChildren().size(), 2u);
  ASSERT_EQ(res1->getChildren()[0]->getResult(), children[0]);
  ASSERT_EQ(res1->getChildren()[1]->getResult(), children[2]);
}

}  // namespace test
}  // namespace cvc5::internal
