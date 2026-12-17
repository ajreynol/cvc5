/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Black box testing of the proof node updater.
 */

#include <unordered_map>

#include "proof/proof.h"
#include "proof/proof_node.h"
#include "proof/proof_node_algorithm.h"
#include "proof/proof_node_manager.h"
#include "proof/proof_node_updater.h"
#include "test_smt.h"
#include "util/rational.h"

namespace cvc5::internal {
namespace test {

/**
 * A callback that, at post-visit, replaces a REFL step by a SCOPE without
 * assumptions around a separate REFL proof of the same fact.
 */
class EmptyScopeCallback : public ProofNodeUpdaterCallback
{
 public:
  EmptyScopeCallback(ProofNodeManager* pnm) : d_pnm(pnm) {}
  bool shouldUpdatePost(std::shared_ptr<ProofNode> pn,
                        CVC5_UNUSED const std::vector<Node>& fa) override
  {
    return pn->getRule() == ProofRule::REFL;
  }
  bool updatePost(Node res,
                  CVC5_UNUSED ProofRule id,
                  CVC5_UNUSED const std::vector<Node>& children,
                  const std::vector<Node>& args,
                  CDProof* cdp) override
  {
    std::shared_ptr<ProofNode> refl =
        d_pnm->mkNode(ProofRule::REFL, {}, args, res);
    cdp->addProof(d_pnm->mkNode(ProofRule::SCOPE, {refl}, {}, res));
    return true;
  }

 private:
  ProofNodeManager* d_pnm;
};

class TestProofBlackProofNodeUpdater : public TestSmtNoFinishInit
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
    d_a = d_skolemManager->mkDummySkolem("a", bt);
    d_b = d_skolemManager->mkDummySkolem("b", bt);
  }

  /** Is the proof pn acyclic? */
  static bool isAcyclic(const ProofNode* pn)
  {
    // maps proof nodes to false if they are on the current path, and to true
    // once all their descendants are visited
    std::unordered_map<const ProofNode*, bool> visited;
    // the current path, with the index of the next child to visit
    std::vector<std::pair<const ProofNode*, size_t>> visit;
    visit.emplace_back(pn, 0);
    visited[pn] = false;
    while (!visit.empty())
    {
      std::pair<const ProofNode*, size_t>& cur = visit.back();
      const std::vector<std::shared_ptr<ProofNode>>& cs =
          cur.first->getChildren();
      if (cur.second == cs.size())
      {
        visited[cur.first] = true;
        visit.pop_back();
        continue;
      }
      const ProofNode* c = cs[cur.second].get();
      cur.second++;
      auto it = visited.find(c);
      if (it == visited.end())
      {
        visited[c] = false;
        visit.emplace_back(c, 0);
      }
      else if (!it->second)
      {
        return false;
      }
    }
    return true;
  }

  ProofNodeManager* d_pnm;
  Node d_a;
  Node d_b;
};

TEST_F(TestProofBlackProofNodeUpdater, merge_child_with_same_conclusion)
{
  // The callback replaces the REFL step for (= a a) at post-visit by
  //   (SCOPE (REFL a))
  // whose child proves the same fact as the root. Merging must not replace
  // that child by the root, which would make the root its own child.
  Node eq = d_a.eqNode(d_a);
  std::shared_ptr<ProofNode> pf = d_pnm->mkNode(ProofRule::REFL, {}, {d_a}, eq);
  EmptyScopeCallback cb(d_pnm);
  ProofNodeUpdater pnu(d_slvEngine->getEnv(), cb, true);
  // We process the updated proof a second time, where the callback updates the
  // REFL step below the SCOPE in the same way.
  for (size_t i = 0; i < 2; i++)
  {
    pnu.process(pf);
    ASSERT_EQ(pf->getRule(), ProofRule::SCOPE);
    ASSERT_EQ(pf->getResult(), eq);
    ASSERT_EQ(pf->getChildren().size(), 1u);
    ASSERT_NE(pf->getChildren()[0], pf);
    ASSERT_EQ(pf->getChildren()[0]->getRule(), ProofRule::REFL);
    ASSERT_TRUE(isAcyclic(pf.get()));
    std::vector<Node> assumptions;
    expr::getFreeAssumptions(pf.get(), assumptions);
    ASSERT_TRUE(assumptions.empty());
  }
}

TEST_F(TestProofBlackProofNodeUpdater, and_elim_over_unary_and_intro)
{
  // AND_INTRO with one premise concludes that premise, here (and a b). The
  // premise of the AND_INTRO does not prove the conclusion a of the AND_ELIM,
  // so pre-simplification cannot replace the AND_ELIM by it.
  Node ab = d_nodeManager->mkNode(Kind::AND, d_a, d_b);
  Node zero = d_nodeManager->mkConstInt(Rational(0));
  for (bool merge : {false, true})
  {
    std::shared_ptr<ProofNode> pab = d_pnm->mkAssume(ab);
    std::shared_ptr<ProofNode> intro =
        d_pnm->mkNode(ProofRule::AND_INTRO, {pab}, {}, ab);
    std::shared_ptr<ProofNode> pf =
        d_pnm->mkNode(ProofRule::AND_ELIM, {intro}, {zero}, d_a);
    ProofNodeUpdaterCallback cb;
    ProofNodeUpdater pnu(d_slvEngine->getEnv(), cb, merge);
    pnu.process(pf);
    ASSERT_EQ(pf->getRule(), ProofRule::AND_ELIM);
    ASSERT_EQ(pf->getResult(), d_a);
    ASSERT_EQ(pf->getChildren().size(), 1u);
    ASSERT_EQ(pf->getChildren()[0]->getResult(), ab);
    ASSERT_TRUE(isAcyclic(pf.get()));
    std::vector<Node> assumptions;
    expr::getFreeAssumptions(pf.get(), assumptions);
    ASSERT_EQ(assumptions, std::vector<Node>{ab});
  }
}

TEST_F(TestProofBlackProofNodeUpdater, and_elim_over_and_intro)
{
  // When merging subproofs, (AND_ELIM 1 (AND_INTRO (ASSUME a) (ASSUME b))) is
  // simplified to (ASSUME b).
  Node ab = d_nodeManager->mkNode(Kind::AND, d_a, d_b);
  Node one = d_nodeManager->mkConstInt(Rational(1));
  std::shared_ptr<ProofNode> intro =
      d_pnm->mkNode(ProofRule::AND_INTRO,
                    {d_pnm->mkAssume(d_a), d_pnm->mkAssume(d_b)},
                    {},
                    ab);
  std::shared_ptr<ProofNode> pf =
      d_pnm->mkNode(ProofRule::AND_ELIM, {intro}, {one}, d_b);
  ProofNodeUpdaterCallback cb;
  ProofNodeUpdater pnu(d_slvEngine->getEnv(), cb, true);
  pnu.process(pf);
  ASSERT_EQ(pf->getRule(), ProofRule::ASSUME);
  ASSERT_EQ(pf->getResult(), d_b);
}

}  // namespace test
}  // namespace cvc5::internal
