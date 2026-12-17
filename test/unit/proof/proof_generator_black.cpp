/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Unit tests for proof step buffers and proof generators.
 */

#include <algorithm>
#include <unordered_set>

#include "context/context.h"
#include "expr/node_manager.h"
#include "proof/buffered_proof_generator.h"
#include "proof/proof.h"
#include "proof/proof_checker.h"
#include "proof/proof_node.h"
#include "proof/proof_node_algorithm.h"
#include "proof/proof_node_manager.h"
#include "proof/proof_step_buffer.h"
#include "test_smt.h"

namespace cvc5::internal {
namespace test {

class TestProofBlackProofGenerator : public TestSmtNoFinishInit
{
 protected:
  void SetUp() override
  {
    TestSmtNoFinishInit::SetUp();
    d_slvEngine->setOption("produce-proofs", "true");
    // check each proof step against its conclusion when it is constructed
    d_slvEngine->setOption("proof-check", "eager");
    d_slvEngine->finishInit();
    NodeManager* nm = d_nodeManager.get();
    TypeNode intType = nm->integerType();
    d_x = nm->mkDummySkolem("x", intType);
    d_y = nm->mkDummySkolem("y", intType);
    d_z = nm->mkDummySkolem("z", intType);
    d_p = nm->mkDummySkolem("p", nm->booleanType());
    d_q = nm->mkDummySkolem("q", nm->booleanType());
  }

  Env& env() { return d_slvEngine->getEnv(); }

  /**
   * Check that pf proves expected, that each of its steps is valid with
   * respect to its conclusion, and that its free assumptions are included in
   * assumps.
   */
  void checkProof(std::shared_ptr<ProofNode> pf,
                  const Node& expected,
                  const std::vector<Node>& assumps)
  {
    ASSERT_NE(pf, nullptr);
    ASSERT_EQ(pf->getResult(), expected);
    ProofChecker* pc = env().getProofNodeManager()->getChecker();
    std::unordered_set<ProofNode*> visited;
    std::vector<ProofNode*> visit{pf.get()};
    while (!visit.empty())
    {
      ProofNode* cur = visit.back();
      visit.pop_back();
      if (!visited.insert(cur).second)
      {
        continue;
      }
      std::vector<Node> cres;
      for (const std::shared_ptr<ProofNode>& c : cur->getChildren())
      {
        cres.push_back(c->getResult());
        visit.push_back(c.get());
      }
      Node res = pc->checkDebug(
          cur->getRule(), cres, cur->getArguments(), cur->getResult());
      ASSERT_EQ(res, cur->getResult())
          << "step " << cur->getRule() << " does not prove its conclusion";
    }
    std::vector<Node> fassumps;
    expr::getFreeAssumptions(pf.get(), fassumps);
    for (const Node& a : fassumps)
    {
      ASSERT_NE(std::find(assumps.begin(), assumps.end(), a), assumps.end())
          << "unexpected free assumption " << a;
    }
  }

  Node d_x, d_y, d_z, d_p, d_q;
};

TEST_F(TestProofBlackProofGenerator, step_buffer_pop_symmetric)
{
  Node xy = d_x.eqNode(d_y);
  Node yx = d_y.eqNode(d_x);
  for (bool pol : {true, false})
  {
    Node f = pol ? xy : xy.notNode();
    Node fs = pol ? yx : yx.notNode();
    ProofStepBuffer psb(nullptr, true, true);
    ASSERT_TRUE(psb.addStep(ProofRule::ASSUME, {}, {f}, f));
    // the symmetric conclusion is a duplicate while the step is buffered
    ASSERT_FALSE(psb.addStep(ProofRule::ASSUME, {}, {fs}, fs));
    ASSERT_EQ(psb.getNumSteps(), 1);
    psb.popStep();
    ASSERT_EQ(psb.getNumSteps(), 0);
    // after popping, neither orientation is a duplicate
    ASSERT_TRUE(psb.addStep(ProofRule::ASSUME, {}, {fs}, fs));
    ASSERT_EQ(psb.getNumSteps(), 1);
    psb.popStep();
    ASSERT_TRUE(psb.addStep(ProofRule::ASSUME, {}, {f}, f));
    ASSERT_EQ(psb.getNumSteps(), 1);
    // without automatic symmetry, both orientations may be buffered, and
    // popping one of them does not affect the other
    ProofStepBuffer psbn(nullptr, true, false);
    ASSERT_TRUE(psbn.addStep(ProofRule::ASSUME, {}, {f}, f));
    ASSERT_TRUE(psbn.addStep(ProofRule::ASSUME, {}, {fs}, fs));
    psbn.popStep();
    ASSERT_EQ(psbn.getNumSteps(), 1);
    ASSERT_FALSE(psbn.addStep(ProofRule::ASSUME, {}, {f}, f));
    ASSERT_TRUE(psbn.addStep(ProofRule::ASSUME, {}, {fs}, fs));
    ASSERT_EQ(psbn.getNumSteps(), 2);
  }
}

TEST_F(TestProofBlackProofGenerator, buffered_generator_symmetric_request)
{
  Node xy = d_x.eqNode(d_y);
  Node yz = d_y.eqNode(d_z);
  Node xz = d_x.eqNode(d_z);
  Node zx = d_z.eqNode(d_x);
  for (bool mkUniqueAssume : {false, true})
  {
    context::Context ctx;
    BufferedProofGenerator bpg(env(), &ctx, mkUniqueAssume, true);
    ASSERT_TRUE(bpg.addStep(xz, ProofStep(ProofRule::TRANS, {xy, yz}, {})));
    ASSERT_TRUE(bpg.hasProofFor(zx));
    std::shared_ptr<ProofNode> pf = bpg.getProofFor(zx);
    checkProof(pf, zx, {xy, yz});
    // the stored step is used for its own conclusion, followed by symmetry
    ASSERT_EQ(pf->getRule(), ProofRule::SYMM);
    ASSERT_EQ(pf->getChildren()[0]->getRule(), ProofRule::TRANS);
    ASSERT_EQ(pf->getChildren()[0]->getResult(), xz);
    // the stored orientation is unchanged
    checkProof(bpg.getProofFor(xz), xz, {xy, yz});
  }
  // without automatic symmetry, only the stored orientation has a proof
  context::Context ctx;
  BufferedProofGenerator bpg(env(), &ctx, false, false);
  ASSERT_TRUE(bpg.addStep(xz, ProofStep(ProofRule::TRANS, {xy, yz}, {})));
  ASSERT_FALSE(bpg.hasProofFor(zx));
  ASSERT_EQ(bpg.getProofFor(zx), nullptr);
  checkProof(bpg.getProofFor(xz), xz, {xy, yz});
}

}  // namespace test
}  // namespace cvc5::internal
