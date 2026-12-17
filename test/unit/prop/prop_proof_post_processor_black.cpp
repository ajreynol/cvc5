/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Black box testing of the post-processing of the prop engine's proofs.
 */

#include "proof/lazy_proof.h"
#include "proof/proof.h"
#include "proof/proof_node.h"
#include "proof/proof_node_algorithm.h"
#include "proof/proof_node_manager.h"
#include "prop/proof_post_processor.h"
#include "test_smt.h"

namespace cvc5::internal {
namespace test {

class TestPropBlackProofPostProcessor : public TestSmtNoFinishInit
{
 protected:
  void SetUp() override
  {
    TestSmtNoFinishInit::SetUp();
    d_slvEngine->setOption("produce-proofs", "true");
    d_slvEngine->setOption("proof-check", "eager");
    d_slvEngine->finishInit();
  }
};

TEST_F(TestPropBlackProofPostProcessor, process_twice)
{
  Env& env = d_slvEngine->getEnv();
  ProofNodeManager* pnm = env.getProofNodeManager();
  Node p = d_skolemManager->mkDummySkolem("p", d_nodeManager->booleanType());
  Node nnp = p.notNode().notNode();
  Node nnnnp = nnp.notNode().notNode();
  // The CNF proof of p is provided by a proof generator, whose proof has the
  // premise (not (not p)). The CNF proof also has a step for that premise.
  CDProof gen(env);
  gen.addStep(p, ProofRule::NOT_NOT_ELIM, {nnp}, {});
  LazyCDProof cnf(env);
  cnf.addLazyStep(p, &gen);
  cnf.addStep(nnp, ProofRule::NOT_NOT_ELIM, {nnnnp}, {});
  prop::ProofPostprocess ppp(env, &cnf);
  // a leaf of the SAT proof
  std::shared_ptr<ProofNode> pf = pnm->mkAssume(p);
  ppp.process(pf);
  // the leaf is replaced by the CNF proof of p, which is not traversed further
  ASSERT_EQ(pf->getRule(), ProofRule::NOT_NOT_ELIM);
  ASSERT_EQ(pf->getChildren().size(), 1u);
  std::shared_ptr<ProofNode> premise = pf->getChildren()[0];
  ASSERT_EQ(premise->getRule(), ProofRule::ASSUME);
  ASSERT_EQ(premise->getResult(), nnp);
  // the premise is the one of the proof of the generator
  std::shared_ptr<ProofNode> genPf = gen.getProofFor(p);
  ASSERT_EQ(genPf->getChildren().size(), 1u);
  ASSERT_EQ(genPf->getChildren()[0], premise);
  // processing the same proof again must not traverse the CNF proof either,
  // which would update the premise shared with the proof of the generator
  ppp.process(pf);
  ASSERT_EQ(pf->getRule(), ProofRule::NOT_NOT_ELIM);
  ASSERT_EQ(pf->getChildren().size(), 1u);
  ASSERT_EQ(pf->getChildren()[0], premise);
  ASSERT_EQ(premise->getRule(), ProofRule::ASSUME);
  ASSERT_EQ(genPf->getChildren()[0], premise);
  std::vector<Node> assumptions;
  expr::getFreeAssumptions(pf.get(), assumptions);
  ASSERT_EQ(assumptions, std::vector<Node>{nnp});
}

}  // namespace test
}  // namespace cvc5::internal
