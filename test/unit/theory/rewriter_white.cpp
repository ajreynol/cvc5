/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * White box testing of the core rewriter.
 */

#include "test_smt.h"
#include "theory/theory_rewriter.h"
#include "util/rational.h"

namespace cvc5::internal {
namespace test {

using namespace theory;

class TestTheoryWhiteRewriter : public TestSmt
{
};

#ifdef CVC5_ASSERTIONS
TEST_F(TestTheoryWhiteRewriter, preRewriteType)
{
  struct BadRewriter : NoOpTheoryRewriter
  {
    BadRewriter(NodeManager* nm) : NoOpTheoryRewriter(nm, THEORY_BOOL) {}
    RewriteResponse preRewrite(TNode n) override
    {
      return RewriteResponse(REWRITE_DONE,
                             n.getNodeManager()->mkConstInt(Rational(0)));
    }
  };
  Node p = d_nodeManager->mkVar("p", d_nodeManager->booleanType());
  Rewriter* rr = d_slvEngine->getEnv().getRewriter();
  ASSERT_DEATH(
      {
        BadRewriter bad(d_nodeManager.get());
        rr->registerTheoryRewriter(THEORY_BOOL, &bad);
        rr->rewrite(p.notNode());
      },
      "Pre-rewriting .* does not preserve type");
}
#endif

TEST_F(TestTheoryWhiteRewriter, equalityChainSubsumption)
{
  Rewriter* rr = d_slvEngine->getEnv().getRewriter();
  for (bool largerFirst : {true, false})
  {
    TypeNode boolean = d_nodeManager->booleanType();
    Node a = d_nodeManager->mkVar("a", boolean);
    Node b = d_nodeManager->mkVar("b", boolean);
    Node c = d_nodeManager->mkVar("c", boolean);
    Node first = largerFirst ? d_nodeManager->mkNode(Kind::OR, a, b, c)
                             : d_nodeManager->mkNode(Kind::OR, a, b);
    Node second = largerFirst ? d_nodeManager->mkNode(Kind::OR, a, b)
                              : d_nodeManager->mkNode(Kind::OR, a, b, c);
    Node expected = d_nodeManager->mkNode(Kind::OR, a, b, c.notNode());
    EXPECT_EQ(rr->extendedRewrite(first.eqNode(second)),
              rr->extendedRewrite(expected));
  }
}

TEST_F(TestTheoryWhiteRewriter, deepFullRewrite)
{
  Rewriter* rr = d_slvEngine->getEnv().getRewriter();
  TypeNode intType = d_nodeManager->integerType();
  TypeNode setType = d_nodeManager->mkSetType(intType);
  Node x = d_skolemManager->mkDummySkolem("x", intType);
  Node tail = d_skolemManager->mkDummySkolem("tail", setType);
  Node set = tail;

  constexpr size_t kDepth = 4000;
  for (size_t i = 0; i < kDepth; ++i)
  {
    Node elem = d_nodeManager->mkConstInt(Rational(i));
    Node singleton = d_nodeManager->mkNode(Kind::SET_SINGLETON, elem);
    set = d_nodeManager->mkNode(Kind::SET_UNION, singleton, set);
  }

  Node mem = d_nodeManager->mkNode(Kind::SET_MEMBER, x, set);
  Node rewritten = rr->rewrite(mem);

  ASSERT_EQ(rewritten.getKind(), Kind::OR);
  ASSERT_EQ(rewritten.getNumChildren(), kDepth + 1);

  Node memberTail = d_nodeManager->mkNode(Kind::SET_MEMBER, x, tail);
  bool foundTail = false;
  for (const Node& c : rewritten)
  {
    if (c == memberTail)
    {
      foundTail = true;
      break;
    }
  }
  ASSERT_TRUE(foundTail);
}

}  // namespace test
}  // namespace cvc5::internal
