/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Tests for SyGuS sampling and conditional selection.
 */

#include <set>

#include "expr/sygus_datatype.h"
#include "test_smt.h"
#include "theory/datatypes/sygus_datatype_utils.h"
#include "theory/quantifiers/sygus/sygus_unif.h"
#include "theory/quantifiers/sygus_sampler.h"

namespace cvc5::internal::test {

using namespace theory::quantifiers;

class TestTheoryWhiteSygusSampler : public TestSmt
{
};

TEST_F(TestTheoryWhiteSygusSampler, finiteSpace)
{
  TypeNode bt = d_nodeManager->booleanType();
  Node x = d_nodeManager->mkBoundVar(bt);
  Node y = d_nodeManager->mkBoundVar(bt);
  SygusSampler sampler(d_slvEngine->getEnv());

  // Request more samples than there are assignments, twice on the same
  // sampler. Each initialization must start with an empty trie.
  for (size_t i = 0; i < 2; ++i)
  {
    sampler.initialize(bt, {x, y}, 64);
    ASSERT_EQ(sampler.getNumSamplePoints(), 4u);
    std::set<std::vector<Node>> points;
    for (size_t j = 0; j < 4; ++j)
    {
      points.insert(sampler.getSamplePoint(j));
    }
    EXPECT_EQ(points.size(), 4u);
  }
  sampler.initialize(bt, {}, 64);
  ASSERT_EQ(sampler.getNumSamplePoints(), 1u);
  EXPECT_TRUE(sampler.getSamplePoint(0).empty());
}

TEST_F(TestTheoryWhiteSygusSampler, grammarVariableOrder)
{
  TypeNode bt = d_nodeManager->booleanType();
  for (size_t i = 0; i < 2; ++i)
  {
    Node x = d_nodeManager->mkVar("x", bt);
    if (i == 1)
    {
      d_nodeManager->mkVar("unused", bt);
    }
    Node y = d_nodeManager->mkVar("y", bt);
    SygusDatatype grammar("S");
    grammar.addConstructor(x, "x", {});
    grammar.addConstructor(y, "y", {});
    grammar.initializeDatatype(bt, Node::null(), false, false);
    DType dt = grammar.getDatatype();
    TypeNode tn = d_nodeManager->mkDatatypeType(dt);
    TypeNode generalized = theory::datatypes::utils::generalizeSygusType(tn);
    Node vars = generalized.getDType().getSygusVarList();
    ASSERT_EQ(vars.getNumChildren(), 2u);
    EXPECT_EQ(vars[0].getName(), "x");
    EXPECT_EQ(vars[1].getName(), "y");
  }
}

TEST_F(TestTheoryWhiteSygusSampler, conditionalIndex)
{
  EXPECT_EQ(SygusUnif::getConditionalIndex(3, 0.0), 0u);
  EXPECT_EQ(SygusUnif::getConditionalIndex(3, 0.5), 1u);
  EXPECT_EQ(SygusUnif::getConditionalIndex(3, 1.0), 2u);
  EXPECT_EQ(SygusUnif::getConditionalIndex(1, 1.0), 0u);
}

}  // namespace cvc5::internal::test
