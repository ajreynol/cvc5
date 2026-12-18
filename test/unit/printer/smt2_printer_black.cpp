/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Black box testing of the SMT2 printer.
 */

#include <cvc5/cvc5.h>

#include <iostream>

#include "expr/dtype.h"
#include "expr/node.h"
#include "expr/node_manager.h"
#include "options/language.h"
#include "smt/solver_engine.h"
#include "test_smt.h"
#include "util/regexp.h"
#include "util/sexpr.h"
#include "util/string.h"

namespace cvc5::internal {

using namespace kind;

namespace test {

class TestPrinterBlackSmt2 : public TestSmt
{
 protected:
  void checkToString(TNode n, const std::string& expected)
  {
    std::stringstream ss;
    options::ioutils::applyNodeDepth(ss, -1);
    options::ioutils::applyOutputLanguage(ss, Language::LANG_SMTLIB_V2_6);
    ss << n;
    ASSERT_EQ(ss.str(), expected);
  }
};

TEST_F(TestPrinterBlackSmt2, booleanSExpr)
{
  EXPECT_EQ(toSExpr(true), "true");
  EXPECT_EQ(toSExpr(false), "false");
  EXPECT_EQ(toSExpr(42), "42");
}

TEST_F(TestPrinterBlackSmt2, tupleSelectors)
{
  TypeNode integer = d_nodeManager->integerType();
  TypeNode type = d_nodeManager->mkTupleType(
      {integer, d_nodeManager->booleanType(), integer});
  const DTypeConstructor& ctor = type.getDType()[0];
  Node t = d_nodeManager->mkBoundVar("t", type);
  for (size_t i = 0; i < 3; ++i)
  {
    for (Node op : {ctor[i].getSelector(), ctor.getSharedSelector(type, i)})
    {
      checkToString(d_nodeManager->mkNode(Kind::APPLY_SELECTOR, op, t),
                    "((_ tuple.select " + std::to_string(i) + ") t)");
    }
  }
}

TEST_F(TestPrinterBlackSmt2, binderDepth)
{
  Node x = d_nodeManager->mkBoundVar("x", d_nodeManager->booleanType());
  Node vars = d_nodeManager->mkNode(Kind::BOUND_VAR_LIST, x);
  Node f = d_nodeManager->mkNode(Kind::FORALL, vars, x.notNode());
  std::ostringstream out;
  options::ioutils::applyOutputLanguage(out, Language::LANG_SMTLIB_V2_6);
  options::ioutils::applyNodeDepth(out, 1);
  out << f.notNode();
  EXPECT_EQ(out.str(), "(not (forall (...)))");
}

TEST_F(TestPrinterBlackSmt2, regexp_repeat)
{
  Node n = d_nodeManager->mkNode(
      d_nodeManager->mkConst(RegExpRepeat(5)),
      d_nodeManager->mkNode(Kind::STRING_TO_REGEXP,
                            d_nodeManager->mkConst(String("x"))));
  checkToString(n, "((_ re.^ 5) (str.to_re \"x\"))");
}

TEST_F(TestPrinterBlackSmt2, regexp_loop)
{
  Node n = d_nodeManager->mkNode(
      d_nodeManager->mkConst(RegExpLoop(1, 3)),
      d_nodeManager->mkNode(Kind::STRING_TO_REGEXP,
                            d_nodeManager->mkConst(String("x"))));
  checkToString(n, "((_ re.loop 1 3) (str.to_re \"x\"))");
}
}  // namespace test
}  // namespace cvc5::internal
