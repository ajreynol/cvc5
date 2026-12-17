/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Black box testing of the Solver class of the  C++ API.
 */

#include "base/configuration.h"
#include "base/modal_exception.h"
#include "smt/solver_engine.h"
#include "test_api.h"

namespace cvc5::internal {

namespace test {

class TestApiWhiteSolver : public TestApi
{
};

TEST_F(TestApiWhiteSolver, getOp)
{
  DatatypeDecl consListSpec = d_tm.mkDatatypeDecl("list");
  DatatypeConstructorDecl cons = d_tm.mkDatatypeConstructorDecl("cons");
  cons.addSelector("head", d_tm.getIntegerSort());
  cons.addSelectorSelf("tail");
  consListSpec.addConstructor(cons);
  DatatypeConstructorDecl nil = d_tm.mkDatatypeConstructorDecl("nil");
  consListSpec.addConstructor(nil);
  Sort consListSort = d_tm.mkDatatypeSort(consListSpec);
  Datatype consList = consListSort.getDatatype();

  Term nilTerm = consList.getConstructor("nil").getTerm();
  Term consTerm = consList.getConstructor("cons").getTerm();
  Term headTerm = consList["cons"].getSelector("head").getTerm();

  Term listnil = d_tm.mkTerm(Kind::APPLY_CONSTRUCTOR, {nilTerm});
  Term listcons1 = d_tm.mkTerm(Kind::APPLY_CONSTRUCTOR,
                               {consTerm, d_tm.mkInteger(1), listnil});
  Term listhead = d_tm.mkTerm(Kind::APPLY_SELECTOR, {headTerm, listcons1});

  ASSERT_EQ(listnil.getOp(),
            Op(d_solver->getTermManager().d_nm, Kind::APPLY_CONSTRUCTOR));
  ASSERT_EQ(listcons1.getOp(),
            Op(d_solver->getTermManager().d_nm, Kind::APPLY_CONSTRUCTOR));
  ASSERT_EQ(listhead.getOp(),
            Op(d_solver->getTermManager().d_nm, Kind::APPLY_SELECTOR));
}

TEST_F(TestApiWhiteSolver, pushPopNotIncremental)
{
  // The API refuses push and pop without incremental solving before calling
  // the solver engine, which must also refuse them, naming the right command.
  d_solver->setOption("incremental", "false");
  internal::SolverEngine* slv = d_solver->d_slv.get();
  try
  {
    slv->push();
    FAIL() << "push succeeded without incremental solving";
  }
  catch (const internal::ModalException& e)
  {
    ASSERT_NE(e.getMessage().find("Cannot push"), std::string::npos)
        << e.getMessage();
  }
  try
  {
    slv->pop();
    FAIL() << "pop succeeded without incremental solving";
  }
  catch (const internal::ModalException& e)
  {
    ASSERT_NE(e.getMessage().find("Cannot pop"), std::string::npos)
        << e.getMessage();
  }
}

}  // namespace test
}  // namespace cvc5::internal
