/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * White box testing of cvc5::internal::Minisat::Solver, in particular the
 * state it keeps across interrupted solves, backtracking and user pops.
 */

#include "context/context.h"
#include "prop/minisat/core/Solver.h"
#include "prop/prop_engine.h"
#include "prop/theory_proxy.h"
#include "smt/smt_solver.h"
#include "test_smt.h"

namespace cvc5::internal {

using namespace Minisat;

namespace test {

class TestPropWhiteMinisatSolver : public TestSmtNoFinishInit
{
 protected:
  void SetUp() override
  {
    TestSmtNoFinishInit::SetUp();
    d_slvEngine->setLogic(std::string("QF_UF"));
    d_slvEngine->finishInit();
    // The solver only uses Boolean variables that are not theory atoms, so
    // the theory proxy of the SMT solver only sees theory checks with no
    // assertions. The SAT context is our own.
    prop::TheoryProxy* proxy =
        d_slvEngine->d_smtSolver->getPropEngine()->d_theoryProxy;
    d_context.reset(new context::Context());
    d_solver.reset(
        new Solver(d_slvEngine->getEnv(), proxy, d_context.get(), true));
  }

  void TearDown() override
  {
    d_solver.reset(nullptr);
    d_context.reset(nullptr);
    TestSmtNoFinishInit::TearDown();
  }

  /** Add the four binary clauses over p and q, which are unsatisfiable. */
  void addUnsatClauses(Var p, Var q)
  {
    ClauseId id = ClauseIdUndef;
    ASSERT_TRUE(d_solver->addClause(mkLit(p), mkLit(q), false, id));
    ASSERT_TRUE(d_solver->addClause(mkLit(p), ~mkLit(q), false, id));
    ASSERT_TRUE(d_solver->addClause(~mkLit(p), mkLit(q), false, id));
    ASSERT_TRUE(d_solver->addClause(~mkLit(p), ~mkLit(q), false, id));
  }

  std::unique_ptr<context::Context> d_context;
  std::unique_ptr<Solver> d_solver;
};

TEST_F(TestPropWhiteMinisatSolver, root_conflict_survives_budget_exit)
{
  Var p = d_solver->newVar();
  Var q = d_solver->newVar();
  addUnsatClauses(p, q);
  // The search decides (not p), finds a conflict and learns p, then finds a
  // second conflict at level zero. The budget of two conflicts is spent at
  // that point, so the limited call gives up.
  d_solver->setConfBudget(2);
  vec<Lit> noAssumptions;
  ASSERT_EQ(d_solver->solveLimited(noAssumptions), l_Undef);
  // The root conflict must not be forgotten.
  ASSERT_FALSE(d_solver->okay());
  ASSERT_EQ(d_solver->solve(), l_False);
}

TEST_F(TestPropWhiteMinisatSolver, backtracked_literal_is_not_decision)
{
  Var p = d_solver->newVar();
  ASSERT_EQ(d_solver->propagate(Solver::CHECK_WITHOUT_THEORY), CRef_Undef);
  d_solver->newDecisionLevel();
  d_solver->uncheckedEnqueue(mkLit(p));
  ASSERT_TRUE(d_solver->isDecision(p));
  d_solver->cancelUntil(0);
  ASSERT_EQ(d_solver->value(p), l_Undef);
  ASSERT_FALSE(d_solver->isDecision(p));
}

}  // namespace test
}  // namespace cvc5::internal
