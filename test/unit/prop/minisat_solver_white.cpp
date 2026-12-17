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

  /** Is every variable in the decision heap a variable of the solver? */
  bool heapHasOnlyLiveVars()
  {
    for (int i = 0, size = d_solver->order_heap.size(); i < size; ++i)
    {
      if (d_solver->order_heap[i] >= d_solver->nVars())
      {
        return false;
      }
    }
    return true;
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

TEST_F(TestPropWhiteMinisatSolver, limited_retry_then_pop_and_reuse)
{
  Var a = d_solver->newVar();
  Var b = d_solver->newVar();
  ClauseId id = ClauseIdUndef;
  ASSERT_TRUE(d_solver->addClause(mkLit(a), mkLit(b), false, id));
  int levelZeroVars = d_solver->nVars();

  d_solver->push();
  Var p = d_solver->newVar();
  Var q = d_solver->newVar();
  addUnsatClauses(p, q);
  d_solver->setConfBudget(2);
  vec<Lit> noAssumptions;
  ASSERT_EQ(d_solver->solveLimited(noAssumptions), l_Undef);
  // The unrestricted retry must still see the conflict at level zero.
  ASSERT_EQ(d_solver->solve(), l_False);
  d_solver->pop();

  // The pop retires p and q, and restores the solver.
  ASSERT_TRUE(d_solver->okay());
  ASSERT_EQ(d_solver->nVars(), levelZeroVars);
  ASSERT_TRUE(heapHasOnlyLiveVars());

  // New variables reuse the indices of p and q.
  Var r = d_solver->newVar();
  Var t = d_solver->newVar();
  ASSERT_EQ(r, p);
  ASSERT_EQ(t, q);
  ASSERT_TRUE(d_solver->addClause(mkLit(r), false, id));
  ASSERT_TRUE(d_solver->addClause(~mkLit(r), mkLit(t), false, id));
  ASSERT_EQ(d_solver->solve(), l_True);
  ASSERT_EQ(d_solver->modelValue(mkLit(r)), l_True);
  ASSERT_EQ(d_solver->modelValue(mkLit(t)), l_True);
  ASSERT_TRUE(d_solver->modelValue(mkLit(a)) == l_True
              || d_solver->modelValue(mkLit(b)) == l_True);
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

TEST_F(TestPropWhiteMinisatSolver, pop_removes_retired_vars_from_heap)
{
  // Variables 2 and 3 (after the constants true and false) stay, variables
  // 4 and 5 are retired by the pop.
  Var v2 = d_solver->newVar();
  Var v3 = d_solver->newVar();
  d_solver->varBumpActivity(v2, 3);
  d_solver->varBumpActivity(v3, 5);
  d_solver->push();
  Var v4 = d_solver->newVar();
  Var v5 = d_solver->newVar();
  d_solver->varBumpActivity(v4, 7);
  d_solver->varBumpActivity(v5, 100);
  d_solver->pop();
  ASSERT_EQ(d_solver->nVars(), v4);
  ASSERT_TRUE(heapHasOnlyLiveVars());

  // New variables reuse the retired indices, with activity zero, so they come
  // last in the order of decisions.
  ASSERT_EQ(d_solver->newVar(), v4);
  ASSERT_EQ(d_solver->newVar(), v5);
  ASSERT_EQ(d_solver->order_heap.size(), 4);
  ASSERT_EQ(d_solver->order_heap.removeMin(), v3);
  ASSERT_EQ(d_solver->order_heap.removeMin(), v2);
  Var x = d_solver->order_heap.removeMin();
  Var y = d_solver->order_heap.removeMin();
  ASSERT_TRUE((x == v4 && y == v5) || (x == v5 && y == v4));
  ASSERT_TRUE(d_solver->order_heap.empty());
}

}  // namespace test
}  // namespace cvc5::internal
