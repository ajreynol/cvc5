/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Utility for checking for illegal inputs
 */

#include "cvc5_private.h"

#ifndef __CVC5__THEORY__ILLEGAL_CHECKER_H
#define __CVC5__THEORY__ILLEGAL_CHECKER_H

#include <cvc5/cvc5_types.h>

#include <exception>
#include <unordered_set>

#include "context/cdhashset.h"
#include "expr/node.h"
#include "smt/assertions.h"
#include "smt/env_obj.h"

namespace cvc5::internal {
namespace smt {

/**
 * A utility for determining whether inputs to the solver engine are illegal.
 */
class IllegalChecker : protected EnvObj
{
 public:
  IllegalChecker(Env& e);
  /**
   * Check new assertions and throw the first legality error in the active
   * user context, if any.
   */
  void checkAssertions(const Assertions& as);
  /**
   * Check a term of a user request that does not assert it, e.g. simplify or
   * get-value, and throw a logic exception if it is illegal. This is done
   * only in restricted modes (safe or stable). It does not impact later checks
   * of assertions, even if it throws.
   */
  void checkTerm(TNode n);

 private:
  /**
   * The terms that checkInternal has found to be legal, together with all of
   * their subterms (user-context dependent)
   */
  context::CDHashSet<Node> d_visited;
  /**
   * The terms that checkFunctionTerms has found to be legal, together with all
   * of their subterms (user-context dependent)
   */
  context::CDHashSet<Node> d_visitedFun;
  /** The illegal kinds that cannot appear in assertions */
  std::unordered_set<Kind, kind::KindHashFunction> d_illegalKinds;
  /**
   * Illegal types. We only require adding atomic types (e.g. RoundingMode)
   * to this set, as their kind is TYPE_CONSTANT, which cannot be excluded.
   */
  std::unordered_set<TypeNode> d_illegalTypes;
  /** The index up to the index in the assertions we have checked */
  context::CDO<size_t> d_assertionIndex;
  /** The first legality error in the active user context. */
  context::CDO<std::exception_ptr> d_illegalAssertionError;
  /** Scan unchecked assertions, throwing on the first illegal assertion. */
  void checkAssertionsInternal(const Assertions& as);
  /**
   * Check that the kinds and types of the terms in n are legal, and throw a
   * logic exception otherwise.
   *
   * @param n The term to check.
   * @param isAssertion Whether n is an assertion, which is used for the error
   * message.
   */
  void checkKinds(TNode n, bool isAssertion);
  /**
   * Check internal, which traverses the term to look for terms whose kind is
   * illegal, which it returns, or whose type has an illegal component type,
   * for which it throws a logic exception. It returns UNDEFINED_KIND if n is
   * legal. The terms it visits are added to d_visited only in that case.
   */
  Kind checkInternal(TNode n);
  /**
   * Check that defined functions (and functions in general, up to the
   * internal uses for synthesis noted in the implementation) occur only as
   * operators of applications in n, and throw a logic exception otherwise. This
   * is called in logics that are not higher-order. Note it does not suffice to
   * rely on the theory solvers for this, since function terms may be eliminated
   * by rewriting beforehand, e.g. (set.map f (set.singleton t)) where f is a
   * defined function. The terms it visits are added to d_visitedFun only if
   * it does not throw.
   */
  void checkFunctionTerms(TNode n);
};

}  // namespace smt
}  // namespace cvc5::internal

#endif /* __CVC5__THEORY__ILLEGAL_CHECKER_H */
