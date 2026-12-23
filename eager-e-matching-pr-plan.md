# PR plan: `--eager-e-matching` to cvc5 main

As of 2026-12-23, C13 has landed in main (`53f8913088`, #13450).
The integration branch `eagerInst-z3-3` includes it via `03e102bce2`.
The estimates below compare the branch with that base. Aim for
**at most ~800 changed lines per PR**, counting comments.

**C14 is open** as #13452, from `eager-c14-mam-path-index` (+826, based on
`53f8913088`). It adds the `CodeTreeMap`, the path trees and `PatternIndex`,
which adds a pattern to them. It has no stubs. C15 adds `MamImpl`, which uses
the index, and `quantifier_manager.cpp`.

| Area | Lines |
|---|---|
| The core, `src/theory/quantifiers/eager/` (7 files + README) | +4,104 including the README, −55 of which 53 for `pending.cpp` |
| Options, `set_defaults`, prop engine policy, module creation, CMake, the `notifyMasterMerge` hook and `getSkolemizationLemma` | +166, −18 |
| Regressions, `regress0/quantifiers/eager/` (39 files + CMake) | +650 |

**8 PRs remain**, including C14. Six cover the core (C14, C15, H3,
C17–C19). W1 and W2 enable the module and add regressions. Each PR should
build, link and pass CI on its own. Temporary stubs cover callbacks whose
implementations land later. The solver creates no module until W1.

---

## Done

- [x] #13130: supporting quantifiers changes (`--inst-when=last-call-delay`,
      module reset, pre-skolemization fix, ...).
- [x] #13156: hooks: `TheoryEngineModule::needsFacts/notifyFact`,
      `TheoryEngine::addModule`, `QuantifiersModule::finishInit/
      notifyMasterMerge`, `Skolemize::getSkolemizationLemma`.
      **`notifyMasterMerge` is no longer in main**: #13305 (2026-12-08)
      removed it, and the forwarding of merges to it, as part of its change to
      the term database. The branch still has it; it lands again in H3.
      **`getSkolemizationLemma` is no longer in main** either: #13399
      (2026-12-21) removed it as dead code. The branch restored it in
      `1507e96e24`; it lands again in C19, with its caller.
- [x] D1: on the branch, commit `496c11f7dc`.
- [x] C1: #13163 (merged 2026-12-10).
- [x] C2: #13323 (merged 2026-12-11, `322d384ad4`), 875 lines, 238 of them
      unit tests. Changed since the PR was opened, all of it on the branch
      through the merge of main:
  - `normalizeRec` is memoized (it was exponential on shared subterms), and
    also normalizes operators, which may contain bound variables in
    higher-order logic;
  - `LemmaProofGenerator::d_terms` is in the user context; instances whose
    body is `false` are proven as `(=> q false)`; steps without a proof
    generator have a `TrustId`;
  - new unit tests, `test/unit/theory/theory_quantifiers_eager_white.cpp`.
- [x] C3: #13332 (merged 2026-12-11, `faf0d3b3a9`), 1041 lines, 213 of them
      unit tests. Changed in review, brought to the branch by the merge of
      main:
  - `ENode::mk` pushes a trail object that destroys the enode when its scope
    is popped, and `ENode::destroy` is private. So `EGraph::undoMkENode` no
    longer destroys the enode itself: it is destroyed right after, by the
    trail object pushed just before `d_mkENodeTrail`;
  - `ApproxSet(uint32_t)` is `explicit`;
  - `isTrueEq` is false for an equality whose arguments are suppressed;
  - unit tests for construction and destruction, congruence, temporary
    enodes and label hashes.
- [x] C4: #13350 (merged 2026-12-14, `bf3638a562`), 951 lines, 126 of them
      unit tests. Differences from the branch, brought to it by the merge of
      main (`2105c629d7`):
  - a fingerprint is hashed on its quantifier and its current bindings, as
    in Z3, so the lookup modulo the equivalence classes hashes the roots. It
    used to hash the bindings as first passed to `insert`, so that lookup
    could miss a recorded duplicate. A fingerprint without bindings
    allocates nothing;
  - `TrailStack`: allocations too large for the context memory manager are
    freed after the pop, not by a trail object during it, so the
    context-dependent data restored in the same pop can still read them.
    `~TrailStack` undoes and frees everything, and it is not copyable;
  - `CgTable::erase` asserts that its argument is in the table;
  - unit tests for commutative lookup in `CgTable` and for fingerprint
    backtracking.
- [x] H1 and C5, as one PR: #13358 (merged 2026-12-14, `c38100ea43`), 1335
      lines, no unit tests. This introduced `pending.cpp` with the stubs of
      `PropCore::{findAssignment, notifyRelevant}`. Differences from the
      branch, brought to it by the merge of main (`29d7f963d2`):
  - `RelevancyPropagator::d_qhead` is a `context::CDO<size_t>`. A pop
    restores the head saved at the enclosing scope, so the expressions still
    pending at the push are propagated again. The branch used to move the
    head to the end, as Z3's `unmark_relevant_exprs` does. Sound, but it
    changes behavior: see Testing;
  - the edge maps (`d_dependents`, `d_gateWatches`) hold `Node`, not
    `TNode`;
  - `PropCore`'s relevancy accessors assert that the propagator exists.
- [x] H2 and C6 landed together in #13363 (`44e0e33cfd`, 2026-12-16).
      The Boolean core replaces both `PropCore` stubs. Two `SmtContext` stubs cover
      relevancy and Boolean variable deletion. The comments document what
      must be propagated before pushing a scope and how simplified clauses
      contribute to the literal count.
- [x] C8 landed in #13367 (`bfb3997b01`, 2026-12-17 UTC). It adds
      `egraph.cpp` and three more `SmtContext` stubs. Review changes carried
      back to the integration branch include the following fixes.
  - When a congruence class splits, a generation reduction follows the
    enode that caused it.
  - Cancellation leaves unprocessed equalities queued for the next check.
  - Recording a term before it enters the master equality engine lets the
    E-graph see its first merge.
- [x] C9 landed in #13380 (`d3f784a339`, 2026-12-22), +450/−31. It adds
      `checker.cpp`, `qi_queue.cpp` and two more `SmtContext` stubs.
      Differences from the branch, brought to it by the merge of main
      (`0329e8d5c3`):
  - the queue is a `context::CDQueue` on the trail stack's context. Pending
    matches backtrack with their fingerprints, and a cancelled
    `instantiate` leaves the unprocessed ones for the next check. The queue
    used to be cleared, although the fingerprints kept the matcher from
    finding those matches again;
  - `initSearch` and `QiQueue::notifyPop` are gone. C15 and C17 land
    without them.
- [x] C10 landed in #13438 (`ba2ef6042a`, 2026-12-22), +709. The only
      difference from the branch is `[[maybe_unused]]` on `TaggedPtr::tag`
      and `TaggedPtr::untag` (see "Notes on the splits").
- [x] C11 landed in #13441 (`a61111c7c0`, 2026-12-22), with two more stubs,
      `SmtContext::internalize` and `QuantifierManager::getGeneration`.
      Changed in review, brought to the branch by the merge of main
      (`1fb5a1ba20`):
  - `mkTree` documents its preconditions and asserts them: the patterns have
    no binders and bind every variable of the quantified formula, which is
    normalized at depth 0;
  - on the branch, a pattern that does not bind every variable failed the
    new assertion. `PatternIndex::addPattern` now ignores those
    (`canCompile`, `eager/ematch-unbound-var-pattern.smt2`).
- [x] C12 landed in #13447 (`2195810dcc`, 2026-12-23), +791/−8, of which 224
      are unit tests. Changed in review, brought to the branch by the merge of
      main (`9566fb477f`):
  - a pattern that shares a `COMPARE` only processes its second register. Z3
    also drops the first one, even if its variable is bound to another
    register, which loses an equality: `f(X, X, X, X)` inserted into the tree
    of `f(X, X, Y, Y)` matched `f(a, a, b, b)`. The instances were sound, but
    not of a match;
  - new unit tests, `test/unit/theory/theory_quantifiers_eager_mam_white.cpp`,
    which include `mam.cpp` and run the code trees of the compiler on all
    arguments. They need a change in C15 (see "Notes on the splits").
- [x] C13 landed in #13450 (`53f8913088`, 2026-12-23), +868/−6, of which 70
      are unit tests, with one more stub, `QuantifierManager::addInstance`.
      Changed in review, brought to the branch by the merge of main
      (`03e102bce2`):
  - `IS_CGR` accepts the arguments of a commutative application in either
    order, as congruence does. Z3 does not, so it misses matches;
  - the comment on `Interpreter::isFApp` has a case that is still missed, as
    in Z3: `BIND` and `CONTINUE` only visit the root of a congruence class,
    and the root of a commutative application may have its arguments in
    another order than the application that matches;
  - a new unit test, `is_cgr_commutative`, which constructs an `Interpreter`
    and an `EGraph` in memory for a `SmtContext`.

At `03e102bce2`, the files in `src/theory/quantifiers/eager/` that have
landed match main at `53f8913088`, except for `mam.cpp`, of which main has a
part, and the threshold lookup in
`qi_queue.cpp`. Only main has `pending.cpp` (see Process).

## Loose ends

- [x] Commit `licenses/z3-LICENSE` (landed with C1).
- [x] How ported MIT code is accepted: C1 was merged with the `COPYING` entry,
      `licenses/z3-LICENSE` and the "Ported from Z3" file headers. The
      remaining ported files use the same header.
- [ ] Record the Z3 version the port came from, in `eager/README.md`
      (before W1, which lands the README).
- [ ] Trim the README for upstream: move "Next step: arithmetic equalities"
      and "Size" to a GitHub issue (before W1).

---

## Why the core cannot simply be cut by file

The original dependency analysis used `nm` on the eager object files
before D1. The table under D1 tracks the callbacks that remain.

1. **Header hub.** Ten of the 16 `.cpp` files include `smt_context.h`, only
   for its inline accessors (`getPropCore()`, `getEGraph()`, `getStats()`,
   `getTrailStack()`). `SmtContext` holds every component by value, so
   including it needs every other header. As the code stands, nothing but the
   leaf files can land before all ~3.8k lines of headers have.
2. **Back-edges.** Fifteen non-inline functions are called against the
   layering, almost all into `SmtContext`:

   | Caller | Callees |
   |---|---|
   | `egraph.cpp` | `SmtContext::{notifyMerge, propagateBoolENodeAssignment, getCancelFlag}` |
   | `prop_core.cpp` | `SmtContext::{notifyRelevant, notifyBoolVarDeleted}` (and `enqueueAtom`, inline) |
   | `checker.cpp` | `SmtContext::isDiseq` |
   | `mam.cpp` | `SmtContext::{internalize, resourceLimitsExceeded, getCancelFlag}`, `QuantifierManager::{addInstance, getGeneration}` |
   | `qi_queue.cpp` | `SmtContext::{internalizeInstance, resourceLimitsExceeded, getCancelFlag}` |
   | `smt_context.cpp` | `EagerEMatching::{mkInstance, mkSkolemization, sendLemma}` |

   There are also two true cycles: `PropCore` ↔ `RelevancyPropagator`, and
   `Mam` ↔ `QuantifierManager`.
3. **Undefined symbols do not link.** An emitted function that calls a
   function defined in a later PR fails to link: in the cvc5 executable
   (`--no-allow-shlib-undefined` is the default) and on the macOS dylib. So
   within a PR, every function defined in it may only call functions that are
   defined by then. Functions that are declared and never called are fine.

Two ways to leave a connection dangling legally:
- **(A) Notify interfaces**: the lower layer calls a pure virtual method,
  and the upper layer implements it once it lands. Tried and reverted: the
  user does not want the extra layers.
- **(B) Temporary stubs**, in an `eager/pending.cpp`: each stub calls
  `Unreachable()`, and each later PR deletes the stubs it replaces. **Chosen.**
  The code stays as it is, with components passed directly; the stubs are
  throwaway, and never run, since nothing creates the module before W1.

---

## D1: pass components directly (done on the branch, `496c11f7dc`)

No new classes or interfaces. A component that used `SmtContext` only to
reach other components now takes them directly:
- `Checker(EGraph&, PropCore&)`. `isDiseq` moved from `SmtContext` to
  `Checker`, its only user. `checker.cpp` no longer includes
  `smt_context.h`.
- `RelevancyPropagator(PropCore&, EGraph&, TrailStack&, Statistics&)`.
  `relevancy.cpp` no longer includes `smt_context.h`.
- `enode.cpp` dropped its unused include of `smt_context.h`.

Diff: 9 files, +96/−74. Verified on the 388-file set: 381 files identical in
result and in every non-timing statistic. The other 7 hit the 150s wall
limit in the baseline; with less machine load, 4 of them reached the rlimit.
Geometric-mean time 1.02x.

What still dangles: the calls that are callbacks into a component landing
later. These need a stub until their PR. Measured with `nm` on the eager
objects, in landing order (checked again after C2, see "Landing order"):

| Caller (PR) | Calls, defined later | Stub until |
|---|---|---|
| `relevancy` (C5, merged) | `PropCore::{findAssignment, notifyRelevant}` | Resolved in C6 |
| `prop_core` (C6, merged) | `SmtContext::{notifyRelevant, notifyBoolVarDeleted}` | C17 |
| `egraph` (C8, merged) | `SmtContext::{notifyMerge, propagateBoolENodeAssignment, getCancelFlag}` | C17 |
| `qi_queue` (C9, merged) | `SmtContext::{internalizeInstance, resourceLimitsExceeded}` plus C8's `getCancelFlag` | C17 |
| `mam` (C11 to C13, merged, to C15; C10, C12 and C14 add no stubs) | `SmtContext::{internalize, resourceLimitsExceeded, getCancelFlag}`; `QuantifierManager::{addInstance, getGeneration}` | `internalize` C18, the others C17; C15 |
| `smt_context`, search (C17) | `SmtContext::{internalize, internalizeAssertion, mkENode, generationOf}` | C18 |
| `smt_context` (C17) | `EagerEMatching::{mkInstance, mkSkolemization, sendLemma}` | C19 |
| `eager_e_matching` (C19) | `FactFeed::{FactFeed, flush}` | same PR (C19) |

Main has ten stubs after C13: eight in `SmtContext` and two in
`QuantifierManager`. After C15, eight remain, all in `SmtContext`.

The three groups of headers follow the first caller of each component.

- **H1 landed with C5** (#13358). `relevancy.cpp` calls `PropCore`, so
  that PR included `prop_core.h` as well as `relevancy.h`, `checker.h`
  and `qi_queue.h`.
- **H2 landed with C6** (#13363). `prop_core.cpp` calls `SmtContext`, so
  that PR included `smt_context.h`, `mam.h` and `quantifier_manager.h`.
  All headers needed before C17 are now in main.
- **H3, before C17**: `fact_feed.h`, `eager_e_matching.h`, and the hook that
  #13305 removed, which `EagerEMatching` overrides:
  `QuantifiersModule::notifyMasterMerge`, `QuantifiersEngine::eqNotifyMerge`
  and the forwarding in `MasterNotifyClass`. The merges go to the modules only,
  not to the term database, so that what #13305 gained is kept. Say so in the
  PR, as it reverts part of #13305.

### Landing order

C1–C4, H1 + C5, H2 + C6 and C8–C13 have merged. The remaining order is
**C14, C15, H3, C17, C18, C19, W1, W2**.

Checked on 2026-12-11 by adding the files of each PR to main @ `322d384ad4` in
this order: every new `.cpp` file compiles, every new header compiles on its
own, with no `-Wall -Wextra` warnings, and the undefined symbols after each PR
are those of the table above, and none after C19. `mam.cpp` was compiled only
as a whole, so the cut of C15 is not checked. C14 was built on main @
`53f8913088` on 2026-12-23, and passes the Clang of CI's wasm job. The two
halves of
`smt_context.cpp` (C17, C18) were compiled separately.

## The core: C1–C19

Line counts are current file sizes, including doc comments, and will move a
little. Rule for a file split across PRs: a function lands only
once everything it calls has landed or has a stub, and later PRs only append.
"Ported" means reviewed side by side with the named Z3 file. In landing order;
the labels are kept from the first version of this plan, so C7 (now in C6),
C16 (now H2) and C20 (now in C19 and W1) are gone.

| PR | Contents | ~Lines | Z3 source |
|---|---|---|---|
| C1 (merged, #13163) | `trail.h`, `statistics.h`, `bool_var_data.h`, `clause.h`, `watch_list.{h,cpp}`; CMake entries; `licenses/z3-LICENSE`, `COPYING` | 810 | util/trail.h, smt_statistics.h, smt_bool_var_data.h, smt_clause.h, watch_list.* |
| C2 (merged, #13323) | `quantifier_normalizer.{h,cpp}`, `BoundVarId::EAGER_QUANT_VAR`; `lemma_proof_generator.{h,cpp}`, `InferenceId::QUANTIFIERS_INST_EAGER_E_MATCHING` (which it uses); unit tests | 875 | (original cvc5) |
| C3 (merged, #13332) | `enode.{h,cpp}`; unit tests | 1041 | smt_enode.* |
| C4 (merged, #13350) | `cg_table.{h,cpp}`, `fingerprints.{h,cpp}`, `egraph.h`; unit tests | 951 | smt_cg_table.*, fingerprints.*, smt_context.h (E-graph part) |
| H1 + C5 (merged as one PR, #13358) | `relevancy.{h,cpp}`, `prop_core.h`; `pending.cpp` with its first stubs; `checker.h`, `qi_queue.h` | 1335 | smt_relevancy.*, smt_context.h, smt_checker.h, qi_queue.h |
| H2 + C6 (merged, #13363) | `mam.h`, `quantifier_manager.h`, `smt_context.h`, `prop_core.cpp` and two replacement stubs | +1478/−7 | mam.h, smt_quantifier.h, smt_context.h, smt_internalizer.cpp, smt_context.cpp (Boolean parts) |
| C8 (merged, #13367) | `egraph.cpp`, updates to `egraph.h` and three stubs | +714/−4 | smt_context.cpp (E-graph part) |
| C9 (merged, #13380) | `checker.cpp`, `qi_queue.cpp`, updates to three headers, CMake entries and two stubs | +450/−31 | smt_checker.cpp, qi_queue.cpp |
| C10 (merged, #13438) | `mam.cpp` lines 1–729 without `isGroundPat` and `mkPatENode`: tagged pointers, label hashing, instructions, `CodeTree`, `CodeTreeManager`; CMake entry | +709 | mam.cpp |
| C11 (merged, #13441) | `isGroundPat` and `mkPatENode`, with stubs for `SmtContext::internalize` and `QuantifierManager::getGeneration`; `Compiler`, part 1: `mkTree` and `linearise*`, which compile into a new tree | +646/−2 | mam.cpp |
| C12 (merged, #13447) | `Compiler`, part 2: `insert`, the compatibility checks, `findBestChild`, `setNext` and their members, which compile into an existing tree; unit tests | +791/−8 | mam.cpp |
| C13 (merged, #13450) | `Interpreter`, with a stub for `QuantifierManager::addInstance`; unit tests | +868/−6 | mam.cpp |
| **C14 (open, #13452)** | `CodeTreeMap`, path trees, `PatternIndex`: `addPattern` and what it calls, which build the inverted path index; unit test | +826 | mam.cpp |
| C15 | The lookups of `PatternIndex`; `MamImpl`: candidates, merges and matching, which use the index; the `Mam` facade; `quantifier_manager.cpp`; unit tests rewritten to use `Mam` | 660 + tests | mam.cpp, smt_quantifier.cpp |
| H3 | `fact_feed.h`, `eager_e_matching.h`; the `notifyMasterMerge` hook (see above) | 430 | (original cvc5) |
| C17 | `smt_context.cpp`: construction, search, propagation, scopes (lines 1–618) | 620 | smt_context.cpp |
| C18 | `smt_context.cpp`: internalization (lines 619–1334) | 715 | smt_context.cpp, smt_internalizer.cpp |
| C19 | `eager_e_matching.cpp`, `fact_feed.cpp` (mutually dependent with `EagerEMatching::finishInit`); `Skolemize::getSkolemizationLemma` (removed by #13399); deletes `pending.cpp` | 670 | (original cvc5) |

Notes on the splits:
- **C17/C18** swapped contents: the search half comes first in the file, so
  C18 only appends to it. C17 also resolves all but one of the stubs that C15
  leaves (`internalize`).
- **C11/C12, `Compiler`**: one class in an anonymous namespace, with its
  methods defined in the class body. No code motion was needed: C11 has the
  methods that compile into a new tree, and C12 adds to the class those that
  compile into an existing one, the members only they use (`d_isTmpTree`,
  `d_toReset`, `d_compatible`, `d_incompatible`) and the rest of the class
  comment. C12 also moves the assertion that the patterns have no binders
  from `mkTree` to `init`, so that it covers `insert`.
- **C14/C15, `PatternIndex`**: Z3's `mam_impl` is split into two classes on the
  branch. `PatternIndex` has the code trees and the inverted path index, and is
  in the anonymous namespace. `MamImpl` has one, and does the matching. C14 has
  the first without its lookups (`notifyRelevant`, `getCodeTreeFor`, `getPp`,
  `getPc`, `isPlbl`, `isClbl`), which C15 adds. The rest of C15 is appended:
  `isFlatAssociative`, `MamImpl` and the facade.
- **`mam.cpp` stays one file**, appended to across C10–C15 (apart from the
  includes and the two helpers that C11 adds near the top), since its
  classes are internal (anonymous namespace) and defined in dependency order.
  Splitting it into `mam_*.cpp` files would need an internal header. That is
  a reasonable upstream request; decide it with the reviewers on C10.
- **Anonymous-namespace code unused until C15** triggers `-Wunused-*`
  warnings, and CI uses `-Werror`. GCC does not show all of them: the Clang
  of CI's wasm job (emsdk 6.0.8) also has `-Wunused-template`, which failed
  C10 at first. C13 and C14 pass with that Clang.
- **`theory_quantifiers_eager_mam_white` includes `mam.cpp`**, since the
  compiler, the interpreter and the index are local to it. `MamImpl` is not in
  the anonymous namespace, as `mam.h` declares it, but has members whose types
  are. GCC gives `-Wsubobject-linkage` for that in the test, and CI builds the
  unit tests with `-Werror`. The branch has these warnings now. C14 avoids them,
  as it has no `MamImpl`. C15 has to rewrite the tests to use `Mam`, as their
  comment asks for, instead of including `mam.cpp`. Do not ignore the warning
  with a pragma.
- **C13, differences from Z3**, all on the branch as well: `INIT` compares the
  number of arguments before narrowing it to 16 bits, so an n-ary application
  with 65538 arguments does not match a pattern with two; registers are
  asserted not to be null, where Z3 tests some of them due to higher-order
  matching; and a cancellation at a `YIELD` returns the vectors of the open
  `CONTINUE`s to the pool, as a soft timeout does. Review added the order of
  the arguments in `IS_CGR` (see Done).
- **C14, differences from Z3**, all on the branch as well: `addPattern` ignores
  a multi-pattern with more than 65535 arguments in an application, or a
  quantified formula with more variables, as the instructions store these
  numbers in 16 bits. A pattern with 65538 arguments failed an assertion in
  `CodeTreeMap::addPattern`, and without assertions its code would read
  registers that do not exist. And `collectGroundExprs`, now
  `markGroundPatsRelevant`, does not visit the ground subterms of the other
  patterns: Z3 does that for `m_shared_enodes`, which the port does not have,
  and `updateFilters` has internalized them already.
- **C9** landed with a threshold of 100 in `QiQueue::setup`. The branch
  still reads `--eager-e-matching-threshold` there, while the decision to
  expose it upstream is open. Keep that difference when merging main.
- **Patterns that are variables** failed `numArgs >= 1` in
  `CodeTreeManager`. Z3 rejects them when parsing. `PatternIndex::addPattern`
  (C14) ignores a multi-pattern that has one, or that has a binder or
  does not bind every variable (`canCompile`). `Compiler::mkTree` documents
  these preconditions.
- **Ground first patterns**: `matchNewPatterns` (C15) always uses the first
  pattern of a multi-pattern as the head, as in Z3. For a pattern such as
  `(a (P x))`, where `a` is a constant, no enode is found for the head, so the
  instances for the existing terms are missed; `((P x) a)` works. Use the
  first non-ground pattern instead, before C15 is cut.
- Estimates for remaining PRs exclude any new unit tests.

## W1: `--eager-e-matching`, wired in (~550 lines)

- Add `--eager-e-matching` (regular). Leave the cost threshold internal
  unless a separate decision is made to expose it. `QuantifiersModules` creates
  `EagerEMatching` first. `TheoryQuantifiers`: `d_checkEarlyExit = false`.
  `PropEngine`: `TRACK_AND_NOTIFY_VAR`, which #13399 removed from
  `CnfStream` as dead code, so W1 adds it back (9 lines).
  `SetDefaults` (`last-call-delay`, no `cbqi`, `sat-proof` cores outside
  incremental, keep CaDiCaL incrementally, refuse HO and
  `--dump-instantiations` without proofs). The `getPropDecisions` fix for
  user-scope activation literals. `NEWS.md`. About 110 lines.
- The README, trimmed (~175 lines).
- About 15 of the regressions: E-matching, proofs, unsat cores, incremental,
  and the refusals.

The questions reviewers will ask (why CaDiCaL incrementally, why not
`sat-proof` cores incrementally, what is refused, why sat answers are
`unknown`): see the answers in the README's "Hooks in cvc5" and
"Incremental solving".
- [ ] File the plain-cvc5 bug: `--sat-solver=cadical --incremental
      --unsat-cores-mode=sat-proof` gives wrong cores. Link it from
      `set_defaults.cpp`.

## W2: the remaining ~24 regressions (~400 lines)

With W1 they would be ~900 lines. Merge the two if the reviewers do not mind.

---

## Process

- **One description template** for every PR up to C19: what lands; which interfaces
  are left dangling and which PR implements them; the Z3 file to compare
  against; "dead code until W1".
- **Stack the PRs** (C*n* based on C*n−1*), and keep the branch as the
  source of truth. Generate each PR by checking out its file ranges from the
  branch, so the end state is exactly the tested branch. Script it: one
  manifest of (PR, file, line range).
- **Untested until W1**: the PRs before it have no regression that exercises
  them. That is the cost of small PRs. To reduce it, run the full eager testing
  (below) on the branch at every rebase, and keep the time between C1 and W1
  short. C2 added a unit test file, `theory_quantifiers_eager_white.cpp`;
  extend it where a component can be tested alone: `ENode` (C3, done),
  `CgTable` and `FingerprintSet` (C4, done). Direct `EGraph` tests remain
  open after C8.
- **Changes made in review** come back to the branch by merging main, as for
  C1–C13. After each merge, check that the files landed so far are
  identical: `git diff cvcm/main HEAD -- src/theory/quantifiers/eager` should
  list only files that have not landed, `mam.cpp`, `pending.cpp` and the
  threshold lookup in `qi_queue.cpp` while the option stays experimental.
- **`pending.cpp` is in main only.** The branch defines everything it stubs,
  so a merge of main that changes it conflicts (modify/delete): resolve with
  `git rm`, and keep it out of the branch's `src/CMakeLists.txt`, where it
  would define those functions twice. Each PR writes main's version itself,
  since the branch has none to check out.
- **`mam.cpp` conflicts too** at each merge from C10 to C15, as main
  has a prefix of it: keep the branch's file, and carry over by hand what
  review changed in the part that landed.
- **A clean merge can still break the branch**: main removes code that only
  the branch uses (#13305, #13399). Build before pushing a merge.
- After the last PR: delete the branch's copy of anything left over and diff
  main against the branch. The diff should be empty, apart from the
  non-upstreamed README sections.

## Testing (branch, before W1)

The last Verus run recorded here is the D1 one (`496c11f7dc`). The branch has
changed since: the review changes to C1 (`trail.h`), C2 (normalizer,
proofs), C4 (fingerprint hashing, which can change which instances are
found to be duplicates; `TrailStack` heap allocations) and C5 (the relevancy
queue head after a pop, which now differs from Z3), and main's #13305, which
changes the terms that cvc5's own E-matching considers. So measure again,
against a new baseline. If C5's queue head costs time, raise it in a later
PR, with the numbers.

- [x] D1 equivalence on the 388-file Verus set (identical results and
      stats). See D1.
- [x] After C8 (`0c482924b0`, debug build), all 37 eager regressions and
      all 19 tests in `theory_quantifiers_eager_white` passed.
- [x] After C9 (`0329e8d5c3`, debug build): `ctest` on regress0, including
      the 37 eager regressions, and the 19 eager unit tests. Two tests failed
      once as `python3` crashed, and passed when rerun.
- [x] After C11 and the changes for C12 (debug build): `ctest -L regress0`
      passed (3098 tests, 39 of them eager). `--eager-e-matching` added to
      606 quantified regressions of regress0 and `regress1/quantifiers`
      gave no assertion failure, crash or timeout (8s); 44 of them are
      higher-order and are refused. Between them and two hand-written files,
      every case of `Compiler::insert` was reached. No sat or
      unsat answer contradicts the expected one.
- [x] After C12 and the changes for C13 (debug build): `ctest -L regress0`
      passed (3099 tests, 39 of them eager), and the 21 eager unit tests.
      `--eager-e-matching` added to the 686 regressions of regress0 and
      `regress1/quantifiers` that have a quantifier: no sat or unsat answer
      contradicts the expected one, 52 are refused, 10 time out (8s) and 2
      crash. These 12 behave the same with the `mam.cpp` from before the
      merge. See below for them.
- [x] After C13 and the changes for C14 (debug build): `ctest -L regress0`
      passed (3133 tests, 39 of them eager), and the 23 eager unit tests.
      `--eager-e-matching` added to the 690 regressions of regress0 and
      `regress1/quantifiers` that have a quantifier: no sat or unsat answer
      contradicts the expected one, 10 time out (5s) and 2 crash, the ones
      below. On the files that finish, the changes for C14 give the same
      answers, and the same statistics except for 2 files whose statistics vary
      between runs of one binary.
- [x] Every instruction of the `Interpreter` was run, and its cleanup after an
      interruption. The regressions do not reach `IS_CGR`, nor the joints of
      `CONTINUE` that are ground or nested, so this took 16 hand-written files,
      all of which gave the right answer. Consider adding some of them to W2,
      with `--simplification=none`: without it, 3 of them answer unknown, as
      the terms to match are eliminated.
- [ ] The 2 crashes are bugs in main, not in the eager module, and open PRs
      fix them. Merging both PRs into the branch (2026-12-23) stops both
      crashes. Rerun these files once the PRs land.
  - `regress1/quantifiers/issue9477-mbqi-ran`: #13420, fixed by #13433. MBQI
    instantiates with a real algebraic number, which becomes a `WITNESS`. It
    also fails without the option, and in production builds. It is a disabled
    regression, which #13433 changes; it then answers sat.
  - `regress0/fmf/fmf-strange-bounds-2`: fixed by #13424
    (`CardinalityExtension::checkNormalForm`). It also fails in main with
    `--no-cbqi`, which `--eager-e-matching` implies. With the fix it times out
    (40s) with either option, while plain cvc5 answers unsat at once.
- [ ] Of the 10 timeouts, 7 are solved in under 4s without the option.
- [ ] Compare solved count and time on the 388-file Verus set against D1. C9
      changed what happens to pending matches after a cancellation or a pop,
      so it is included in what to measure.
- [ ] Debug build: `ctest -L regress0` through `regress2`. Also rerun every
      quantified regression with `--eager-e-matching` added.
- [x] The assertion failures in `CodeTreeManager` on
      `regress0/quantifiers/{ufnia-fv-delta,issue1805}` are fixed (patterns
      that are variables; `eager/ematch-variable-pattern.smt2`).
- [ ] Re-check the other failures previously known in the port:
      `SkolemDefManager` on
      `regress1/quantifiers/choice-unk-ho-no-deadlock`; files that run past
      `--rlimit` without spending resources (Verus `slow/cs56`).
- [ ] Production: the 388-file Verus set against plain cvc5 and Z3 (solved
      count, geometric-mean time). Use separate install prefixes and pinned
      cores.
- [ ] Option off: `--stats-internal` against main on a quantified sample,
      identical.
- [ ] CI on macOS and static builds for every PR (undefined symbols,
      `-Wunused`).

## Open questions for the maintainers

1. ~~Is ported MIT code acceptable under the `COPYING` scheme, and in which
   header form?~~ Answered by the merge of C1.
2. Can we keep splitting the core across 6 more PRs before enabling it in W1?
   The alternative is a few large PRs reviewed as commit series. Do they want
   `mam.cpp` split into several files?
3. Is the option `regular` or `expert` while experimental? And do the
   regressions stay in `regress0`?
4. Should users be able to change the eager cost threshold?
