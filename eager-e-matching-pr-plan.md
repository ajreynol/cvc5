# PR plan: `--eager-e-matching` to cvc5 main

Branch `eagerInst-z3-3`, measured against `cvcm/main` @ `c38100ea43`
(2026-12-14, just after H1 and C5 were merged together; merged into the
branch as `29d7f963d2`).
Target: **at most ~800 changed lines per PR**, counting comments. What
remains after #13130, #13156 and C1–C5 (with H1):

| Area | Lines |
|---|---|
| The core, `src/theory/quantifiers/eager/` (14 files + README) | ~8.8k, 254 of them the README |
| Wiring: options, `set_defaults`, prop engine policy, module creation, CMake, the `notifyMasterMerge` hook (again) | ~145 |
| Regressions, `regress0/quantifiers/eager/` (37 files + CMake) | ~620 |

That is **16 PRs**: 14 for the core (H2, C6, C8–C15, H3, C17–C19; C7 and C16
were folded into others), and W1–W2, which wire it in and test it. The
connections still dangling are covered by temporary stubs (see D1). Each PR
builds, links and passes CI on its own. Until W1 lands, no module is created,
so everything before it is dead code; the "dangling" connections are
functions whose implementation has not landed yet.

**Next: H2** (`mam.h`, `quantifier_manager.h`, `smt_context.h`, ~745
lines). Header-only, and every eager header they include has landed or is
in H2, so it needs no stubs.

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
      lines, no unit tests. Main now has `pending.cpp`, with the stubs of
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

The files landed so far are identical on the branch and in main (checked
after `29d7f963d2`), except `pending.cpp`, which only main has (see Process).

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

Measured from the symbols of the eager object files (`nm`, current branch):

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
| `relevancy` (C5, merged) | `PropCore::{findAssignment, notifyRelevant}`, stubbed in main's `pending.cpp` | C6 |
| `prop_core` (C6) | `SmtContext::{notifyRelevant, notifyBoolVarDeleted}` | C17 |
| `egraph` (C8) | `SmtContext::{notifyMerge, propagateBoolENodeAssignment, getCancelFlag}` | C17 |
| `qi_queue` (C9) | `SmtContext::{internalizeInstance, resourceLimitsExceeded, getCancelFlag}` | C17 |
| `mam` (C10–C15) | `SmtContext::{internalize, resourceLimitsExceeded, getCancelFlag}`; `QuantifierManager::{addInstance, getGeneration}` | `internalize` C18, the others C17; C15 |
| `smt_context`, search (C17) | `SmtContext::{internalize, internalizeAssertion, mkENode, generationOf}` | C18 |
| `smt_context` (C17) | `EagerEMatching::{mkInstance, mkSkolemization, sendLemma}` | C19 |
| `eager_e_matching` (C19) | `FactFeed::{FactFeed, flush}` | same PR (C19) |

Once C15 has landed, 8 stubs are left, all of `SmtContext`.

The header hub remains as well. `prop_core.cpp`, `egraph.cpp`, `qi_queue.cpp`,
`mam.cpp` and `quantifier_manager.cpp` call `SmtContext`, so they need
`smt_context.h`, and with it every header of the core; `smt_context.cpp` needs
`eager_e_matching.h`. So the headers land before their `.cpp` files, in three
PRs of their own (header-only, but for the hook in H3):

- **H1, before C5** (merged together with C5, #13358): `relevancy.h`,
  `prop_core.h`. They cannot wait for C6:
  `relevancy.cpp` calls `PropCore`.
- **H2, before C6**: `mam.h`, `quantifier_manager.h`, `smt_context.h`. They
  cannot wait for C8, as this plan said before: `prop_core.cpp` calls
  `SmtContext`. `checker.h` and `qi_queue.h`, which they include, landed
  with C5.
- **H3, before C17**: `fact_feed.h`, `eager_e_matching.h`, and the hook that
  #13305 removed, which `EagerEMatching` overrides:
  `QuantifiersModule::notifyMasterMerge`, `QuantifiersEngine::eqNotifyMerge`
  and the forwarding in `MasterNotifyClass`. The merges go to the modules only,
  not to the term database, so that what #13305 gained is kept. Say so in the
  PR, as it reverts part of #13305.

### Landing order

C3, C4, H1, C5 (merged; H1 and C5 as one PR), then **H2, C6, C8, C9,
C10–C15, H3, C17, C18, C19, W1, W2.**

Checked on 2026-12-11 by adding the files of each PR to main @ `322d384ad4` in
this order: every new `.cpp` file compiles, every new header compiles on its
own, with no `-Wall -Wextra` warnings, and the undefined symbols after each PR
are those of the table above, and none after C19. `mam.cpp` was compiled only
as a whole, so the cuts of C10–C15 are not checked. The two halves of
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
| **H2 (next)** | `mam.h`, `quantifier_manager.h`, `smt_context.h` | 745 | mam.h, smt_quantifier.h, smt_context.h |
| C6 | `prop_core.cpp` | 700 | smt_internalizer.cpp, smt_context.cpp (Boolean parts) |
| C8 | `egraph.cpp` | 660 | smt_context.cpp (E-graph part) |
| C9 | `checker.cpp`, `qi_queue.cpp`; option `--eager-e-matching-threshold` (expert; `qi_queue.cpp` reads it) | 440 | smt_checker.cpp, qi_queue.cpp |
| C10 | `mam.cpp` lines 1–594: tagged pointers, label hashing, instructions, `CodeTree`, `CodeTreeManager` | 595 | mam.cpp |
| C11 | `mam.cpp` `Compiler`, part 1 (see below) | 550 | mam.cpp |
| C12 | `mam.cpp` `Compiler`, part 2 | 550 | mam.cpp |
| C13 | `mam.cpp` `Interpreter` (lines 1693–2423) | 730 | mam.cpp |
| C14 | `mam.cpp` `CodeTreeMap`, path trees, `MamImpl` part 1 (lines 2424–~3080) | 660 | mam.cpp |
| C15 | `mam.cpp` `MamImpl` part 2 and the `Mam` facade; `quantifier_manager.cpp` | 590 | mam.cpp, smt_quantifier.cpp |
| H3 | `fact_feed.h`, `eager_e_matching.h`; the `notifyMasterMerge` hook (see above) | 430 | (original cvc5) |
| C17 | `smt_context.cpp`: construction, search, propagation, scopes (lines 1–620) | 620 | smt_context.cpp |
| C18 | `smt_context.cpp`: internalization (lines 621–1337) | 715 | smt_context.cpp, smt_internalizer.cpp |
| C19 | `eager_e_matching.cpp`, `fact_feed.cpp` (mutually dependent with `EagerEMatching::finishInit`); deletes `pending.cpp` | 650 | (original cvc5) |

Notes on the splits:
- **C17/C18** swapped contents: the search half comes first in the file, so
  C18 only appends to it. C17 also resolves all but one of the stubs that C15
  leaves (`internalize`).
- **C11/C12, `Compiler`**: one 1.1k-line class in an anonymous namespace,
  with its methods defined in the class body. To split it, move the
  methods out of the class body (pure code motion, done on the branch).
  Then define the leaf helpers (instruction emission, register allocation,
  filters) in C11, and the entry points (`compile`, the multi-pattern
  handling) in C12. Methods declared in C11 but not called are fine.
  If that turns out unnatural, land `Compiler` as one ~1.1k-line exception
  rather than distort it.
- **`mam.cpp` stays one file**, appended to across C10–C15, since its
  classes are internal (anonymous namespace) and defined in dependency order.
  Splitting it into `mam_*.cpp` files would need an internal header. That is
  a reasonable upstream request; decide it with the reviewers on C10.
- **Anonymous-namespace code unused until C15** may trigger `-Wunused-*`
  warnings, which fail CI builds that use `-Werror`. Check the C10–C14 CI
  logs. If needed, open with `[[maybe_unused]]` and remove it in C15.
- **The regular option `--eager-e-matching`** waits for W1, so no
  user-visible option does nothing in the meantime.
- **Unit tests** are not counted in the table of what remains. Merged
  sizes, with their tests: C2 875, C3 1041, C4 951; H1 + C5, without
  tests, 1335.

## W1: `--eager-e-matching`, wired in (~540 lines)

- Option `--eager-e-matching` (regular). `QuantifiersModules` creates
  `EagerEMatching` first. `TheoryQuantifiers`: `d_checkEarlyExit = false`.
  `PropEngine`: `TRACK_AND_NOTIFY_VAR`.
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

## W2: the remaining ~22 regressions (~370 lines)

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
  `CgTable` and `FingerprintSet` (C4, done), `EGraph` (C8).
- **Changes made in review** come back to the branch by merging main, as for
  C1–C5. After each merge, check that the files landed so far are
  identical: `git diff cvcm/main HEAD -- src/theory/quantifiers/eager` should
  list only files that have not landed, and `pending.cpp`.
- **`pending.cpp` is in main only.** The branch defines everything it stubs,
  so a merge of main that changes it conflicts (modify/delete): resolve with
  `git rm`, and keep it out of the branch's `src/CMakeLists.txt`, where it
  would define those functions twice. Each PR writes main's version itself,
  since the branch has none to check out.
- After the last PR: delete the branch's copy of anything left over and diff
  main against the branch. The diff should be empty, apart from the
  non-upstreamed README sections.

## Testing (branch, before W1)

The last run recorded here is the D1 one (`496c11f7dc`). The branch has
changed since: the review changes to C1 (`trail.h`), C2 (normalizer,
proofs), C4 (fingerprint hashing, which can change which instances are
found to be duplicates; `TrailStack` heap allocations) and C5 (the relevancy
queue head after a pop, which now differs from Z3), and main's #13305, which
changes the terms that cvc5's own E-matching considers. So measure again,
against a new baseline. If C5's queue head costs time, raise it in a later
PR, with the numbers.

- [x] D1 equivalence on the 388-file Verus set (identical results and
      stats). See D1.
- [x] After `29d7f963d2` (debug build): the 37 regressions that use
      `--eager-e-matching` pass.
- [ ] The same set on the current branch: solved count and time against D1.
- [ ] Debug build: `ctest -L regress0` through `regress2`. Also rerun every
      quantified regression with `--eager-e-matching` added.
- [ ] Re-check the assertion failures previously known in the port:
      mam `CodeTreeManager` `mkInit`/`mkGetCgr`/`mkIsCgr` on
      `regress0/quantifiers/{ufnia-fv-delta,issue1805}`; `SkolemDefManager` on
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
2. Are 14 more PRs of dead code acceptable? C1–C5 were merged this way.
   The alternative is a few large PRs reviewed as commit series. Do they want
   `mam.cpp` split into several files?
3. Is the option `regular` or `expert` while experimental? And do the
   regressions stay in `regress0`?
