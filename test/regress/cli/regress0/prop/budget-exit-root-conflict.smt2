; COMMAND-LINE: --incremental --sat-solver=minisat --rlimit-per=71
; COMMAND-LINE: --incremental --sat-solver=minisat --produce-proofs --rlimit-per=67
; SCRUBBER: grep -v '^unknown$' | uniq
; EXPECT: unsat
; With these resource limits, MiniSat finds a conflict at decision level zero,
; and runs out of resources right after, so the first check-sat answers
; unknown. The conflict must be kept for the second check-sat, which answered
; sat before. Since the exact resource use may change, the scrubber accepts
; unsat for the first check-sat too. The external proof checkers cannot
; extract a proof from this output.
; DISABLE-TESTER: cpc
; DISABLE-TESTER: alethe
(set-logic QF_UF)
(declare-const p Bool)
(declare-const q Bool)
(assert (or p q))
(assert (or p (not q)))
(assert (or (not p) q))
(assert (or (not p) (not q)))
(check-sat)
(check-sat)
