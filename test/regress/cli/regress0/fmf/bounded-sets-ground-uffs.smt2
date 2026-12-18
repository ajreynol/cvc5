; COMMAND-LINE: --incremental --fmf-bound
; EXPECT: sat
; EXPECT: unsat
(set-logic UFFS)
(declare-sort U 0)
(declare-const S (Set U))
(declare-fun P (U) Bool)
(declare-const a U)
(assert (forall ((x U)) (=> (set.member x S) (P x))))
(assert (set.member a S))
(check-sat)
(assert (not (P a)))
(check-sat)
