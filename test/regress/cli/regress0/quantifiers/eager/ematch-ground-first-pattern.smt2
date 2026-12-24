; COMMAND-LINE: --eager-e-matching
; EXPECT: unsat
; the first pattern of the multi-pattern is ground, and the terms that match
; the other one exist before the quantified formula is asserted
(set-logic UF)
(declare-sort U 0)
(declare-fun a () U)
(declare-fun b () U)
(declare-fun P (U) Bool)
(declare-fun Q (U) Bool)
(assert (P b))
(assert (not (Q b)))
(assert (forall ((x U)) (! (=> (P x) (Q x)) :pattern (a (P x)))))
(check-sat)
