; REQUIRES: unrestricted-mode
; COMMAND-LINE: --incremental --fmf-bound --no-sets-card-exp
; EXPECT: sat
; EXPECT: unsat
(set-logic ALL)
(declare-fun S () (Set Int))
(declare-fun f (Int) (Set Int))
(assert (forall ((x Int) (y Int)) (=> (and (set.member x S) (set.member y (f x))) (> y x))))
(assert (set.member 3 S))
(assert (set.member 4 (f 3)))
(check-sat)
(assert (set.member 2 (f 3)))
(check-sat)
