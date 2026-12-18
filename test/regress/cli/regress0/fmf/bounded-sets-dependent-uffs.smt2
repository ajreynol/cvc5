; COMMAND-LINE: --incremental --fmf-bound
; EXPECT: sat
; EXPECT: unsat
(set-logic UFFS)
(declare-sort U 0)
(declare-fun f (U) (Set U))
(declare-fun P (U U) Bool)
(declare-const a U)
(declare-const b U)
(assert (forall ((x U) (y U)) (=> (and (or (= x a) (= x b)) (set.member y (f x))) (P x y))))
(assert (set.member b (f a)))
(check-sat)
(assert (not (P a b)))
(check-sat)
