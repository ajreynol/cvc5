; COMMAND-LINE: --eager-e-matching
; EXPECT: unsat
; patterns that are variables are ignored, also in a multi-pattern
(set-logic UF)
(declare-sort U 0)
(declare-fun f (U) U)
(declare-fun a () U)
(declare-fun p (U U) Bool)
(assert (forall ((x U) (y U))
  (! (p x y) :pattern (x y) :pattern ((f x) y) :pattern ((f x) (f y)))))
(assert (not (p (f a) (f (f a)))))
(assert (p (f (f (f a))) a))
(check-sat)
