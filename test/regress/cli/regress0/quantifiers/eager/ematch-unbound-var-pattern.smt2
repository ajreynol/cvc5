; COMMAND-LINE: --eager-e-matching
; EXPECT: unsat
; The first pattern does not have y, so it is ignored. The second one gives the
; instance that is needed.
(set-logic UFLIA)
(declare-fun f (Int) Int)
(declare-fun g (Int Int) Int)
(assert (forall ((x Int) (y Int))
  (! (> (g x y) (f x)) :pattern ((f x)) :pattern ((g x y)))))
(assert (= (f 1) 5))
(assert (< (g 1 2) 3))
(check-sat)
