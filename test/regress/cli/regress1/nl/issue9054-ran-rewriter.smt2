; REQUIRES: poly
; COMMAND-LINE: --nl-cov -q
; EXPECT: sat
(set-logic ALL)
(declare-fun a () Real)
(declare-fun b () Real)
(declare-fun c () Real)
(assert (= (+ 75.0 (- (* (ite (= (* c c (ite (= 75.0 (* b b)) 0.0 1.0)) (- 5.0 (* b b))) (* c 0.0) (* a a)) (- (to_real (to_int (* a a))))) b)) 1.0))
(check-sat)
