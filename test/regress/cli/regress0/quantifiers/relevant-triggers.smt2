; REQUIRES: no-competition
; COMMAND-LINE: --no-cbqi --relevant-triggers -o trigger
; Inspect the first quantifier and the answer. Core checking can print a
; second set of triggers for the reduced problem.
; SCRUBBER: sed -n '1,2p;$p'
; EXPECT: (trigger (forall ((x U)) (= (f x) (g x))) ((g x)) :simple)
; EXPECT: (trigger (forall ((x U)) (= (f x) (g x))) ((f x)) :simple)
; EXPECT: unsat
; g occurs in fewer quantifiers, but only f has ground applications.
(set-logic UF)
(declare-sort U 0)
(declare-fun f (U) U)
(declare-fun g (U) U)
(declare-fun P (U) Bool)
(declare-fun a () U)
(assert (forall ((x U)) (= (f x) (g x))))
(assert (forall ((x U)) (distinct (g x) (f (f x)))))
(assert (forall ((x U)) (P (f x))))
(assert (= (f a) (f (f a))))
(check-sat)
