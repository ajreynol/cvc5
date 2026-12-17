; set.comprehension requires --sets-exp, also when it is eliminated by rewriting
; REQUIRES: safe-mode
; REQUIRES: no-competition
; DISABLE-TESTER: dump
; EXPECT: (error "Logic restricted in safe mode. Cannot handle assertion with term of kind set.comprehension in this configuration.")
; EXIT: 1
(set-logic UFLIAFS)
(declare-const x Int)
(assert (> x 0))
(assert (not (= (set.comprehension ((z Int)) (> z x) z) (set.comprehension ((z Int)) (> z x) z))))
(check-sat)
