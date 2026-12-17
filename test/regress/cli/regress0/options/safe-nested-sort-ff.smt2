; finite fields are not supported in safe mode, also when they only occur in
; the sort of a constant that is eliminated by rewriting
; REQUIRES: safe-mode
; REQUIRES: no-competition
; DISABLE-TESTER: dump
; EXPECT: (error "Logic restricted in safe mode. Cannot handle term with type (_ FiniteField 3) in this configuration")
; EXIT: 1
(set-logic ALL)
(assert (not (= (as set.empty (Set (_ FiniteField 3))) (as set.empty (Set (_ FiniteField 3))))))
(check-sat)
