; get-value refuses the terms that safe mode refuses in assertions
; REQUIRES: safe-mode
; REQUIRES: no-competition
; DISABLE-TESTER: dump
; EXPECT: sat
; EXPECT: ((S (set.singleton 3)))
; EXPECT: (error "Logic restricted in safe mode. Cannot handle term of kind set.card in this configuration.")
; EXIT: 1
(set-logic ALL)
(set-option :produce-models true)
(declare-const S (Set Int))
(assert (set.member 3 S))
(check-sat)
(get-value (S))
(get-value ((set.card S)))
