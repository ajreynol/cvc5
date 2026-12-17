; RoundingMode is not supported in safe mode, also when it only occurs in the
; sort of a constant
; REQUIRES: safe-mode
; REQUIRES: no-competition
; DISABLE-TESTER: dump
; EXPECT: (error "Logic restricted in safe mode. Cannot handle term with type RoundingMode in this configuration")
; EXIT: 1
(set-logic ALL)
(declare-const i Int)
(assert (= (seq.len (seq.unit (seq.nth (as seq.empty (Seq RoundingMode)) i))) 1))
(check-sat)
