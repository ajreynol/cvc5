; REQUIRES: unrestricted-mode
; REQUIRES: no-competition
; DISABLE-TESTER: dump
; COMMAND-LINE: --safe-mode=safe
; COMMAND-LINE: --safe-mode=safe --produce-models
; EXPECT: (error "Cannot handle term with type (_ FiniteField 3) in this configuration")
; EXIT: 1
(set-logic ALL)
(declare-fun f ((_ FiniteField 3)) Int)
