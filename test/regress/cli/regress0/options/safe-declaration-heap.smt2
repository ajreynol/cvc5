; REQUIRES: unrestricted-mode
; REQUIRES: no-competition
; DISABLE-TESTER: dump
; COMMAND-LINE: --safe-mode=safe
; COMMAND-LINE: --safe-mode=safe --produce-models
; EXPECT: (error "Cannot declare heap with separation logic disabled.")
; EXIT: 1
(set-logic ALL)
(declare-heap (Int Int))
