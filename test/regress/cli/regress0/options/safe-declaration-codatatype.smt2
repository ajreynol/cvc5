; REQUIRES: unrestricted-mode
; REQUIRES: no-competition
; DISABLE-TESTER: dump
; COMMAND-LINE: --safe-mode=safe
; COMMAND-LINE: --safe-mode=safe --produce-models
; EXPECT: (error "Codatatypes not available in this configuration.")
; EXIT: 1
(set-logic ALL)
(declare-codatatypes ((S 0)) (((cons (hd Int) (tl S)))))
