; REQUIRES: unrestricted-mode
; REQUIRES: no-competition
; DISABLE-TESTER: dump
; COMMAND-LINE: --safe-mode=safe
; COMMAND-LINE: --safe-mode=safe --produce-models
; COMMAND-LINE: --dt-nested-rec --safe-mode=safe
; EXPECT: (error "Cannot handle nested-recursive datatype DD")
; EXIT: 1
(set-logic ALL)
(declare-datatypes ((DD 0)) (((c (f (Array Int DD))) (e))))
