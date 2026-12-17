; simplify refuses the terms that safe mode refuses in assertions
; REQUIRES: safe-mode
; REQUIRES: no-competition
; DISABLE-TESTER: dump
; EXPECT: 8
; EXPECT: (error "Logic restricted in safe mode. Cannot handle term of kind ^ in this configuration.")
; EXIT: 1
(set-logic ALL)
(simplify (* 2 4))
(simplify (^ 2 3))
