; REQUIRES: unrestricted-mode
; REQUIRES: no-competition
; COMMAND-LINE: --safe-mode=safe --datatypes-exp
; EXPECT-ERROR: (error "Fatal error in option parsing: expert option datatypes-exp cannot be set in safe mode.")
; EXIT: 1
; DISABLE-TESTER: dump
(set-logic ALL)
(check-sat)
