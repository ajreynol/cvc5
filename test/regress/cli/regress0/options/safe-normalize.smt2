; REQUIRES: unrestricted-mode
; REQUIRES: no-competition
; DISABLE-TESTER: dump
; COMMAND-LINE: --safe-mode=safe -o normalize
; COMMAND-LINE: -o normalize --safe-mode=safe
; EXPECT-ERROR: (error "Fatal error in option parsing: cannot use -o normalize in safe mode.")
; EXIT: 1
(set-logic QF_UF)
(check-sat)
