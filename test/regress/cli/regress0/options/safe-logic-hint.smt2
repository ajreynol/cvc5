; REQUIRES: unrestricted-mode
; COMMAND-LINE: --safe-mode=safe
; COMMAND-LINE: --safe-mode=stable
; DISABLE-TESTER: dump
; EXPECT: (error "Higher-order logic not available in this configuration.")
; EXIT: 1
(set-logic HO_ALL)
(check-sat)
