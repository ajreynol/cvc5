; The MBQI subsolver must not re-enable proof checking.
; REQUIRES: unrestricted-mode
; REQUIRES: no-competition
; DISABLE-TESTER: dump
; COMMAND-LINE: --safe-mode=safe --check-proofs --mbqi -v
; ERROR-SCRUBBER: grep "setting check-proofs"
; EXPECT-ERROR: SetDefaults: setting check-proofs-complete to true due to safe options with check-proofs
; EXPECT: sat
(set-logic UF)
(declare-sort U 0)
(declare-fun P (U) Bool)
(declare-fun Q (U) Bool)
(declare-const a U)
(assert (forall ((x U)) (P x)))
(assert (Q a))
(check-sat)
