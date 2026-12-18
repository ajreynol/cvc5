; REQUIRES: no-competition
; COMMAND-LINE: -v
; ERROR-SCRUBBER: grep -F 'Warning: (bvlshr s #b0000) and s'
; EXPECT-ERROR: Warning: (bvlshr s #b0000) and s evaluate to different (non-constant) values on point:
; EXPECT: fail
; The verifier must see the shift even though it rewrites to the earlier s.
(set-logic BV)
(declare-const s (_ BitVec 4))
(find-synth :rewrite_unsound
  ((S (_ BitVec 4)) (A (_ BitVec 4)))
  ((S (_ BitVec 4) (s (bvlshr A A))) (A (_ BitVec 4) (s #x0))))
