; COMMAND-LINE: --incremental
; EXPECT: sat
; EXPECT: sat
(set-logic ALL)
(set-option :solve-real-as-int true)
(declare-const f0 Bool)
(declare-const f1 Real)
(assert (=> f0 (= (to_real 0) f1)))
(check-sat)
(assert (= (to_real 0) f1))
(check-sat)
