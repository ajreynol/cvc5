; COMMAND-LINE: --mbqi
; COMMAND-LINE: --mbqi --mbqi-enum
; EXPECT: unknown
(set-logic AUFLIA)
(declare-sort U 0)
(declare-fun a () U)
(declare-fun y0 () (Array U U))
(declare-fun y1 () (Array U U))
; U has one element, hence there is one array from U to U
(assert (forall ((z U)) (= z a)))
(assert (not (= y0 y1)))
(check-sat)
