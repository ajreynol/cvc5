; COMMAND-LINE: --mbqi
; COMMAND-LINE: --mbqi --mbqi-enum
; EXPECT: unknown
(set-logic UFDT)
(declare-sort U 0)
(declare-datatype D ((mk (sel U))))
(declare-fun a () U)
(declare-fun d0 () D)
(declare-fun d1 () D)
; U has one element, hence D has one element
(assert (forall ((z U)) (= z a)))
(assert (not (= d0 d1)))
(check-sat)
