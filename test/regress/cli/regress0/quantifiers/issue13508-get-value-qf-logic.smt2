; EXPECT: sat
; EXPECT: (((forall ((x U)) (= x a)) false))
; The logic does not include quantifiers, but they may occur in get-value.
(set-logic QF_UF)
(set-option :produce-models true)
(declare-sort U 0)
(declare-const a U)
(declare-const b U)
(assert (distinct a b))
(check-sat)
(get-value ((forall ((x U)) (= x a))))
