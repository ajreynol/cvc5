; EXPECT: sat
(set-logic QF_FP)
(declare-const b Bool)
(assert b)
(check-sat)
