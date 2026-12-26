; COMMAND-LINE: --incremental
; EXPECT: sat
; EXPECT: sat
; EXPECT: unsat
(set-logic ALL)
; a parametric datatype named Tuple, where (Tuple Int) is not a builtin tuple
(push 1)
(declare-datatypes ((Tuple 1)) ((par (X) ((mk (first X) (rest (Tuple X))) (nil)))))
(declare-const x (Tuple Int))
(assert (= x (mk 3 (mk 4 (as nil (Tuple Int))))))
(check-sat)
(pop 1)
; a defined sort named Set
(push 1)
(define-sort Set (X) (Array X Bool))
(declare-const y (Set Int))
(assert (select y 3))
(check-sat)
(pop 1)
; the declarations above are out of scope, so this is the builtin array sort
(push 1)
(declare-sort Array 2)
(pop 1)
(declare-const z (Array Int Int))
(assert (distinct (select (store z 0 1) 0) 1))
(check-sat)
