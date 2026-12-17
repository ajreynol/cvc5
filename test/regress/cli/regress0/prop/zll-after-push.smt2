; COMMAND-LINE: --incremental
; SCRUBBER: sed -e 's/^(= .*/learned/'
; EXPECT: sat
; EXPECT: (
; EXPECT: learned
; EXPECT: learned
; EXPECT: learned
; EXPECT: )
; The literals propagated at decision level zero must be learned after a user
; push, which also pushes the SAT context.
(set-logic QF_UF)
(set-option :produce-learned-literals true)
(declare-sort U 0)
(declare-const x U)
(declare-const y U)
(declare-const z U)
(declare-const p Bool)
(assert (or (= x y) p))
(assert (or (= x y) (not p)))
(assert (or (= y z) (= x z)))
(push 1)
(check-sat)
(get-learned-literals)
