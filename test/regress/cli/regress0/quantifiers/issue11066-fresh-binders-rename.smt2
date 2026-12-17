; DISABLE-TESTER: alethe
; REQUIRES: no-competition
; Ethos does not read this input as a reference, since it binds x in the scope
; of a let term that has x free.
; DISABLE-TESTER: cpc-reference
; EXPECT-ERROR: Constructing a fresh variable for x since this symbol occurs in a let term that is present in the current context. Set fresh-binders to true or use -q to avoid this warning.
; EXPECT-ERROR: Constructing a fresh variable for x@1 since a variable of this name and sort is referred to by another symbol in the current context. Set fresh-binders to true or use -q to avoid this warning.
; EXPECT-ERROR: Constructing a fresh variable for x@1 since this symbol occurs in a let term that is present in the current context. Set fresh-binders to true or use -q to avoid this warning.
; EXPECT: unsat
; The inner x is parsed as a fresh variable named x@1. The binders of x@1 below
; must not capture it, neither directly nor through the let term ?z.
(set-logic ALL)
(assert (exists ((x Real))
          (let ((?y x))
          (and (> ?y 0)
               (exists ((x Real))
                 (or (forall ((x@1 Real)) (= x@1 x))
                     (let ((?z x))
                     (exists ((x Int)) (forall ((x@1 Real)) (= x@1 ?z))))))))))
(check-sat)
