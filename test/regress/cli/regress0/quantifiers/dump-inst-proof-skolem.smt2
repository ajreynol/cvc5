; COMMAND-LINE: --dump-instantiations
; COMMAND-LINE: --dump-instantiations --produce-proofs
; SCRUBBER: sed -e 's/@quantifiers_skolemize_[0-9]*/@quantifiers_skolemize_K/'
; EXPECT: unsat
; EXPECT: (skolem nq
; EXPECT:   ( @quantifiers_skolemize_K )
; EXPECT: )
; EXPECT: (skolem ne
; EXPECT:   ( @quantifiers_skolemize_K )
; EXPECT: )
; EXPECT: (instantiations p
; EXPECT:   ( @quantifiers_skolemize_K )
; EXPECT: )
; EXPECT: (instantiations q
; EXPECT:   ( @quantifiers_skolemize_K )
; EXPECT: )
; EXPECT: (instantiations r
; EXPECT:   ( @quantifiers_skolemize_K )
; EXPECT:   ( @quantifiers_skolemize_K )
; EXPECT: )
; The skolemizations are printed with and without proofs.
; Without proofs, --check-unsat-cores leads to also printing a skolemization
; of r.
; DISABLE-TESTER: unsat-core
(set-logic UF)
(declare-sort U 0)
(declare-fun P (U) Bool)
(declare-fun Q (U) Bool)
(declare-fun R (U) Bool)
(assert (or (not (forall ((x U)) (! (P x) :qid nq)))
            (exists ((x U)) (! (not (Q x)) :qid ne))))
(assert (forall ((y U)) (! (or (P y) (R y)) :pattern ((P y)) :qid p)))
(assert (forall ((y U)) (! (or (Q y) (R y)) :pattern ((Q y)) :qid q)))
(assert (forall ((z U)) (! (not (R z)) :qid r)))
(check-sat)
