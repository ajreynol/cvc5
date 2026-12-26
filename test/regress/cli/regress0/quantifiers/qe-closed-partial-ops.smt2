; COMMAND-LINE: --incremental
; EXPECT: (exists ((x Int)) (= (div x 0) 5))
; EXPECT: (exists ((x Int)) (= (div x 0) 5))
; EXPECT: (forall ((x Int)) (= (mod x 0) 5))
; EXPECT: (exists ((x Real)) (= (/ x 0.0) 5.0))
; EXPECT: (= (div 3 0) 5)
; EXPECT: (exists ((s (Seq Int))) (= (seq.nth s (- 1)) 5))
; EXPECT: (exists ((s (Set Int))) (and (= (set.card s) 0) (= (set.choose s) 5)))
; EXPECT: true
; EXPECT: true
; EXPECT: false
; EXPECT: true
; EXPECT: false
; EXPECT: true
(set-logic ALL)
; The truth value of these depends on the interpretation of partial operators
; outside of their domain.
(get-qe (exists ((x Int)) (= (div x 0) 5)))
(get-qe-disjunct (exists ((x Int)) (= (div x 0) 5)))
(get-qe (forall ((x Int)) (= (mod x 0) 5)))
(get-qe (exists ((x Real)) (= (/ x 0.0) 5.0)))
(get-qe (exists ((x Int)) (= (div 3 0) 5)))
(get-qe (exists ((s (Seq Int))) (= (seq.nth s (- 1)) 5)))
(get-qe (exists ((s (Set Int))) (and (= (set.card s) 0) (= (set.choose s) 5))))
; The truth value of these does not.
(get-qe (exists ((x Int)) (= (div x 3) 5)))
(get-qe (exists ((x Int) (y Int)) (and (> y 0) (= (div x y) 5))))
(get-qe (exists ((x Int) (y Int)) (and (> y 0) (= (mod x y) (- 1)))))
(get-qe (forall ((x Int) (y Int)) (=> (> y 0) (<= 0 (mod x y)))))
(get-qe (forall ((x Real)) (= (* x (/ 1.0 x)) 1.0)))
(get-qe (exists ((s (Seq Int)) (i Int)) (and (<= 0 i) (< i (seq.len s)) (= (seq.nth s i) 5))))
