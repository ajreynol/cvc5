; REQUIRES: unrestricted-mode
; REQUIRES: no-competition
; DISABLE-TESTER: dump
; EXPECT-ERROR: Option --prop-proof-mode is deprecated and has no effect.
; EXPECT-ERROR: Option --sat-proof-min-dimacs is deprecated and has no effect.
; EXPECT-ERROR: Option --sygus-rr-synth-accel is deprecated and has no effect.
; EXPECT-ERROR: Option --nl-ext-rbound is deprecated and has no effect.
; EXPECT: sat-external-prove
; EXPECT: false
; EXPECT: true
; EXPECT: true
(set-logic ALL)
(set-option :prop-proof-mode sat-external-prove)
(set-option :sat-proof-min-dimacs false)
(set-option :sygus-rr-synth-accel true)
(set-option :nl-ext-rbound true)
(get-option :prop-proof-mode)
(get-option :sat-proof-min-dimacs)
(get-option :sygus-rr-synth-accel)
(get-option :nl-ext-rbound)
