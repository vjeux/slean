/-!
spec 023 FR39: `synthInstance.maxHeartbeats` stops a native search where Lean's stops it. A chain
of 20,050 applications of `instance [A n] : A n.succ` down to a missing `A 0` (Lean spends about
528 heartbeats a link, 10.6M in all, under the default 20,000 × 1000) fails cleanly, as in Lean,
where the native search's heartbeats per step made it time out (a mutation of
tests/elab/5333.lean by the frontend's fuzzer).
-/

class A (n : Nat) where

instance [A n] : A n.succ where

class B [A 20050] where

class D where

instance inst1 : D where
instance inst2 [B] : D where

#synth D
