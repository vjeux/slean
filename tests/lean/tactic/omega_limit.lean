import Lean
/-!
spec 027 FR18, spec 001 FR5: `omega`'s elimination counts heartbeats, and no more than Lean's. This problem, of a public project,
combines 1.39 million pairs of constraints: it's proved under the default limit of 200,000, of which official Lean takes 169,973,
and refused under a lower one that official Lean reaches, too.
-/
set_option linter.unusedVariables false

theorem callRec_end (d lo k : Nat) (a P x : BitVec 64) (f g r1 r2 r3 r4 r5 r6 : BitVec 64)
    (hlo : lo + (d + 8 + 8) ≤ BitVec.toNat a) (ha : BitVec.toNat a ≤ BitVec.toNat P)
    (hτ : r1 = a) (hf : r2 = f) (hA₂ : r3 = a - 16)
    (hP' : BitVec.toNat (P - 8) = BitVec.toNat P - 8) (hXs : r4 = a - 16) (hd : d < 2 ^ 64) (hu₁ : r5 = r6 - 8)
    (hx : BitVec.toNat (x - (a - 8 - 8 - BitVec.ofNat 64 d)) + 1 ≤ d)
    (hx' : BitVec.toNat (x - (a - 8 - 8)) + 1 ≤ 16) : False := by
  bv_omega

set_option maxHeartbeats 60000 in
theorem callRec_end' (d lo k : Nat) (a P x : BitVec 64) (f g r1 r2 r3 r4 r5 r6 : BitVec 64)
    (hlo : lo + (d + 8 + 8) ≤ BitVec.toNat a) (ha : BitVec.toNat a ≤ BitVec.toNat P)
    (hτ : r1 = a) (hf : r2 = f) (hA₂ : r3 = a - 16)
    (hP' : BitVec.toNat (P - 8) = BitVec.toNat P - 8) (hXs : r4 = a - 16) (hd : d < 2 ^ 64) (hu₁ : r5 = r6 - 8)
    (hx : BitVec.toNat (x - (a - 8 - 8 - BitVec.ofNat 64 d)) + 1 ≤ d)
    (hx' : BitVec.toNat (x - (a - 8 - 8)) + 1 ≤ 16) : False := by
  bv_omega
