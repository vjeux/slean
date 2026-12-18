/-!
spec 036 FR3: Lean v4.37.0's `MatcherApp.transform` looks past the splitter's thunking unit
parameter, which a splitter can have even if the matcher has none: here it eliminates the
variable of the `n@5` pattern. Lean v4.36 read the matcher's flag and failed to derive the
functional induction principle ("function expected").
-/

def h : Nat → Nat
  | 0 => 0
  | n@5 => h (n - 1) + 1
  | n + 1 => h n

/--
info: h.induct : ∀ (motive : Nat → Prop),
  motive 0 →
    (motive (5 - 1) → motive 5) → (∀ (n : Nat), (n = 4 → False) → motive n → motive n.succ) → ∀ (a : Nat), motive a
-/
#guard_msgs in #check @h.induct

theorem h_le (n : Nat) : h n ≤ n := by
  induction n using h.induct <;> simp_all [h] <;> omega
