/-!
`findSplit?` (Lean/Meta/Tactic/SplitIf.lean, `FindSplitImpl`) skips an `if` whose condition has
loose bound variables, and asks `isProof` only of terms without loose bound variables. In the Rust
port, `!x.loose_bvar_range() > 0` parsed as `(!range) > 0`, which is a bitwise not, so both
checks always passed. `split` then picked an `if` under a binder, and Mathlib.CategoryTheory.Profunctor.Comp
had a different .olean.private.

spec 001 FR1: same messages.
-/

example : ∀ x : Nat, (if x = 0 then 1 else 2) ≤ 2 := by
  split

example (g : Nat → Nat) (h : g = fun x => if x = 0 then 1 else 2) :
    (fun x => if x = 0 then 1 else 2) = g := by
  split

example (b : Bool) : (∀ x : Nat, (if x = 0 then 1 else 2) ≤ 2) ∧ (if b then 1 else 2) ≤ 2 := by
  split
  · exact ⟨fun x => by split <;> decide, by decide⟩
  · exact ⟨fun x => by split <;> decide, by decide⟩

example (n : Nat) (p : Nat → Prop) (h : ∀ m, p m) : p (match n with | 0 => 1 | k+1 => k) := by
  split <;> apply h
