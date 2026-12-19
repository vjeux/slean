import Lean
/-! Every environment change at `MetaM` or above resets `MetaM`'s caches as Lean's `modifyEnv` does:
`example`s (the environment swapped in and out by `withoutModifyingEnv`/`withEnv`), data
instances and class parents made `[instance_reducible]` and well-founded definitions made
`[irreducible]` (`setReducibilityStatus`). The fresh names drawn afterwards (the command's name
generator) and the messages match the reference's (spec 001 FR1, FR3): a cached result reused
across the change drew fewer fresh ids (Mathlib canary, Dec 11). -/

open Lean Elab Command

elab "#ngen" : command => do
  logInfo m!"ngen {(← get).ngen.idx}"

class Foo (α : Type) where foo : α → α
instance : Foo Nat := ⟨(· + 1)⟩
instance {α} [Foo α] : Foo (List α) := ⟨List.map Foo.foo⟩

section
variable {α : Type} [Foo α] [Inhabited α] (xs : List α)
#ngen
example : List α := Foo.foo xs
#ngen
example : Foo (List (List α)) := inferInstance
#ngen
example (n : Nat) : Foo.foo n = n + 1 := rfl
#ngen
def useFoo : List α := Foo.foo (Foo.foo xs)
#ngen
example : useFoo xs = Foo.foo (Foo.foo xs) := rfl
#ngen
theorem useFoo_eq : useFoo xs = Foo.foo (Foo.foo xs) := by rfl
#ngen
end

example : Foo (List (List Nat)) := inferInstance
#ngen
example : (Foo.foo [1, 2] : List Nat) = [2, 3] := by decide
#ngen

-- data instances become `[instance_reducible]` (`setReducibilityStatus`) before their attribute
instance instFooProd {α β} [Foo α] [Foo β] : Foo (α × β) := ⟨fun (a, b) => (Foo.foo a, Foo.foo b)⟩
#ngen
example : (Foo.foo ((1 : Nat), [2]) : Nat × List Nat) = (2, [3]) := rfl
#ngen
instance : Foo (Option Nat) where
  foo | none => none | some n => some (Foo.foo n)
#ngen
-- a class structure's parent projections become `[instance_reducible]`
class Bar (α : Type) extends Foo α, Inhabited α
#ngen
instance : Bar Nat := {}
#ngen
example : Foo Nat := inferInstance
#ngen
-- well-founded definitions become `[irreducible]` (the termination proof without `omega`, whose
-- proofs draw fewer fresh names than Lean's: DIFFERENCES.md)
def halve (n : Nat) : Nat := if h : n ≤ 1 then 0 else halve (n / 2) + 1
decreasing_by exact Nat.div_lt_self (Nat.lt_trans Nat.zero_lt_one (Nat.lt_of_not_le h)) (by decide)
#ngen
example : halve 8 = 3 := by unfold halve; simp [halve]
#ngen
