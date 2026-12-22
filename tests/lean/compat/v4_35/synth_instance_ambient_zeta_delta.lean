/-!
spec 036 FR5 Layer 2 (v4.33–v4.35): a type class resolution query runs under the caller's
`Meta.Config` with six of its fields overridden (`synthInstanceCore?`'s `withConfig fun config =>
{ config with isDefEqStuckEx := true, transparency := .instances, … }`), so under `simp`
(`zetaDelta := false`) it does not see through a `let` variable's value: `M F` for `let F := Nat`
finds no instance, `inr_eq` does not apply, and `simp` makes no progress. From v4.36 the query
replaces the whole configuration (`synthInstanceConfig`) and finds `instMNat`. slean ran v4.36's on
every version, so its `simp` closed goals stock v4.34.1 leaves open (a Mathlib proof's `· simp;
ring` then failed with "No goals to be solved"). Byte-identical against stock v4.33.1, v4.34.1 and
v4.35.0, and against stock v4.36.0, where both examples succeed.
-/

class Z (α : Type) where z : α
class M (α : Type) extends Z α
instance instZNat : Z Nat := ⟨0⟩
instance instMNat : M Nat := { z := 0 }
def inr {α : Type} [Z α] (x : α) : α := x
@[simp] theorem inr_eq {α : Type} [M α] (x : α) : inr x = x := rfl

-- under `simp`: no instance for `M F` up to v4.35, `instMNat` from v4.36
example : True := by
  let F := Nat
  have : inr (5 : F) = 5 := by simp
  trivial

-- outside `simp`, `zetaDelta` is on: found on every version
example : True := by
  let F := Nat
  have : M F := inferInstance
  trivial
