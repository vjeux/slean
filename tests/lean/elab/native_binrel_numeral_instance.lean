-- spec 027 FR28: `binrel%` runs under `withSynthesizeLight`, which synthesizes at the relation's
-- end the instance a numeral operand leaves pending (`processLeaf`), so `mkInstanceName` finds no
-- pending instance to abstract over the instance's binders and a binder the conclusion does not
-- otherwise mention gets into the name. The native `binrel%` synthesizes them the same way, so the
-- names are stock Lean's; the `example`s refer to them.
module

public def MyPrime (p : Nat) : Prop := 2 ≤ p

public class Fact' (p : Prop) : Prop where
  out : p

public class HasRootsP (q : Prop) : Prop where
  ok : True

public instance {p : Nat} [Fact' (MyPrime p)] : HasRootsP (p ≤ 1) := ⟨trivial⟩

public instance {p : Nat} [Fact' (MyPrime p)] : HasRootsP (p + 1 ≤ 3) := ⟨trivial⟩

example : HasRootsP (5 ≤ 1) := @instHasRootsPLeNatOfNatOfFact'MyPrime 5 ⟨(by decide : 2 ≤ 5)⟩

example : HasRootsP (5 + 1 ≤ 3) :=
  @instHasRootsPLeNatHAddOfNatOfFact'MyPrime 5 ⟨(by decide : 2 ≤ 5)⟩

-- The binder's type comes from `b[i + 1]'h` (stdlib's `Init/Data/String/Decode.lean`): the
-- instance of `i + 1`'s numeral is synthesized before the `by simp; omega` that reads `h` runs.
example (b : ByteArray) (i : Nat) : True := by
  have h₆ : ∀ h, b[i + 1]'h = (b.extract i b.size)[1]'(by simp; omega) := by
    simp [ByteArray.getElem_extract]
  trivial
