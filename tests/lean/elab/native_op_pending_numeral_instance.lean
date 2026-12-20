-- spec 027 FR28: `binop%` and `unop%` elaborate each leaf with no expected type (`processLeaf`),
-- so a numeral there keeps its `OfNat ?α n` instance pending after `applyCoe` assigns `?α`;
-- `binrel%` runs under `withSynthesizeLight`, which synthesizes it at the relation's end.
-- `mkInstanceName` abstracts a still pending instance over the instance's binders, so a binder the
-- conclusion does not otherwise mention counts as dependent and is left out of the name (Mathlib's
-- `RingTheory/ZMod/Torsion.lean`: `instHasEnoughRootsOfUnityHSubNatOfNat`), and `dite`'s `fun h`
-- abstracts it so that the unused-variables linter counts `h` as used. The native operators
-- elaborate numeral operands the same way, so the names and messages are stock Lean's; the
-- `example`s refer to the names.
module

public def MyPrime (p : Nat) : Prop := 2 ≤ p

public class Fact' (p : Prop) : Prop where
  out : p

public class HasRoots (R : Type) (n : Nat) : Prop where
  ok : True

public instance {p : Nat} [Fact' (MyPrime p)] : HasRoots Nat (p - 1) := ⟨trivial⟩

public instance {p : Nat} [Fact' (MyPrime p)] : HasRoots Int (p - p) := ⟨trivial⟩

public instance {p : Nat} [Fact' (MyPrime p)] : HasRoots Nat (Nat.sub p 1) := ⟨trivial⟩

public class HasRootsF (R : Type) (n : Int) : Prop where
  ok : True

public class HasRootsP (q : Prop) : Prop where
  ok : True

public instance {p : Nat} [Fact' (MyPrime p)] : HasRootsF (Fin p) (-1) := ⟨trivial⟩

public instance {p : Nat} [Fact' (MyPrime p)] : HasRootsP (p ≤ 1) := ⟨trivial⟩

public instance {p : Nat} [Fact' (MyPrime p)] : HasRootsP (p + 1 ≤ 3) := ⟨trivial⟩

example : HasRoots Nat (5 - 1) := @instHasRootsNatHSubOfNat 5 ⟨(by decide : 2 ≤ 5)⟩

example : HasRoots Int (5 - 5) := @instHasRootsIntHSubNatOfFact'MyPrime 5 ⟨(by decide : 2 ≤ 5)⟩

example : HasRoots Nat (Nat.sub 5 1) := @instHasRootsNatSubOfNatOfFact'MyPrime 5 ⟨(by decide : 2 ≤ 5)⟩

example : HasRootsF (Fin 5) (-1) := @instHasRootsFFinNegIntOfNat 5 ⟨(by decide : 2 ≤ 5)⟩

example : HasRootsP (5 ≤ 1) := @instHasRootsPLeNatOfNatOfFact'MyPrime 5 ⟨(by decide : 2 ≤ 5)⟩

example : HasRootsP (5 + 1 ≤ 3) :=
  @instHasRootsPLeNatHAddOfNatOfFact'MyPrime 5 ⟨(by decide : 2 ≤ 5)⟩

example (x : Nat) : x + 1 ≤ x + 2 := Nat.add_le_add_left (by decide) x

-- A pending instance unified into a metavariable of a smaller local context stays pending: the
-- binder's type comes from `b[i + 1]'h` (stdlib's `Init/Data/String/Decode.lean`), and the
-- instance of `i + 1`'s numeral is synthesized before the `by simp; omega` that reads `h` runs.
example (b : ByteArray) (i : Nat) : True := by
  have h₆ : ∀ h, b[i + 1]'h = (b.extract i b.size)[1]'(by simp; omega) := by
    simp [ByteArray.getElem_extract]
  trivial

-- The pending instance of `2` in `n / 2` is abstracted over `h` by `dite`'s `fun h`
-- (`?inst := ?n h`), and the unused-variables linter, which reads the assignments once
-- `decreasing_by`'s tactic infos are there, counts `h` as used: stock Lean warns only where the
-- numeral is typed by an ascription, `(2 : Nat)`.
def halve (n : Nat) : Nat := if h : n = 0 then 0 else halve (n / 2)

def halveAscribed (n : Nat) : Nat := if h : n = 0 then 0 else halveAscribed (n / (2 : Nat))
