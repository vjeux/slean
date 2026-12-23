import Lean
/-! What a constant of an imported module says, field by field, for every constant of Lean's library: its name, its
universe parameters and type, its value and hints, its block, its counts and its rules (spec 014 FR15). `lean` reads
them from packs, where they are rows of tables, and turns them into Lean's objects by one table of fields
(`slean_leanobj::decl`). A field left out or taken for its neighbour changes a line below. (A theorem's proof isn't in
its line: slean's own library has 32 proofs that aren't stock's.) Then the same for constants that the kernel makes
itself, for a block with indices, two motives, a nested type and a reflexive one. -/
open Lean

/-- A hash of all that a constant says, in the order of its fields. -/
def said (c : ConstantInfo) : UInt64 :=
  let names (h : UInt64) (l : List Name) := l.foldl (fun h n => mixHash h n.hash) (mixHash h l.length.toUInt64)
  let bool (h : UInt64) (b : Bool) := mixHash h (if b then 3 else 5)
  let nat (h : UInt64) (n : Nat) := mixHash h (hash n)
  let h := mixHash (names c.name.hash c.levelParams) c.type.hash
  match c with
  | .axiomInfo v => bool h v.isUnsafe
  | .defnInfo v =>
    let hints := match v.hints with
      | .opaque => 1
      | .abbrev => 2
      | .regular n => mixHash 3 n.toUInt64
    let safety := match v.safety with
      | .unsafe => 1
      | .safe => 2
      | .partial => 3
    names (mixHash (mixHash (mixHash h v.value.hash) hints) safety) v.all
  | .thmInfo v => names (bool (bool h v.value.hasLooseBVars) (v.value == v.type)) v.all
  | .opaqueInfo v => names (bool (mixHash h v.value.hash) v.isUnsafe) v.all
  | .quotInfo v => mixHash h (match v.kind with | .type => 1 | .ctor => 2 | .lift => 3 | .ind => 4)
  | .inductInfo v =>
    let h := nat (nat (nat h v.numParams) v.numIndices) v.numNested
    bool (bool (bool (names (names h v.all) v.ctors) v.isRec) v.isUnsafe) v.isReflexive
  | .ctorInfo v =>
    bool (nat (nat (nat (mixHash h v.induct.hash) v.cidx) v.numParams) v.numFields) v.isUnsafe
  | .recInfo v =>
    let h := nat (nat (nat (nat (names h v.all) v.numParams) v.numIndices) v.numMotives) v.numMinors
    let rule (h : UInt64) (r : RecursorRule) := mixHash (nat (mixHash h r.ctor.hash) r.nfields) r.rhs.hash
    bool (bool (v.rules.foldl rule (nat h v.rules.length)) v.k) v.isUnsafe

def kind : ConstantInfo → String
  | .axiomInfo _ => "axioms"
  | .defnInfo _ => "definitions"
  | .thmInfo _ => "theorems"
  | .opaqueInfo _ => "opaque constants"
  | .quotInfo _ => "quotients"
  | .inductInfo _ => "types"
  | .ctorInfo _ => "constructors"
  | .recInfo _ => "recursors"

run_meta do
  let mut all : Std.TreeMap String (Nat × UInt64) := {}
  for m in (← getEnv).header.moduleData do
    for c in m.constants do
      all := all.alter (kind c) fun x =>
        let (n, h) := x.getD (0, 7)
        some (n + 1, mixHash h (said c))
  for (k, n, h) in all do
    IO.println s!"{n} {k}: {h}"

mutual
inductive Even (α : Type u) : Nat → Type u
  | zero : Even α 0
  | succ {n} (a : α) (below : Odd α n) : Even α (n + 1)
inductive Odd (α : Type u) : Nat → Type u
  | succ {n} (below : Even α n) (others : List (Odd α 0)) (f : Nat → Even α n) : Odd α (n + 1)
end
structure Point (α : Type u) (β : Type v) extends Inhabited α where
  x : α
  y : β × α
inductive Two : Prop
  | left : 1 = 1 → Two
unsafe inductive Knot
  | tie : (Knot → Nat) → Knot
unsafe def untie : Knot → Nat
  | .tie f => f (.tie f)
partial def forever (n : Nat) : Nat := forever (n + 1)
opaque hidden : Nat

run_meta do
  for n in [``Even, ``Odd, ``Even.succ, ``Odd.succ, ``Even.rec, ``Odd.rec, ``Even.rec_1, ``Point, ``Point.mk, ``Point.rec,
      ``Two.rec, ``Knot, ``Knot.tie, ``Knot.rec, ``untie, ``forever, ``hidden] do
    let c ← getConstInfo n
    IO.println s!"{n}: {kind c}, {said c}"
