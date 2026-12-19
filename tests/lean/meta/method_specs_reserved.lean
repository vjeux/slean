import Lean

/-! spec 001 FR1: MethodSpecs' reserved-name predicate against Lean. Every global name
resolution asks it about each candidate, and slean answers `none` without looking up
`methodSpecsAttr` when the last component has no `_spec`, and looks up `p` once when `p` is not
private. Spec theorem names of a public and of a private `@[method_specs]` instance resolve
(realized on first use); near misses stay unknown. -/
inductive L (α : Type u) where
  | nil
  | cons (x : α) (xs : L α)

def L.beqImpl [BEq α] : L α → L α → Bool
  | .nil, .nil => true
  | .cons x xs, .cons y ys => x == y && L.beqImpl xs ys
  | _, _ => false

@[method_specs] instance [BEq α] : BEq (L α) := ⟨L.beqImpl⟩

#print sig instBEqL.beq_spec_1
#check @instBEqL.beq_spec

inductive P where
  | a
  | b

def P.beqImpl : P → P → Bool
  | .a, .a => true
  | .b, .b => true
  | _, _ => false

@[method_specs] private instance instBEqP : BEq P := ⟨P.beqImpl⟩

#check @instBEqP.beq_spec_1
#print sig instBEqP.beq_spec

#check instBEqL.beq_foo
#check instBEqL.beq_spec_9
#check instBEqP.beqspec
#check instBEqL.spec

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  for n in [`instBEqL.beq_spec, `instBEqL.beq_spec_2, `instBEqL.beq, `instBEqL.beq_specx,
      `foo.bar_spec, `instBEqP.beq_spec, `instBEqL.beq_spec_x] do
    IO.println s!"{n}: {isReservedName env n}"
