-- by-definition: stock Lean's answer isn't asked
/-!
A type with a computed field has a form of its own in compiled code, and a `match` on it gets that form's fields. slean's compiler left
their variables the types from before types were taken out of the program. A function that gives a type is nothing then, a small number in
the place of an object, and the older type said that it's an object: a program that counted one ended with a segmentation fault.
-/

inductive Fam (α : Type u) where
  | none
  | one (a : α) (n : Nat) (f : Nat → α) (g : α → Nat) (o : Option α) (w : UInt64)
with
  @[computed_field] size : (α : Type u) → Fam α → Nat
    | _, .none => 0
    | _, .one _ n _ _ _ _ => n + 1

@[noinline] def first {α : Type u} (d : α) : Fam α → α | .none => d | .one a .. => a
@[noinline] def given {α : Type u} (d : α) : Fam α → α | .none => d | .one _ n f .. => f n
/-- Each of these gives a function that holds a field twice, beside a number: so it's made here and called later. -/
abbrev Held (β : Type u) := (Unit → β × β) × Nat
@[noinline] def value {α : Type u} (d : α) : Fam α → Held α
  | .none => (fun _ => (d, d), 0) | .one a .. => (fun _ => (a, a), 1)
@[noinline] def gives {α : Type u} (d : Nat → α) : Fam α → Held (Nat → α)
  | .none => (fun _ => (d, d), 0) | .one _ _ f .. => (fun _ => (f, f), 1)
@[noinline] def takes {α : Type u} (d : α → Nat) : Fam α → Held (α → Nat)
  | .none => (fun _ => (d, d), 0) | .one _ _ _ g .. => (fun _ => (g, g), 1)
@[noinline] def option {α : Type u} : Fam α → Held (Option α)
  | .none => (fun _ => (none, none), 0) | .one _ _ _ _ o _ => (fun _ => (o, o), 1)
/-- What's in a field's value. -/
@[noinline] def within {α : Type u} (d : α) : Fam α → Held α
  | .one _ _ _ _ (some a) _ => (fun _ => (a, a), 1) | _ => (fun _ => (d, d), 0)
@[noinline] def word {α : Type u} : Fam α → UInt64 | .none => 0 | .one _ _ _ _ _ w => w + 1

@[noinline] def ofNumber (k : Nat) : Fam Nat := if k = 0 then .none else .one k (k + 1) (· + k) (· * k) (some k) k.toUInt64
@[noinline] def ofType (k : Nat) : Fam Type := if k = 0 then .none else .one Nat 3 (fun _ => Nat) (fun _ => k) (some Nat) 7
@[noinline] def ofFunction (k : Nat) : Fam (Nat → Type) :=
  if k = 0 then .none else .one (fun _ => Nat) 4 (fun _ _ => Nat) (fun _ => k + 1) none 8

def numbers (k : Nat) : List Nat :=
  let b := ofNumber k
  [first 1 b, given 1 b, ((value 4 b).1 ()).1, ((gives (· + 9) b).1 ()).1 2, ((takes (· + 9) b).1 ()).2 2,
    (((option b).1 ()).2).getD 6, ((within 3 b).1 ()).2, (word b).toNat, b.size]
/-- What's held twice is counted when it's dropped. -/
def types {α : Type 1} (d : α) (b : Fam α) : List Nat :=
  let v := (value d b).1 ()
  let g := (gives (fun _ => d) b).1 ()
  let t := (takes (fun _ => 8) b).1 ()
  let w := (within d b).1 ()
  [t.1 v.1, t.2 (g.1 0), t.1 w.2, ((option b).1 ()).1.elim 0 (fun _ => 1), (word b).toNat, b.size, (gives (fun _ => d) b).2]

/-- One without a value of the type itself among its fields. -/
inductive Chain (α : Type u) where
  | nil
  | cons (f : Nat → α) (xs : Chain α)
with
  @[computed_field] size : (α : Type u) → Chain α → Nat
    | _, .nil => 0
    | _, .cons _ xs => size _ xs + 1
@[noinline] def later {α : Type u} (d : Nat → α) : Chain α → (Unit → ((Nat → α) × (Nat → α)) × Nat) × Nat
  | .nil => (fun _ => ((d, d), 10), 0)
  | .cons f _ => (fun _ => ((f, f), 42), 1)
def chained (n : Nat) : Nat :=
  let xs : Chain Type := if n = 0 then .nil else .cons (fun _ => Nat) .nil
  let (k, tag) := later (fun _ => Nat) xs
  (k ()).2 + tag

theorem numbers_eq : numbers 5 = [5, 11, 5, 7, 10, 5, 5, 6, 7] := by decide
-- (what Lean makes for the type's form in compiled code has this axiom)
#print axioms Fam.size._override

def main : IO Unit := do
  IO.println s!"{chained 0} {chained 1}"
  for k in [0, 5] do
    IO.println s!"{numbers k} {types Nat (ofType k)} {types (fun _ => Nat) (ofFunction k)}"
#eval main
