-- by-definition: stock Lean's answer isn't asked
/-!
What occurs twice is computed once. slean's compiler knew a value by its expression alone, and once types are gone `mk UInt8 x` and
`mk (Array Nat) x` are one expression. In code that never runs a hypothesis can give a value another type, and an instance is computed before
that code. So one variable stood for both, held as a number.

A type may not say yet how its values are held: a copy of the function puts a type in the place of a variable, and a type can depend on a
value.
-/

class Src (α : Type) where
  a : Nat
  b : Unit → α
class Word (α : Type) where
  val : α

@[noinline] def fromByte (x : UInt8) : Nat := x.toNat
@[noinline] def push (x : Array Nat) : Array Nat := x.push 5
@[noinline] def size (x : Array Nat) : Nat := x.size
@[noinline, nospecialize] def whenever (c : Bool) (g : c = true → Nat) : Nat := if h : c = true then g h else 0

@[noinline, nospecialize] def sizes (mk : (α : Type) → Src α → Word α) (g0 : Src (Array Nat)) (c : Bool)
    (hc : c = true → Src (Array Nat) = Src UInt8) : Nat × Nat :=
  let never := fun (h : c = true) =>
    let g : Src UInt8 := hc h ▸ g0
    let w : Word UInt8 := mk UInt8 g
    fromByte w.val
  let w : Word (Array Nat) := mk (Array Nat) g0
  let first := push w.val
  (whenever c never + size first, size w.val)

@[noinline] def numbers (n : Nat) : Array Nat := (List.range n).toArray
def ofThree (n : Nat) : Nat × Nat := sizes (fun _ s => ⟨s.b ()⟩) ⟨0, fun _ => numbers n⟩ false (fun h => nomatch h)

theorem ofThree_eq : ofThree 3 = (4, 3) := by decide
theorem ofThree_eq' : ofThree 3 = (4, 3) := by native_decide

@[noinline] def noNumber : Option Nat → Bool | none => true | some _ => false
@[noinline] def noText : Option String → Bool | none => true | some _ => false

/-- Two types that are held in the same way: one variable stands for both. -/
@[noinline, nospecialize] def bothEmpty (c : Bool) (a : Option Nat) (b : Option String) : Nat :=
  let none' : Option Nat := none
  let none'' : Option String := none
  (if noNumber (if c then none' else a) then 1 else 0) + (if noText (if c then none'' else b) then 2 else 0)
theorem bothEmpty_eq :
    (bothEmpty true (some 1) (some ""), bothEmpty false (some 1) none, bothEmpty false none (some "")) = (3, 2, 1) := by native_decide

@[inline, reducible] def wordOf {β : Type} (s : Src β) : Word β := ⟨s.b ()⟩
@[noinline] def next (x : Nat) : Nat := x + 1
@[noinline, nospecialize] def always (g : Unit → Nat) : Nat := g ()

/-- A copy of this function puts `UInt8` in the place of `α`. -/
@[specialize, noinline] def ofAny {α : Type} (asNat : α → Nat) (g0 : Src Nat) (c : Bool) (hc : c = true → Src Nat = Src α) : Nat × Nat :=
  let never := fun (h : c = true) =>
    let g : Src α := hc h ▸ g0
    let w : Word α := wordOf g
    asNat w.val
  let w : Word Nat := wordOf g0
  let first := always fun _ => next w.val
  (whenever c never + first, w.val)
@[noinline, nospecialize] def ofBytes (s : Src Nat) : Nat × Nat := ofAny (α := UInt8) (fun x => fromByte x) s false (fun h => nomatch h)
@[noinline] def fields (n : Nat) : Nat × (Unit → Nat) := (0, fun _ => n)
def ofNumber (n : Nat) : Nat × Nat := let p := fields n; ofBytes ⟨p.1, p.2⟩
theorem ofNumber_eq : ofNumber 300 = (301, 300) := by native_decide

def T : Bool → Type
  | true => Array Nat
  | false => Nat
@[noinline] def twice {β : Type} (x : β) : β × β := (x, x)

/-- `T d` can be a number's type, and `Array Nat` can't. -/
@[noinline, nospecialize] def ofFamily (d : Bool) (g0 : Src (T d)) (c : Bool) (hc : c = true → Src (T d) = Src (Array Nat)) :
    Nat × (T d × T d) × T d :=
  let never := fun (h : c = true) =>
    let g : Src (Array Nat) := hc h ▸ g0
    let w : Word (Array Nat) := wordOf g
    size w.val
  let w : Word (T d) := wordOf g0
  let first := twice w.val
  (whenever c never, first, w.val)
def ofSmall (n : Nat) : Nat × (Nat × Nat) × Nat := ofFamily false ⟨0, fun _ => n⟩ false (fun h => nomatch h)
theorem ofSmall_eq : ofSmall 3 = (0, (3, 3), 3) := by native_decide

def main : IO Unit := do
  IO.println s!"{ofThree 3} {ofThree 0} {bothEmpty true (some 1) (some "")} {bothEmpty false (some 1) none}"
  IO.println s!"{ofNumber 300} {ofNumber 3} {ofSmall 3} {ofSmall 300}"
#print axioms ofThree_eq'
#print axioms ofNumber_eq
#print axioms ofSmall_eq
#print axioms bothEmpty_eq
#eval main
