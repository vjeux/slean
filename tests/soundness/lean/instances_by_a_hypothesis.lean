-- by-definition: stock Lean's answer isn't asked
/-!
A type class instance is computed before the branches and local functions that use it, so that it's computed once. In code that never runs
a hypothesis can give a value another type (`h ▸ x`), and an instance that's made of such a value is right only there. slean's compiler
took it out: a program counted a small number as an array, read a word out of it, or wrote outside of an array, and ended with a
segmentation fault. The compiler's own types don't show it: they leave out what the hypothesis says.
-/

class Src (α : Type) where
  a : Nat
  b : Unit → α
class Sink (α : Type) where
  a : Nat
  f : α → Nat
class Word (α : Type) where
  val : α
class Num (α : Type) where
  n : Nat
class Pack (α : Type) where
  a : Nat
  inst : Word α
inductive Way where
  | one | two | three

@[noinline] def size (x : Array Nat) : Nat := x.size
@[noinline] def number (x : UInt64) : Nat := x.toNat
@[noinline, nospecialize] def whenever (c : Bool) (g : c = true → Nat) : Nat := if h : c = true then g h else 0

/-- An instance that a function gives, in two local functions. -/
@[noinline, nospecialize] def inFunctions (mk : (α : Type) → Src α → Word α) (g0 : Src Nat) (c : Bool)
    (hc : c = true → Src Nat = Src (Array Nat)) : Nat × Nat :=
  let never := fun (h : c = true) =>
    let g : Src (Array Nat) := hc h ▸ g0
    let w : Word (Array Nat) := mk (Array Nat) g
    size w.val
  let never' := fun (h : c = true) =>
    let g : Src (Array Nat) := hc h ▸ g0
    let w : Word (Array Nat) := mk (Array Nat) g
    size w.val + 1
  (whenever c never, whenever c never')

/-- The same in two branches, with another one that runs. -/
@[noinline, nospecialize] def inBranches (mk : (α : Type) → Src α → Word α) (g0 : Src Nat) (way : Way)
    (hc : way ≠ .three → Src Nat = Src (Array Nat)) : Nat :=
  match way, hc with
  | .one, hc =>
    let g : Src (Array Nat) := hc nofun ▸ g0
    let w : Word (Array Nat) := mk (Array Nat) g
    size w.val
  | .two, hc =>
    let g : Src (Array Nat) := hc nofun ▸ g0
    let w : Word (Array Nat) := mk (Array Nat) g
    size w.val + 1
  | .three, _ => g0.a

/-- An instance that a machine word is in, which is read as soon as it's there. -/
@[noinline, nospecialize] def ofWord (mk : (α : Type) → Src α → Word α) (g0 : Src Nat) (c : Bool)
    (hc : c = true → Src Nat = Src UInt64) : Nat × Nat :=
  let never := fun (h : c = true) =>
    let g : Src UInt64 := hc h ▸ g0
    let w : Word UInt64 := mk UInt64 g
    number w.val
  let never' := fun (h : c = true) =>
    let g : Src UInt64 := hc h ▸ g0
    let w : Word UInt64 := mk UInt64 g
    number w.val + 1
  (whenever c never, whenever c never')

/-- An instance that's a field of another one. -/
@[noinline, nospecialize] def ofField (p0 : Pack Nat) (c : Bool) (hc : c = true → Pack Nat = Pack (Array Nat)) : Nat × Nat :=
  let never := fun (h : c = true) =>
    let p : Pack (Array Nat) := hc h ▸ p0
    size p.inst.val
  let never' := fun (h : c = true) =>
    let p : Pack (Array Nat) := hc h ▸ p0
    size p.inst.val + 1
  (whenever c never, whenever c never')

/-- A type that the compiler doesn't know. -/
def T (b : Bool) : Type := match b with | true => Nat | false => Array Nat

/-- Two instances that each fit such a type, and not one and the same. -/
@[noinline, nospecialize] def ofTwo (mk : (α : Type) → Sink α → Src α → Num α) (i0 : Sink Nat) (g0 : Src (Array Nat)) (b c : Bool)
    (h1 : c = true → Nat = T b) (h2 : c = true → Array Nat = T b) : Nat × Nat :=
  let never := fun (h : c = true) =>
    let i : Sink (T b) := h1 h ▸ i0
    let g : Src (T b) := h2 h ▸ g0
    let w : Num (T b) := mk (T b) i g
    w.n
  let never' := fun (h : c = true) =>
    let i : Sink (T b) := h1 h ▸ i0
    let g : Src (T b) := h2 h ▸ g0
    let w : Num (T b) := mk (T b) i g
    w.n + 1
  (whenever c never, whenever c never')

/-- An index that's gone when the program runs: both types are one to the compiler. -/
inductive Fam : Bool → Type where
  | number (n : Nat) : Fam true
  | array (a : Array Nat) : Fam false
@[noinline, nospecialize, reducible] def ofNumber : Fam true → Num Nat | .number n => ⟨n * 7 + 1⟩
@[noinline, nospecialize] def ofIndex (mk : Fam true → Num Nat) (x : Fam false) (c : Bool)
    (h1 : c = true → Fam false = Fam true) : Nat × Nat :=
  let never := fun (h : c = true) => (mk (h1 h ▸ x)).n
  let never' := fun (h : c = true) => (mk (h1 h ▸ x)).n + 1
  (whenever c never, whenever c never')

/-- The equation is a field of a proof, or it's a part of one. -/
structure Same (α β : Type) : Prop where
  eq : α = β
@[noinline, nospecialize] def ofProof (mk : Array Nat → Num Nat) (n0 : Nat) (c : Bool) (h1 : c = true → Same Nat (Array Nat))
    (h2 : c = true → (Nat = Array Nat ∧ True)) : Nat × Nat × Nat :=
  let never := fun (h : c = true) => (mk ((h1 h).eq ▸ n0)).n
  let never' := fun (h : c = true) => (mk (cast (h1 h).eq n0)).n + 1
  let never'' := fun (h : c = true) => have ⟨e, _⟩ := h2 h; (mk (e ▸ n0)).n + 2
  (whenever c never, whenever c never', whenever c never'')

/-- By the function that eliminates a relation, of Lean's own or another, and in an inlined function. -/
inductive Is (α : Type) : Type → Prop where
  | refl : Is α α
@[inline] def to {α β : Type} (h : α = β) (x : α) : β := h ▸ x
@[noinline, nospecialize] def ofRelation (mk : Array Nat → Num Nat) (n0 : Nat) (a0 : Array Nat) (c : Bool)
    (h1 : c = true → Is Nat (Array Nat)) (h2 : c = true → HEq n0 a0) (h3 : c = true → (Nat = Array Nat ↔ True)) : Nat × Nat × Nat × Nat :=
  let never := fun (h : c = true) => (mk (@Is.casesOn Nat (fun β _ => β) (Array Nat) (h1 h) n0)).n
  let never' := fun (h : c = true) => (mk (@HEq.rec Nat n0 (fun {β} _ _ => β) n0 (Array Nat) a0 (h2 h))).n + 1
  let third := fun (h : c = true) =>
    (mk (@Iff.rec (Nat = Array Nat) True (fun _ => Array Nat) (fun _ e => cast (e trivial) n0) (h3 h))).n + 2
  let last := fun (h : c = true) => (mk (to ((h3 h).mpr trivial) n0)).n + 3
  (whenever c never, whenever c never', whenever c third, whenever c last)

/-- An index that's right only behind its `if`, of an array that nobody else has. -/
class Tbl where
  vals : Array Nat
  count : Nat
@[reducible] def mkTbl (xs : Array Nat) (i : Fin xs.size) (v : Nat) : Tbl := if v = 0 then ⟨xs, 0⟩ else ⟨xs.set i v, 1⟩
def use (xs : Array Nat) (i : Fin 8) (v : Nat) : Nat := if h : xs.size = 8 then (mkTbl xs (h ▸ i) v).count else 0
@[noinline] def guarded (n : Nat) : Nat × Array Nat :=
  let xs := Array.replicate 2 n
  let ys := Array.replicate 2 (n + 1)
  (use xs 5 777, ys)

/-- An instance without a hypothesis is computed once for both, as before. -/
@[noinline, nospecialize] def honest (mk : (α : Type) → Src α → Word α) (g0 : Src (Array Nat)) (c : Bool) : Nat × Nat :=
  let one := fun (_ : c = true) =>
    let w : Word (Array Nat) := mk (Array Nat) g0
    size w.val
  let two := fun (_ : c = true) =>
    let w : Word (Array Nat) := mk (Array Nat) g0
    size w.val + 1
  (whenever c one, whenever c two)
/-- And one by a hypothesis that's outside as well. -/
@[noinline, nospecialize] def outside (α : Type) (hα : α = Array Nat) (g0 : Src α) (c : Bool) : Nat × Nat :=
  let one := fun (_ : c = true) => let g : Src (Array Nat) := hα ▸ g0; size (g.b ())
  let two := fun (_ : c = true) => let g : Src (Array Nat) := hα ▸ g0; size (g.b ()) + 1
  (whenever c one, whenever c two)

def functions (n : Nat) : Nat × Nat := inFunctions (fun _ s => ⟨s.b ()⟩) ⟨0, fun _ => n⟩ false (fun h => nomatch h)
def branches (n : Nat) : Nat := inBranches (fun _ s => ⟨s.b ()⟩) ⟨7, fun _ => n⟩ .three (fun h => absurd rfl h)
def words (n : Nat) : Nat × Nat := ofWord (fun _ s => ⟨s.b ()⟩) ⟨0, fun _ => n⟩ false (fun h => nomatch h)
def fields (n : Nat) : Nat × Nat := ofField ⟨0, ⟨n⟩⟩ false (fun h => nomatch h)
def twoOfThem (n : Nat) : Nat × Nat :=
  ofTwo (fun _ s g => ⟨s.f (g.b ())⟩) ⟨0, fun m => m * 7 + n⟩ ⟨0, fun _ => #[n, n, n]⟩ true false (fun h => nomatch h) (fun h => nomatch h)
def indices (n : Nat) : Nat × Nat := ofIndex ofNumber (.array #[n, n, n]) false (fun h => nomatch h)
def proofs (n : Nat) : Nat × Nat × Nat := ofProof (fun x => ⟨x.size⟩) n false (fun h => nomatch h) (fun h => nomatch h)
def relations (n : Nat) : Nat × Nat × Nat × Nat :=
  ofRelation (fun x => ⟨x.size⟩) n #[] false (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h)
def arrays (c : Bool) : Nat × Nat := honest (fun _ s => ⟨s.b ()⟩) ⟨0, fun _ => #[1, 2, 3]⟩ c
def outsides (c : Bool) : Nat × Nat := outside (Array Nat) rfl ⟨0, fun _ => #[1, 2, 3]⟩ c

def main : IO Unit := do
  IO.println s!"{functions 3} {functions 300} {branches 3} {branches 300} {words 3} {words 300} {fields 3} {fields 300}"
  IO.println s!"{twoOfThem 3} {indices 3} {proofs 3} {proofs 300} {relations 3} {guarded 0}"
  IO.println s!"{arrays true} {arrays false} {outsides true} {outsides false}"
#eval main
