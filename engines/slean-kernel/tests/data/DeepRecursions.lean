import Lean
/-! Recursions on a number: the terms are small, and the kernel goes as many levels deep as the number says. Each `x` stands beside an `x'` that is the same but for what lies at the bottom, so
they're found to be equal only there. `deep-recursions.ndjson.zst` is `leanexport`'s output of this file's theorems, by Lean v4.36.0: in that of the `i`-th row the number is `7654300 + i`,
and `withoutAnEnd` is none of them.

With `LEAN_STACK_SIZE_KB` set, this says of each row for which number Lean's own kernel has too little of that stack. -/
open Lean

namespace DeepRecursions
inductive L | nil | cons (l : L)
structure P where
  b : Bool
structure S where
  a : Nat
  b : Nat
axiom b0 : Bool
axiom s0 : S
axiom g : Nat → S
axiom F : S → S
axiom h : (Nat → Nat) → Nat → Nat
axiom two : Nat → Nat → Nat
axiom R : (P : Prop) → P → Prop
axiom mkR : ∀ (P : Prop) (p : P), R P p

/-- `s` so many times on `z`. -/
noncomputable abbrev times {α : Sort u} (z : α) (s : α → α) (n : Nat) : α := Nat.rec z (fun _ r => s r) n

/-! The form of a recursor's major premise is asked for, and that is one of the same: what GitHub #69 has with the number 2^64. -/
noncomputable def major : Nat → Bool := times b0 fun r => Bool.rec true false r
noncomputable def major' : Nat → Bool := times (id b0) fun r => Bool.rec true false r
def flip (b : Bool) : Bool := match b with | true => false | false => true
noncomputable def matched : Nat → Bool := times b0 flip
noncomputable def matched' : Nat → Bool := times (id b0) flip
/-! A projection's structure, a quotient's element, an operation's argument. -/
noncomputable def ofStructure (n : Nat) : Bool := (times (P.mk b0) (fun r => P.mk (Bool.rec true false r.b)) n).b
noncomputable def ofStructure' (n : Nat) : Bool := (times (P.mk (id b0)) (fun r => P.mk (Bool.rec true false r.b)) n).b
def Any (_ _ : Bool) : Prop := False
noncomputable def lifted (q : Quot Any) : Bool := Quot.lift id (fun _ _ h => h.elim) q
noncomputable def ofQuotient (n : Nat) : Bool := lifted (times (Quot.mk Any b0) (fun r => Quot.mk Any (Bool.rec true false (lifted r))) n)
noncomputable def ofQuotient' (n : Nat) : Bool := lifted (times (Quot.mk Any (id b0)) (fun r => Quot.mk Any (Bool.rec true false (lifted r))) n)
noncomputable def sum : Nat → Nat := times 0 fun r => Nat.add r 1
/-! Numbers, lists and pairs are compared, the outer one first. -/
noncomputable def number : Nat → Nat := times 0 fun r => Nat.succ r
noncomputable def number' : Nat → Nat := times (id 0) fun r => Nat.succ r
noncomputable def list : Nat → L := times .nil fun r => .cons r
noncomputable def list' : Nat → L := times (id .nil) fun r => .cons r
noncomputable def pair : Nat → L × L := times (.nil, .nil) fun r => (.cons r.1, .cons r.2)
noncomputable def pair' : Nat → L × L := times (id (.nil, .nil)) fun r => (.cons r.1, .cons r.2)
noncomputable def ofTwo : Nat → Nat := times 0 fun r => two r 3
noncomputable def ofTwo' : Nat → Nat := times (id 0) fun r => two r 3
/-! Functions, and their types. -/
noncomputable def function : Nat → Nat → L := times (fun _ => .nil) fun r => fun x => .cons (r x)
noncomputable def function' : Nat → Nat → L := times (fun _ => id .nil) fun r => fun x => .cons (r x)
noncomputable def type : Nat → Type := times Nat fun r => Nat → r
noncomputable def type' : Nat → Type := times (id Nat) fun r => Nat → r
noncomputable def dependent (n : Nat) : Type := times (fun _ : Nat => Nat) (fun r x => (y : Nat) → r (Nat.add x y)) n 0
noncomputable def dependent' (n : Nat) : Type := times (fun _ : Nat => id Nat) (fun r x => (y : Nat) → r (Nat.add x y)) n 0
/-! A definition on both sides, whose arguments are compared before it unfolds. -/
def step (l : L) : L := .cons l
noncomputable def steps : Nat → L := times .nil step
noncomputable def steps' : Nat → L := times (id .nil) step
/-! What's equal by another rule than its parts: projections, functions and structures against what they're made of, and proofs. -/
noncomputable def projection : Nat → Nat := times 0 fun r => (g r).a
noncomputable def projection' : Nat → Nat := times (id 0) fun r => (g r).a
noncomputable def etaOfFunctions : Nat → Nat → Nat := times (h fun x => x) fun r x => h r x
noncomputable def etaOfFunctions' : Nat → Nat → Nat := times (h fun x => id x) fun r => h r
noncomputable def etaOfStructures : Nat → S := times s0 fun r => S.mk (F r).a (F r).b
noncomputable def etaOfStructures' : Nat → S := times (id s0) fun r => F r
noncomputable def proofs (n : Nat) : Prop := let r : (P : Prop) ×' P := times ⟨True, trivial⟩ (fun r => ⟨R r.1 r.2, mkR r.1 r.2⟩) n; R r.1 r.2
noncomputable def proofs' (n : Nat) : Prop := let r : (P : Prop) ×' P := times ⟨id True, trivial⟩ (fun r => ⟨R r.1 r.2, mkR r.1 r.2⟩) n; R r.1 r.2

/-- As many steps as the number says, one after the other and none inside another, each of which makes the list longer: with 2^64 of them it's the memory that is over at some time. -/
noncomputable def longer (n : Nat) : L := times (fun l => l) (fun r l => r (.cons l)) n .nil

/-- What stands on each side, with the number `n`. -/
def rows : List (Name × (Expr → Expr) × (Expr → Expr)) :=
  let of (a : Name) := (a, (mkApp (.const a []) ·), (mkApp (.const (a.appendAfter "'") []) ·))
  [of ``major, of ``matched, of ``ofStructure, of ``ofQuotient, (``sum, (mkApp (.const ``sum []) ·), id), of ``number, of ``list, of ``pair, of ``ofTwo, of ``function, of ``type,
    of ``dependent, of ``steps, of ``projection, of ``etaOfFunctions, of ``etaOfStructures, of ``proofs]

/-- Whether Lean's kernel comes to a yes at the depth `n`. -/
def isTold (env : Environment) (l r : Expr → Expr) (n : Nat) : Except String Bool :=
  match Kernel.isDefEq env {} (l (mkRawNatLit n)) (r (mkRawNatLit n)) with
  | .ok true => .ok true
  | .ok false => .error "not equal"
  | .error .deepRecursion => .ok false
  | .error _ => .error "another exception"

/-- The first number that isn't told, to a 32nd: at least that much larger than one that is. -/
partial def firstUntold (is : Nat → Except String Bool) : Except String Nat := do
  let rec doubles (n : Nat) : Except String Nat := do if ← is (2 * n) then doubles (2 * n) else return n
  let n ← doubles 64
  -- (`n` is told and `n + 2 * step` isn't)
  let rec halves (n step : Nat) : Except String Nat := do
    if 64 * step ≤ n then return n + 2 * step
    if ← is (n + step) then halves (n + step) (step / 2) else halves n (step / 2)
  halves n (n / 2)

set_option debug.skipKernelTC true in
run_meta do
  for (name, l, r) in rows, i in [0:rows.length] do
    let n := mkRawNatLit (7654300 + i)
    let α ← Meta.inferType (l n)
    let u ← Meta.getLevel α
    let type := mkApp3 (.const ``Eq [u]) α (l n) (r n)
    addDecl (.thmDecl { name := `DeepRecursions.rows ++ name.getString!.toName, levelParams := [], type, value := mkApp2 (.const ``Eq.refl [u]) α (r n) })

set_option debug.skipKernelTC true in
run_meta do
  let l := mkApp (.const ``longer []) (mkRawNatLit (2 ^ 64))
  let α : Expr := .const ``L []
  addDecl (.thmDecl { name := `DeepRecursions.withoutAnEnd, levelParams := [], type := mkApp3 (.const ``Eq [1]) α l (.const ``L.nil []), value := mkApp2 (.const ``Eq.refl [1]) α l })

run_meta do
  let some _ ← IO.getEnv "LEAN_STACK_SIZE_KB" | return
  let env ← getEnv
  let asked := rows.map fun (name, l, r) => (name, Task.spawn (prio := .dedicated) fun _ => firstUntold (isTold env l r))
  for (name, n) in asked do
    match n.get with
    | .ok n => IO.println s!"{name.getString!} {n}"
    | .error e => throwError "{name}: {e}"
