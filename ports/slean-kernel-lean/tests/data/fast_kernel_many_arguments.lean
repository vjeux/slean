import Lean
open Lean

/-! An axiom of type `Nat → … → Nat`, of 300,000 arrows, applied to as many arguments: its check binds
one argument after another in the type. -/

/-- The kernel's answer on `def X : Nat := g 0 … 0`, `g` an axiom of `n` arrows. -/
def applied (n : Nat) : CoreM Unit := do
  let nat := mkConst ``Nat
  let mut type := nat
  for _ in [0:n] do type := .forallE `x nat type .default
  let env ← ofExceptKernelException <| (← getEnv).addDeclCore 0 0
    (.axiomDecl { name := `g, levelParams := [], type, isUnsafe := false }) none
  let mut value := mkConst `g
  for _ in [0:n] do value := .app value (mkRawNatLit 0)
  let answer := match env.addDeclCore 0 0 (.defnDecl {
      name := `X, levelParams := [], type := nat, value, hints := .abbrev, safety := .safe }) none with
    | .ok _ => "accept"
    | .error _ => "error"
  IO.println s!"an axiom applied to {n} arguments: {answer}"

#eval applied 300
#eval applied 300000

/-! The same application of 300,000 functions with their variable named otherwise, as a hypothesis' type
and as the type it is used at: a term with binders is compared as a term, not by its number. -/
def functions (n : Nat) : CoreM Unit := do
  let nat := mkConst ``Nat
  let fn := Expr.forallE `x nat nat .default
  let mut type := nat
  for _ in [0:n] do type := .forallE `f fn type .default
  let mut env ← getEnv
  for (name, t) in [(`g, type), (`p, .forallE `x nat (.sort .zero) .default)] do
    env ← ofExceptKernelException (env.addDeclCore 0 0 (.axiomDecl { name, levelParams := [], type := t, isUnsafe := false }) none)
  let app (x : Name) (last : Expr) := Id.run do
    let mut e := mkConst `g
    for _ in [1:n] do e := .app e (.lam x nat (.bvar 0) .default)
    return Expr.app (mkConst `p) (.app e (.lam x nat last .default))
  for (what, last) in [("the same", .bvar 0), ("another last one", mkRawNatLit 0)] do
    let (h, goal) := (app `x (.bvar 0), app `y last)
    let answer := match env.addDeclCore 0 0 (.thmDecl {
        name := `X, levelParams := [], type := .forallE `h h goal .default, value := .lam `h h (.bvar 0) .default }) none with
      | .ok _ => "accept"
      | .error (.declTypeMismatch ..) => "reject"
      | .error _ => "another error"
    IO.println s!"an application to {n} functions, {what}: {answer}"

#eval functions 40
#eval functions 300000

/-! `run n f = f 0 … 0`, one argument at a time: `c n` is an axiom, so each step makes an application
of one argument more that no reduction removes. -/

/-- `Nat → … → Nat → Nat`, of `n` arrows. -/
def Arrow (n : Nat) : Type := Nat.rec Nat (fun _ T => Nat → T) n
axiom c : (n : Nat) → Arrow n
noncomputable def run (n : Nat) : Arrow n → Nat :=
  Nat.rec (motive := fun n => Arrow n → Nat) (fun x => x) (fun _ ih f => ih (f (0 : Nat))) n

/-- The kernel's answer on `theorem X : run n (c n) = 0 := rfl`, which it finds false. -/
def stuck (n : Nat) : CoreM Unit := do
  let nat := mkConst ``Nat
  let t := mkApp2 (mkConst ``run) (mkNatLit n) (mkApp (mkConst ``c) (mkNatLit n))
  let zero := mkNatLit 0
  let d : Declaration := .thmDecl {
    name := `X, levelParams := [], type := mkApp3 (mkConst ``Eq [1]) nat t zero
    value := mkApp2 (mkConst ``Eq.refl [1]) nat zero }
  let answer := match (← getEnv).addDeclCore 0 0 d none with
    | .ok _ => "accept"
    | .error (.declTypeMismatch ..) => "reject"
    | .error _ => "another error"
  IO.println s!"a stuck term of {n} arguments: {answer}"

#eval stuck 100
#eval stuck 20000
#eval stuck 100000

/-! `go n f` names the stuck `f 0 … 0 1` and goes on with `f 0 … 0 0`: each form is extended in two
ways, so they share a beginning that no one of them can hold alone. -/

inductive P {α : Type} (x : α) : Prop where
  | intro : P x
def Arity : Nat → Type
  | 0 => Nat
  | n + 1 => Nat → Arity n
axiom F : (n : Nat) → Arity n
def go : (n : Nat) → Arity n → List Prop
  | 0, _ => []
  | n + 1, f => P (f 1) :: go n (f 0)
def len : List Prop → Nat
  | [] => 0
  | _ :: l => len l + 1

theorem two_ways : len (go 60000 (F 60000)) = 60000 := by decide +kernel
#print axioms two_ways
