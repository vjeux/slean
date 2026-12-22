import Lean
/-! spec 023 FR104: a `simp` call goes on in the environment a simproc leaves. One that adds an
instance, makes a definition reducible or declares a constant again changes what the call does after
it, and nothing before it. -/
open Lean Meta Simp

class C (_α : Type) : Prop where
  h : True
/-- `f α n` is `n` where `α` has an instance. -/
def f (_α : Type) (n : Nat) : Nat := n
@[defeq] theorem f_eq (α : Type) [C α] (n : Nat) : f α n = n := rfl

theorem natC : C Nat := ⟨trivial⟩
theorem intC : C Int := ⟨trivial⟩
theorem boolC : C Bool := ⟨trivial⟩
theorem unitC : C Unit := ⟨trivial⟩
theorem prodC {α β : Type} : C (α × β) := ⟨trivial⟩
instance listC {α : Type} [C α] : C (List α) := ⟨trivial⟩
def MyNat := Nat

inductive Act where
  | addNat | addInt | addBool | addProd | unfoldMyNat | askInt
def mark (_ : Act) (n : Nat) : Nat := n

/-- Does what `a` of `mark a n` says, and goes on with `n`. -/
simproc_decl act (mark _ _) := fun e => do
  match e.appFn!.appArg!.constName? with
  | some ``Act.addNat => addInstance ``natC .global 1000
  | some ``Act.addInt => addInstance ``intC .global 1000
  | some ``Act.addBool => addInstance ``boolC .global 1000
  | some ``Act.addProd => addInstance ``prodC .global 1000
  | some ``Act.unfoldMyNat => setReducibilityStatus ``MyNat .reducible
  | _ => logInfo m!"C Int: {(← synthInstance? (mkApp (mkConst ``C) (mkConst ``Int))).isSome}"
  return .visit { expr := e.appArg! }

/-- The queries before the step are answered without the instance, those after it with it. -/
example : f Nat 1 + (mark .addNat 2 + f Nat 3) = 0 := by
  simp only [f_eq, ↓act]; trace_state; sorry

/-- The query of an instance's instance, asked before. -/
example : f (List Bool) 1 + f Bool 2 + (mark .addBool 3 + f (List Bool) 4) + f Bool 5 = 0 := by
  simp only [f_eq, ↓act]; trace_state; sorry

/-- Not only instances: what a query's type unfolds to. -/
example : f MyNat 1 + (mark .addNat 2 + f MyNat 3) + (mark .unfoldMyNat 4 + f MyNat 5) = 0 := by
  simp only [f_eq, ↓act]; trace_state; sorry

/-- The simproc's own queries see the same environment. -/
example : f Int 1 + (mark .askInt 2 + f Int 3) + (mark .addInt (mark .askInt 4) + f Int 5) = 0 := by
  simp only [f_eq, ↓act]; trace_state; sorry

/-- Under a binder: a query that names a variable of `simp`'s own, asked before and after. -/
example : (fun α : Type => f (α × α) 1 + (mark .addProd 2 + f (α × α) 3) + f (List (α × Nat)) 4) = fun _ => 0 := by
  simp only [f_eq, ↓act]; trace_state; sorry

/-- The same in `dsimp`. -/
def dmark (n : Nat) : Nat := n
dsimproc_decl dact (dmark _) := fun e => do
  addInstance ``unitC .global 1000
  return .visit e.appArg!
example : f Unit 1 + (dmark 2 + f Unit 3) = 0 := by
  dsimp only [f_eq, ↓dact]; trace_state; sorry

/-! A constant declared as something else by each call of the simproc, in the environment the run
began in: the terms the calls leave name it, and each is read in the environment of its time. -/
def again (_n : Nat) : Nat := 0

run_meta do
  let saved ← IO.mkRef (none : Option Environment)
  let turn ← IO.mkRef 0
  let declare (e : Expr) : SimpM Simp.Step := do
    match ← saved.get with
    | some env => setEnv env
    | none => saved.set (← getEnv)
    let v := if (← turn.modifyGet fun k => (k, k + 1)) % 2 == 0 then ``String else ``Bool
    addDecl (.defnDecl { name := `D, levelParams := [], type := mkSort 1, value := mkConst v, hints := .abbrev, safety := .safe })
    setReducibilityStatus `D .reducible
    return .visit { expr := mkApp2 (mkConst ``f) (mkConst `D) e.appArg! }
  addInstance ``boolC .global 1000
  let mut thms : SimpTheorems := {}
  thms ← thms.addConst ``f_eq
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let procs := ({} : Simprocs).addCore #[.const ``again 1, .star] `declare (post := false) (.inl declare)
  let at' (n : Nat) := mkApp (mkConst ``again) (mkNatLit n)
  let add (a b : Expr) := mkApp2 (mkConst ``Nat.add) a b
  let e := add (add (at' 1) (at' 2)) (add (at' 3) (at' 4))
  let (r, _) ← Simp.main e ctx (methods := Simp.mkDefaultMethodsCore #[procs])
  logInfo m!"{r.expr}"
