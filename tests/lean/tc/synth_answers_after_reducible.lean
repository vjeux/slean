import Lean
/-!
spec 023 FR38: an answer is dropped when a definition it rests on gets another reducibility.

Type class resolution keeps its answers with the environment, "no instance" too. Stock Lean logs a
change of reducibility only for a definition a query could have seen: one declared before the last
query started. The native engine's own queries, inside a unification or a `simp` call, have to count
as such: otherwise the change is not logged, and the old answer is given again.

Every definition below is new, so that no query has seen it but the one under test.
-/
open Lean Meta

class Tag (α : Type) where
  val : Nat
instance : Tag Nat := ⟨5⟩
class Good (α : Type) : Prop where
  good : True
instance : Good Nat := ⟨trivial⟩
def f (_α : Type) (n : Nat) : Nat := n
theorem f_eq (α : Type) [Good α] (n : Nat) : f α n = n := rfl

/-- The question is asked, `α` is made reducible, and the question is asked again. -/
def twice (ask : Expr → MetaM MessageData) (α : Name) : MetaM Unit := do
  let before ← ask (mkConst α)
  setReducibilityStatus α .reducible
  logInfo m!"{α}: {before}, then {← ask (mkConst α)}"

/-- A theorem with an instance argument, which `simp` looks for. -/
def bySimp (α : Expr) : MetaM MessageData := do
  let mut thms : SimpTheorems := {}
  thms ← thms.addConst ``f_eq
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← simp (mkApp2 (mkConst ``f) α (mkNatLit 7)) ctx
  return m!"{r.expr}"

/-- An instance still to be found, which the unification looks for. -/
def byDefEq (α : Expr) : MetaM MessageData := do
  let i ← mkFreshExprMVar (mkApp (mkConst ``Tag) α) .synthetic
  return m!"{← isDefEq (mkApp2 (mkConst ``Tag.val) α i) (mkRawNatLit 5)}"

/-- The query itself. -/
def byInstance (α : Expr) : MetaM MessageData := do
  return m!"{(← synthInstance? (mkApp (mkConst ``Tag) α)).isSome}"

/-! Where the last query started, by the count of constants there were: what decides whether a change
is logged. Each question below is the first after a new definition. -/

def started (what : String) : MetaM Unit := do
  let env ← getEnv
  logInfo m!"{what}: {env.constGen - env.recordingConstGen} constants since the last query"

def S1 := Nat
run_meta do started "before simp"; discard <| bySimp (mkConst ``S1); started "after simp"
def S2 := Nat
run_meta do started "before isDefEq"; discard <| byDefEq (mkConst ``S2); started "after isDefEq"
def S3 := Nat
run_meta do started "before a query"; discard <| byInstance (mkConst ``S3); started "after a query"
def S4 := Nat
run_meta do started "before no query"; discard <| isDefEq (mkConst ``S4) (mkConst ``S3); started "after no query"
theorem byExact (n : Nat) (h : n = 0) : f Nat n = 0 := by simp only [f_eq]; exact h
run_meta started "after a proof by simp"

/-! The answers. -/

def A1 := Nat
run_meta twice bySimp ``A1
def A2 := Nat
run_meta twice byDefEq ``A2
def A3 := Nat
run_meta twice byInstance ``A3

/-! The same in two commands, with the attribute between them. -/

def B1 := Nat
run_meta logInfo (← bySimp (mkConst ``B1))
attribute [reducible] B1
run_meta logInfo (← bySimp (mkConst ``B1))
def B2 := Nat
run_meta logInfo (← byDefEq (mkConst ``B2))
attribute [reducible] B2
run_meta logInfo (← byDefEq (mkConst ``B2))

/-! The other way: an instance found while the definition was reducible. -/

set_option allowUnsafeReducibility true
@[reducible] def C1 := Nat
run_meta logInfo (← bySimp (mkConst ``C1))
attribute [irreducible] C1
run_meta logInfo (← bySimp (mkConst ``C1))
@[reducible] def C2 := Nat
run_meta logInfo (← byDefEq (mkConst ``C2))
attribute [irreducible] C2
run_meta logInfo (← byDefEq (mkConst ``C2))
@[reducible] def C3 := Nat
run_meta logInfo (← byDefEq (mkConst ``C3))
attribute [semireducible] C3
run_meta logInfo (← byDefEq (mkConst ``C3))

/-! Definitions whose proofs succeed without the instance, or with it, and a proof after them. -/

def D1 := Nat
def d1 (n : Nat) : { m : Nat // f D1 m = m ∧ True } := ⟨n, by simp only [f_eq, and_true]; rfl⟩
attribute [reducible] D1
theorem d1' (n : Nat) : f D1 n = n := by simp only [f_eq]
def D2 := Nat
def d2 (n : Nat) (h : f D2 n = n ∧ True) : { m : Nat // f D2 m = m ∧ True } :=
  ⟨n, by simp_all only [f_eq, and_true]⟩
attribute [reducible] D2
theorem d2' (n : Nat) : f D2 n = n := by simp_all only [f_eq]
@[reducible] def D3 := Nat
def d3 (n : Nat) : { m : Nat // f D3 m = m ∧ True } := ⟨n, by simp only [f_eq, and_true]⟩
attribute [semireducible] D3
theorem d3' (n : Nat) : f D3 n = n := by simp only [f_eq]

/-! In the middle of one `simp` call, by a simproc: the second `f D _` is asked again. -/

def mark (n : Nat) : Nat := n
def D := Nat
run_meta do
  let act (e : Expr) : SimpM Simp.Step := do
    setReducibilityStatus ``D .reducible
    return .visit { expr := e.appArg! }
  let mut thms : SimpTheorems := {}
  thms ← thms.addConst ``f_eq
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let procs := ({} : Simprocs).addCore #[.const ``mark 1, .star] `act (post := false) (.inl act)
  let ask (n : Nat) := mkApp2 (mkConst ``f) (mkConst ``D) (mkNatLit n)
  let e := mkApp2 (mkConst ``Nat.add) (mkApp2 (mkConst ``Nat.add) (ask 1)
    (mkApp (mkConst ``mark) (mkNatLit 2))) (ask 3)
  let (r, _) ← Simp.main e ctx (methods := Simp.mkDefaultMethodsCore #[procs])
  logInfo m!"{r.expr}"
