import Lean
open Lean Meta

/-! Declarations compiled callers reach by symbol (link references and Mathlib/Batteries'
compiled C), called through `evalConst`: `MkBinding.visit`, `MkBinding.elimApp` and
`MkBinding.mkAuxMVarType` (private, `Lean.MetavarContext`; `wlog` calls the last) on states with
metavariables to eliminate, the state's own `ExprStructEq` cache included, and Simp's private
`preprocess` (Batteries' simp linter calls it) on equations, iffs, inverted and universally
quantified statements. -/

-- spec 002 FR3: each entry keeps its compiled ABI, so a compiled caller reaches the Rust port.

def getFn (α : Type) (name : Name) : MetaM α := do
  match unsafe (← getEnv).evalConst α (← getOptions) name with
  | .ok f => pure f
  | .error e => throwError e

/-- The private name `_private.<mod>.0.<n>`. -/
def priv (mod n : Name) : Name := Name.mkNum (`_private ++ mod) 0 ++ n

open MetavarContext in
def mkCtx (abstract : MVarIdSet := {}) : MkBinding.Context :=
  { quotContext := `test, preserveOrder := false, mvarIdsToAbstract := abstract }

open MetavarContext in
def mkState : MetaM MkBinding.State := do
  return { mctx := ← getMCtx, nextMacroScope := (← getThe Core.State).nextMacroScope,
           ngen := ← getNGen }

open MetavarContext in
def report (name : String) (r : EStateM.Result MkBinding.Exception MkBinding.State Expr) :
    MetaM Unit := do
  match r with
  | .ok e s =>
    -- printed against the result state's metavariable context, the caller's restored after
    let saved ← getMCtx
    setMCtx s.mctx
    IO.println s!"{name}: {← ppExpr (← instantiateMVars e)} (cache {s.cache.size})"
    setMCtx saved
  | .error ex s =>
    IO.println s!"{name}: error {toString ex} (cache {s.cache.size})"

open MetavarContext in
#eval show MetaM Unit from do
  let visit ← getFn (Array Expr → Expr → MkBinding.M Expr)
    (priv `Lean.MetavarContext `Lean.MetavarContext.MkBinding.visit)
  let elimApp ← getFn (Array Expr → Expr → Array Expr → MkBinding.M Expr)
    (priv `Lean.MetavarContext `Lean.MetavarContext.MkBinding.elimApp)
  let mkAux ← getFn (LocalContext → Array Expr → MetavarKind → Expr → Bool → MkBinding.M Expr)
    (priv `Lean.MetavarContext `Lean.MetavarContext.MkBinding.mkAuxMVarType)
  withLocalDeclD `x (mkConst ``Nat) fun x => do
  withLetDecl `y (mkConst ``Nat) (mkNatLit 2) fun y => do
    let m ← mkFreshExprMVar (mkConst ``Nat)
    let n ← mkFreshExprMVar (mkConst ``Nat) (kind := .syntheticOpaque)
    let e := mkApp2 (mkConst ``Nat.add) x (mkApp2 (mkConst ``Nat.mul) m (mkApp2 (mkConst ``Nat.add) m n))
    report "visit" (visit #[x, y] e (mkCtx) (← mkState))
    report "visit (no mvar)" (visit #[x] x (mkCtx) (← mkState))
    let m2 ← mkFreshExprMVar (← mkArrow (mkConst ``Nat) (mkConst ``Nat))
    report "elimApp" (elimApp #[x] m2 #[x, y] (mkCtx) (← mkState))
    report "elimApp (abstracted)" (elimApp #[x] m2 #[y] (mkCtx ((∅ : MVarIdSet).insert m2.mvarId!)) (← mkState))
    let ty := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkApp2 (mkConst ``Nat.add) x y) m
    report "mkAuxMVarType natural" (mkAux (← getLCtx) #[x, y] .natural ty true (mkCtx) (← mkState))
    let m3 ← mkFreshExprMVar (mkConst ``Nat)
    let ty3 := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkApp2 (mkConst ``Nat.add) x x) m3
    report "mkAuxMVarType all lets" (mkAux (← getLCtx) #[x, y] .natural ty3 false (mkCtx) (← mkState))
    -- the state's cache is read: a cached entry answers `visit`
    let s ← mkState
    let s := { s with cache := s.cache.insert { val := e } (mkNatLit 7) }
    report "visit (cached)" (visit #[x] e (mkCtx) s)

theorem t1 (a b : Nat) : a + b = b + a := Nat.add_comm a b
theorem t2 (p q : Prop) (hp : p) (hq : q) : p ↔ q := ⟨fun _ => hq, fun _ => hp⟩
theorem t3 : ∀ n : Nat, n + 0 = n := fun _ => rfl
theorem t4 (p : Prop) (h : p) : p := h

#eval show MetaM Unit from do
  let pre ← getFn (Expr → Expr → Bool → Bool → MetaM (List (Expr × Expr)))
    (priv `Lean.Meta.Tactic.Simp.SimpTheorems `Lean.Meta.preprocess)
  for (c, inv) in [(``t1, false), (``t1, true), (``t2, false), (``t2, true), (``t3, false), (``t4, false)] do
    let info ← getConstInfo c
    let ps ← pre (mkConst c (info.levelParams.map mkLevelParam)) info.type inv false
    for (e, t) in ps do
      IO.println s!"{c} inv={inv}: {← ppExpr t} := {← ppExpr e}"
