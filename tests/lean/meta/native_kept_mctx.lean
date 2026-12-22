import Lean

/-!
spec 027 FR20, FR41, spec 023 FR84: the same questions while a metavariable (an expression, a type, a
universe) is free or stands for one thing or another, the metavariable context going back between
them: each answer is the one for what it stands for now, but where Meta's own caches, which stay in
one Meta state, answer. The output is reference Lean's.
-/

open Lean Meta

universe u v
class C (α : Type u) where c : Nat
class G (β : Type u) where g : Nat
instance [C Nat] : G Unit := ⟨0⟩
instance [C Bool] : G Unit := ⟨1⟩
class H (β : Type u) where h : Nat
instance [C Nat] : H β := ⟨2⟩
instance [C Bool] : H β := ⟨3⟩
instance : C Nat := ⟨5⟩
instance : C (List α) := ⟨6⟩
def F : Nat → Type | 0 => Nat | _ + 1 => Bool
def K (b : Bool) : Type := cond b Nat Bool
axiom ax : Nat = Bool
opaque f : Nat → Nat
@[simp] axiom f0 : f 0 = 0
@[simp] axiom f1 : f 1 = 7
@[reducible] def two := 2

/-- What each question answers, one line each. -/
def answers (qs : List (String × MetaM MessageData)) : MetaM MessageData := do
  let mut out := m!""
  for (what, q) in qs do
    let mctx ← getMCtx
    let r ← try q catch ex => pure m!"throws {ex.toMessageData}"
    let r ← withOptions (·.setBool `pp.explicit true) do (← addMessageContext r).toString
    setMCtx mctx
    out := out ++ m!"\n  {what}: {r}"
  return out

def ask (e t a b : Expr) : MetaM MessageData := do
  let bool (x : MetaM Bool) : MetaM MessageData := do return m!"{← x}"
  answers [
      ("inferType", do return m!"{← inferType e}"),
      ("whnf", do return m!"{← whnf e}, {← whnfR e}, {← whnfI e}, {← whnfCore e}"),
      ("whnf type", do return m!"{← whnf t}, {← whnfR t}, {← whnfCore t}"),
      ("isDefEq", bool <| isDefEq a b),
      ("isDefEq reducible", bool <| withReducible <| isDefEq a b),
      ("isDefEq no assignment", bool <| withNewMCtxDepth <| isDefEq a b),
      ("isDefEq types", do return m!"{← isDefEq (← inferType a) (← inferType b)}"),
      ("isProp", do return m!"{← isProp e}, {← isProof e}, {← isType e}, {← isTypeFormer e}"),
      ("isTypeCorrect", do return m!"{← isTypeCorrect e}, {← isTypeCorrect t}"),
      ("simp", do
        let r ← simp e (← Simp.mkContext (simpTheorems := #[← getSimpTheorems]))
        return m!"{r.1.expr}, {r.1.proof?.isSome}"),
      ("dsimp", do
        return m!"{(← dsimp t (← Simp.mkContext (simpTheorems := #[← getSimpTheorems]))).1}"),
      ("reduce", do return m!"{← reduce e}"),
      ("kabstract", do return m!"{← kabstract e a}, {← kabstract t a}"),
      ("instantiate", do return m!"{← instantiateMVars e} : {← instantiateMVars t}"),
      ("synth C", do return m!"{← synthInstance? (← mkAppM ``C #[t])}"),
      ("synth Decidable", do return m!"{← synthInstance? (mkApp (mkConst ``Decidable) (← mkEq a b))}"),
      ("mkCongrArg", do
        withLocalDeclD `h (← mkEq a b) fun h => do
          inferType (← mkCongrArg (mkConst ``f) h) >>= fun t => return m!"{t}"),
      ("evalNat", do return m!"{← (evalNat a).run}"),
      ("getFunInfo", do
        return m!"{(← getFunInfo e.getAppFn).paramInfo.map (·.binderInfo.isInstImplicit)}")
    ]

/-- Asks after each of `ways`, the metavariable context as it was before each and after the last as
after the first. Meta's own caches stay when `keep`, as they do in one proof. -/
def inMCtxs (ways : List (String × MetaM Unit)) (keep : Bool) (x : MetaM MessageData) : MetaM Unit := do
  for (what, way) in ways ++ ways.head?.toList do
    let mctx ← getMCtx
    unless keep do resetCache
    way
    logInfo m!"{what}{if keep then ", caches kept" else ""}:{← x}"
    setMCtx mctx

/-- The questions on terms with the metavariable `n : Nat` itself and in a variable's type. -/
def natCase (keep : Bool) : MetaM Unit := do
  let n ← mkFreshExprMVar (mkConst ``Nat) (userName := `n)
  let to (v : Expr) (s : String) : String × MetaM Unit := (s, n.mvarId!.assign v)
  let ways := [to (mkNatLit 0) "n = 0", to (mkNatLit 1) "n = 1", ("n free", pure ()), to (mkConst ``two) "n = two"]
  inMCtxs ways keep <|
    ask (mkApp (mkConst ``f) n) (mkApp (mkConst ``F) n) (mkApp (mkConst ``f) n) (mkNatLit 7)
  withLocalDeclsDND #[(`x, mkApp (mkConst ``F) n), (`y, mkApp (mkConst ``F) n)] fun xs =>
    inMCtxs ways keep <| ask xs[0]! (mkApp (mkConst ``F) n) xs[0]! xs[1]!
  withLetDecl `z (mkConst ``Nat) n fun z =>
    inMCtxs ways keep <|
      ask (mkApp (mkConst ``f) z) (mkApp (mkConst ``F) z) (mkApp (mkConst ``f) z) (mkNatLit 7)

/-- The same for a type metavariable. -/
def typeCase (keep : Bool) : MetaM Unit := do
  let α ← mkFreshExprMVar (mkSort 1) (userName := `α)
  let to (v : Expr) (s : String) : String × MetaM Unit := (s, α.mvarId!.assign v)
  let ways := [to (mkConst ``Nat) "α = Nat", to (mkConst ``Bool) "α = Bool", ("α free", pure ()),
    to (mkApp (mkConst ``List [0]) (mkConst ``Nat)) "α = List Nat", to (mkConst ``PUnit [1]) "α = PUnit"]
  withLocalDeclsDND #[(`x, α), (`y, α)] fun xs => do
    let id := mkApp2 (mkConst ``id [1]) α xs[0]!
    inMCtxs ways keep <| ask id α id xs[1]!
    withLocalDecl `inst .instImplicit (mkApp (mkConst ``C [0]) α) fun _ => do
      let synth (c : Name) (α : Expr) := do return m!"{← synthInstance? (mkApp (mkConst c [0]) α)}"
      let β ← mkFreshExprMVar (mkSort 1) (userName := `β)
      inMCtxs ways keep <| answers [("C Nat", synth ``C (mkConst ``Nat)), ("C α", synth ``C α),
        ("G Unit", synth ``G (mkConst ``Unit)), ("H β", synth ``H β)]

/-- The same for a universe metavariable, in constants and variables' types. -/
def levelCase (keep : Bool) : MetaM Unit := do
  let u ← mkFreshLevelMVar
  let to (v : Level) (s : String) : String × MetaM Unit := (s, assignLevelMVar u.mvarId! v)
  let ways := [to 0 "u = 0", to 1 "u = 1", ("u free", pure ()), to (.param `v) "u = v"]
  let p := mkConst ``PUnit [.succ u]
  withLocalDeclsDND #[(`x, p), (`y, mkSort u), (`h, mkApp3 (mkConst ``Eq [2]) (mkSort 1) (mkConst ``PUnit [1]) (mkConst ``PUnit [1]))] fun xs => do
    inMCtxs ways keep <| ask xs[0]! p xs[0]! (mkConst ``PUnit.unit [.succ u])
    inMCtxs ways keep <| ask xs[1]! (mkSort u) (mkSort u) (mkSort 1)
    inMCtxs ways keep <| ask (mkConst ``PUnit.unit [.succ u]) p (mkConst ``PUnit.unit [.succ u]) (mkConst ``PUnit.unit [1])

run_meta natCase false
run_meta natCase true
run_meta typeCase false
run_meta typeCase true
run_meta levelCase false
run_meta levelCase true
