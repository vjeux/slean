import Lean
/-!
Adversarial meta test (spec 040 FR92, spec 023 FR1): metavariables, their contexts and what abstracts over
them. Assignments that need a smaller context, delayed ones, instantiation through `let`s, applied and
nested ones, depth, `abstractMVars` and universe metavariables, `mkLambdaFVars`/`mkForallFVars` over
variables a metavariable depends on, `revert`, `clear` and `generalizeIndices`, `exprMVarAt`, telescopes that
create metavariables, `kabstract` under them, `ensureAssignableRHS`, and terms with nothing to instantiate,
which must come back as they were. Metavariables print by the names the test gives them.
-/
open Lean Meta Elab Command Term

def nat : Expr := .const ``Nat []
def nm (names : List (Name × Expr)) (e : Expr) : MetaM MessageData := do
  let e ← instantiateMVars e
  let e := e.replace fun
    | .mvar m => some (.const (match names.find? (·.2 == .mvar m) with | some (n, _) => n | none => `«?») [])
    | .sort l => some (.sort (l.replace fun | .mvar _ => some (.param `«?u») | _ => none))
    | .const c us => some (.const c (us.map (·.replace fun | .mvar _ => some (.param `«?u») | _ => none)))
    | _ => none
  addMessageContextFull m!"{e}"
def tryIt (k : MetaM MessageData) : MetaM MessageData := do try k catch e => return m!"refused: {← (← addMessageContextFull e.toMessageData).toString}"
def say (what : String) (k : MetaM MessageData) : MetaM Unit := do logInfo m!"{what}: {← tryIt k}"

run_meta do
  -- Contexts: a metavariable made outside a binder cannot see what is inside it.
  let outer ← mkFreshExprMVar nat (userName := `outer)
  withLocalDeclD `x nat fun x => do
    let inner ← mkFreshExprMVar nat (userName := `inner)
    let names := [(`outer, outer), (`inner, inner)]
    say "outer =?= x" do return m!"{← isDefEq outer x} {← nm names outer}"
    say "outer =?= inner" do return m!"{← isDefEq outer inner} {← nm names outer} {← nm names inner}"
    say "inner =?= x + 1" do return m!"{← isDefEq inner (← mkAppM ``HAdd.hAdd #[x, mkNatLit 1])} {← nm names inner} {← nm names outer}"
    let g ← mkFreshExprMVar (← mkArrow nat nat) (userName := `g)
    say "g x =?= x + outer" do return m!"{← isDefEq (.app g x) (← mkAppM ``HAdd.hAdd #[x, outer])} {← nm [(`g, g), (`outer, outer)] g}"
  -- With `ctxApprox`, a smaller context is allowed.
  let outer ← mkFreshExprMVar nat (userName := `outer)
  withLocalDeclD `x nat fun x => do
    let inner ← mkFreshExprMVar nat (userName := `inner)
    say "ctxApprox, outer =?= Nat.succ inner" do
      let r ← withConfig ({ · with ctxApprox := true }) <| isDefEq outer (.app (.const ``Nat.succ []) inner)
      return m!"{r} {← nm [(`outer, outer), (`inner, inner)] outer} {← inner.mvarId!.isAssigned} {(← inner.mvarId!.getDecl).lctx.contains x.fvarId!}"
  -- Delayed assignments.
  withLocalDeclD `x nat fun x => do
    let hole ← mkFreshExprSyntheticOpaqueMVar nat `hole
    let lam ← mkLambdaFVars #[x] (.app (.const ``Nat.succ []) hole)
    say "abstracted over x" do return m!"{← nm [(`hole, hole)] lam} assigned {← hole.mvarId!.isAssigned} delayed {← hole.mvarId!.isDelayedAssigned}"
    say "its value, instantiated" do hole.mvarId!.assign (← mkAppM ``HMul.hMul #[x, mkNatLit 2]); return m!"{← instantiateMVars lam} beta {(← instantiateMVars (.app lam (mkNatLit 3)))}"
  -- A partial instantiation: the delayed one's own value still holds another.
  withLocalDeclD `x nat fun x => withLocalDeclD `y nat fun y => do
    let hole ← mkFreshExprSyntheticOpaqueMVar nat `hole
    let more ← mkFreshExprMVar nat (userName := `more)
    let lam ← mkLambdaFVars #[x, y] hole
    hole.mvarId!.assign (← mkAppM ``HAdd.hAdd #[x, more])
    say "still open" do return m!"{← nm [(`hole, hole), (`more, more)] lam}"
    more.mvarId!.assign y
    say "closed" do return m!"{← nm [] lam}"
  -- `let` variables, zeta and abstraction.
  withLetDecl `z nat (mkNatLit 5) fun z => do
    let m ← mkFreshExprMVar nat (userName := `m)
    say "m =?= z" do return m!"{← isDefEq m z} {← nm [(`m, m)] m}"
    say "z =?= 5" do return m!"{← isDefEq z (mkNatLit 5)} without zetaDelta {← withConfig ({ · with zetaDelta := false, zeta := false }) (isDefEq z (mkNatLit 5))}"
    let e ← mkAppM ``HAdd.hAdd #[z, m]
    say "let abstracted" do return m!"{← nm [] (← mkLetFVars #[z] e)} | {← nm [] (← mkLambdaFVars #[z] e)} | {← nm [] (← mkForallFVars #[z] (← mkEq e e))}"
    say "used only" do return m!"{← nm [] (← mkLetFVars (usedLetOnly := true) #[z] (mkNatLit 1))} | {← nm [] (← mkLetFVars (usedLetOnly := false) #[z] (mkNatLit 1))}"
  -- `abstractMVars`, twice, with universes.
  let u ← mkFreshLevelMVar
  let α ← mkFreshExprMVar (some (.sort (.succ u))) (userName := `α)
  let a ← mkFreshExprMVar α (userName := `a)
  let e ← mkAppM ``Prod.mk #[a, a]
  say "abstractMVars" do
    let r ← abstractMVars e
    let r2 ← abstractMVars (← mkAppM ``List.cons #[a, ← mkFreshExprMVar (← mkAppM ``List #[α])])
    let (ms, bi, back) ← openAbstractMVarsResult r
    return m!"{r.numMVars} {r.paramNames.size} {(← instantiateMVars r.expr)} | {r2.numMVars} | {ms.size} {bi.map fun | .default => "d" | _ => "o"} {back.isAppOf ``Prod.mk}"
  -- Telescopes that make metavariables.
  say "forallMetaTelescope" do
    let ty ← inferType (← mkConstWithFreshMVarLevels ``Eq.trans)
    let (ms, bi, r) ← forallMetaTelescope ty
    let (ms2, _, r2) ← forallMetaBoundedTelescope ty 4
    return m!"{ms.size} {bi.map fun | .default => "d" | .implicit => "i" | _ => "o"} {r.isAppOf ``Eq} | {ms2.size} {r2.isForall}"
  say "forallMetaTelescopeReducing" do
    let ty ← mkArrow nat (← mkAppM ``Not #[mkConst ``True])
    let (ms, _, r) ← forallMetaTelescopeReducing ty
    let (ms1, _, r1) ← forallMetaTelescopeReducing ty (some 1)
    return m!"{ms.size} {r} | {ms1.size} {r1}"
  -- Depth: a metavariable of a lower depth is not assignable.
  let low ← mkFreshExprMVar nat (userName := `low)
  say "at a new depth" do
    let r ← withNewMCtxDepth do
      let high ← mkFreshExprMVar nat
      return m!"{← isDefEq low (mkNatLit 1)} {← isDefEq high (mkNatLit 1)} {← isDefEq high low} {← isDefEq low high}"
    return m!"{r} then {← isDefEq low (mkNatLit 1)}"
  -- Occurs checks through assignments and types.
  let p ← mkFreshExprMVar nat (userName := `p)
  let q ← mkFreshExprMVar nat (userName := `q)
  say "p := q + 1, then q =?= p" do return m!"{← isDefEq p (.app (.const ``Nat.succ []) q)} {← isDefEq q p} {← isDefEq q (.app (.const ``Nat.succ []) p)}"
  let t ← mkFreshTypeMVar
  let v ← mkFreshExprMVar t (userName := `v)
  say "a type found from its member" do return m!"{← isDefEq v (mkNatLit 3)} {← nm [(`v, v)] v} {← instantiateMVars t}"
  say "a member of another type" do
    let w ← mkFreshExprMVar nat
    return m!"{← isDefEq w (.lit (.strVal "a"))} {← w.mvarId!.isAssigned} {← isDefEq (.lit (.strVal "a")) w}"
  -- Nothing to instantiate: the same object back.
  say "untouched" do
    let e := mkApp2 (.const ``Nat.add []) (mkNatLit 1) (.lam `x nat (.bvar 0) .default)
    return m!"{(← instantiateMVars e) == e} {e.hasMVar} {(← instantiateMVars (.mdata {} e)).isMData}"

/-! Goals. -/

def goals (gs : List MVarId) : MetaM MessageData := do return .joinSep (← gs.mapM fun g => return m!"{g}") "\n--\n"
/-- Runs `f` on the main goal and shows what it leaves, or why it refuses. -/
def act (f : MVarId → MetaM (List MVarId)) : Tactic.TacticM Unit := do
  let g ← Tactic.getMainGoal
  try
    let gs ← g.withContext (f g)
    logInfo (← goals gs)
    Tactic.replaceMainGoal gs
  catch e => logInfo m!"refused: {e.toMessageData}"
def named (n : Name) : MetaM FVarId := return (← getLocalDeclFromUserName n).fvarId

example (n : Nat) (v : Fin n) (h : v.val = 0) (k : n > 0) : v.val ≤ n := by
  run_tac act fun g => do let (_, g) ← g.revert #[← named `v]; return [g]
  run_tac act fun g => do let (_, g) ← g.introN 2 [`w, `hw]; return [g]
  run_tac act fun g => do let (_, g) ← g.revert #[← named `n]; return [g]
  run_tac act fun g => do let (_, g) ← g.introNP 4; return [g]
  run_tac act fun g => do let (_, g) ← g.introN 1; return [g]
  omega
example (n m : Nat) (h : n = m) (v : Fin n) (unused : 1 = 1) : v.val < m := by
  run_tac act fun g => do return [← g.clear (← named `m)]
  run_tac act fun g => do return [← g.clear (← named `unused)]
  run_tac act fun g => do return [← g.tryClear (← named `h)]
  exact Nat.lt_of_lt_of_eq v.2 (by first | assumption | exact sorry)
example (n m : Nat) (h : n = m) (v : Fin n) (e : v = v) : v.val < m := by
  run_tac act fun g => do let (_, g) ← substCore g (← named `h); return [g]
  exact v.2
example (n m : Nat) (h : n = m) (v : Fin n) (e : v = v) : v.val < m := by
  run_tac act fun g => do let (_, g) ← substCore g (← named `h) (symm := true) (clearH := false); return [g]
  exact v.2
example (a b : Nat) (h : a + b = 5) : ∃ x, x + b = 5 := by
  run_tac act fun g => g.constructor
  run_tac act fun g => do g.setTag `renamed; return [g]
  run_tac act fun g => do return [← g.assert `more (mkConst ``True) (mkConst ``True.intro)]
  run_tac act fun g => do let (_, g) ← g.intro1P; return [g]
  run_tac act fun g => do return [← g.define `d nat (mkNatLit 5)]
  run_tac act fun g => do let (_, g) ← g.intro `d; return [g]
  run_tac act fun g => do return [← g.change (← g.getType)]
  run_tac act fun g => do let t ← g.getType; return [← g.replaceTargetEq t (← mkEqRefl t)]
  run_tac act fun g => g.applyConst ``Eq.trans
  all_goals first | exact h | exact sorry
example (f : Nat → Nat) (a b : Nat) (h : a = b) : f a = f b ∧ (∀ x : Fin a, x.val < b) := by
  run_tac act fun g => g.apply (mkConst ``And.intro)
  run_tac act fun g => do let r ← g.rewrite (← g.getType) (.fvar (← named `h)); return (← g.replaceTargetEq r.eNew r.eqProof) :: r.mvarIds
  rfl
  run_tac act fun g => do let (xs, g) ← g.intros; g.withContext do logInfo m!"{xs.map Expr.fvar}"; return [g]
  run_tac act fun g => do let r ← g.generalizeHyp #[{ expr := .fvar (← named `b), xName? := some `c, hName? := some `hc }] #[← named `h]; return [r.2.2]
  run_tac act fun g => do let gs ← g.cases (← named `x); return gs.toList.map (·.mvarId)
  omega
