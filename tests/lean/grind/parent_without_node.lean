import Lean
open Lean Meta

/-! `registerParent` with a parent that has no `ENode` (spec 003 FR27): once it gets one it's still the same
parent, and a merge that needs its node throws. -/

/-- What `x` gives, or its error. -/
def tell (what : String) (x : Grind.GoalM MessageData) : Grind.GoalM Unit := do
  let r ← try x catch e => pure m!"error: {e.toMessageData}"
  logInfo m!"{what}: {r}"

/-- Runs `k` on the goal's `a`, `b` and `f`. -/
def run (k : (a b : Expr) → (f : Expr) → Grind.GoalM Unit) : Elab.Tactic.TacticM Unit := do
  let mvarId ← Elab.Tactic.getMainGoal
  let params ← Grind.mkDefaultParams {}
  mvarId.withContext do withoutModifyingMCtx do
    let ds := (← getLCtx).decls.toList.filterMap id |>.filter (!·.isImplementationDetail)
    let var (n : Name) := (ds.find? (·.userName == n)).get!.toExpr
    discard <| Grind.GrindM.runAtGoal mvarId params fun goal => do
      discard <| Grind.GoalM.run goal do
        k (← Sym.shareCommon (var `a)) (← Sym.shareCommon (var `b)) (← Sym.shareCommon (var `f))

/-- `e`'s parents. -/
def parents (e : Expr) : Grind.GoalM MessageData := do
  return m!"{(← Grind.getParents e).elems}"

/-- The congruence table's terms. -/
def table : Grind.GoalM MessageData := do
  let l ← (← get).congrTable.fold (init := #[]) (·.push ·.e) |>.mapM fun e => return toString (← ppExpr e)
  return m!"{l.qsort (fun a b => decide (a < b))}"

example (a b : Nat) (f : Nat → Nat) (h : f a = b) : f a = b := by
  run_tac run fun a b f => do
    let p ← Sym.shareCommon (mkApp (mkConst ``Nat.succ) a)
    let q ← Sym.shareCommon (mkApp (mkConst ``Nat.succ) b)
    let r ← Sym.shareCommon (mkApp f (mkApp f a))
    -- a parent without a node, then with one
    Grind.registerParent p a
    tell "registered" (parents a)
    Grind.internalize p 0
    tell "internalized" (parents a)
    Grind.registerParent p a
    tell "registered again" (parents a)
    tell "table" table
    -- of a term without a node, and both get one
    Grind.registerParent r p
    Grind.registerParent r q
    tell "of q" (parents q)
    Grind.internalize q 0
    tell "of q, internalized" (parents q)
    Grind.internalize r 0
    tell "of q, and r" (parents q)
    Grind.registerParent r q
    tell "of q, again" (parents q)
    tell "of p" (parents p)
    tell "table" table
    tell "sizes" do return m!"{(← get).exprs.size} {(← get).enodeMap.toList.length}"
  exact h

example (a b : Nat) (f : Nat → Nat) (h : f a = b) : f a = b := by
  run_tac run fun a b f => do
    -- a parent that never gets one: the classes merge up to it
    let p ← Sym.shareCommon (mkApp (mkConst ``Nat.succ) a)
    let q ← Sym.shareCommon (mkApp f b)
    Grind.internalize q 0
    Grind.registerParent p a
    tell "merged" do Grind.addNewEq a b (← mkFreshExprMVar (← mkEq a b)) 0; return "done"
    tell "a's root" do return m!"{← Grind.getRoot a}"
    tell "parents" do return m!"{← parents a} {← parents b}"
    tell "table" table
  exact h

example (a b : Nat) (f : Nat → Nat) (h : f a = b) : f a = b := by
  run_tac run fun a b f => do
    -- one that isn't an application, which no congruence is looked for
    let p ← Sym.shareCommon (mkLambda `x .default (mkConst ``Nat) a)
    let q ← Sym.shareCommon (mkApp f b)
    Grind.internalize q 0
    Grind.registerParent p a
    Grind.registerParent p b
    modify fun s => { s with ematch.gmt := 5 }
    tell "merged" do Grind.addNewEq a b (← mkFreshExprMVar (← mkEq a b)) 0; return "done"
    tell "a's root" do return m!"{← Grind.getRoot a}"
    tell "parents" do return m!"{← parents a} {← parents b}"
    tell "times" do return m!"{(← get).enodeMap.toList.map (·.2.mt) |>.toArray.qsort (fun a b => decide (a < b))}"
    tell "table" table
  exact h
