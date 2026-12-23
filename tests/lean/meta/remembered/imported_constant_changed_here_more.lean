import Lean
/-!
spec 027 FR43: more that a file can say of an imported constant after it was asked about, and a constant that is declared,
gone and declared otherwise between two questions.
-/
open Lean Meta

def tell (what : String) (x : MetaM String) : MetaM Unit := do
  let r ← try x catch e => pure s!"throws {← e.toMessageData.toString}"
  IO.println s!"{what}: {r}"
def nat := mkConst ``Nat
def pr (e : Expr) : MetaM String := return s!"{← ppExpr e}"

-- marked an auxiliary recursor here
run_meta do
  let e (n : Nat) := mkApp (mkConst ``Nat.pred) (mkNatLit n)
  tell "aux before" do return s!"{← pr (← whnfCore (e 5))} {← pr (← whnfR (e 5))}"
  modifyEnv fun env => markAuxRecursor env ``Nat.pred
  tell "aux after" do return s!"{(← whnfCore (e 6)).getAppNumArgs} {(← whnfR (e 6)).getAppNumArgs}"

-- made a projection here
run_meta do
  let e (n : Nat) := mkApp (mkConst ``Nat.succ) (mkNatLit n)
  tell "projection before" do return s!"{(← getProjectionFnInfo? ``Nat.pred).isSome} {← pr (← whnfR (mkApp (mkConst ``Nat.pred) (e 5)))}"
  modifyEnv fun env => addProjectionFnInfo env ``Nat.pred ``Nat.succ 0 0 false
  tell "projection after" do return s!"{(← getProjectionFnInfo? ``Nat.pred).isSome} {← pr (← whnfR (mkApp (mkConst ``Nat.pred) (e 6)))} {← pr (← whnf (mkApp (mkConst ``Nat.pred) (e 7)))}"

-- a constant that wasn't there, then is, then is another
run_meta do
  let c := mkConst `later
  let s ← saveState
  let ask (w : String) : MetaM Unit := tell w do
    return s!"{← try pr (← inferType c) catch _ => pure "unknown"} {← try pr (← whnf c) catch _ => pure "throws"} {← try pure (toString (← isDefEq c (mkNatLit 2))) catch _ => pure "throws"}"
  ask "not there"
  addDecl <| .defnDecl { name := `later, levelParams := [], type := nat, value := mkNatLit 2, hints := .abbrev, safety := .safe }
  ask "there"
  s.restore
  ask "gone"
  addDecl <| .defnDecl { name := `later, levelParams := [], type := nat, value := mkNatLit 3, hints := .abbrev, safety := .safe }
  ask "another"
  s.restore
  addDecl <| .axiomDecl { name := `later, levelParams := [], type := mkSort 1, isUnsafe := false }
  ask "an axiom"

-- a structure's eta and fields asked before the structure exists
run_meta do
  let s ← saveState
  let ask (w : String) : MetaM Unit := tell w do
    return s!"{isStructure (← getEnv) `St} {(← getUnfoldableConst? `St.a).isSome}"
  ask "no structure"
  addDecl <| .inductDecl [] 0 [{ name := `St, type := mkSort 1, ctors := [{ name := `St.mk, type := ← mkArrow nat (mkConst `St) }] }] false
  tell "eta" do
    withLocalDeclD `x (mkConst `St) fun x => withLocalDeclD `y (mkConst `St) fun y => do
      return s!"{← isDefEq x y} {← isDefEq x (mkApp (mkConst `St.mk) (.proj `St 0 x))}"
  ask "inductive"
  s.restore
  ask "gone"

-- a metavariable's kind and depth between two askings
run_meta do
  let m ← mkFreshExprMVar nat .syntheticOpaque
  tell "opaque" do return s!"{← isDefEq m (mkNatLit 3)}"
  m.mvarId!.setKind .natural
  tell "natural" do return s!"{← isDefEq m (mkNatLit 3)}"
  let n ← mkFreshExprMVar nat
  let a ← withNewMCtxDepth do return s!"{← isDefEq n (mkNatLit 3)} {← isDefEq n (mkNatLit 3)}"
  tell "deeper, then here" do return s!"{a} {← isDefEq n (mkNatLit 3)}"
  let k ← mkFreshExprMVar nat
  withLocalDeclD `x nat fun x => do
    tell "out of scope" do return s!"{← isDefEq k x} {← isDefEq (mkNatAdd k k) (mkNatAdd x x)}"
    tell "in scope" do
      let k' ← mkFreshExprMVar nat
      return s!"{← isDefEq (mkNatAdd k k') (mkNatAdd x x)} {← isDefEq k' x}"

-- universe metavariables: not equal while postponed, equal later
run_meta do
  let u ← mkFreshLevelMVar
  let v ← mkFreshLevelMVar
  tell "levels" do
    let a := mkSort (mkLevelMax u v)
    let b := mkSort levelOne
    return s!"{← isDefEq a b} {← isDefEqNoConstantApprox a b}"
  assignLevelMVar u.mvarId! levelOne
  assignLevelMVar v.mvarId! levelZero
  tell "levels, assigned" do return s!"{← isDefEq (mkSort (mkLevelMax u v)) (mkSort levelOne)} {← isDefEq (mkSort (mkLevelMax u v)) (mkSort levelZero)}"
