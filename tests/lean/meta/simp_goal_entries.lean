import Lean
open Lean Meta

/-! simpGoal, simpTarget, simpLocalDecl, simpTargetStar and dsimpGoal against Lean: rewriting
hypotheses and the target, closing goals (a `False` hypothesis, a `True` target, a reflexive
equation), unchanged goals, and the "made no progress" errors. -/

def showGoal (g : MVarId) : MetaM Unit := do
  IO.println s!"goal: {← ppGoal g}"

def ctxOf : MetaM Simp.Context := do
  Simp.mkContext {} (simpTheorems := #[← getSimpTheorems]) (congrTheorems := ← getSimpCongrTheorems)

def guarded (name : String) (x : MetaM Unit) : MetaM Unit := do
  try x catch e => IO.println s!"{name}: error: {← e.toMessageData.toString}"

#eval show MetaM Unit from do
  guarded "hyp+target" do
    let ty ← mkArrow (← mkEq (mkNatLit 1) (← mkAppM ``HAdd.hAdd #[mkNatLit 0, mkNatLit 1])) (← mkEq (← mkAppM ``HAdd.hAdd #[mkNatLit 2, mkNatLit 0]) (mkNatLit 2))
    let g ← mkFreshExprMVar ty
    let (h, g) ← g.mvarId!.intro `h
    match ← simpGoal g (← ctxOf) (fvarIdsToSimp := #[h]) with
    | (none, _) => IO.println "hyp+target: closed"
    | (some (fs, g'), _) => IO.println s!"{fs.size} new"; showGoal g'
  guarded "false hyp" do
    let x ← mkFreshExprMVar (mkConst ``Nat)
    let _ := x
    let ty ← mkArrow (← mkEq (mkApp (mkConst ``Nat.succ) (mkNatLit 0)) (mkNatLit 0)) (mkConst ``False)
    let g ← mkFreshExprMVar ty
    let (h, g) ← g.mvarId!.intro `h
    match ← simpGoal g (← ctxOf) (fvarIdsToSimp := #[h]) (simplifyTarget := false) with
    | (none, _) => IO.println "false hyp: closed"
    | (some (_, g'), _) => showGoal g'
  guarded "local decl" do
    let ty ← mkArrow (← mkEq (← mkAppM ``HAdd.hAdd #[mkNatLit 3, mkNatLit 0]) (mkNatLit 4)) (mkConst ``True)
    let g ← mkFreshExprMVar ty
    let (h, g) ← g.mvarId!.intro `h
    match ← simpLocalDecl g h (← ctxOf) with
    | (none, _) => IO.println "local decl: closed"
    | (some (_, g'), _) => showGoal g'
  guarded "no progress" do
    let g ← mkFreshExprMVar (mkConst ``Nat)
    let _ ← simpGoal g.mvarId! (← ctxOf) (simplifyTarget := false)
    IO.println "no progress: no error"
  guarded "target" do
    let g ← mkFreshExprMVar (← mkEq (← mkAppM ``HAdd.hAdd #[mkNatLit 4, mkNatLit 0]) (mkNatLit 7))
    match ← simpTarget g.mvarId! (← ctxOf) with
    | (none, _) => IO.println "target: closed"
    | (some g', _) => showGoal g'
  guarded "star" do
    let g ← mkFreshExprMVar (← mkArrow (mkConst ``False) (mkConst ``Nat))
    let (_, g) ← g.mvarId!.intro `h
    let (r, _) ← simpTargetStar g (← ctxOf)
    IO.println s!"star: {match r with | .closed => "closed" | .noChange => "noChange" | .modified _ => "modified"}"
  guarded "dsimp rfl" do
    let g ← mkFreshExprMVar (← mkEq (← mkAppM ``id #[mkNatLit 5]) (mkNatLit 5))
    match ← dsimpGoal g.mvarId! (← ctxOf) with
    | (none, _) => IO.println "dsimp rfl: closed"
    | (some g', _) => showGoal g'
  guarded "dsimp no progress" do
    let g ← mkFreshExprMVar (mkConst ``Nat)
    let _ ← dsimpGoal g.mvarId! (← ctxOf)
    IO.println "dsimp no progress: no error"
