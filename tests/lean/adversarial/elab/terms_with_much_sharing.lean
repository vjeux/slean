import Lean
open Lean Meta Elab

/-! spec 002 FR47: 60 applications, each on the one below it twice, are 60 objects and 2^60 places. What Lean goes
through by objects comes back at once; a port that goes through every place never does. -/

/-- 60 steps of `f`, each on the one before twice. -/
def shared {α : Type} (f : α → α → α) (e : α) : α := (List.range 60).foldl (fun e _ => f e e) e
def sums (e : Expr) : Expr := shared (mkApp2 (mkConst ``Nat.add)) e

/-- `f`, a function of Lean's that its module keeps to itself, or `none` where this version has none. -/
unsafe def private? (α : Type) (module f : Name) : MetaM (Option α) := do
  let f := mkPrivateNameCore module f
  if (← getEnv).contains f then some <$> evalConst α f else return none

/-! The name of an anonymous instance looks for macro scopes at last. -/
class Is (n : Nat) : Prop
run_meta do
  let type := mkApp (mkConst ``Is) (sums (mkNatLit 1))
  logInfo m!"{← Command.NameGen.mkBaseNameWithSuffix "inst" type}"

/-! A theorem for `simp` to go below a function by: its parameters are collected from the left side, and nothing else
is allowed in its hypotheses. -/
opaque f : Nat → Nat
run_meta do
  let nat := mkConst ``Nat
  let n := Expr.fvar ⟨`n⟩
  let eq (a b : Expr) := mkApp3 (mkConst ``Eq [1]) nat a b
  let at_ (k : Nat) := (sums n).replaceFVar n (.bvar k)
  let side (k : Nat) := mkApp (mkConst ``f) (at_ k)
  let type := mkForall `a .default nat <| mkForall `b .default nat <|
    mkForall `h .default (eq (at_ 1) (.bvar 0)) (eq (side 2) (side 1))
  addDecl <| .axiomDecl { name := `f_congr, levelParams := [], type, isUnsafe := false }
attribute [congr] f_congr
run_meta logInfo m!"{((← getSimpCongrTheorems).get ``f).map (·.hypothesesPos)}"

/-! Whether a verification condition's metavariable is only where a conjunction may be split (from Lean 4.36 on). -/
run_meta do
  let m ← mkFreshExprMVar (mkSort .zero)
  let id := m.mvarId!
  let ands (e : Expr) := shared (mkApp2 (mkConst ``And)) e
  let module := `Lean.Elab.Tactic.Do.ConjunctivePre
  if let some occurs ← unsafe private? (Array MVarId → Expr → Bool) module `Lean.Elab.Tactic.VCGen.SpecAttr.occursMVar then
    unless occurs #[id] (ands m) && !occurs #[id] (ands (← mkFreshExprMVar (mkSort .zero))) do throwError "occursMVar"
