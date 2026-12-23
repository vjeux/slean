import Lean

/-!
From v4.37.0 on, `simp` simplifies the structure of a projection first (`simpProj` of
src/Lean/Meta/Tactic/Simp/Main.lean) and looks for a motive only where that gives a proof. Before, it looked for the
motive first, and without one left the structure to `dsimp`.
-/

open Lean Meta Elab Command Term

structure S where
  n : Nat
  v : Fin n

axiom s : S
axiom t : S
axiom h : s = t

/-- What `simp only [h]` makes of `term`, and which theorems it says it used. -/
def ask (what : String) (term : Expr) : CommandElabM Unit := liftTermElabM do
  let theorems ← ({} : SimpTheorems).addConst ``h
  let ctx ← Simp.mkContext (simpTheorems := #[theorems]) (congrTheorems := ← getSimpCongrTheorems)
  let (r, stats) ← simp term ctx
  let used := stats.usedTheorems.toArray.map (·.key)
  IO.println s!"{what}: {if r.expr == term then "left as it is" else "simplified"}, used {used}"

#eval ask "a field whose type names no other" (mkProj ``S 0 (Lean.mkConst ``s))
#eval ask "a field whose type names another" (mkProj ``S 1 (Lean.mkConst ``s))
#eval ask "a structure that stays" (mkProj ``S 1 (Lean.mkConst ``t))
