-- spec 014 FR31: Lean's kernel checks that a declaration holds no metavariable before it checks
-- its value's type, and "declaration has metavariables" names the declaration alone, so an
-- earlier error's sorry in the value (a synthetic `sorryAx _ true`, as admitting an unsolved goal
-- leaves) does not hide it. slean reported its rejections of a declaration holding such a sorry
-- as a type mismatch over it, which the elaborator leaves out: Aesop's
-- `AesopTest/SafeExtractionCopyIntroducedMVars.lean` lost its expected
-- "(kernel) declaration has metavariables '_example'".
import Lean
open Lean Meta Elab Tactic

axiom P : Prop
axiom S : Nat → Prop
axiom f : ∀ y, S y → P

/-- The goal `S ?y` is left, with `?y` itself no goal: admitted, `?y` stays in the proof. -/
elab "leave_mvar" : tactic => do
  let g ← getMainGoal
  let y ← mkFreshExprMVar (mkConst ``Nat) (userName := `y)
  let h ← mkFreshExprMVar (mkApp (mkConst ``S) y) (userName := `a)
  g.assign (mkApp2 (mkConst ``f) y h)
  replaceMainGoal [h.mvarId!]

example : P := by
  leave_mvar

theorem t2 : P := by
  leave_mvar

def d3 : P := by
  leave_mvar

-- The same added directly, with a synthetic `sorry` and with a plain one.
def addWithMVar (n : Name) (synth : Bool) : MetaM Unit := do
  let y ← mkFreshExprMVar (mkConst ``Nat) (userName := `y)
  let pf := mkApp2 (mkConst ``sorryAx [.zero]) (mkApp (mkConst ``S) y) (toExpr synth)
  let val : DefinitionVal :=
    { name := n, levelParams := [], type := mkConst ``P, value := mkApp2 (mkConst ``f) y pf,
      hints := .abbrev, safety := .safe }
  try addDecl (.defnDecl val)
  catch e => logInfo m!"caught: {e.toMessageData}"

run_meta addWithMVar `d4 true
run_meta addWithMVar `d5 false
