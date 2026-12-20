-- spec 027 FR29: dot notation elaborated natively adds the `CompletionInfo.dot` Lean's
-- `addDotCompletionInfo` adds before each field access (at the field, on the head elaborated so
-- far, under the term's expected type), so a command that keeps every info tree sees the trees
-- Lean makes: field and method accesses on constants and on locals, chains, projections of
-- parenthesized terms, pipe projections, and index accesses (which add none).
import Lean
open Lean Elab Command Term

structure Pt where
  x : Nat
  y : Nat

def Pt.sum (p : Pt) : Nat := p.x + p.y

def Pt.scale (k : Nat) (p : Pt) : Pt := ⟨k * p.x, k * p.y⟩

def q : Pt := ⟨1, 2⟩

/-- Elaborates `t` (with the section's variables) and prints the info trees it made. -/
elab "#trees " t:term : command => runTermElabM fun _ => do
  let e ← Term.elabTerm t none
  Term.synthesizeSyntheticMVarsNoPostponing
  let ctx : ContextInfo := { ← CommandContextInfo.save with }
  for tree in (← getInfoTrees) do
    logInfo m!"{← tree.format ctx}"
  logInfo m!"{← instantiateMVars e}"

variable (p : Pt)

#trees q.sum + q.x
#trees p.sum * p.y.succ
#trees (Pt.scale 2 q).x + Nat.succ q.y
#trees (q |>.sum) + p.x
#trees (q.scale 3).sum + (p, q).1.x
