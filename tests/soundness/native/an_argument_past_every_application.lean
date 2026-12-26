-- min-lean: 4.35.0 `setAppArg` is new there
import Lean
open Lean

/-! spec 002 FR35: an argument is found by its number, past 2^63 too. slean up to 1.12.0 cut both numbers to the same machine word,
so the argument stayed what it was in a program, and was replaced in a proof. -/

elab "setAppArg" : term => return mkConst (mkPrivateNameCore `Lean.Elab.Tactic.VCGen.Solve `Lean.Elab.Tactic.VCGen.setAppArg)
def r : Expr := setAppArg (.app (.const `f []) (.const `a [])) (2 ^ 63) (2 ^ 63 + 1) (.const `v [])
def changed : Bool := match r with | .app _ (.const n _) => n == `v | _ => false

theorem f : changed = false := by native_decide
theorem t : changed = true := by rfl
theorem no : False := by have h := f; rw [t] at h; exact absurd h (by decide)
#print axioms no
