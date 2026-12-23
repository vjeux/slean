-- spec 002 FR17: a derived instance takes the instance of its field's type as declared. A position's
-- (`SubExpr.Pos`, a `Nat`) is text in JSON; read as a `Nat`'s, `native_decide` says what the kernel refutes.
import Lean
open Lean

def positionIsNumber : Bool :=
  match toJson (SubExpr.GoalLocation.target SubExpr.Pos.root) with
  | .obj fields => fields.toList.any fun (_, v) => match v with | .num _ => true | _ => false
  | _ => false

theorem by_running : positionIsNumber = true := by native_decide
theorem by_kernel : positionIsNumber = false := by decide +kernel
theorem boom : False := by have := by_running.symm.trans by_kernel; contradiction
#print axioms boom
