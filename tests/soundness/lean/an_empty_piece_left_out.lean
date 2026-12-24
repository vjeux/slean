module
import all Lean.Elab.MutualDef
import all Lean.Elab.ErrorUtils
import all Lean.Message
import Lean
open Lean Elab Term

/-! spec 023 FR119: a message has the pieces that Lean's has, the empty ones too. The plural in `m!"identifier{n.plural}"` is an
empty piece and an "s"; slean up to 1.12.0 had the "s" alone in a program, and both in a proof. -/

/-- The message without its last `n` pieces. -/
def start : Nat → MessageData → MessageData
  | n + 1, .compose a _ => start n a
  | _, m => m
/-- Whether its second piece, the plural of "identifier", has two pieces, an empty one and the "s". -/
def found : Bool := match start 9 (getPendingMVarErrorMessage.interpretedAsParameters [`a, `b]) with
  | .compose _ (.compose _ _) => true
  | _ => false
#eval found
theorem slow : found = true := by decide +kernel
theorem fast : found = false := by native_decide
theorem no : False := by have := slow.symm.trans fast; contradiction
#print axioms no
