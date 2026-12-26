import Lean
/-!
`ShareCommon.shareCommon'` makes one object of equal ones, but not of a number from `2^63` on that comes from an imported module's file and
an equal one that was worked out here (spec 010 FR40): their headers say different sizes. A goal's sizes with `pp.exprSizes` show it, and
so does `Sym`'s question whether two terms are one object.
-/
open Lean Meta

/-- Whether an imported literal, an equal one made here, and that one once more are one object. -/
def shared (c : Name) (n : Nat) : CoreM String := do
  let some v := (← getConstInfo c).value? (allowOpaque := true) | return "no value"
  let isIt (e : Expr) : Bool := match e with
    | .lit (.natVal m) => m == n
    | _ => false
  let some old := v.find? isIt | return "no literal"
  -- (made of its digits: a new object)
  let new := Expr.lit (.natVal ((toString n).toNat?.getD 0))
  let again := Expr.lit (.natVal ((toString n).toNat?.getD 0))
  let all := ShareCommon.shareCommon' #[old, new, again, old]
  let same (i j : Nat) := Sym.isSameExpr all[i]! all[j]!
  return s!"{n}: with a new one {same 0 1}, two new ones {same 1 2}, with itself {same 0 3}"

run_cmd Elab.Command.liftCoreM do
  for (c, n) in [(``UInt32.size, 2^32), (``USize.ofInt_neg_one, 2^64 - 1), (``Int64.size, 2^64)] do
    logInfo s!"{c} has {← shared c n}"

set_option pp.exprSizes true in
example : ∃ n, n = Int64.size ∧ n = 18446744073709551616 := by
  refine ⟨_, by delta Int64.size; exact rfl, ?_⟩
  trace_state
  rfl

set_option pp.exprSizes true in
example : ∃ n, n = UInt32.size ∧ n = 4294967296 := by
  refine ⟨_, by delta UInt32.size; exact rfl, ?_⟩
  trace_state
  rfl
