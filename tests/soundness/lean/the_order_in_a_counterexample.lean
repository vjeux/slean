import Lean
/-!
`bv_decide`'s `reconstructCounterExample` drops the bits that it made itself from the map of the variables with `HashMap.filter`, which turns the entries of
each bucket around. slean's port left them in their order, so two variables in one bucket came out the other way round.
(specs/002-port-structure/spec.md, FR36)
-/
open Lean Meta Elab Command Tactic BVDecide Std.Tactic.BVDecide

/-- `copy_of a as b`: the definition of `a`, compiled anew under the name `b`. -/
elab "copy_of " a:ident " as " b:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let some (.defnInfo v) := (← getEnv).find? n | throwError "no definition"
  liftCoreM <| addAndCompile (.defnDecl { v with name := b.getId })
copy_of Lean.Meta.Tactic.BVDecide.reconstructCounterExample as again

def bits (l : List Nat) : Std.HashMap BVBit Nat := Std.HashMap.ofList (l.map fun n => ({ w := 1, var := n, idx := 0 }, 0))
def atoms (l : List Nat) : Std.HashMap Nat (Nat × Expr × Bool) := Std.HashMap.ofList (l.map fun n => (n, 1, .bvar n, false))
/-- the variables 10 and 26, one bit each, in the order in which they come out -/
def order (f : Std.HashMap BVBit Nat → Array (Bool × Nat) → Nat → Std.HashMap Nat (Nat × Expr × Bool) → Array (Expr × BVExpr.PackedBitVec)) : List Nat :=
  (f (bits [10, 26]) #[] 0 (atoms [10, 26])).toList.map fun (e, _) => e.looseBVarRange

theorem same : reconstructCounterExample = again := rfl
theorem runs : order reconstructCounterExample ≠ order again := by native_decide
theorem boom : False := runs (congrArg order same)
#print axioms boom
#eval (order reconstructCounterExample, order again)
