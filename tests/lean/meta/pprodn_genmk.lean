import Lean
open Lean Meta

/-! PProdN.genMk against Lean: folding from the right with a monadic combiner over expressions
and over strings (not the specialized pack/mk paths), one element, and the order of calls. -/

#eval show MetaM Unit from do
  let r ← PProdN.genMk (fun a b => do IO.println s!"mk {a} {b}"; return s!"({a},{b})") #["x", "y", "z"]
  IO.println r
  let r ← PProdN.genMk (fun a b => return s!"({a},{b})") #["only"]
  IO.println r
  let e ← PProdN.genMk mkPProd #[mkConst ``Nat, mkConst ``Bool, mkConst ``Int]
  IO.println s!"{← ppExpr e}"
