import Lean
open Lean Meta

/-! mkHasTypeButIsExpectedMsg against Lean: types whose sorts agree (exposed differences only),
types of different sorts (with `of sort`), a trailing message and trailing expressions, and the
application type mismatch errors built from it. -/

#eval show MetaM Unit from do
  let m1 ← mkHasTypeButIsExpectedMsg (mkConst ``Nat) (mkConst ``Int)
  logInfo m1
  let m2 ← mkHasTypeButIsExpectedMsg (mkConst ``Nat) (mkSort Level.one)
  logInfo m2
  let m3 ← mkHasTypeButIsExpectedMsg (← mkAppM ``id #[mkNatLit 1]) (← mkAppM ``id #[mkNatLit 2]) (some m!"extra info") #[mkNatLit 3]
  logInfo m3
  let m4 ← mkHasTypeButIsExpectedMsg (mkConst ``Nat) (mkConst ``Nat) (some m!"tail")
  logInfo m4

example : Nat := (fun (x : Int) => x) (3 : Nat)
example (f : Nat → Nat) (b : Bool) : Nat := f b
