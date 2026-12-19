import Lean

/-! `Sym.Arith.denoteRingExpr` over a test monad: its compiled body is monad-generic, so it calls
the private `denoteRingExprCore.go._redArg` (slean-sym's entry) with the instance dictionaries
and `getVar` as the variable denotation. Each expression is reified, denoted back with the
current ring's variables, and printed. -/

-- spec 002 FR3: each entry keeps its compiled ABI, so a compiled caller reaches the Rust port.

open Lean Meta Sym Arith

def getDefValue (n : Name) : MetaM Expr := do
  let some (.defnInfo info) := (← getEnv).find? n
    | throwError "expected definition: {n}"
  return info.value

structure TestState where
  ring : CommRing
  vars : Array Expr := {}
  varMap : PHashMap ExprPtr Var := {}

abbrev TestM := StateRefT TestState SymM

instance : MonadCanon TestM where
  canonExpr e := Sym.canon e
  synthInstance? e := Sym.synthInstance? e

instance : MonadCommRing TestM where
  getCommRing := return (← get).ring
  modifyCommRing f := modify fun s => { s with ring := f s.ring }

instance : MonadMkVar TestM where
  mkVar e := do
    if let some v := (← get).varMap.find? { expr := e } then
      return v
    let v := (← get).vars.size
    modify fun s => { s with
      vars := s.vars.push e
      varMap := s.varMap.insert { expr := e } v
    }
    return v

instance : MonadGetVar TestM where
  getVar x := return (← get).vars[x]!

def runTestOnInt (x : TestM α) : SymM α := do
  let .commRing id ← classify? (mkConst ``Int) | throwError "Int is not a CommRing"
  let ring := (← getArithState).rings[id]!
  x |>.run' { ring }

opaque a : Int
opaque b : Int
opaque c : Int
def e1 : Int := (a + b * 2) - (c * a + a * (3 * b + c))
def e2 : Int := -(a ^ 3) + 7
def e3 : Int := (2 : Int) * 3 + 1
def e4 : Int := ((a : Int) - b) * (a + b) - (-c) ^ 2

def denote (n : Name) : TestM Unit := do
  let orig ← canonExpr (← getDefValue n)
  let some re ← reifyRing? orig (skipVar := false) | throwError "reify failed"
  let denoted ← denoteRingExpr re
  logInfo m!"{n}: {denoted} (defeq: {← isDefEq orig (← canonExpr denoted)})"

run_meta SymM.run do runTestOnInt do
  denote ``e1
  denote ``e2
  denote ``e3
  denote ``e4
