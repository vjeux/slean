import Lean
/-!
spec 002 FR36: a `do` element of one's own that calls Lean's `elabDoLetOrReassignWith`. That function is there in this version, and its last
argument is a `TermElabM` function, while the one before is a `DoElabM` action.
-/
open Lean Elab Do Term Parser.Term

set_option backward.do.legacy false

syntax (name := twiceStx) "twice " ident " := " term : doElem

@[doElem_elab twiceStx] def elabTwice : DoElab := fun stx dec => do
  let `(doElem| twice $x := $e) := stx | throwUnsupportedSyntax
  elabDoLetOrReassignWith m!"twice {x}" (.let none) #[x] dec.continueWithUnit fun body => do
    logInfo m!"in TermElabM: {(← read).declName?} {(← getLCtx).getFVars.size}"
    Term.elabTerm (← `(let $x := $e + $e; $body)) none

@[doElem_control_info twiceStx] def twiceInfo : ControlInfoHandler := fun _ => return .pure

def f (n : Nat) : Id Nat := do
  twice a := n + 1
  let b := a * 2
  twice c := b
  return a + b + c
#eval f 3
#print f
example : f 3 = 56 := rfl

def g (n : Nat) : IO Unit := do
  let mut s := 0
  for i in [0:n] do
    twice k := i
    if k > 6 then break
    if k > 2 then IO.println s!"{i} {k}"
    s := s + k
  IO.println s!"{s}"
#eval g 9
#print axioms g

-- an error of the inner function, and one in the element's own term
def h : Id Nat := do
  twice a := nothing
  return a
def h2 : Id Nat := do
  twice a := "a"
  return a
