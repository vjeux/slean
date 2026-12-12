import Lean
/-!
Spec 001 FR1: one delaboration keeps its `unresolveNameGlobalAvoidingLocals?` answers (slean-pp's
`delab_memo`), so the same constant must still print differently where a binder shadows its short
name, under another namespace or open declaration, with `pp.fullNames`, and after the environment
changes; the generated formatters' inline `andthen`/`orelse` (spec 024 FR4) print `choice` nodes
and antiquotations as the reference does. Output compared to the reference Lean's.
-/
namespace N
def x : Nat := 1
def f (n : Nat) : Nat := n
end N

def x : Nat := 2

open N in
#check (N.x, fun (x : Nat) => (N.x, x, _root_.x), N.f N.x, fun (f : Nat → Nat) => (f 0, N.f N.x))

#check (N.x, fun (x : Nat) => (N.x, x, _root_.x), N.f N.x)

namespace N
#check (N.x, x, fun (x : Nat) => (N.x, x), N.f (N.f N.x))
end N

set_option pp.fullNames true in
open N in
#check (N.x, fun (x : Nat) => (N.x, x), N.f N.x)

namespace N
def y : Nat := x + x
end N

open N in
#check (N.y, N.x, fun (y : Nat) => (N.y, y), N.f N.y)

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let stx ← `(term| fun x => (x, $(Lean.mkIdent `N.x), ($(Lean.mkIdent `y) : Nat)))
  logInfo m!"{stx}"
  let ch := Lean.Syntax.node .none choiceKind #[← `(term| N.x), ← `(term| N.f 1)]
  logInfo m!"{ch}"
  let anti := Lean.Syntax.mkAntiquotNode `term (Lean.mkIdent `e)
  logInfo m!"{anti}"
