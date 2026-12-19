import Lean
/-!
Spec 001 FR1: one delaboration keeps its `unresolveNameGlobalAvoidingLocals?` answers (slean-pp's
`delab_memo`), so the same constant must still print differently where a binder shadows its short
name, under another namespace or open declaration, with `pp.fullNames`, and after the environment
changes. Output compared to the reference Lean's.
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
