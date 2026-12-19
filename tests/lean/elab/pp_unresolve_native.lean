import Lean
/-!
Spec 001 FR1: slean-pp answers `unresolveNameGlobalAvoidingLocals?` natively, keeping
`resolveGlobalName` and `getRevAliases` answers across delaborations (slean-pp's `unresolve`).
The shortest name must still respect aliases from a parent namespace (and skip horizontal ones),
private names, `open ... renaming`/`hiding`, a binder shadowing a prefix of the name, `_root_`,
`pp.fullNames`, the environment growing between two commands, and a local context with an
auxiliary declaration (a recursive definition's own name, answered through `MetaM`).
Output compared to the reference Lean's.
-/
namespace A.Inner
def bar : Nat := 1
end A.Inner

namespace A
export A.Inner (bar)
end A

namespace B
export A.Inner (bar)
end B

open A in
#check (A.Inner.bar, fun (bar : Nat) => (A.Inner.bar, bar))

open B in
#check A.Inner.bar

#check A.Inner.bar

namespace N
def x : Nat := 1
def f (n : Nat) : Nat := n
end N

def x : Nat := 2

#check fun (N : Nat) => (_root_.N.x, _root_.N.f N, N)

open N renaming x → xx in
#check (N.x, N.f N.x)

open N hiding x in
#check (N.x, N.f N.x, x)

private def p : Nat := 3

#check (p, fun (p : Nat) => (p, _root_.p))

set_option pp.fullNames true in
#check (p, N.x, x, fun (x : Nat) => (x, N.x))

open N in
#check (N.x, fun (x : Nat) => (N.x, x, _root_.x))

namespace N
def z : Nat := 3
end N

open N in
#check (N.z, N.x, fun (z : Nat) => (N.z, z))

def h : Nat → Nat
  | 0 => 0
  | n + 1 => (h n : Bool)
