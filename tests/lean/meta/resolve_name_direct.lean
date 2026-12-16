/-!
Name resolution and unresolution on the elaborator's monads (`resolveGlobalName`,
`resolveLocalName`, `unresolveNameGlobalAvoidingLocals`), as Lean v4.36.0 prints them:
suggestions that avoid a local declaration with the same short name, `_root_`, aliases,
projections of locals, and fresh variable names that avoid global ones. slean runs these
declarations directly on the monads (slean-env's resolve_name::direct) instead of on instance
dictionaries.
-/

-- spec 001 FR1: slean's output is Lean v4.36.0's.

namespace A
def myf (n : Nat) : Nat := n
theorem myf_eq (n : Nat) : myf n = n := rfl
def bar : Nat := 3
theorem bar_eq : bar = 3 := rfl
end A

open A in
example (n : Nat) : myf n = n := by simp? [myf_eq]

-- A local `myf_eq` shadows the global: the suggestion keeps the namespace.
open A in
example (n : Nat) (myf_eq : True) : myf n = n := by simp? [A.myf_eq]

namespace B
export A (bar_eq)
end B

open B in
example : A.bar = 3 := by simp? [bar_eq]

def baz (x : Nat) : Nat := x + 1
@[deprecated baz (since := "2026-01-01")]
def oldBaz (x : Nat) : Nat := x + 1

example : oldBaz 1 = 2 := rfl

section
variable (baz : Nat)
-- the replacement suggestion avoids the local `baz`
example : oldBaz 1 = 2 := rfl
end

theorem uses_try (a b : Nat) (h : a = b) : b = a := by try? (max := 1)

example (xs : List Nat) (h : xs ≠ []) : xs.length > 0 := by
  grind? [List.length_pos_iff]

-- a local hypothesis as a `grind` parameter
example (p q : Prop) (hp : p) (h : p → q) : q := by grind [h]

-- a projection of a local through `resolveLocalName`
example (s : Nat × Nat) (h : s.1 = 2) : s.fst + 0 = 2 := by simp [h]

-- the suggested measure's variables avoid the global `x1`
def x1 : Nat := 0
def ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m+1, 0 => ack m 1
  | m+1, n+1 => ack m (ack (m+1) n)
termination_by?

example (x y : Nat) (h : x < y) : y < x := by omega

-- Verso docstrings: name roles (`resolveGlobalConstNoOverload`: ambiguous, unknown) and the `open`
-- command (`resolveNamespace`: an unknown namespace).
set_option doc.verso true

namespace C
def amb : Nat := 1
def onlyC : Nat := 3
end C
namespace D
def amb : Nat := 2
end D

open C D in
/-- Refers to {name}`onlyC`, {name}`C.amb`, the ambiguous {name}`amb` and the unknown {name}`nope`. -/
def usesDocs : Nat := 0

/--
{open C}

Then {name}`onlyC` resolves.

{open Nope}
-/
def usesOpen : Nat := 0

-- Structure resolution orders (C3, slean-env structure::direct): #print's, an inconsistent one under
-- the strict check, and a class whose parents' instances come from the order.
structure S1 where x : Nat
structure S2 extends S1 where y : Nat
structure S3 extends S1 where z : Nat
structure S4 extends S2, S3 where w : Nat
#print S4

structure T1 where a : Nat
structure T2 extends T1 where b : Nat
set_option structure.strictResolutionOrder true in
structure T3 extends T1, T2 where c : Nat

class C1 (α : Type) where c1 : α
class C2 (α : Type) extends C1 α where c2 : α
class C3 (α : Type) extends C2 α, C1 α where c3 : α
example (α : Type) [C3 α] : α := C1.c1
example (s : S4) : s.toS3.x = s.x := rfl

-- The reserved name `foo.induct` is taken: the recursive definition cannot be declared.
def foo.induct : Nat := 0
def foo : Nat → Nat
  | 0 => 0
  | n + 1 => foo n
