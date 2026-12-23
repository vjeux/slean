/-!
spec 023 FR114: `.id` (`resolveDottedIdentFn`). It is looked up in the namespace of the expected type's
head, where it may be a local recursive call or several declarations, and in that of the head's
unfolding only when it is not there.
-/
inductive U where
  | a
  | b
  deriving Repr

def U.foo (_ : Nat) : U := .b
abbrev T := U

/-- `.foo n` is the recursive call `T.foo n`, not `U.foo n`. -/
def T.foo : Nat → T
  | 0 => U.a
  | n + 1 => id (.foo n)

#eval T.foo 3

def U.bar (_ : Nat) : U := .b
mutual
def T.bar : Nat → T
  | 0 => U.a
  | n + 1 => id (.baz n)
def T.baz : Nat → T
  | 0 => U.a
  | n + 1 => id (.bar n)
end

#eval T.bar 4

-- Two candidates: an error about the name, not the constructor of the definition's value.
namespace N1
def T.two : T := U.a
end N1
namespace N2
def T.two : T := U.b
end N2
section
open N1 N2
example : T := id .two
example : T := id .a
end

-- A private type.
private abbrev P := U
private def P.mk : P := U.a
private def P.other : P := U.b
example : P := id .mk
example : P := id .b
private def P.nope : Nat := 0
example : P := id .nope

-- The parameters of a function type, dependent ones too.
def V (n : Nat) : Type := Fin (n + 1)
def V.of (n : Nat) (h : n = n) : V n := Fin.last n
example : (n : Nat) → n = n → V n := id .of
example : (n : Nat) → n = n → V n := .of

-- Annotations.
example (h : (n : Nat) → optParam U .b → U) : U := h 0 .a
def withDefault (u : U := .b) : U := u
example : U := withDefault .a
