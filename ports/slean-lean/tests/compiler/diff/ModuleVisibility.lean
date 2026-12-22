module

/-!
Visibility inference in a module (spec 023 FR69): a public definition is marked public, its small
body is exported (transparent) and the private definitions it references become opaque-public;
`@[inline]` templates check the visibility of what they use.
-/
def helper (n : Nat) : Nat := n + 1

public def small (n : Nat) : Nat := helper n

public def big (n : Nat) : Nat :=
  let a := helper n
  let b := helper a
  let c := a * b + n
  if c > 10 then c - 3 else c + a + b

@[inline] public def inl (n : Nat) : Nat := n * 2 + 1

public def useInl (n : Nat) : Nat := inl n + inl (n + 1)

private def priv (n : Nat) : Nat := n - 1

public def usesPriv (n : Nat) : Nat := priv n + 2
