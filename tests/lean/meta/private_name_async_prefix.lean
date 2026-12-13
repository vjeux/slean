import Lean
open Lean

/-! spec 001 FR1: name resolution and `Environment.contains` against Lean, now that slean's
`AsyncConsts.findPrefix?` and `findRec?` read a private name's user components in place instead
of building `privateToUserName`. Covered: private declarations found from inside and outside
their namespace, a public name whose private twin exists (only privacy differs), nested names
under a local constant (found and missing), the equation lemmas of a private definition, a
private structure's projections, and private names with a numeric component after the marker, a
non-zero marker, or no marker at all. -/

namespace A.B
private def foo : Nat := 1
def bar : Nat := 2
private def baz (n : Nat) : Nat :=
  match n with
  | 0 => 1
  | n + 1 => baz n + 1
end A.B

namespace A.B
#check foo
#check (foo, bar)
end A.B

open A.B in
#check foo

#check A.B.foo
#check A.B.bar.missing
#check A.B.foo.missing
#check A.B.baz.eq_1
#check A.B.baz.eq_def

private structure P where
  x : Nat

#check P.x
#check ({ x := 1 } : P)

#eval show MetaM Unit from do
  let env ← getEnv
  let m := env.mainModule
  let priv (n : Name) : Name := mkPrivateName env n
  let names : List Name := [
    priv `A.B.foo, priv `A.B.foo.bar, priv `A.B.bar, `A.B.foo, `A.B.bar, `A.B.bar.x,
    priv `A.B.baz, priv `A.B.baz.eq_1, `A.B.baz, priv `P.x, priv `P, `P.x, `P,
    ((Name.mkNum (`_private ++ m) 1).str "A" |>.str "B" |>.str "foo"),
    (`_private ++ m ++ `A.B.foo),
    Name.mkNum (priv `A.B.foo) 3,
    ((Name.mkNum (priv `A.B) 7).str "foo")]
  for n in names do
    IO.println s!"{n}: {env.contains n}"
