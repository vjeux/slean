import Lean
open Lean

/-! spec 001 FR1: reserved names against Lean, now that slean's `isReservedName` calls the
borrowed Rust forms of the builtin predicates it knows instead of applying their closures (the
other predicates are still applied). Each builtin predicate's names resolve when the declaration
they name exists, and look-alike names do not: equation lemmas (`eq_<n>`, `eq_def`), congruence
theorems (`hcongr_<n>`, `congr_simp`), constructor `hinj` theorems, matcher equations, splitters
and congruence equations, and sparse `casesOn` `else_eq` theorems, through `#check` and
`Lean.isReservedName`. -/

def f : Nat → Nat
  | 0 => 1
  | n + 1 => f n + 2

def g (b : Bool) : Nat := match b with
  | true => 1
  | false => 0

inductive T where
  | a | b (n : Nat) | c (x y : Nat)

#check f.eq_1
#check f.eq_2
#check f.eq_def
#check f.eq_3
#check f.eq_x
#check g.match_1.eq_1
#check g.match_1.splitter
#check g.match_1.congr_eq_1
#check T.b.hinj
#check T.a.hinj
#check Nat.add.congr_simp
#check Nat.add.hcongr_2
#check Nat.add.hcongr_
#check Nat.add.congr_eq_1

#eval show MetaM Unit from do
  let env ← getEnv
  let names : List Name := [
    `f.eq_1, `f.eq_2, `f.eq_def, `f.eq_3, `f.eq_x, `f.unfold, `f.splitter, `f.eq_,
    `g.match_1.eq_1, `g.match_1.eq_2, `g.match_1.eq_3, `g.match_1.splitter,
    `g.match_1.congr_eq_1, `g.match_1.congr_eq_x, `g.eq_1, `g.eq_def,
    `T.b.hinj, `T.c.hinj, `T.a.hinj, `T.hinj, `T.ctorIdx.hinj, `T.b.inj, `T.b.injEq,
    `Nat.add.congr_simp, `Nat.add.hcongr_1, `Nat.add.hcongr_2, `Nat.add.hcongr_,
    `Nat.add.hcongr_x, `Nat.missing.congr_simp, `List.map.eq_1, `List.map.eq_def,
    `T.casesOn.else_eq, `Nat.else_eq, `else_eq, `eq_1, `x.y.z, .anonymous,
    Name.mkNum `f 1, (Name.mkNum `f 1).str "eq_1"]
  for n in names do
    IO.println s!"{n}: {isReservedName env n}"
