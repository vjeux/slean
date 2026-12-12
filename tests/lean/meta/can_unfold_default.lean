import Lean
open Lean Meta

/-! canUnfoldDefault, canUnfoldAtMatcher and mkCongrSimp? against Lean: each transparency
against reducible, instance, irreducible and default definitions, the matcher-only extras, and
the congruence theorems for a dependent and a simple function. -/

@[reducible] def r1 := 1
def d1 := 1
@[irreducible] def i1 := 1
@[instance_reducible] def ir1 := 1
def h (n : Nat) (v : Fin n) : Nat := v.val

#eval show MetaM Unit from do
  for n in [``r1, ``d1, ``i1, ``ir1, ``OfNat.ofNat, ``Nat.add] do
    let info ← getConstInfo n
    let mut line := s!"{n}:"
    for t in [TransparencyMode.none, .reducible, .instances, .implicit, .default, .all] do
      let cfg : Meta.Config := { transparency := t }
      line := line ++ s!" {repr t}={← canUnfoldDefault cfg info}/{← canUnfoldAtMatcher cfg info}"
    IO.println line
  for f in [mkConst ``h, mkConst ``Nat.add] do
    match ← mkCongrSimp? f with
    | some thm => IO.println s!"{← ppExpr thm.type}"
    | none => IO.println "none"
