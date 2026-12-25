import Lean
/-!
`getMaxHeight` goes through a term as `Expr.foldConsts` does: on Lean 4.33 neither comes to a projection's structure name. (specs/002-port-structure/spec.md,
FR36)
-/
open Lean Meta

def deep : Nat := (List.range 3).foldl (· + ·) 0
structure S where
  x : Nat := deep

run_meta do
  let env ← getEnv
  for n in [`List.map, `deep, `S, `Function.comp, `Nat.add, `nothing] do
    for b in [Expr.bvar 0, mkConst `deep, .proj n 1 (mkConst ``List.map)] do
      let e := Expr.proj n 0 b
      IO.println s!"{n} {b}: {getMaxHeight env e} {e.getUsedConstants} {e.foldConsts 0 fun _ k => k + 1}"
