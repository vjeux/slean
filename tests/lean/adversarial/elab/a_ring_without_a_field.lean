-- min-lean: 4.36.0 `mkInvAtomsOk` is new there
import Lean
open Lean Meta Sym Arith

/-! spec 023 FR109: a ring without the instance that a function asks `Option.get!` for, and an index past the variables: Lean prints
its message and goes on with `Inhabited Expr`'s own value, the constant `_inhabitedExprDummy`. slean gave a bound variable. -/
elab "p% " m:ident n:ident : term => do mkConstWithFreshMVarLevels (mkPrivateNameCore m.getId n.getId)
def ring (fieldInst? : Option Expr) : CommRing :=
  { u := 0, type := mkConst `R, ringInst := mkConst `ri, id := 0, semiringInst := mkConst `si, semiringId? := none,
    commSemiringInst := mkConst `csi, commRingInst := mkConst `ci, charInst? := none, noZeroDivInst? := none, fieldInst? }
#eval do
  for fi in [none, some (mkConst `fi)] do
    for n in [0, 1, 2] do
      let vars := (Array.range n).map fun i => mkConst (.num `v i)
      for x in [0, 1, 2, 5] do
        IO.println s!"{fi.isSome} {n} {x}: {repr ((p% Lean.Meta.Sym.Arith.Norm Lean.Meta.Sym.Arith.mkInvAtomsOk) (ring fi) (mkConst `ctx) vars #[(0, x, mkConst `h)])}"
