-- spec 014 FR15, FR31: a declaration nested near Lean's kernel's recursion limit is checked by
-- slean-kernel's reference port, which counts its recursion depth as Lean's kernel does: past
-- `maxRecDepth`'s limit, `deepRecursion`; within it, accepted (Lean's tests/elab/kernelMaxRecDepth).
import Lean
open Lean

private partial def mkDeepNat : Nat → Expr
  | 0     => .const ``Nat.zero []
  | n + 1 => .app (.const ``Nat.succ []) (mkDeepNat n)

private def addDeepDef (name : Name) : MetaM Unit :=
  Lean.addDecl <| .defnDecl {
    name, levelParams := [], type := .const ``Nat [],
    value := mkDeepNat 8000, hints := .opaque, safety := .safe
  }

set_option maxRecDepth 256 in
run_meta addDeepDef `tooDeep

set_option maxRecDepth 100000 in
run_meta addDeepDef `deepEnough

#print axioms deepEnough
