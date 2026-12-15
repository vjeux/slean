import Lean
open Lean Meta

/-! withAuxDecl and withLCtx against Lean: the auxiliary declaration's user name, type, full name
and kind, a class-typed auxiliary declaration becoming a local instance, and withLCtx replacing
the local context and local instances and restoring them. -/

#eval show MetaM Unit from do
  withAuxDecl `f (mkConst ``Nat) `Foo.f fun x => do
    let d ← x.fvarId!.getDecl
    IO.println s!"{d.userName} : {← ppExpr d.type} aux={d.isAuxDecl} insts={(← getLocalInstances).size}"
    IO.println s!"full={(← getLCtx).auxDeclToFullName.get? x.fvarId!}"
  withAuxDecl `inst (mkApp (mkConst ``Inhabited [1]) (mkConst ``Nat)) `Foo.inst fun x => do
    IO.println s!"insts={(← getLocalInstances).size} {(← getLocalInstances).map (·.fvar == x)}"
  withLocalDeclD `y (mkConst ``Nat) fun y => do
    let outer ← getLCtx
    withLCtx {} {} do
      IO.println s!"empty: {(← getLCtx).numIndices} {(← getLocalInstances).size}"
      withLCtx outer #[] do
        IO.println s!"outer: {(← getLCtx).numIndices} {(← y.fvarId!.getDecl).userName}"
    IO.println s!"restored: {(← getLCtx).numIndices}"
