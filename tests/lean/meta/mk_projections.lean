import Lean
open Lean Meta

/-! mkProjections against Lean: plain and parametric one-constructor inductives, instance-implicit
projections and parameters, an outParam, a Prop-valued inductive's proof fields, a binder-info
override, and the error cases (two constructors, too few fields, too many overrides, a non-proof
field of a Prop-valued type). -/

inductive P1 where
  | mk : Nat → Bool → P1

inductive P2 (α : Type) [Inhabited α] {β : Type} where
  | mk : α → β → P2 α (β := β)

class C1 (α : Type) (β : outParam Type) where
  mk' ::
  f : α → β

inductive P3 : Prop where
  | mk : True → 1 = 1 → P3

inductive P4 : Prop where
  | mk : Nat → P4

inductive Two where
  | a | b

inductive P5 (n : Nat) : Type where
  | mk : Fin n → P5 n

def mkPDs (names : List Name) (overrides : List (Option BinderInfo) := []) : Array StructProjDecl :=
  names.toArray.map fun n => { ref := .missing, projName := n, paramInfoOverrides := overrides }

def run (x : MetaM Unit) : MetaM Unit := do
  try x catch ex => IO.println s!"error: {← ex.toMessageData.toString}"

def showC (n : Name) : MetaM Unit := do
  let info ← getConstInfo n
  let kind := match info with
    | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .opaqueInfo _ => "opaque" | _ => "other"
  let red ← getReducibilityStatus n
  let pinfo ← getProjectionFnInfo? n
  let v := match info with
    | .thmInfo t => t.value | .defnInfo d => d.value | .opaqueInfo o => o.value | _ => mkConst `none
  IO.println s!"{n} {kind} {repr red} : {← ppExpr info.type} := {← ppExpr v}"
  if let some p := pinfo then
    IO.println s!"  proj ctor={p.ctorName} nparams={p.numParams} i={p.i} fromClass={p.fromClass}"

#eval show MetaM Unit from do
  run do mkProjections ``P1 (mkPDs [`P1.x, `P1.y]) false; showC `P1.x; showC `P1.y
  run do mkProjections ``P2 (mkPDs [`P2.x, `P2.y]) false; showC `P2.x; showC `P2.y
  run do mkProjections ``P2 (mkPDs [`P2.x', `P2.y'] [some .implicit]) true; showC `P2.x'; showC `P2.y'
  run do mkProjections ``C1 (mkPDs [`C1.f']) true; showC `C1.f'
  run do mkProjections ``P3 (mkPDs [`P3.t, `P3.e]) false; showC `P3.t; showC `P3.e
  run do mkProjections ``P5 (mkPDs [`P5.v]) false; showC `P5.v
  run do mkProjections ``Two (mkPDs [`Two.x]) false
  run do mkProjections ``P1 (mkPDs [`P1.x2, `P1.y2, `P1.z2]) false
  run do mkProjections ``P1 (mkPDs [`P1.x3] [some .implicit, some .implicit]) false
  run do mkProjections ``P4 (mkPDs [`P4.n]) false
  run do mkProjections ``Nat.succ (mkPDs [`foo]) false
