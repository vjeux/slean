import Lean

/-!
spec 002 FR16: StructProjCases' entries called from Lean with Lean's state:
- findStructCtorInfo? on a structure, a type with two constructors and a definition;
- mkFieldParamsForCtorType for `Prod.mk`;
- remapFVar and visitArg through `fvarMap`;
- visitCode on a `cases` of a value whose fields `projMap` already binds;
- visitCode on a projection, which becomes a `cases` binding the fields.
Fresh variables are printed by position, not by their unique names.
-/

open Lean Compiler LCNF StructProjCases

def x : FVarId := ⟨`x⟩
def y : FVarId := ⟨`y⟩
def a : FVarId := ⟨`a⟩
def b : FVarId := ⟨`b⟩
def nat : Expr := .const ``Nat []
def p (v : FVarId) : Param .pure := { fvarId := v, binderName := v.name, type := nat, borrow := false }

def describe : Code .pure → String
  | .return f => s!"return {f.name}"
  | .cases cs => match cs.alts with
    | #[.alt c ps (.return f)] =>
      let i := (ps.findIdx? (·.fvarId == f)).map toString |>.getD "?"
      s!"cases {cs.typeName} on {cs.discr.name} : {cs.resultType}, {c} with {ps.size} fields returning field {i}"
    | _ => "cases ?"
  | _ => "other"

#eval show CoreM Unit from do
  let n (o : Option ConstructorVal) := o.map (·.name)
  IO.println s!"findStructCtorInfo?: {n (← findStructCtorInfo? ``Prod)} {n (← findStructCtorInfo? ``Bool)} {n (← findStructCtorInfo? ``Nat.add)}"
  let info ← getConstInfoCtor ``Prod.mk
  let ps ← (mkFieldParamsForCtorType info.type info.numParams info.numFields).run (phase := .mono)
  IO.println s!"mkFieldParamsForCtorType: {ps.map (·.binderName)} {ps.map (·.type)}"
  let s : State := { fvarMap := ({} : Std.HashMap FVarId FVarId).insert a b }
  let (r₁, _) ← (StateRefT'.run (remapFVar a) s).run
  let (r₂, _) ← (StateRefT'.run (remapFVar x) s).run
  IO.println s!"remapFVar: {r₁.name} {r₂.name}"
  let (arg, _) ← (StateRefT'.run (visitArg (.fvar a)) s).run
  IO.println s!"visitArg: {match arg with | .fvar f => f.name | _ => `other}"
  let s₂ : State := { projMap := ({} : Std.HashMap FVarId (Array FVarId)).insert x #[a, b] }
  let c : Code .pure := .cases ⟨``Prod, nat, x, #[.alt ``Prod.mk #[p ⟨`p⟩, p ⟨`q⟩] (.return ⟨`q⟩)]⟩
  let (c', s') ← (StateRefT'.run (visitCode c) s₂).run (phase := .mono)
  IO.println s!"visitCode bound cases: {describe c'}; fvarMap {s'.fvarMap.size}, projMap {s'.projMap.size}"
  let c : Code .pure := .let { fvarId := y, binderName := `y, type := nat, value := .proj ``Prod 1 x } (.return y)
  let (c', s') ← (StateRefT'.run (visitCode c) {}).run (phase := .mono)
  IO.println s!"visitCode projection: {describe c'}; fvarMap {s'.fvarMap.size}, projMap {s'.projMap.size}"
