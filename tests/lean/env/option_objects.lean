import Lean
/-!
spec 002 FR42: the option objects, which slean's ports read the options through (`Lean.Option.get`): each one's name, type
and default, and that the default is the registered one. Until Dec 22, 2026, some 200 places had a default of their own
beside them.
-/
open Lean Meta

unsafe def object [ToString α] (α' : Name) (n : Name) (value : α → DataValue) : MetaM String := do
  let o ← evalConst (Lean.Option α) n
  let registered := (← getOptionDecls).find? o.name
  return s!"{n}: {o.name} : {α'} := {o.defValue}, registered so: {registered.map (·.defValue) == some (value o.defValue)}"

unsafe def objects : MetaM Unit := do
  let mut out : Array String := #[]
  for (n, info) in (← getEnv).constants.map₁.toArray do
    if info.type.isAppOfArity ``Lean.Option 1 && !info.type.hasLooseBVars then
      out := out.push (← match info.type.appArg! with
        | .const ``Bool _ => object (α := Bool) ``Bool n .ofBool
        | .const ``Nat _ => object (α := Nat) ``Nat n .ofNat
        | .const ``String _ => object (α := String) ``String n .ofString
        | α => pure s!"{n}: {α}")
  for line in out.qsort (· < ·) do IO.println line

run_meta objects
