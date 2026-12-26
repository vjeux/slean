module
import Lean
import all Lean.Environment
import all Lean.Util.CollectAxioms
public meta import Lean.Elab.Command
open Lean CollectAxioms

/-! spec 014 FR99: what a constant rests on, in an environment that no import and no declaration made: one put together by hand, and one
with a constant that was added without a check. `collectAndGet` is a pure function of it. slean up to 1.14.0 gave, among the axioms, the
constants that its kernel had never taken in or found wrong: another answer than the function's own definition. That belongs into a report,
such as `#print axioms`. -/

open Elab Command in
/-- `copy_of a as b`: the definition of `a`, compiled anew under the name `b`. -/
elab "copy_of " a:ident " as " b:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let some (.defnInfo v) := (← getEnv).find? n | throwError "no definition"
  liftCoreM <| addAndCompile (.defnDecl { v with name := b.getId })
copy_of Lean.CollectAxioms.collectAndGet as again

def bare : Kernel.Environment := by first
  | exact { constants := {}, const2ModIdx := {}, extensions := #[], irBaseExts := #[], extGens := #[], header := {} }
  | exact { constants := {}, const2ModIdx := {}, extensions := #[], irBaseExts := #[], header := {} }
  | exact { constants := {}, extensions := #[], irBaseExts := #[], extGens := #[], header := {} }
/-- A map of constants with these alone in it, none of them imported (up to Lean 4.36 it's in its second stage then) -/
def mapOf (cs : PHashMap Name ConstantInfo) : ConstMap := by first
  | exact { map₁ := {}, map₂ := cs, stage₁ := false }
  | exact { map₂ := cs }
def wrong : TheoremVal := { name := `wrong, levelParams := [], type := .sort .zero, value := .sort .zero }
/-- `wrong` put into the map by hand -/
def byHand : Kernel.Environment := { bare with constants := mapOf (({} : PHashMap Name ConstantInfo).insert `wrong (.thmInfo wrong)) }
/-- `wrong` added by the kernel's own function, which is told not to check it -/
def unchecked : Kernel.Environment := match ({ bare with constants := mapOf {} } : Kernel.Environment).addDeclWithoutChecking (.thmDecl wrong) with
  | .ok env => env
  | .error _ => bare

def count (f : (Environment → Name → Option (Array Name)) → Name → M (Array Name)) (env : Kernel.Environment) : Nat :=
  (f (fun _ _ => none) `wrong (.ofKernelEnv env) {}).1.size
theorem same : collectAndGet = again := rfl
theorem one : count collectAndGet byHand ≠ count again byHand := by native_decide
theorem two : count collectAndGet unchecked ≠ count again unchecked := by native_decide
theorem boom : False := one (congrArg (count · byHand) same)
theorem boom' : False := two (congrArg (count · unchecked) same)
#print axioms boom
#print axioms boom'
#eval (count collectAndGet byHand, count again byHand, count collectAndGet unchecked, count again unchecked, (unchecked.find? `wrong).isSome)
