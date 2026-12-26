import Lean
open Lean Meta Elab Term
elab "private% " m:ident n:ident : term => mkConstWithFreshMVarLevels (mkPrivateNameCore m.getId n.getId)

def header : EnvironmentHeader := by first
  | exact (private% Lean.Environment Lean.EnvironmentHeader.mk) 0 `N false #[] #[] #[] #[] {} #[] #[]
  | exact (private% Lean.Environment Lean.EnvironmentHeader.mk) 0 `N false #[] #[] #[] {} #[] #[]
def ofModule : by first | exact ImportedConsts Unit | exact Std.HashMap Name ModuleIdx := by first
  | exact { tree := .merged .anonymous none #[] }
  | exact (∅ : Std.HashMap Name ModuleIdx)
/-- an environment without any extension's state -/
def empty : Kernel.Environment := by first
  | exact (private% Lean.Environment Lean.Kernel.Environment.mk) {} false {} ofModule #[] #[] #[] 0 header
  | exact (private% Lean.Environment Lean.Kernel.Environment.mk) {} false {} ofModule #[] #[] #[] header
  | exact (private% Lean.Environment Lean.Kernel.Environment.mk) {} false {} ofModule #[] #[] header
/-- its first state is the time at which it is asked -/
@[noinline] def ext (n : Nat) : EnvExtension Nat := by first
  | exact (private% Lean.Environment Lean.EnvExtension.mk) (n / (n + 1)) IO.monoNanosNow .local none `e none false
  | exact (private% Lean.Environment Lean.EnvExtension.mk) (n / (n + 1)) IO.monoNanosNow .local none `e
  | exact (private% Lean.Environment Lean.EnvExtension.mk) (n / (n + 1)) IO.monoNanosNow .local none
@[noinline] def env : Environment := .ofKernelEnv empty
@[noinline] def state (n : Nat) : Nat := (ext n).getState env
theorem same : state 1 = state 2 := rfl
#eval (state 1, state 2)
theorem other : (state 1 == state 2) = false := by native_decide
theorem no : False := by have h := other; rw [same] at h; simp at h
#print axioms no
