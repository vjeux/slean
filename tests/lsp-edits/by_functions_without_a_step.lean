-- lsp-edits: module WithoutAStep
-- spec 043 FR39, FR41: more of Lean's functions that change an environment, called by a program: none of them has a step of its own, so whoever calls one runs each time.
import Lean
open Lean Elab Command Meta
instance : Inhabited (Name → Environment → Environment) := ⟨fun _ e => e⟩
instance : Inhabited (Environment → Kernel.Environment → Environment) := ⟨fun e _ => e⟩
unsafe def privImpl (α : Type) [Inhabited α] (n : Name) : CoreM α := evalConst α (mkPrivateNameCore `Lean.Environment n)
@[implemented_by privImpl] opaque priv (α : Type) [Inhabited α] (n : Name) : CoreM α
def notes (x : Ident) (says : String) : CommandElabM Unit := do elabCommand (← `(theorem $x : $(quote says) = $(quote says) := rfl))
elab "enters " n:ident : command => do
  let f ← liftCoreM (priv (Name → Environment → Environment) `Lean.Environment.enterAsync)
  modifyEnv (f n.getId ·)
elab "realizes " n:ident : command => do
  let f ← liftCoreM (priv (Name → Environment → Environment) `Lean.Environment.enterAsyncRealizing)
  modifyEnv (f n.getId ·)
elab "leaves" : command => modifyEnv (·.unlockAsync)
elab "sets_it" : command => do
  let f ← liftCoreM (priv (Environment → Kernel.Environment → Environment) `Lean.Environment.setCheckedSync)
  modifyEnv (fun env => f env env.toKernelEnv)
elab "is_realizing " x:ident : command => do notes x s!"{(← getEnv).isRealizing}"
-- lsp-edits: first version
import WithoutAStep
theorem edited : 1 + 1 = 2 := rfl
theorem before : 1 + 1 = 2 := rfl
theorem between : 1 + 1 = 2 := rfl
theorem between_too : 1 + 1 = 2 := rfl
instance : Inhabited (Nat × Nat) := ⟨(1, 2)⟩
theorem between_as_well : (default : Nat × Nat) = (1, 2) := rfl
realizes bar
is_realizing five
leaves
is_realizing six
sets_it
theorem last : 1 + 1 = 2 := rfl
#print six
-- lsp-edits: next version
import WithoutAStep
theorem edited : 1 + 1 = 2 := by decide
theorem before : 1 + 1 = 2 := rfl
theorem between : 1 + 1 = 2 := rfl
theorem between_too : 1 + 1 = 2 := rfl
instance : Inhabited (Nat × Nat) := ⟨(1, 2)⟩
theorem between_as_well : (default : Nat × Nat) = (1, 2) := rfl
realizes bar
is_realizing five
leaves
is_realizing six
sets_it
theorem last : 1 + 1 = 2 := rfl
#print six
-- lsp-edits: next version
import WithoutAStep
theorem edited : 1 + 1 = 2 := by decide
theorem one_more : 1 + 1 = 2 := rfl
theorem before : 1 + 1 = 2 := rfl
theorem between : 1 + 1 = 2 := rfl
theorem between_too : 1 + 1 = 2 := rfl
instance : Inhabited (Nat × Nat) := ⟨(1, 2)⟩
theorem between_as_well : (default : Nat × Nat) = (1, 2) := rfl
is_realizing five
is_realizing six
theorem last : 1 + 1 = 2 := rfl
#print six
