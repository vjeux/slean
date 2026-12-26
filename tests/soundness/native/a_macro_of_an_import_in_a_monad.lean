import Lean
open Lean Meta Elab Term

/-! spec 002 FR36: `Monad` asks for no law, and this one counts the `bind`s that an action was made with. `liftMacroM` records the
module of a macro that was expanded in a loop over the modules that are used through that one, here none. Lean's loop over nothing is a
`pure` that something is bound to; slean up to 1.12.0 left that `bind` out. -/
structure Count (α : Type) where
  binds : Nat
  val : Option α
instance : Monad Count where
  pure a := ⟨0, some a⟩
  bind x f := match x.val with
    | some a => let y := f a; ⟨x.binds + y.binds + 1, y.val⟩
    | none => ⟨x.binds + 1, none⟩

/-- `private% M n`: the private `n` of the module `M`. -/
elab "private% " m:ident n:ident : term => mkConstWithFreshMVarLevels (mkPrivateNameCore m.getId n.getId)

/-- An environment in which the constant `m` is of an imported module. -/
def modules : Array EffectiveImport := by first
  | exact #[{ module := `M, irPhases := .runtime, hasData := true }]
  | exact #[{ module := `M, irPhases := .runtime }]
def header : EnvironmentHeader := by first
  | exact (private% Lean.Environment Lean.EnvironmentHeader.mk) 0 `N false #[] #[] modules #[`M] {} #[] #[]
  | exact (private% Lean.Environment Lean.EnvironmentHeader.mk) 0 `N false #[] #[] modules {} #[] #[]
def ofModule : by first | exact ImportedConsts Unit | exact Std.HashMap Name ModuleIdx := by first
  | exact { tree := .merged .anonymous none #[.merged `m (some ((), 0)) #[]] }
  | exact (∅ : Std.HashMap Name ModuleIdx).insert `m (show Nat from 0)
def kernelEnv : Kernel.Environment := by first
  | exact (private% Lean.Environment Lean.Kernel.Environment.mk) {} false {} ofModule #[] #[] #[] 0 header
  | exact (private% Lean.Environment Lean.Kernel.Environment.mk) {} false {} ofModule #[] #[] #[] header
  | exact (private% Lean.Environment Lean.Kernel.Environment.mk) {} false {} ofModule #[] #[] header
def env : Environment := .ofKernelEnv kernelEnv

def step {α : Type} (a : α) : Count α := ⟨0, some a⟩
instance : MonadEnv Count := ⟨step env, fun _ => step ()⟩
instance : MonadOptions Count := by first | exact ⟨step {}, step {}⟩ | exact ⟨step {}⟩
instance : MonadRef Count := ⟨step .missing, fun _ x => x⟩
instance : MonadExceptOf Exception Count := ⟨fun _ => ⟨0, none⟩, fun x _ => x⟩
instance : AddMessageContext Count := ⟨fun m => step m⟩
instance : MonadError Count := {}
instance : MonadTrace Count := ⟨fun _ => step (), step {}, step {}⟩
instance : MonadResolveName Count := ⟨step .anonymous, step []⟩
instance : MonadRecDepth Count := ⟨fun _ x => x, step 0, step 0⟩
instance : MonadQuotation Count := { getCurrMacroScope := step 0, getContext := step .anonymous, withFreshMacroScope := fun x => x }
instance : MonadMacroAdapter Count := ⟨step 0, fun _ => step ()⟩
instance : MonadLift IO Count := ⟨fun _ => ⟨0, none⟩⟩

/-- An action that says the macro `m` was expanded. -/
def expanded : MacroM Unit := fun _ _ => .ok () ((private% Init.Prelude Lean.Macro.State.mk) 0 [] [`m])

/-- a class's field holds the function itself: compiled code expands it where it is called -/
class Lifts (m : Type → Type) where
  lift : MacroM Unit → m Unit
@[noinline, nospecialize] instance lifts {m : Type → Type} [Monad m] [MonadMacroAdapter m] [MonadEnv m] [MonadRecDepth m] [MonadError m]
    [MonadResolveName m] [MonadTrace m] [MonadOptions m] [AddMessageContext m] [MonadLiftT IO m] : Lifts m := ⟨liftMacroM⟩
@[noinline, nospecialize] def binds (l : Lifts Count) : Nat := (l.lift expanded).binds
@[noinline, nospecialize] def bindsHere (_ : Unit) : Nat := (liftMacroM (m := Count) expanded).binds

/-- what `t` prints on the way isn't shown: `env` has no state for any extension, and Lean says so at each question for one -/
elab "quietly " t:tactic : tactic => discard <| IO.FS.withIsolatedStreams (Tactic.evalTactic t)

theorem same : binds lifts = bindsHere () := rfl
theorem other : (binds lifts == bindsHere ()) = false := by quietly native_decide
theorem no : False := by have h := other; rw [same] at h; simp at h
#print axioms no
