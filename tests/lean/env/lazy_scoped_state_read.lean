import Lean
open Lean Meta

/-!
spec 017 FR23: Lean code that reads a scoped extension's state stack itself, through
`PersistentEnvExtension.getState` and `modifyState` rather than `ScopedEnvExtension`'s functions,
finds the states Lean computes at import (slean's lazy imported state is forced first). Found on
the Reservoir corpus: VCVio's `modifySimpSet` adds simp theorems to `top.state` this way.
-/

-- Reading the top state of `simp`'s stack.
elab "#simp_stack_top" : command => do
  let st := simpExtension.ext.getState (← getEnv)
  match st.stateStack with
  | top :: _ => logInfo m!"{top.state.isLemma (.decl ``Nat.add_zero)} {st.stateStack.length}"
  | [] => logInfo "no state"

#simp_stack_top

-- Changing it, as VCVio does.
elab "#simp_stack_erase" : command => do
  let env := simpExtension.ext.modifyState (asyncMode := .local) (← getEnv) fun st =>
    match st.stateStack with
    | top :: stack =>
      { st with stateStack := { top with state := top.state.eraseCore (.decl ``Nat.add_zero) } :: stack }
    | [] => st
  setEnv env
  logInfo m!"{(simpExtension.getState env).isLemma (.decl ``Nat.add_zero)}"

#simp_stack_erase

-- Through the extension's `EnvExtension` too, inside a section (a copy of the lazy state on the
-- stack).
section
elab "#simp_env_ext" : command => do
  let s := simpExtension.ext.toEnvExtension.getState (← getEnv)
  logInfo m!"{s.state.stateStack.map (·.state.isLemma (.decl ``Nat.zero_add))}"

#simp_env_ext
end

example (n : Nat) : 0 + n = n := by simp
