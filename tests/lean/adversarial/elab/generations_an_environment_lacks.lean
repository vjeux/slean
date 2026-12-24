-- min-lean: 4.36.0 (extensions have no generations before)
module
import all Lean.Environment
public import Lean
public meta import Lean
open Lean

/-! spec 011 FR30: what a write and a question say where an environment has no generation for an extension that's followed by one: the report,
and the write happens; the question's answer is 0. -/

meta def one : EnvExtensionState := default
meta def kernel (extGens : Array Nat) : Kernel.Environment := by first
  | exact { constants := {}, const2ModIdx := {}, extensions := #[one, one], irBaseExts := #[], extGens, header := {} }
  | exact { constants := {}, extensions := #[one, one], irBaseExts := #[], extGens, header := {} }
meta def ext (idx : Nat) (asyncMode : EnvExtension.AsyncMode) (gen : Nat) : EnvExtension Nat :=
  { idx, mkInitial := throw (.userError "asked"), asyncMode, replay? := none, logWrites := false, name := `x, genIdx? := some gen }
meta def shown (e : Environment) : String :=
  let k := e.base.private
  s!"{k.extensions.size} states, generations {k.extGens} {k.trackedGen}, checked {e.checked.get.extGens}"

#eval show IO Unit from do
  for gens in [#[], #[4], #[4, 5]] do
    let e := Environment.ofKernelEnv (kernel gens)
    for gen in ([0, 1, 2, 2 ^ 63, 2 ^ 64, 2 ^ 64 + 1] : List Nat) do
      for idx in [0, 2] do
        IO.println s!"generations {gens}, extension {idx} with {gen}: written"
        IO.println s!"  {shown ((ext idx .local gen).modifyState e (· + 1))}"
        IO.println s!"  {shown ((ext idx .sync gen).modifyState e (· + 1))}"
        IO.println s!"  written without one"
        IO.println s!"  {shown ((ext idx .sync gen).modifyState e (· + 1) (bumpGen := false))}"
      IO.println s!"  asked"
      IO.println s!"  {EnvExtension.getGenAt e gen}"
