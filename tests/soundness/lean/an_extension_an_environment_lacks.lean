module
import Lean
import all Lean.Environment
open Lean
-- (each report as often as the function is run: compiled code runs a closed term once)
set_option compiler.extract_closed false

/-! spec 011 FR30: `getState` and `modifyState` for an extension that an environment has no state of. Lean's definitions say that before they
read or write anything they report it, and that then the state is the default one and the environment stays as it is. slean made the
extension's initial state there, by running `mkInitial`, up to 1.12.0: a state that's thrown like a die here, so two readings of the same
environment differed. -/

def ke : Kernel.Environment := by first
  | exact { constants := {}, const2ModIdx := {}, extensions := #[], irBaseExts := #[], extGens := #[], header := {} }
  | exact { constants := {}, const2ModIdx := {}, extensions := #[], irBaseExts := #[], header := {} }
  | exact { constants := {}, extensions := #[], irBaseExts := #[], extGens := #[], header := {} }
def en : Environment := .ofKernelEnv ke
def dice : IO Nat := do return (← IO.getRandomBytes 1)[0]!.toNat
def ex : EnvExtension Nat := by first
  | exact { idx := 0, mkInitial := dice, asyncMode := .local, replay? := none, logWrites := false, name := `x, genIdx? := none }
  | exact { idx := 0, mkInitial := dice, asyncMode := .local, replay? := none, name := `x, genIdx? := none }
  | exact { idx := 0, mkInitial := dice, asyncMode := .local, replay? := none }
  | exact { idx := 0, mkInitial := dice, asyncMode := .local }
def state (_ : Unit) : Nat := ex.getState en
def written (_ : Unit) : Nat := (ex.modifyState en id).base.private.extensions.size
#eval IO.println s!"state {state ()}, {written ()} states after a write"

theorem even : state () % 2 = 0 := by first | native_decide | native_decide | native_decide | native_decide | native_decide | native_decide | native_decide | native_decide
theorem odd : state () % 2 = 1 := by first | native_decide | native_decide | native_decide | native_decide | native_decide | native_decide | native_decide | native_decide
theorem no : False := by have h := even; rw [odd] at h; exact absurd h (by decide)
#print axioms no
example : written () = 0 := by decide +kernel
example : written () = 1 := by native_decide
