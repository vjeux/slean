module
import all Lean.Environment
public import Lean
public meta import Lean
open Lean

/-! spec 011 FR30: what Lean's functions on an extension say of an environment that has no state for it, or whose constant has none: the
report, then the default state or the environment as it was. Nothing asks the extension how its state begins (`mkInitial` throws here). -/

meta def one : EnvExtensionState := default
meta def kernel (exts : Array EnvExtensionState) : Kernel.Environment := by first
  | exact { constants := {}, const2ModIdx := {}, extensions := exts, irBaseExts := #[], extGens := #[], header := {} }
  | exact { constants := {}, const2ModIdx := {}, extensions := exts, irBaseExts := #[], header := {} }
  | exact { constants := {}, extensions := exts, irBaseExts := #[], extGens := #[], header := {} }
meta def ext (idx : Nat) (asyncMode : EnvExtension.AsyncMode) : EnvExtension Nat := by first
  | exact { idx, mkInitial := throw (.userError "asked"), asyncMode, replay? := none, logWrites := false, name := `x, genIdx? := none }
  | exact { idx, mkInitial := throw (.userError "asked"), asyncMode, replay? := none }
meta def constant (exts : Option (Array EnvExtensionState)) (realized : Bool) (below : AsyncConsts := default) (n : Name := `c) : AsyncConst :=
  { constInfo := { name := n, kind := .axiom, sig := .pure { name := n, levelParams := [], type := .sort .zero },
                   constInfo := .pure (.axiomInfo { name := n, levelParams := [], type := .sort .zero, isUnsafe := false }) }
    exts? := exts.map .pure, aconstsImpl := .pure (.mk (α := AsyncConsts) below), isRealized := realized }
meta def environment (exts : Array EnvExtensionState) (c : Option AsyncConst := none) : Environment :=
  let e := Environment.ofKernelEnv (kernel exts)
  match c with
  | none => e
  | some c => let cs := (default : AsyncConsts).add c; { e with asyncConstsMap := { «private» := cs, «public» := cs } }
meta def sizes (e : Environment) : String := s!"{e.base.private.extensions.size} states, checked {e.checked.get.extensions.size}"

#eval show IO Unit from do
  for has in [0, 1, 2] do
    let e := environment (.replicate has one)
    for idx in [0, 1, 2, 2 ^ 63, 2 ^ 64, 2 ^ 64 + 1] do
      for (what, mode) in [("local", EnvExtension.AsyncMode.local), ("mainOnly", .mainOnly), ("sync", .sync)] do
        if idx < has then continue
        IO.println s!"{has} states, {idx} {what}: read"
        IO.println s!"  {(ext idx mode).getState e}"
        IO.println s!"  written"
        IO.println s!"  {sizes ((ext idx mode).modifyState e (· + 1))}"
        IO.println s!"  set"
        IO.println s!"  {sizes ((ext idx mode).setState e 3)}"
#eval show IO Unit from do
  for (what, c) in [("none", constant none false), ("no state", constant (some #[]) false), ("no state, realized", constant (some #[]) true),
      ("none, realized", constant none true), ("one below", constant (some #[]) false ((default : AsyncConsts).add (constant (some #[]) false default `c.d)))] do
    let e := environment #[one] (some c)
    for n in [`c, `c.d, `c.e, `other] do
      for (which, mode) in [("asyncEnv", EnvExtension.AsyncMode.async .asyncEnv), ("mainEnv", .async .mainEnv)] do
        IO.println s!"the constant has {what}, {n} by {which}"
        IO.println s!"  {(ext 1 mode).getState e (asyncDecl := n)}"
