import Lean
/-! Stock Lean's side of `core_rt_defaults.rs`: its `{}` contexts and states of `MetaM` and
`TermElabM`, then a context with one field changed, as the entries of a module file. A function
cannot be written to one: the text "function" is in its place. -/
open Lean

unsafe def main (args : List String) : IO Unit := do
  let mctx : Meta.Context := {}
  let ms : Meta.State := {}
  let tctx : Elab.Term.Context := { autoBoundImplicitForbidden := unsafeCast "function" }
  let ts : Elab.Term.State := {}
  let changed := { mctx with trackZetaDelta := true }
  let entry {α : Type} (a : α) : EnvExtensionEntry := unsafeCast a
  let entries := #[entry mctx, entry ms, entry tctx, entry ts, entry changed]
  saveModuleData args[0]! `defaults
    { (default : ModuleData) with entries := #[(`defaults, entries)] }
