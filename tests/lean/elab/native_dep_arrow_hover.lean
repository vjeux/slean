import Lean

/-!
spec 027 FR28: `Lowered::commit` in `arena_elab.rs` MUST record the syntax kind's registered term
elaborator name and `isDisplayableTerm := false` on `TermInfo` nodes (matching
`elabUsingElabFnsAux` -> `withTermInfoContext'`), so hover on `(α : Type 0) → List α` displays
`Type 1` with `Lean.Elab.Term.elabDepArrow`'s docstring (`tests/server_interactive/4078.lean`).
-/

open Lean Elab Command

#eval show CommandElabM Unit from do
  let input := "def foo6 (i : (α : Type 0) → List α) : List β := i β\n"
  let opts := Options.empty
  let inputCtx := Parser.mkInputContext input "test.lean"
  let (header, parserState, msgs) ← Parser.parseHeader inputCtx
  let (env, msgs) ← processHeader header opts msgs inputCtx
  let cmdState := { Command.mkState env msgs opts with infoState.enabled := true }
  let s ← IO.processCommands inputCtx parserState cmdState
  let pos : String.Pos.Raw := ⟨16⟩
  for t in s.commandState.infoState.trees.toList do
    if let some info := t.hoverableInfoAtM? (m := Id) pos then
      if let some fmt ← info.info.fmtHover? info.ctx then
        IO.println fmt.fmt.pretty
