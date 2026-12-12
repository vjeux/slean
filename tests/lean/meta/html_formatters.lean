import Lean
open Lean

/-! `Lean.Html.Syntax`'s atom formatters (tag and attribute names, text, comments), now Rust
entries, against Lean: `html%` terms pretty-printed back. -/

#eval show Elab.Command.CommandElabM Unit from do
  let env ← getEnv
  for s in ["html%{<b>hello world</b>}", "html%{<div class=\"x\"><i>a</i> and <br/></div>}", "html%{<p><!-- c --> x</p>}"] do
    match Parser.runParserCategory env `term s with
    | .ok stx =>
      let fmt ← Elab.Command.liftCoreM <| PrettyPrinter.ppTerm ⟨stx⟩
      IO.println fmt
    | .error e => IO.println s!"error: {e}"
