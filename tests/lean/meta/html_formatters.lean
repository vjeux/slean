-- min-lean: 4.36.0 (Lean has an HTML syntax since then)
import Lean
open Lean

/-! `Lean.Html.Syntax`'s formatters and parenthesizers (atoms, interpolations, attribute values,
attributes, elements), now Rust entries, against Lean: `html%` terms with interpolations pretty-printed
back. -/

#eval show Elab.Command.CommandElabM Unit from do
  let env ← getEnv
  for s in ["html%{<b>hello world</b>}", "html%{<div class=\"x\"><i>a</i> and <br/></div>}", "html%{<p><!-- c --> x</p>}",
      "html%{<div {...attrs} id={v} hidden>{t} and {...ts}</div>}", "html%{<a href={f   x}  >  {y}</a>}"] do
    match Parser.runParserCategory env `term s with
    | .ok stx =>
      let fmt ← Elab.Command.liftCoreM <| PrettyPrinter.ppTerm ⟨stx⟩
      IO.println fmt
    | .error e => IO.println s!"error: {e}"
