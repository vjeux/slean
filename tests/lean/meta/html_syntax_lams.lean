-- min-lean: 4.36.0 (Lean has an HTML syntax since then)
import Lean
open Lean

/-! `Lean.Html.Syntax`'s `text` parser function and `tagName`'s first-character predicate
(the lambdas FR46's generated parser descriptors close over), against Lean: parsing HTML terms
with text, tag names (letters first), attributes and nesting, and a malformed tag. -/

open Lean.Html in
#eval show CoreM Unit from do
  let env ← getEnv
  for s in ["<b>hello world</b>", "<div class=\"x\"><i>a</i> and <br/></div>", "<a1>t</a1>", "<1a>t</1a>", "<p>x &amp; y</p>"] do
    match Parser.runParserCategory env `term s!"html%\{{s}}" with
    | .ok stx => IO.println s!"ok: {stx.getKind}"
    | .error e => IO.println s!"error: {e}"
