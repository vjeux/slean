import Lean
open Lean Parser

/-! `categoryParserFnRef` and `categoryParserFnExtension` (Parser/Basic.lean:1767-1769), whose
initFns batch 28 ports, against Lean: category parsers run through the extension's state
(`categoryParser` reads `categoryParserFnExtension.getState env`), for terms, commands, tactics
and an unknown category. -/

#eval show CoreM Unit from do
  let env ← getEnv
  for (cat, s) in [(`term, "1 + f x"), (`command, "#check Nat"), (`tactic, "simp [foo]"),
      (`term, "fun x => x +"), (`nosuchcat, "x")] do
    match runParserCategory env cat s with
    | .ok stx => IO.println s!"{cat}: {stx}"
    | .error e => IO.println s!"{cat}: error {e}"
