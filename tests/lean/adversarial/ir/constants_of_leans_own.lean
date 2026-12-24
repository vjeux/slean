-- min-lean: 4.35.0 (`builtinLatticeOps` has another name before)
import Lean
/-!
Constants of Lean's own library in a program (spec 035 FR10, FR33). The ones slean's `libleanshared`
doesn't have are computed as the program starts, by code that the link gives it, and read constants of
other modules: `«json{_}»` the syntax `jsonField` of its own, `builtinLatticeOps` eleven of theirs.
In 1.9.0 the program ended with a segmentation fault before `main` ran.
-/
open Lean

/-- The kinds, tokens and other parsers a parser's description names, in their order. -/
partial def named : ParserDescr → List String
  | .const n => [s!"const {n}"]
  | .unary n p => s!"unary {n}" :: named p
  | .binary n p q => s!"binary {n}" :: named p ++ named q
  | .node k prec p => s!"node {k} {prec}" :: named p
  | .trailingNode k prec l p => s!"trailing {k} {prec} {l}" :: named p
  | .symbol s => [s!"symbol {s}"]
  | .nonReservedSymbol s i => [s!"word {s} {i}"]
  | .cat c r => [s!"category {c} {r}"]
  | .parser d => [s!"parser {d}"]
  | .nodeWithAntiquot n k p => s!"node {n} {k}" :: named p
  | .sepBy p s q t => s!"sepBy {s} {t}" :: named p ++ named q
  | .sepBy1 p s q t => s!"sepBy1 {s} {t}" :: named p ++ named q
  | .unicodeSymbol s a t => [s!"symbol {s} {a} {t}"]

def main : IO Unit := do
  IO.println (named Lean.Json.«json{_}»)
  IO.println (named Lean.Json.«json[_]»)
  for op in Lean.Elab.Tactic.VCGen.builtinLatticeOps do
    IO.println s!"{op.head} {op.rewrites} {op.terminal?}"
  -- (the rest of `Lean` is there when it is asked for)
  IO.println s!"{(← getOptionDecls).toList.length} options"

#eval main
