import Lean
open Lean

partial def descrToString : ParserDescr → String
  | .const n => s!"(const {n})"
  | .unary n d => s!"(unary {n} {descrToString d})"
  | .binary n d1 d2 => s!"(binary {n} {descrToString d1} {descrToString d2})"
  | .node k p d => s!"(node {k} {p} {descrToString d})"
  | .trailingNode k p lp d => s!"(trailingNode {k} {p} {lp} {descrToString d})"
  | .symbol s => s!"(symbol {repr s})"
  | .nonReservedSymbol s b => s!"(nonReservedSymbol {repr s} {b})"
  | .cat n p => s!"(cat {n} {p})"
  | .parser n => s!"(parser {n})"
  | .nodeWithAntiquot nm k d => s!"(nodeWithAntiquot {repr nm} {k} {descrToString d})"
  | .sepBy p sep psep t => s!"(sepBy {descrToString p} {repr sep} {descrToString psep} {t})"
  | .sepBy1 p sep psep t => s!"(sepBy1 {descrToString p} {repr sep} {descrToString psep} {t})"
  | .unicodeSymbol s a b => s!"(unicodeSymbol {repr s} {repr a} {b})"

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{module := `Lean}] {} (trustLevel := 1024) (loadExts := true)
  let prefixes := args
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!.toString
    unless prefixes.any (fun p => mod.startsWith p) do continue
    match ci.type with
    | .const ``Lean.ParserDescr [] | .const ``Lean.TrailingParserDescr [] =>
      if (IR.findEnvDecl env n).isSome then names := names.push n
    | _ => pure ()
  let sorted := names.qsort (fun a b => a.toString < b.toString)
  for n in sorted do
    match env.evalConst ParserDescr {} n with
    | .ok d => IO.println s!"{n}\t{descrToString d}"
    | .error e => IO.println s!"{n}\tERROR {e}"
