/-
Prints, for each TOML file named on the command line, how Lake's TOML loader
(`Lake.Toml.loadToml`, Lean v4.36.0) treats it: `parse L:C <message>` for a parse
error, `elab L:C <message>` for an elaboration error, or `ok`. A test input for
slean-build's Rust port of Lake's TOML (its golden outputs).
-/
import Lake.Toml
open Lean Parser Lake Toml

def describe (path : String) : IO String := do
  let bytes ← IO.FS.readBinFile path
  let some input := String.fromUTF8? bytes | return "invalid-utf8"
  let input := input.crlfToLf
  let ictx := mkInputContext input path
  let env ← mkEmptyEnvironment
  let s := toml.fn.run ictx { env, options := {} } {} (mkParserState ictx.inputString)
  if let some err := s.errorMsg then
    let p := ictx.fileMap.toPosition s.pos
    return s!"parse {p.line}:{p.column} {err}"
  if !ictx.atEnd s.pos then
    let p := ictx.fileMap.toPosition s.pos
    return s!"parse {p.line}:{p.column} expected end of input"
  match (← (loadToml ictx).toBaseIO) with
  | .ok _ => return "ok"
  | .error log =>
    match log.toList.head? with
    | some m =>
      let s ← m.data.toString
      return s!"elab {m.pos.line}:{m.pos.column} {s}"
    | none => return "elab ?"

def main (args : List String) : IO Unit := do
  for a in args do
    let d ← describe a
    IO.println s!"{a}\t{d.replace "\n" "\\n"}"
