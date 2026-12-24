import Lean
/-! Writes to a file every constant of Lean's library (`c`), and every function that is no constant (`f`), which the
compiler made for another one: a line each, with the parts of its name, the last one first, a number after `#`. -/
open Lean

def parts : Name → List String
  | .str p s => ("\"" ++ s) :: parts p
  | .num p n => s!"#{n}" :: parts p
  | .anonymous => []

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Lean }] {}
  IO.FS.withFile args[0]! .write fun h => do
    let line (kind : String) (n : Name) : IO Unit := h.putStrLn ("\t".intercalate (kind :: parts n))
    for d in env.header.moduleData do
      for n in d.constNames do line "c" n
      for n in d.extraConstNames do unless env.contains n do line "f" n
