import Lean
/-!
spec 002 FR43: the symbols in C that names get, and the names that symbols are read back to, against Lean. Every name of
up to three parts from those that the rules are about: escapes and what only looks like one, runs of `_`, digits, NUL,
characters of each width, numbers past 64 bits. No two of them have one symbol. Then text that is no name's symbol, what
stands before a package's symbols and a module's initializers, and all of Lean's own constants.
-/
open Lean

def parts : List (Name → Name) :=
  (["", "_", "__", "a", "a_", "_a", "0", "00", "1", "1a", "x", "x0", "x00", "x00_", "_x00", "xg0", "X00", "u0000",
    "U00000000", "\x00", ".", "«»", "a b", "é", "∀", "𝒜"].map fun s p => .str p s) ++
  ([0, 1, 10, 2 ^ 63, 2 ^ 64, 2 ^ 128 + 1].map fun i p => .num p i)

def names : Nat → List Name
  | 0 => [.anonymous]
  | n + 1 => (names n).flatMap fun p => parts.map (· p)

/-- The symbol of `n`, once it was read back. -/
def symbol (n : Name) : IO String := do
  let s := n.mangle ""
  unless Name.demangle? s == some n && Name.demangle s == n do
    throw <| .userError s!"{s} is read as {repr (Name.demangle s)}, not {repr n}"
  return s

#eval show IO Unit from do
  for n in names 1 ++ names 2 do
    IO.println s!"{repr n}: {← symbol n}, {mkMangledBoxedName (n.mangle)}"
  let mut (all, sum) := (({} : Std.HashSet String), (0 : UInt64))
  for n in names 1 ++ names 2 ++ names 3 do
    let s ← symbol n
    (all, sum) := (all.insert s, sum + hash s)
  IO.println s!"{all.size} symbols of {(names 1 ++ names 2 ++ names 3).length} names: {sum}"

#eval ["", "007", "1_007_", "012_", "a_xzz", "_ud800", "_U00110000", "_xAB", "a.b", "0", "a_0", "a_00", "é_", "_", "a_",
  "99999999999999999999999_", "_x4", "a__b_", "a_0_", "a_0__b"].map fun s => (Name.demangle s, Name.demangle? s)

#eval [none, some "", some "a", some "a-b_c", some "mathlib4", some "é"].map fun p =>
  (mkPackageSymbolPrefix p, mkModuleInitializationStem `Lean.Meta.«a_b» p,
    [IRPhases.runtime, .comptime, .all].map (mkModuleInitializationFunctionName `Init.Data.«x.y» p ·))

run_meta do
  let mut (count, sum) := (0, (0 : UInt64))
  for (n, _) in (← getEnv).constants.map₁.toArray do
    (count, sum) := (count + 1, sum + hash (← symbol n))
  logInfo m!"{count} constants: {sum}"
