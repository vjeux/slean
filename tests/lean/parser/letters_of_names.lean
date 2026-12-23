import Lean
/-! Which characters a name may have, for every character that is a letter somewhere: what Lean's functions say, whether a name with it is printed
between `«»`, and whether the parser reads on over it, in a term and in a module's imports. -/
open Lean

def hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

/-- The ranges of the characters up to `last` that `p` holds of. -/
def ranges (p : Char → Bool) (last : Nat := 0x1ffff) : String := Id.run do
  let mut out := #[]
  let mut start : Option Nat := none
  for n in [0:last + 2] do
    let holds := if h : n.toUInt32.isValidChar then n ≤ last && p ⟨n.toUInt32, h⟩ else false
    if holds && start.isNone then start := some n
    if let some first := start then
      if !holds then
        out := out.push s!"{hex first}-{hex (n - 1)}"
        start := none
  return " ".intercalate out.toList

#eval ranges isLetterLike
#eval ranges isSubScriptAlnum
#eval ranges isIdFirst
#eval ranges isIdRest
#eval ranges (isIdFirstAscii ·.toUInt8) 255
#eval ranges (isIdRestAscii ·.toUInt8) 255
#eval ranges fun c => ((Name.mkSimple s!"{c}").toString).front != '«'
#eval ranges fun c => ((Name.mkSimple s!"a{c}").toString).front != '«'

/-- Whether `s` is one identifier as the parser reads it. -/
def reads (env : Environment) (s : String) : Bool :=
  match Parser.runParserCategory env `term s with
  | .ok stx => stx.getId == .mkSimple s
  | .error _ => false

run_cmd
  let env ← getEnv
  logInfo m!"{ranges (fun c => reads env s!"{c}x") 0x2fff}"
  logInfo m!"{ranges (fun c => reads env s!"x{c}y") 0x2fff}"

#eval show IO _ from do
  let mut read := #[]
  for (first, last) in [(33, 0x250), (0x391, 0x400), (0x2080, 0x20a0)] do
    for n in [first:last] do
      let c := Char.ofNat n
      let r ← (parseImports' s!"import x{c}y\n" "f").toBaseIO
      if r.toOption.any (·.imports.any (·.module == .mkSimple s!"x{c}y")) then read := read.push c
  return String.ofList read.toList
