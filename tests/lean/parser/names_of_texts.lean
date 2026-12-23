import Lean
/-! Which name a text is to Lean, and which text a name is: every text of up to four of some pieces, a name literal's parts from each position
of a text to each other one, and every name of up to three of some parts, written and read back. -/
open Lean

/-- A name with each of its parts as it is. -/
def parts : Name → String
  | .anonymous => ""
  | .str p s => s!"{parts p}[{s}]"
  | .num p n => s!"{parts p}#{n}"

/-- What Lean's readers of a name say of `s`. -/
def read (s : String) : List String :=
  [ parts s.toName, parts s.toRawSubstring.toName, toString ((Syntax.decodeNameLit s!"`{s}").map parts),
    toString ((Syntax.splitNameLit s.toRawSubstring).map toString),
    match (fromJson? (.str s) : Except String Name) with | .ok n => parts n | .error e => e ]

#eval for s in ["Nat.add", "«Nat.add»", "Quot.«sound»", "«Quot.sound»", "«Quot.sound».x", "a.1.b", "a.«1».b", "007", "4294967296", "18446744073709551616",
    "«»", "«a«b»", "«a»b", "«a", "a»", "«\x00propext»", "\x00propext", "propext\x00", "x'.y?.z!.ℕ.a₁", "₁", "a._@.b", "«_@».b", "1a", "a b", "a.", ".a", "a..b", "",
    "[anonymous]", "_", "λ", "«λ»", "Lean.term_+_", "Lean.«term_+_»", "a.\n", "«a\nb»", "«a.»", "«.a»", "«a»..b", "«a».«b", "é.é", "«é.é»"] do
  IO.println s!"{repr s}: {read s}"

def pieces : Array String :=
  #["a", "B'", "_", "0", "12", "18446744073709551616", ".", "«", "»", "é", "₁", "λ", "+", "\x00", " ", "𝒜"]

/-- `f` of every text of up to `n` pieces that begins with `s`. -/
partial def texts (n : Nat) (s : String) (f : String → StateM σ Unit) : StateM σ Unit := do
  f s
  if n > 0 then for p in pieces do texts (n - 1) (s ++ p) f

#eval for p in pieces do
  let ((), names, sum) := (texts 3 p fun s => modify fun (k, h) =>
    (if s.toName.isAnonymous then k else k + 1, (read s).foldl (fun h w => mixHash h (hash w)) h)).run (0, 7)
  IO.println s!"{repr p}: {names} names, {sum}"

/-- A name literal's parts and its name, from each position to each other one, those inside of a character and behind the end too. -/
def cuts (s : String) : UInt64 × Nat := Id.run do
  let mut (sum, names) := (7, 0)
  for i in [0:s.utf8ByteSize + 3] do
    for j in [0:s.utf8ByteSize + 3] do
      let part : Substring.Raw := ⟨s, ⟨i⟩, ⟨j⟩⟩
      for w in parts part.toName :: (Syntax.splitNameLit part).map fun p => s!"{p.startPos.byteIdx} {p.stopPos.byteIdx}" do
        sum := mixHash sum (hash w)
      unless part.toName.isAnonymous do names := names + 1
  return (sum, names)

#eval for s in ["«é.𝒜».λ1.a'", "a.12.«».«1»", "ab.«c", "»«.»".append "«a»", "ℕ₁.ℕ₁", "\x00.a\x00", "a.1.b2"] do
  IO.println s!"{repr s}: {cuts s}"

/-- Every name of up to `n` of these parts. -/
def names : Nat → List Name
  | 0 => [.anonymous]
  | n + 1 => .anonymous :: (names n).flatMap fun p =>
    (["a", "a'", "a b", "a.b", "", "«", "»", "1", "λ", "λx", "_@", "_hyg", "é", "\x00", "+"].map fun s => .str p s) ++
      [0, 12, 2 ^ 32, 2 ^ 64].map fun k => .num p k

#eval show IO Unit from do
  let mut (sum, back) := (7, 0)
  let all := names 3
  for n in all do
    let s := n.toString
    if s.toName == n then back := back + 1
    for w in [s, n.toString (escape := false), parts s.toName] do sum := mixHash sum (hash w)
  IO.println s!"{all.length} names, {back} read back, {sum}"
