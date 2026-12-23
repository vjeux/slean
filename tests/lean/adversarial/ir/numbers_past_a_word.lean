-- min-lean: 4.34.0 (stock Lean v4.33.1 frees a string that the module still holds, and ends with a segmentation fault every other time)
/-
Numbers past a machine word where slean's own code takes them: the formatter's widths, columns and
indentations, the positions of substrings and of the literal decoders. (Exponents: `powers_past_a_word`.)
Each is a `Nat` or an `Int` of any size in Lean, and a number cut to 64 bits is another number: `native_decide` then
proves what the kernel refutes.
-/
open Std Format

/-- `f` of the numbers around the edges of words. -/
def edges [Repr α] (what : String) (f : Nat → α) : IO Unit := do
  let es := [31, 32, 63, 64, 65, 128].flatMap fun e => [2 ^ e - 1, 2 ^ e, 2 ^ e + 1]
  IO.println s!"{what}: {repr (es.map f)}"

def ab (sep : Format := line) : Format := text "a" ++ sep ++ text "b"

-- An indentation that leaves the word and comes back.
def there (e : Nat) (back : Int) (f : Format) : Format := nest e (nest (back - e) f)
def fromBelow (e : Nat) (back : Int) (f : Format) : Format := nest (-e) (nest (back + e) f)

def indentations : IO Unit := do
  edges "there and back" fun e => (there e 2 ab).pretty
  edges "from below" fun e => (fromBelow e 3 ab).pretty
  edges "align" fun e => (there e 4 (ab (align true))).pretty
  edges "the starting indentation" fun e => (nest (4 - e) ab).pretty (indent := e)
  edges "a line break in a group" fun e => (group (there e 2 (ab ++ text "\nc" ++ line ++ text "d"))).pretty
  edges "fill" fun e =>
    (fill (there e 2 (ab ++ line ++ text "cc" ++ align false ++ text "d"))).pretty (width := 4)

-- A width and a column past the word, their difference small: the group fits, or not by one column.
def columns : IO Unit := do
  edges "fits" fun e => (group ab).pretty (width := e + 3) (column := e)
  edges "by one not" fun e => (group ab).pretty (width := e + 2) (column := e)
  edges "no column left" fun e => (group (text "aa" ++ line ++ text "b")).pretty (width := e) (column := e)
  edges "fill" fun e =>
    (fill (ab ++ line ++ text "cc" ++ line ++ text "ddd")).pretty (width := e + 6) (column := e)
  edges "the width alone" fun e => (group ab).pretty (width := e)
  edges "align" fun e => (group (ab (align true))).pretty (width := e + 1) (column := e)

-- The same through a monad of the caller's, whose column is any number it likes.
structure Out where
  out : String := ""
  column : Nat := 0
instance : MonadPrettyFormat (StateM Out) where
  pushOutput s := modify fun o => { o with out := o.out ++ s, column := o.column + s.length }
  pushNewline n := modify fun o => { o with out := s!"{o.out}\n<{n}>", column := n }
  currColumn := return (← get).column
  startTag t := modify fun o => { o with out := s!"{o.out}[{t}:{o.column}|" }
  endTags n := modify fun o => { o with out := o.out ++ "".pushn ']' n }
def inOut (f : Format) (w : Nat := 80) (indent : Nat := 0) (column : Nat := 0) : String :=
  ((prettyM f w indent : StateM Out Unit).run { column }).2.out

def inAMonad : IO Unit := do
  edges "there and back" fun e => inOut (there e 2 ab)
  edges "there" fun e => inOut (nest e ab)
  edges "below" fun e => inOut (nest (-e) ab)
  edges "fits" fun e => inOut (group (nest e ab)) (w := e + 3) (column := e)
  edges "by one not" fun e => inOut (group (nest e (ab ++ line ++ text "c"))) (w := e + 4) (column := e)
  edges "fill" fun e => inOut (fill (tag 7 ab ++ line ++ tag 8 (text "cc"))) (w := e + 6) (column := e)
  edges "a line break" fun e => inOut (nest e (text "x\ny" ++ line ++ text "z")) (indent := e)
  edges "align" fun e => inOut (nest (e + 3) (ab (align true))) (column := e)

-- What the kernel says of `pretty` and what its compiled code says are one.
def F : Format := nest 18446744073709551616 (nest (-18446744073709551614) ab)
theorem compiled : F.pretty = "a\n  b" := by native_decide
theorem unfolded : F.pretty = "a\n  b" := by unfold Format.pretty; native_decide

-- Substrings and name literals whose positions are past the word, or past the string.
def sub (s : String) (b e : Nat) : Substring.Raw := ⟨s, ⟨b⟩, ⟨e⟩⟩
def places (s : Substring.Raw) := (s.startPos.byteIdx, s.stopPos.byteIdx)
def quoted (s : Substring.Raw) : Option String :=
  (((Lean.quote s : Lean.Term).raw.getArg 1).getArg 0).isStrLit?

def substrings : IO Unit := do
  edges "components" fun e => (Lean.Syntax.splitNameLit (sub "abc" e (e + 5))).map places
  edges "name" fun e => (sub "abc" e (e + 5)).toName
  edges "empty" fun e => (sub "abc" e e).toName
  edges "backwards" fun e => (sub "abc" (e + 1) e).toName
  edges "repr from past the end" fun e => toString (repr (sub "abcdef" e 3))
  edges "repr to past the end" fun e => toString (repr (sub "abcdef" 2 e))
  edges "repr of syntax from past the end" fun e =>
    toString (repr (Lean.Syntax.ident (.original (sub "abcdef" e 3) ⟨1⟩ (sub "abcdef" 2 e) ⟨2⟩) (sub "abcdef" e 9) `x []))
  edges "quote from past the end" fun e => quoted (sub "abcdef" e 3)
  edges "quote to past the end" fun e => quoted (sub "abcdef" 2 e)
  IO.println <| repr <| [sub "a.b.«c d»" 0 10, sub "a.b" 1 3, sub "xa.b" 1 4, sub "a.1.b" 0 5,
    sub "a..b" 0 4, sub "é.b" 0 4].map (·.toName)
  IO.println <| repr <|
    ["a.b.c", "a.«b.c»", "«a»", "«a", "a.12", "", ".a", "a.", "é.ß"].map (·.toName)

-- The literal decoders, started past the string.
def decoders : IO Unit := do
  edges "quoted character" fun e => Lean.Syntax.decodeQuotedChar "abc" ⟨e⟩ |>.map fun (c, i) => (c, i.byteIdx)
  edges "string gap" fun e => Lean.Syntax.decodeStringGap "abc" ⟨e⟩ |>.map (·.byteIdx)
  edges "string literal" fun e => Lean.Syntax.decodeStrLitAux "abc" ⟨e⟩ "x"
  IO.println <| repr <| (List.range 8).map fun i =>
    Lean.Syntax.decodeQuotedChar "\\x41\\nz" ⟨i⟩ |>.map fun (c, i) => (c, i.byteIdx)
  IO.println <| repr <| (List.range 6).map fun i =>
    Lean.Syntax.decodeStringGap "a \n b" ⟨i⟩ |>.map (·.byteIdx)
  IO.println <| repr <| (List.range 6).map fun i => Lean.Syntax.decodeStrLitAux "\"ab\"c" ⟨i⟩ ""

def main : IO Unit := do
  indentations
  columns
  inAMonad
  substrings
  decoders

#eval main
