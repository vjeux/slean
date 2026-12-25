-- min-lean: 4.37.0 the Markdown parser came with 4.37
module
import all Lean.Data.Markdown.Parser.Inline
import all Lean.Data.Markdown.InlineSource
import all Lean.Data.Markdown.InlineCursor
import all Lean.Data.Markdown.Lines
import all Lean.Data.Markdown.Inline
public meta import Lean
/-!
The inline parser of 4.37.0's Markdown keeps what it hasn't read yet as a cursor, and a cursor has the lines that it's in with it. The parser's context
has those lines, too. The parser gives both the same ones; a program that puts a state together itself needn't. Then a step on from the cursor goes by the
cursor's lines: over the end of its line, and to the start of its next one. What begins behind a finished link is a cursor into the context's lines. And
a link's label has the lines of the cursor that it was read from.
(specs/002-port-structure/spec.md, FR36)
-/
open Lean Lean.Markdown

def text : String.Slice := "a]\n [b](u) `c` &amp; <i> *d*\n]".toSlice
def place (n : Nat) : text.Pos := Id.run do
  let mut p := text.startPos
  for _ in [0:n] do if h : p = text.endPos then break else p := p.next h
  return p
def part (a b : Nat) : text.Subslice := subsliceClamped (place a) (place b)

/-- the text as one line, and as three -/
def one : InlineSource text := .ofLines (.singleton (part 0 100))
def three : InlineSource text := .ofLines (((Lines.singleton (part 0 2)).push (part 3 29)).push (part 30 31))

/-- the cursor at the place `n` of `own`, a context with `other` -/
def state (own : InlineSource text) (n : Nat) : InlineTokenizerState text :=
  { out := #[], rest := own.cursor (place n) own.stopPos, textStart := place n, prevChar := ' ' }
def context (other : InlineSource text) : InlineContext text := { refs := {}, src := other, extensions := {} }

def byCode : Nat := (closeBracket (part 1 2) (context one) (state three 2)).2.rest.startPos.offset.byteIdx
def byDefinition : Nat := (state three 2).rest.drop1.startPos.offset.byteIdx
theorem same : byCode = byDefinition := rfl
theorem other : ¬ byCode = byDefinition := by native_decide
theorem boom : False := other same
#print axioms boom

/-- a token: what kind it is, where it begins, and its length or its end -/
def shown : InlineTok text → List Nat
  | .inline (.text t) => [0, t.startInclusive.offset.byteIdx, t.endExclusive.offset.byteIdx]
  | .inline (.softBreak t) => [1, t.startInclusive.offset.byteIdx, t.endExclusive.offset.byteIdx]
  | .inline (.code a c b) => [2, a.startInclusive.offset.byteIdx, c.lines.toArray.size, b.endExclusive.offset.byteIdx]
  | .inline (.html l) => [3] ++ l.toArray.toList.map (·.endExclusive.offset.byteIdx)
  | .inline (.entity r _) => [4, r.startInclusive.offset.byteIdx, r.endExclusive.offset.byteIdx]
  | .inline (.link a ..) => [5, a.startInclusive.offset.byteIdx]
  | .inline _ => [6]
  | .delim d => [7, d.startPos.offset.byteIdx, d.origLen]
/-- where a state stands: its tokens, its cursor, the lines that the cursor is in, the text not yet given out -/
def stands (st : InlineTokenizerState text) : List (List Nat) × List Nat × List Nat × Char :=
  (st.out.toList.map shown, [st.rest.startPos.offset.byteIdx, st.rest.line, st.rest.stopPos.offset.byteIdx, st.textStart.offset.byteIdx, st.brackets.size],
    st.rest.source.lines.toList.map (·.startInclusive.offset.byteIdx), st.prevChar)
def bracket (n : Nat) : BracketOpener text := { tokIdx := 0, bang? := none, openBracket := part n (n + 1), active := n != 0 }
-- at every place of the text: a `]` without a `[` before it, with one that no longer counts, and with one that makes a link; then all that follows
#eval (List.range 32).map fun n => stands (closeBracket (part n (n + 1)) (context one) (state three n)).2
#eval (List.range 32).map fun n => stands (closeBracket (part 6 7) (context one) { state three n with brackets := #[bracket 0] }).2
#eval (List.range 32).map fun n => stands (closeBracket (part 6 7) (context one) { state three n with brackets := #[bracket 4] }).2
#eval (List.range 32).map fun n => stands (tokenizeInlines (context one) (state three n)).2
#eval (List.range 32).map fun n => stands (tokenizeInlines (context three) (state one n)).2
#eval (List.range 32).map fun n => stands (tokenizeInlines (context three) (state three n)).2
#eval (List.range 32).map fun n => (tokenizeInlines (context one) (state three n)).1.toList.map shown

-- a label behind a link's text, `[x][a b]` or `[x][]`, read from each place of a text by a cursor into other lines than the context's
section
def text' : String.Slice := "[x][a\n b] [x][\n]".toSlice
def place' (n : Nat) : text'.Pos := Id.run do
  let mut p := text'.startPos
  for _ in [0:n] do if h : p = text'.endPos then break else p := p.next h
  return p
def part' (a b : Nat) : text'.Subslice := subsliceClamped (place' a) (place' b)
def one' : InlineSource text' := .ofLines (.singleton (part' 0 100))
def three' : InlineSource text' := .ofLines (((Lines.singleton (part' 0 5)).push (part' 6 14)).push (part' 15 16))
def table (l : List String) : RefTable text' := .ofList (l.map fun s => (LinkLabel.ofString s, RefTarget.external { destination := s }))
/-- how the link ends, and where its label's lines begin -/
def ends (own other : InlineSource text') (n : Nat) : List Nat :=
  let begin (l : Lines text') := l.toArray.toList.map (·.startInclusive.offset.byteIdx)
  match (parseLinkSuffix?.referenceForm (part' 0 1) (part' 2 3) (place' 3) (own.cursor (place' n) (place' 16))).run { refs := table ["x", "a b", "a"], src := other, extensions := {} } with
  | none => []
  | some (.reference _ l (.full ..), p) => [1, p.offset.byteIdx] ++ begin l
  | some (.reference _ l (.collapsed ..), p) => [2, p.offset.byteIdx] ++ begin l
  | some (.reference _ l .shortcut, p) => [3, p.offset.byteIdx] ++ begin l
  | some (.inline .., p) => [4, p.offset.byteIdx]
#eval (List.range 17).map (ends three' one')
#eval (List.range 17).map (ends one' three')
#eval (List.range 17).map (ends three' three')
end
