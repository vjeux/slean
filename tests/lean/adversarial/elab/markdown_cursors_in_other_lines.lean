-- min-lean: 4.37.0 (whose Markdown parser this is)
module
import all Lean.Data.Markdown.Parser.Inline
import all Lean.Data.Markdown.InlineSource
import all Lean.Data.Markdown.InlineCursor
import all Lean.Data.Markdown.Lines
import all Lean.Data.Markdown.Inline
public meta import Lean
open Lean Lean.Markdown
/-! (specs/002-port-structure/spec.md, FR36) Beside `a_cursor_in_another_text_than_its_context.lean` of the soundness corpus: other texts, more shapes, cursors whose line isn't the one they stand in, a stop before the end, and the context's lines beginning later. -/
def texts : List String := ["`a\n` b``c`` <b\nx=1> <!-- a\nb --> &lt;\\\n\\* ![i](u\n) [l][m\n n]", "$a$ $$b\n$$ $$$ *x\n* __y__ \r\n<http://a.b\nc> <a@b.c> &#65;\n", "[[a](b)](c) ![d][e] [f]\n[g] [] [\n] ]]\\\r\n`` ` ``` "]
def digest (t : String) (rest : Nat → Nat → Nat → Nat → Nat → List Nat) : Nat := Id.run do
  let mut h := 7
  let n := t.length
  for a in [0:6] do for b in [0:6] do for c in [0:5] do for l in [0:4] do for e in [0:3] do
    for x in rest a b (c * n / 4) l e do h := (h * 1000003 + x) % 18446744073709551557
  return h
def run (t : String) (shows : Bool) : List Nat := Id.run do
  let s := t.toSlice
  let place (n : Nat) : s.Pos := Id.run do
    let mut p := s.startPos
    for _ in [0:n] do if h : p = s.endPos then break else p := p.next h
    return p
  let part (a b : Nat) : s.Subslice := subsliceClamped (place a) (place b)
  let n := t.length
  -- six ways of lines
  let src (k : Nat) : InlineSource s := match k with
    | 0 => .ofLines (.singleton (part 0 n))
    | 1 => .ofLines ((Lines.singleton (part 0 (n / 2))).push (part (n / 2 + 1) n))
    | 2 => .ofLines (((Lines.singleton (part 0 3)).push (part 5 (n / 3 + 5))).push (part (n / 3 + 6) (n - 1)))
    | 3 => .ofLines (.singleton (part 4 (n - 3)))
    | 4 => .ofLines ((Lines.singleton (part 2 9)).push (part 9 n))
    | _ => .ofLines (((Lines.singleton (part 0 1)).push (part 1 2)).push (part 3 n))
  let mut out := []
  for a in [0:6] do for b in [0:6] do for c in [0:n] do for l in [0:4] do for e in [0:3] do
    if (a + b + c + l + e) % 3 != 0 then continue
    let own := src a
    let cur0 := own.cursor (place c) (if e == 0 then own.stopPos else place (n - e))
    let cur := { cur0 with line := if l == 0 then cur0.line else if l == 3 then 2 ^ 64 + 1 else cur0.line + l }
    let st : InlineTokenizerState s := { out := #[], rest := cur, textStart := place c, prevChar := 'x', brackets := if e == 1 then #[{ tokIdx := 0, bang? := none, openBracket := part 0 1 }] else #[] }
    let ctx : InlineContext s := { refs := .ofList (["a", "f", "m n", "e", "b"].map fun s => (LinkLabel.ofString s, RefTarget.external { destination := s })), src := src b, extensions := { latexMath := (a + c) % 2 == 0 } }
    let (toks, r) := tokenizeInlines ctx st
    let (_, r2) := closeBracket (part c (c + 1)) ctx st
    let f (r : InlineTokenizerState s) := [r.rest.startPos.offset.byteIdx, r.rest.line, r.rest.stopPos.offset.byteIdx, r.textStart.offset.byteIdx, r.brackets.size, r.prevChar.toNat, r.out.size, r.rest.source.lines.size, (r.rest.source.lines[0]?.map (·.startInclusive.offset.byteIdx)).getD 77]
    let g : InlineTok s → Nat
      | .inline (.text t) => 100000 + t.startInclusive.offset.byteIdx * 100 + t.endExclusive.offset.byteIdx
      | .inline (.softBreak t) => 200000 + t.startInclusive.offset.byteIdx * 100 + t.endExclusive.offset.byteIdx
      | .inline (.hardBreak a t) => 300000 + a.startInclusive.offset.byteIdx * 100 + t.endExclusive.offset.byteIdx
      | .inline (.code a c b) => 400000 + a.startInclusive.offset.byteIdx * 100 + b.endExclusive.offset.byteIdx + 10000 * (c.lines.toArray.foldl (fun h l => h * 31 + l.startInclusive.offset.byteIdx + 7 * l.endExclusive.offset.byteIdx) 1)
      | .inline (.html l) => 500000 + l.toArray.foldl (fun h l => h * 31 + l.startInclusive.offset.byteIdx + 7 * l.endExclusive.offset.byteIdx) 1
      | .inline (.entity r _) => 600000 + r.startInclusive.offset.byteIdx * 100 + r.endExclusive.offset.byteIdx
      | .inline (.escape a r) => 700000 + a.startInclusive.offset.byteIdx * 100 + r.endExclusive.offset.byteIdx
      | .inline (.autolink a u b k) => 800000 + a.startInclusive.offset.byteIdx * 100 + b.endExclusive.offset.byteIdx + u.startInclusive.offset.byteIdx + (if k then 10000 else 0)
      | .inline (.link a i b _) => 900000 + a.startInclusive.offset.byteIdx * 100 + b.endExclusive.offset.byteIdx + i.size * 1000
      | .inline (.image a b i c _) => 1000000 + a.startInclusive.offset.byteIdx * 100 + c.endExclusive.offset.byteIdx + i.size * 1000 + b.startInclusive.offset.byteIdx
      | .inline _ => 1100000
      | .delim d => 2000000 + d.startPos.offset.byteIdx * 10 + d.origLen + (if d.canOpen then 10000 else 0) + (if d.canClose then 20000 else 0)
    let line := f r ++ [999] ++ toks.toList.map g ++ [998] ++ f r2
    if shows then out := out ++ line else out := [(line.foldl (fun h x => (h * 1000003 + x) % 18446744073709551557) (out.headD 7))]
  return out
#eval texts.map (run · false)
