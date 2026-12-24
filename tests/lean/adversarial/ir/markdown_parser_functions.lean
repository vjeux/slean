-- min-lean: 4.37.0 (whose Markdown parser this is)
module
import all Lean.Data.Markdown.Parser.Emphasis
import all Lean.Data.Markdown.Parser.Inline
import all Lean.Data.Markdown.Parser.BlockZipper
import all Lean.Data.Markdown.Parser.Block
import all Lean.Data.Markdown.Parser.LinkSyntax
import all Lean.Data.Markdown.Parser.RefDef
import all Lean.Data.Markdown.Parser.Html
import all Lean.Data.Markdown.InlineSource
import all Lean.Data.Markdown.InlineCursor
import all Lean.Data.Markdown.Lines
import all Lean.Data.Markdown.Text
import all Lean.Data.Markdown.Inline
import all Lean.Data.Markdown.Block
import Lean

/-! spec 002 FR35: the functions of the Markdown parser one by one, private ones included, at every position of texts that have
their syntax whole, cut short and with characters of several bytes. -/

open Lean Markdown

def posS {s : String.Slice} (p : s.Pos) : String := toString p.offset.byteIdx
def subS {s : String.Slice} (r : s.Subslice) : String := s!"[{posS r.startInclusive},{posS r.endExclusive})"
def linesS {s : String.Slice} (l : Lines s) : String := toString (l.toArray.map subS).toList
def curS {s : String.Slice} (c : InlineCursor s) : String := s!"({c.line} {posS c.startPos} {posS c.stopPos})"
def srcS {s : String.Slice} (c : InlineSource s) : String := toString (c.lines.map subS).toList
def titleS {s : String.Slice} (t : LinkTitle s) : String := s!"{subS t.opener}{linesS t.content}{subS t.closer}{repr t.text}"
def destS {s : String.Slice} (d : LinkDestination s) : String := s!"{d.angles?.map fun (a, b) => (subS a, subS b)}{subS d.url}{repr d.text}"
def defS {s : String.Slice} (d : RefDef s) : String := s!"{subS d.openBracket}{linesS d.label}{subS d.closeBracket}{subS d.colon}{destS d.destination}{d.title?.map titleS}"
def refS {s : String.Slice} : RefTarget s → String
  | .inDocument d => s!"in {defS d}"
  | .external e => s!"ex {repr e.destination}{repr e.title?}"
def targetS {s : String.Slice} : LinkTarget s → String
  | .inline a d b t => s!"inline {subS a}{destS d}{subS b}{t.map titleS}"
  | .reference r l _ => s!"ref {refS r}{linesS l}"
partial def inlS {s : String.Slice} : Inline s → String
  | .text r => "t" ++ subS r
  | .bold a c b => s!"b{subS a}{(c.map inlS).toList}{subS b}"
  | .italic a c b => s!"i{subS a}{(c.map inlS).toList}{subS b}"
  | .code a c b => s!"c{subS a}{linesS c.lines}{repr c.text}{subS b}"
  | .math a c b d => s!"m{subS a}{linesS c.lines}{repr c.text}{subS b}{d}"
  | .link a c b t => s!"l{subS a}{(c.map inlS).toList}{subS b}{targetS t}"
  | .image x a c b t => s!"g{subS x}{subS a}{(c.map inlS).toList}{subS b}{targetS t}"
  | i => "o" ++ subS i.extent
def pairS {s : String.Slice} (p : Inline s × s.Pos) : String := s!"({inlS p.1} {posS p.2})"
def tokS {s : String.Slice} : InlineTok s → String
  | .inline i => inlS i
  | .delim d => s!"d({d.ch} {posS d.startPos} {d.origLen} {d.canOpen} {d.canClose})"
def lineS {s : String.Slice} (l : VerbatimLine s) : String := s!"{l.leadingSpaces}{subS l.source}{repr l.text}"
partial def rawS {s : String.Slice} : Block.Raw s → String
  | .paragraph c => s!"p{srcS c}"
  | .atxHeading n h c k => s!"h{n}{subS h}{srcS c}{k.map subS}"
  | .setextHeading n c u => s!"s{n}{srcS c}{subS u}"
  | .fencedCode i o k ls => s!"f{repr i.fenceChar}{i.fenceLen} {i.openIndent.count}{i.infoString?.map subS}{subS o}{k.map subS}{(ls.map lineS).toList}"
  | .indentedCode ls => s!"c{(ls.map lineS).toList}"
  | .html ls => s!"w{(ls.map lineS).toList}"
  | .blockquote ms cs => s!"q{(ms.map subS).toList}{(cs.map rawS).toList}"
  | .list k t is => s!"l{repr k}{t}{(is.map rawS).toList}"
  | .listItem m cs => s!"i{subS m}{(cs.map rawS).toList}"
  | .linkRefDef m => s!"d{defS m}"
  | .thematicBreak l => s!"t{subS l}"

def texts : List String := [
  "[a b](<u v> \"t\\\"x\") ![i][r] [r]: /u 't'\n[é\n x]: <a>\n  (p\nq)\n", "&#65;&#x1F600;&amp;&nope;&#0;&#xD800;&#1114112; &#99999999999999999999;",
  "<a b='c' d=\"e\" f=g h>x</a ><!-- c --><?p?><!D x><![CDATA[y]]><br/><x\ny=\n'z'>", "`a`` b``` ``c ` d`` `\n` $x$$y$$ $\\$z$",
  "*a**b***c****__d__é_f_ g_h\n**i\\\n  j", "<https://a.b/c?d> <é@b.c> <m@x-y.z> <a@b> <s:p q>", "[ẞΣÄ  x\ty] [\\]] [a[b]c](d(e)f) [](<>) [x]()",
  "\t- a\n  \t> b\n10) c\n~~~ x\n\ty\n~~~\n# h #\nk\n==\n***\n    z", "[l]:\n/u\n\"t\nu\" v\n[m]: /w \"q\"\n[n]:", "a  \nb\\\nc\t\nd\r\ne\rf"]

/-- Positions around every character of `s`. -/
def at' (s : String.Slice) (n : Nat) : s.Pos := s.startPos.nextn n

def sources (s : String.Slice) : InlineSource s :=
  let n := s.copy.length
  let ls := (splitLines (subsliceClamped (at' s 0) (at' s n)))
  .ofLines (ls.toList.tail.foldl (·.push ·) (.singleton (ls[0]?.getD default)))

def cursors (t : String) : List String :=
  let s := t.toSlice
  let src := sources s
  let ctx : InlineContext s := { refs := {}, src, extensions := { latexMath := true } }
  (List.range (t.length + 2)).flatMap fun i =>
    let p := at' s i
    let cur := src.cursor p src.stopPos
    let short := src.cursor p (at' s (i + 7))
    let one (c : InlineCursor s) : List String :=
      let memo : HtmlScanMemo s := {}
      [s!"{i} {curS c}{c.isEmpty}{c.front?}{repr c.front}{subS c.toSubslice}{c.charSubslice?.map subS}{curS c.drop1}{c.parseLineEnding?.map fun (a, b) => (subS a, curS b)}{(c.parseChar? '[').map fun (a, b) => (subS a, curS b)}{let (a, d) := c.takeSequence 'b'; (curS a, d)}",
       s!"{(parseLinkDestination? c).map fun (d, a) => (destS d, curS a)}{(parseLinkTitle? c).map fun (d, a) => (titleS d, curS a)}{(parseLinkLabel? c).map fun (d, a) => (linesS d, (normalizeLabel d).name, curS a)}{(skipRefDefDestGap c).map curS}{(consumeRefDefLineEnd c).map curS}{(parseRefDefTitle? c).map fun (d, a) => (titleS d, curS a)}",
       s!"{curS (skipTagWhitespace c)}{(startsWithChars c ['-', '-']).map curS}{(advancePast c ['>']).map curS}{(parseAttributeValue? c).map curS}{(parseOpenTag? c).map curS}{(parseClosingTag? c).map curS}{let (r, m) := (advancePastCloser c .comment).run memo; (r.map curS, m.comment?.map posS, (advancePastCloser c .comment |>.run m).1.map curS)}{(parseCompleteTagLine? c).map curS}{let (r, _) := (parseProcessingInstruction? c).run memo; r.map curS}{let (r, _) := (parseMarkupDeclaration? c).run memo; r.map curS}",
       s!"{countSequence c '`' |>.1}{posS (countSequence c '*').2}{(parseCharacterReference? c).map pairS}{(parseAutolinkUri? c).map posS}{(parseAutolinkEmail? c).map posS}{(parseAutolink? c).map pairS}{((parseRawHtml? c).run memo).1.map pairS}{posS (skipInlineWs c)}{(parseInlineLinkTarget? c).map fun (a, t, b) => (destS a, t.map titleS, posS b)}"]
    one cur ++ one short ++
    [s!"{src.lineIndex p}{srcS src}{posS src.startPos}{posS src.stopPos}{(List.range 4).map fun k => linesS (src.linesBetween p (at' s (i + 5 * k)))}{(src.linesBetween p src.stopPos).text "|" |> repr}{(sourceFrom? src p).map srcS}{(parseLinkRefDef? src p).map fun (d, a) => (defS d, posS a)}",
     s!"{((parseCode? cur).run ctx |>.run (.init src)).1.map pairS}{((finalizeTokens).run ctx |>.run { InlineTokenizerState.init src with textStart := p }).1.map tokS}{((processEmphasis ctx #[.delim { startPos := p, ch := '*', origLen := 2, canOpen := true, canClose := false }, .inline (.text (subsliceClamped p (at' s (i + 3)))), .delim { startPos := at' s (i + 3), ch := '*', origLen := 3, canOpen := i % 2 == 0, canClose := true }]).map inlS).toList}"]

def whole (t : String) : List String :=
  let s := t.toSlice
  let src := sources s
  let ls := src.linesBetween src.startPos src.stopPos
  let math := { latexMath := true : Extensions }
  [s!"{((parseInlines {} src math).map inlS).toList}{((parseInlines {} src {}).map inlS).toList}{let (d, r) := extractRefDefs src; (d.map rawS, r.map srcS)}",
   s!"{linesS (ls.push (subsliceClamped (at' s 1) (at' s 3)))}{subS ls.first}{subS ls.last}{subS ls.extent}{ls.copy}{repr (ls.text)}{repr (decodeText t)}{repr (decodeText t.toUpper)}{(normalizeLabel ls).name}{(LinkLabel.ofString t).name}{repr (caseFold ((at' s 3).get?.getD 'x'))}",
   s!"{(parseBlocks s).map rawS}{(parseBlocks s 1).map rawS}{(postProcessRefDefs (parseBlocksRaw s)).map rawS}"]

def options : List String := (["amp", "#65", "#x41", "#X41", "#xG", "#", "#x", "#4294967361", "#18446744073709551681", "#xFFFFFFFFFFFFFFFFFF", "#1114111", "#1114112", "nbsp", "AMP", "ngE", "NotEqualTilde", "", "#6a", "#-1", "#٣"] : List String).map fun r =>
  s!"{r}: {repr (Lean.Html.numericCharacterReference? r)} {repr (Lean.Html.characterReference? r)}"

public def main : IO Unit := do
  for t in texts do for l in cursors t ++ whole t do IO.println l
  for l in options do IO.println l

#eval main
