-- min-lean: 4.37.0 (which has these functions)
module
import all Lean.Data.Markdown.Parser.Emphasis
import all Lean.Data.Markdown.Parser.Inline
import all Lean.Data.Markdown.Parser.BlockZipper
import all Lean.Data.Markdown.Parser.Block
import all Lean.Data.Markdown.InlineSource
import all Lean.Data.Markdown.InlineCursor
import all Lean.Data.UnionFind
import all Lean.Meta.Match.MatchEqs
import all Lean.Meta.DiscrTree.Basic
import Lean

/-! spec 002 FR35: what's new in Lean 4.37 and takes numbers: the states of the Markdown parser and the union-find with one of any
size at each place that has one (lengths, indices, counters, columns, parents), private functions included, the variables of a
matcher's equations, a path's place in a discrimination tree and the ends of an identifier's text. Only what the parser itself makes
is as long as its text. -/

open Lean Markdown

def text : String.Slice := "a*b**_c_ $x$ d\ne".toSlice

/-- Numbers around every size that a machine word has. -/
def numbers : List Nat := [0, 1, 2, 3, 4, 2^63 - 1, 2^63, 2^63 + 1, 2^64 - 1, 2^64, 2^64 + 1, 2^64 + 2, 2^70 + 1]

def at' (n : Nat) : text.Pos := text.startPos.nextn n
def sub (a b : Nat) : text.Subslice := subsliceClamped (at' a) (at' b)
def sq (n : Nat) (ch : Char := '*') (o c : Bool := true) : DelimSequence text := { startPos := at' 1, ch, origLen := n, canOpen := o, canClose := c }

def posS (p : text.Pos) : String := toString p.offset.byteIdx
def subS (r : text.Subslice) : String := s!"[{r.startInclusive.offset.byteIdx},{r.endExclusive.offset.byteIdx})"
partial def inlS : Inline text → String
  | .text r => "t" ++ subS r
  | .bold a c b => s!"b{subS a}{(c.map inlS).toList}{subS b}"
  | .italic a c b => s!"i{subS a}{(c.map inlS).toList}{subS b}"
  | .math a c b d => s!"m{subS a}{(c.lines.toArray.map subS).toList}{subS b}{d}"
  | i => "o" ++ subS i.extent
def frameS (f : OpenerFrame text) : String := s!"({f.ch} {posS f.startPos} {f.origLen} {f.remaining} {f.canClose} {f.outIdx})"
def stateS (st : DelimiterMatchState text) : String :=
  s!"{(st.delimiters.map frameS).toList} {(st.output.map inlS).toList} {(st.mathOpeners.map fun (p, n, i) => (posS p, n, i)).toList} {st.openersBottom.toArray.toList}"

/-- A state in which `n` stands at each place that a number has. -/
def states (n : Nat) : List (DelimiterMatchState text) :=
  let out : Array (Inline text) := #[.text (sub 0 1), .text (sub 1 2), .text (sub 2 3)]
  let frame (l r i : Nat) : OpenerFrame text := { ch := '*', startPos := at' 1, origLen := l, remaining := r, canClose := true, outIdx := i }
  let bottoms : Vector Nat 12 := .replicate 12 0
  [{ delimiters := #[frame n 1 1], output := out, mathOpeners := #[], openersBottom := bottoms },
   { delimiters := #[frame 1 n 1], output := out, mathOpeners := #[], openersBottom := bottoms },
   { delimiters := #[frame 1 1 n], output := out, mathOpeners := #[(at' 9, 1, n), (at' 9, 1, 0)], openersBottom := bottoms },
   { delimiters := #[frame 1 1 1, frame 2 2 n], output := out, mathOpeners := #[(at' 9, n, 1)], openersBottom := bottoms },
   { delimiters := #[frame 1 1 1], output := out, mathOpeners := #[], openersBottom := .replicate 12 n },
   { delimiters := #[frame 1 1 1, frame 4 4 2], output := out, mathOpeners := #[(at' 9, 1, n)], openersBottom := bottoms.set 3 n }]

def ctx : InlineContext text := { refs := {}, src := .ofLines (.singleton (sub 0 20)), extensions := { latexMath := true } }

def emphasis : List String := numbers.flatMap fun n =>
  let run {α} (m : DelimM text α) := (states n).map fun st => stateS (m.run ctx |>.run st).2
  [s!"{n}: {[true, false].flatMap fun o => ['*', '_', '$'].map fun c => bottomKey (sq n c o)} {subS (delimiterSubslice (at' 1) n)}"]
  ++ run (openDelimiter '_' (at' 5) n 1 true) ++ run (openDelimiter '_' (at' 5) 1 n false)
  ++ (if n == 0 then [] else run (closeMatched 1 (sub 1 2) (sub 3 4)) ++ run (closeMatched 2 (sub 1 2) (sub 3 4)) ++ run (closeMatched n (sub 1 2) (sub 3 4)))
  ++ run abandonOpener ++ run (emit (.text (sub 1 4)))
  ++ (if n > 2^62 then [] else run (processDelimSequence (sq n)))
  ++ run (processDelimSequence (sq n (c := false))) ++ run (processDelimSequence (sq n (o := false) (c := false)))
  ++ run (processMathSequence (sq n '$')) ++ run (processMathSequence (sq n '$' (c := false))) ++ run (processMathSequence (sq 1 '$'))
  ++ (states n).flatMap fun st => numbers.map fun b => s!"{findMatchingOpener st.delimiters (sq n) b} {findMatchingOpener st.delimiters (sq b) 0} {findMatchingOpener st.delimiters (sq n (o := false)) b}"

/-- The tokenizer's state with an opener whose text token is said to be the `n`th. -/
def tokens : List String := numbers.flatMap fun n => [true, false].flatMap fun image =>
  let text' : String.Slice := "ab![c](d) e]".toSlice
  let at'' (k : Nat) := text'.startPos.nextn k
  let r (a b : Nat) := subsliceClamped (at'' a) (at'' b)
  let src : InlineSource text' := .ofLines (.singleton (r 0 12))
  let opener : BracketOpener text' := { tokIdx := n, bang? := if image then some (r 2 3) else none, openBracket := r 3 4 }
  let st : InlineTokenizerState text' :=
    { InlineTokenizerState.init src with
      out := #[.inline (.text (r 0 1)), .inline (.text (r 1 2)), .inline (.text (r 2 4)), .inline (.text (r 4 5))], rest := src.cursor (at'' 5) (at'' 12), textStart := at'' 5
      brackets := #[{ opener with bang? := none }, opener] }
  let (_, st) := closeBracket (r 5 6) |>.run { refs := {}, src, extensions := {} } |>.run st
  let show' (i : Inline text') : String := match i with
    | .text r => s!"t[{r.startInclusive.offset.byteIdx},{r.endExclusive.offset.byteIdx})" | .link _ c .. => s!"link {c.size}" | .image _ _ c .. => s!"image {c.size}" | _ => "other"
  [s!"{n} {image}: {st.out.map fun t => match t with | .inline i => show' i | .delim _ => "delim"} {st.brackets.map fun b => (b.tokIdx, b.active)} {st.textStart.offset.byteIdx}",
   s!"{(closeBracket.deactivateFrom st.brackets 0 (Nat.zero_le _)).map fun b => (b.tokIdx, b.active)} {(closeBracket.deactivateBelow #[opener, { opener with bang? := none }] true).map fun b => (b.tokIdx, b.active)}"]

/-- The open blocks with a blank line's list at `n`, a content column of `n`, and markers of a container `n`. -/
def zippers : List String := numbers.flatMap fun n =>
  let m := sub 0 1
  let item (c : Nat) : ZipperFrame text := { container := .listItem { kind := .ordered n .dot } m ⟨c⟩ }
  let z (f : Nat) : BlockZipper text := { spine := #[item n, { container := .blockquote #[m] }, item 2], blankLineFloor? := some f }
  let say (z : BlockZipper text) : String := s!"{z.spine.map fun f => match f.container with | .blockquote ms => s!"quote {ms.size}" | .listItem l _ c => s!"item {repr l.kind} {l.loose} {c.count}"} {z.blankLineFloor?} {z.listLikeFloor}"
  let cur (c : Nat) : Cursor text := { pos := at' 8, stop := at' 14, col := ⟨c⟩ }
  let curS (c : Cursor text) : String := s!"({posS c.pos} {c.col.count} {c.partialTab})"
  let (a, k) := countIndentCols (cur n)
  let (b, l) := consumeIndentCapped (cur n) ⟨n⟩
  [say (z n |>.markLooseAbove n), say (z n).startBlock, say (z n |>.pushBlockquoteMarker n m), say (z n).closeContainer, say (z n |>.openItem (.ordered n .dot) m ⟨n⟩),
   s!"{curS a} {k.count} {curS b} {l.count} {curS (cur n).next} {curS (cur n |>.intoTab ⟨n⟩)} {(cur n).verbatimLine.leadingSpaces} {({ cur n with partialTab := true }).verbatimLine.leadingSpaces} {(Columns.mk n).tab.count} {(Columns.mk n).tabWidth.count}",
   s!"{subS (dropIndent (sub 8 14) n)} {(({ after := cur n, indent := ⟨n⟩ } : IndentedLine text) |> parseListMarker? |>.map (·.contentColumn.count))} {parseFenceClose? { after := cur 0, indent := ⟨0⟩ } { fenceChar := .tilde, fenceLen := n, openIndent := ⟨n⟩, infoString? := none } |>.map subS}"]

/-- Classes whose nodes hold `n` as parent, as rank and as the next member. -/
def classes : List String := numbers.flatMap fun n =>
  let uf (p r x : Nat) : UnionFind := ⟨#[⟨0, r, x⟩, ⟨p, 0, 1⟩, ⟨1, 0, 2⟩, ⟨3, 2, 3⟩]⟩
  let say (u : UnionFind) : String := s!"{u.arr.map fun n => (n.parent, n.rank, n.next)}"
  let all (u : UnionFind) : List String :=
    let (v, r) := u.find! 2
    let (w, b) := u.checkEquiv! 2 3
    [s!"{say v} {r} {say w} {b} {say (u.union! 0 3)} {say (u.union! 3 0)} {say (u.union! 2 1)} {u.root! 2} {u.next 0} {(u.push).2} {say (u.push).1}"]
  all (uf 0 n 0) ++ all (uf 0 0 n) ++ (if n == 1 || n == 3 then all (uf n 0 0) else []) ++ [toString ((uf 0 0 n).iterClass 1).toList]

/-- Whether terms have a loose variable below `n`. -/
def variables : List String := numbers.map fun n =>
  toString <| [.bvar 0, .bvar 3, .lam `x (.bvar 0) (.bvar 1) .default, .lam `x (.sort .zero) (.bvar 0) .default, .forallE `x (.sort .zero) (.lam `y (.sort .zero) (.bvar 5) .default) .default,
    .app (.bvar 7) (.bvar 2), .letE `x (.bvar 1) (.bvar 2) (.bvar 0) false, .proj `S 0 (.bvar 4), .mdata {} (.bvar 1)].map (Meta.Match.hasLooseBVarLt · n)

/-- The place that a node for the rest of a path keeps. -/
def paths : List String := numbers.map fun n =>
  match Meta.DiscrTree.createNodes #[.star] 1 n with | .suffix ks i v => s!"{ks.size} {i} {v}" | _ => "no path"

/-- Whether an identifier whose text ends at `n` of "a@b" loses its macro scopes, alone and in a node. -/
def identifiers : List String := numbers.flatMap fun n => numbers.map fun b =>
  let s : Syntax := .ident .none ⟨"a@b", ⟨b⟩, ⟨n⟩⟩ (addMacroScope `M `a 3) []
  let erased : Syntax → Bool | .ident _ _ n _ => n == `a | _ => false
  s!"{b} {n} {erased s.eraseQuoteMacroScopes} {(Syntax.node .none `k #[s, s]).eraseQuoteMacroScopes.getArgs.map erased}"

/-- A block's kind, extent and text, to `fuel` levels. -/
def texts {s : String.Slice} (b : Block s) (fuel : Nat) : String :=
  let r := match b.extent? with | some r => s!"[{r.startInclusive.offset.byteIdx},{r.endExclusive.offset.byteIdx})" | none => "-"
  match fuel, b with
  | _, .paragraph c => s!"p{r}{Inline.plainText c}{c.size}"
  | n + 1, .blockquote _ cs => s!"q{r}{(cs.map (texts · n)).toList}"
  | n + 1, .list k t cs => s!"l{r}{repr k}{t}{(cs.map (texts · n)).toList}"
  | n + 1, .listItem _ cs => s!"i{r}{(cs.map (texts · n)).toList}"
  | _, _ => s!"o{r}"

/-- What the parser says of texts whose runs of `*`, `_`, `$`, `` ` `` and `[` have many lengths. -/
def documents : List String := [1, 2, 3, 4, 5, 7, 30].flatMap fun k => ["*", "_", "$", "`", "[", "~~", "*_"].flatMap fun c =>
  let run := "".append (String.join (List.replicate k c))
  ["a" ++ run ++ "b" ++ run ++ " c", run ++ "a* " ++ run ++ " b" ++ run, "> " ++ run ++ "x" ++ run ++ "](y)\n> - 1. " ++ run].map fun d =>
    let doc := parseDocument d.toSlice (extensions := { latexMath := true })
    s!"{(doc.map (texts · 9)).toList}"

public def main : IO Unit := do
  for l in emphasis ++ tokens ++ zippers ++ classes ++ variables ++ paths ++ identifiers ++ documents do IO.println l

#eval main
