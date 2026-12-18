import Lean.Data.Markdown.Parser

/-!
spec 036 FR5: Lean v4.37.0's `Lean.Data.Markdown` block parser, which slean ports to Rust:
`Block`, `Parser.Children`, `Parser.BlockZipper`, `Parser.Block` and `Parser`. Its functions run
through Lean here, on documents with every kind of block, container prefix, tab and line ending,
in slices that do not start at their string's start, and the output is compared with stock Lean's.
-/

open Lean.Markdown

/-! ## Columns, fences and list kinds -/

#eval (List.range 9).map fun n =>
  let c : Columns := ⟨n⟩
  (c.space.count, c.tabWidth.count, c.tab.count, (c + 2).count, (c - 3).count,
    decide (c ≤ 4), decide (c < 4), c == 4, repr c)
#eval (default : Columns).count
#eval ['`', '~', '-', ' '].map fun c => (FenceChar.ofChar? c).map FenceChar.toChar
#eval (repr FenceChar.backtick, repr FenceChar.tilde, FenceChar.backtick == .tilde,
  hash FenceChar.backtick, hash FenceChar.tilde, repr (default : FenceChar))
#eval [BulletKind.star, .hyphen, .plus].map fun k => (repr k, hash k, k == .hyphen)
#eval [OrderedDelim.dot, .rparen].map fun d => (repr d, hash d, d == .dot)

/-- Every list kind of the tests. -/
def kinds : List ListKind :=
  [.bullet .star, .bullet .hyphen, .bullet .plus, .ordered 1 .dot, .ordered 7 .dot,
    .ordered 1 .rparen, .ordered 123456789 .rparen]

#eval kinds.map fun k => (repr k, hash k)
#eval kinds.map fun a => kinds.map fun b => (a.sameKind b, a == b)
#eval Std.Format.pretty (repr (ListKind.ordered 3 .dot)) 10

/-! ## Block structure -/

/-- A subslice as its offsets and its text. -/
def showSub {s : String.Slice} (sl : s.Subslice) : String :=
  s!"{sl.startInclusive.offset.byteIdx}-{sl.endExclusive.offset.byteIdx}{repr sl.copy}"

def showSrc {s : String.Slice} (src : InlineSource s) : String :=
  "|".intercalate (src.lines.toList.map showSub)

def showLine {s : String.Slice} (l : VerbatimLine s) : String :=
  s!"{l.leadingSpaces}+{showSub l.source}={repr l.text}"

/-- A block of the first pass, its every subslice shown. -/
partial def showRaw {s : String.Slice} : Block.Raw s → String
  | .paragraph c => s!"(p {showSrc c})"
  | .atxHeading level hashes c close? => s!"(h{level} {showSub hashes} {showSrc c} {close?.map showSub})"
  | .setextHeading level c underline => s!"(sh{level} {showSrc c} {showSub underline})"
  | .fencedCode info openFence close? lines =>
    s!"(fence {repr info.fenceChar} {info.fenceLen} {info.openIndent.count} \
      {info.infoString?.map showSub} {showSub openFence} {close?.map showSub} \
      {lines.toList.map showLine})"
  | .indentedCode lines => s!"(code {lines.toList.map showLine})"
  | .html lines => s!"(html {lines.toList.map showLine})"
  | .blockquote markers cs => s!"(quote {markers.toList.map showSub} {cs.toList.map showRaw})"
  | .list kind tight items => s!"(list {repr kind} {tight} {items.toList.map showRaw})"
  | .listItem marker cs => s!"(item {showSub marker} {cs.toList.map showRaw})"
  | .linkRefDef m =>
    s!"(def {showSub m.openBracket} {m.label.toArray.toList.map showSub} {showSub m.closeBracket} \
      {showSub m.colon} {m.destination.angles?.map fun (o, c) => (showSub o, showSub c)} \
      {showSub m.destination.url} {m.title?.map fun t => (showSub t.opener, t.text)})"
  | .thematicBreak line => s!"(hr {showSub line})"

/-- `doc` as a slice that starts after its string's start. -/
def slice (doc : String) : String.Slice := ("»x" ++ doc).toSlice.drop 2

/-- The blocks of `doc`, up to `indent` leading spaces of each line skipped. -/
def blocks (doc : String) (indent := 0) : List String :=
  (parseBlocks (slice doc) indent).toList.map showRaw

-- Paragraphs, lazy continuation and line endings.
#eval blocks ""
#eval blocks "\n\n  \n\t\n"
#eval blocks "one\ntwo  \n   three\n\nfour"
#eval blocks "crlf\r\nline\r\rcr\r\n\r\nend\r"
#eval blocks "é 😀 multi\nbyte → ok"
-- ATX headings.
#eval blocks "# one\n## two ##\n###### six\n####### seven\n#nospace\n#\n# #\n### ###\n## a ## b\n# c#\n#\tt\t#\t\n   # three\n    # four"
#eval blocks "# heading #   \n#  \t  spaced  \t  \n## \\#escaped#\n#5 # #\n# é ##"
-- Setext headings, and definitions before an underline.
#eval blocks "Title\n=====\nSub\n---\nmulti\nline\n  ===  \nno\n= =\n\n---\n\nx\n    ==="
#eval blocks "[a]: /u\n===\n\n[b]: /v\ntext\n---\n\n> q\n---\n- i\n==="
-- Thematic breaks.
#eval blocks "***\n- - -\n_ _ _ _\n--\n* * * x\n   ___\n    ***\n*\t*\t*\n-_-\n+++"
#eval blocks "- - - - - - a\n* * *\n- * -\npara\n***\npara\n---"
-- Fenced code.
#eval blocks "```\ncode\n```\n~~~ lean  extra\n  indented\n~~~~\n```  ruby `x`\n```\n````\n```\n````"
#eval blocks "  ```\n code\n   more\n    deep\n  ```\n```\nunterminated\n\n  last"
#eval blocks "``` a\n```  \nb\n~~~\n~~\n```\n~~~\n\t```\n```\t\n\t\tx\n```"
#eval blocks "> ```\n> in quote\nlazy\n- ```\n  item\n  ```"
-- Indented code, blank lines inside and after it, partial tabs.
#eval blocks "    code\n      more\n\n\n    after blank\n\n\npara\n    not code\n\n\tt1\n  \tt2\n \t\tt3"
#eval blocks "- a\n\n      item code\n\n  \tpartial\n>\tquoted tab\n>\t\ttwo tabs"
-- HTML blocks of every kind.
#eval blocks "<script>\nlet x;\n</script>\nafter\n\n<pre a=1>\n\nstill\n</pre>\n<style>x</style>"
#eval blocks "<!-- c\n\nd -->\n<?php\n\n?>\n<!DOCTYPE html>\n<![CDATA[\nx\n]]>\n<!x"
#eval blocks "<div>\nin\n\nout\n<DIV class=\"a\">\n</div>\n<table/>\n<custom-tag a=\"1\" b='2' c=d>\nx\n\n</custom-tag>"
#eval blocks "para\n<div>\npara\n<custom>\n<a href=\"x\">\n\n<a href=\"x\">\n</a>\n<del>\n\n*x*\n\n</del>"
#eval blocks "<textarea>\nx\n</textarea>\n<textareax>\n<!-\n<?x?> y\n</ul\n<!-- -->tail\n  <hr/>\n    <div>"
-- Blockquotes.
#eval blocks "> one\n> two\nlazy\n> > nested\n> > more\n> back\n\n>no space\n>\n> \n> end"
#eval blocks ">\t\tcode\n>  # h\n> - item\n>   cont\n> ```\n> f\n\n> b\n    > c\n   > d"
-- Lists: kinds, tightness, nesting, blank lines.
#eval blocks "- a\n- b\n* c\n+ d\n+ e\n\n1. one\n2. two\n3) three\n10. ten\n1234567890. no\n0. zero"
#eval blocks "- a\n\n- b\n- c\n\n  continued\n- d\n  - nested\n\n  - nested2\n- e"
#eval blocks "-\n  starts blank\n-\n\n  not content\n- \n-   \n1.\n\n2. x"
#eval blocks "para\n- item\npara\n2. no\npara\n1. yes\npara\n-\npara\n- \n\n3. three\n4. four"
#eval blocks "- a\n - b\n  - c\n   - d\n    - e\n\n1.  two spaces\n2.     five spaces\n3.\tx\n-\tt\n- > q\n  > r"
#eval blocks "* a\n\n\n* b\n\n  > quote\n\n  c\n* d\n  ```\n\n  code\n  ```\n* e"
#eval blocks "- a\n  - b\n\n    c\n- d\n\n> - x\n>\n> - y\n\n1. a\n\n   b\n2. c"
-- Link reference definitions.
#eval blocks "[foo]: /url \"title\"\n[Foo]: /other\n[bar]:\n  <a b> 'single'\n[baz]: /u\n(paren)\ntext"
#eval blocks "[a]: /u \"t\" junk\n[b]: <> \n[c]:\n\n/x\n[d] : /y\n[ ]: /z\n[e]: /e\n\"no\nend\""
#eval blocks "> [q]: /q\n> text\n- [i]: /i\n\n  [j]: /j\n[k\nl]: /kl\n[m\n\nn]: /mn"
#eval blocks "[only]: /only\n[defs]: /defs\n\n[x]: /x \"multi\nline title\"\n[y]: /y 'unterminated\nnext"
-- The `indent` argument.
#eval blocks "  two\n   three\n    four\n\t tab\n  - item\n      code" 2
#eval blocks "\t\tdeep\n  # h\n    x" 4

/-! ## Reference tables -/

/-- The entries of `doc`'s reference table, sorted by label, with `ext` as external references. -/
def refs (doc : String) (ext : List (String × ExternalRef)) : List (String × String × Option String) :=
  let s := slice doc
  let table := buildRefTable (parseBlocks s) (Std.HashMap.ofList ext)
  let entries := table.toList.map fun (label, target) => (label.name, target.destination, target.title?)
  entries.toArray.qsort (fun a b => a.1 < b.1) |>.toList

#eval refs "[foo]: /doc \"t\"\n[FOO]: /second\n[bar]: /bar\n> [Quoted  Label]: /q\n- [item]: /i" []
#eval refs "[foo]: /doc\n[bar]: /bar\n[baz]: /baz"
  [("Foo", { destination := "/ext-Foo" }), ("foo", { destination := "/ext-foo", title? := "x" }),
   ("BAR", { destination := "/ext-bar", overrideDocument := true }),
   ("bar", { destination := "/ext-bar2" }), ("  New\tOne ", { destination := "/new" })]
#eval refs "" [("Σ", { destination := "/sigma" }), ("σ", { destination := "/small-sigma" })]

/-! ## Documents -/

/-- A block with its inline content parsed: its kind, extent and plain text. -/
partial def showBlock {s : String.Slice} : Block s → String
  | .paragraph c => s!"(p {(Block.paragraph c).extent?.map showSub} {repr (Inline.plainText c)})"
  | b@(.atxHeading level _ c _) => s!"(h{level} {b.extent?.map showSub} {repr (Inline.plainText c)})"
  | b@(.setextHeading level c _) => s!"(sh{level} {b.extent?.map showSub} {repr (Inline.plainText c)})"
  | b@(.fencedCode ..) => s!"(fence {b.extent?.map showSub})"
  | b@(.indentedCode ..) => s!"(code {b.extent?.map showSub})"
  | b@(.html ..) => s!"(html {b.extent?.map showSub})"
  | b@(.blockquote _ cs) => s!"(quote {b.extent?.map showSub} {cs.toList.map showBlock})"
  | b@(.list _ tight items) => s!"(list {tight} {b.extent?.map showSub} {items.toList.map showBlock})"
  | b@(.listItem _ cs) => s!"(item {b.extent?.map showSub} {cs.toList.map showBlock})"
  | b@(.linkRefDef _) => s!"(def {b.extent?.map showSub})"
  | b@(.thematicBreak _) => s!"(hr {b.extent?.map showSub})"

def document (doc : String) (indent := 0) (extensions : Extensions := {})
    (ext : List (String × ExternalRef) := []) : List String :=
  (parseDocument (slice doc) indent extensions (Std.HashMap.ofList ext)).toList.map showBlock

#eval document "# Title *em*\n\nSome `code` and [link][ref].\n\n[ref]: /u \"t\"\n\nSub\n---"
#eval document "> quote\n> > nested *x*\n\n- a\n- b\n\n  para\n\n1. [ext]\n\n```\ncode\n```\n\n    ind\n\n<div>x</div>\n\n***" (ext := [("Ext", { destination := "/e" })])
#eval document "- \n-\n\n>\n#\n\n``\n``" 0
#eval document "  indented *a*\n   ## h\n  $x$ math" 2 { latexMath := true }

/-! ## Children and the zipper -/

/-- The finished blocks of `c` and its pending list's kind and items. -/
def showChildren {s : String.Slice} (c : Children s) : String :=
  s!"{c.blocks.toList.map showRaw} {c.pendingList?.map fun l => (repr l.kind, l.loose, l.items.size)} {c.isEmpty}"

/-- A slice of three lines for the zipper's blocks. -/
def zs : String.Slice := slice "first\nsecond\nthird"

def sub (a b : Nat) : zs.Subslice := subsliceClamped (zs.pos! ⟨a⟩) (zs.pos! ⟨b⟩)

def openList : OpenList zs := { kind := .bullet .star, items := #[{ marker := sub 0 1, children := #[] }] }

#eval showChildren (Children.empty : Children zs)
#eval showChildren ((default : Children zs).push (.thematicBreak (sub 0 5)))
#eval showChildren (({} : Children zs).setPendingList openList)
#eval showChildren ((({} : Children zs).setPendingList openList).push (.thematicBreak (sub 6 12)))
#eval showChildren ((({} : Children zs).setPendingList openList).setPendingList { kind := .ordered 2 .dot, loose := true })
#eval showChildren ((({} : Children zs).setPendingList openList).flushLists)
#eval (let (c, l) := (({} : Children zs).setPendingList openList).takePendingList (.bullet .star)
  (showChildren c, l.map fun (o : OpenList zs) => o.items.size))
#eval (let (c, l) := (({} : Children zs).setPendingList openList).takePendingList (.bullet .plus)
  (showChildren c, l.map fun (o : OpenList zs) => o.items.size))
#eval (let (c, l) := (Children.empty : Children zs).takePendingList (.ordered 1 .dot)
  (showChildren c, l.map fun (o : OpenList zs) => o.items.size))

/-- Zipper operations on `zs`: a blockquote, an item inside it, leaves and blank lines. -/
def zipperSteps : List (BlockZipper zs → BlockZipper zs) :=
  [ (·.openBlockquote #[sub 0 1]),
    (·.openItem (.bullet .hyphen) (sub 1 2) ⟨2⟩),
    (·.openLeaf (.paragraph (.singleton (sub 2 5)))),
    (·.extendParagraph (sub 6 12)),
    (·.recordBlankLine),
    (·.closeContainer),
    (·.openItem (.bullet .hyphen) (sub 13 14) ⟨2⟩),
    (·.pushBlockquoteMarker 0 (sub 12 13)),
    (·.openLeaf (.fencedCode default (sub 0 3) #[])),
    (·.extendFencedCode { source := sub 6 12, leadingSpaces := 1 }),
    (·.closeFencedCode (sub 13 16)),
    (·.openLeaf (.indentedCode #[{ source := sub 0 5 }] #[])),
    (·.indentedCodeAddBlank { source := sub 5 5 }),
    (·.indentedCodeAddLine { source := sub 6 12 }),
    (·.recordContentLine),
    (·.addBlock (.thematicBreak (sub 13 18))),
    (·.openLeaf (.html .blockTag #[{ source := sub 0 5 }])),
    (·.extendHtml { source := sub 6 12 }),
    (·.closeLeaf) ]

-- The zipper after each step: its spine's depth, the deepest container's kind, the open leaf's
-- kind, the blank line's floor and the blocks it would finalize to.
#eval Id.run do
  let mut z : BlockZipper zs := .empty
  let mut out : Array String := #[]
  for step in zipperSteps do
    z := step z
    let top := match z.top? with
      | some (.blockquote ms) => s!"quote{ms.size}"
      | some (.listItem l _ c) => s!"item{l.items.size}/{c.count}/{l.loose}"
      | none => "doc"
    let leaf := z.openLeaf?.map fun l => showRaw (BlockZipper.leafToBlock l)
    out := out.push s!"{z.spine.size} {top} {leaf} {z.blankLineFloor?} {z.listLikeFloor} {z.finalize.toList.map showRaw}"
  return out
#eval (default : BlockZipper zs).finalize.size
#eval showRaw (default : Block.Raw zs)
#eval showLine (default : VerbatimLine zs)
