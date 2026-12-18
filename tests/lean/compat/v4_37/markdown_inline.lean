import Lean.Data.Markdown.Parser.Inline
import Lean.Data.Markdown.Parser.RefDef
import Lean.Data.Markdown.Parser.Html
import Lean.Data.Markdown.Parser.Cursor

/-!
spec 036 FR5: Lean v4.37.0's `Lean.Data.Markdown` inline parser, which slean ports to Rust:
`Inline`, `InlineCursor`, `Parser.Cursor`, `Parser.LinkSyntax`, `Parser.RefDef`, `Parser.Html`,
`Parser.Emphasis` and `Parser.Inline`. The public functions run through Lean here, on slices that
do not start at their string's start: the inline parser on CommonMark's emphasis, code, link,
image, autolink, raw HTML, entity, escape, line break and LaTeX math cases, link reference
definitions, the cursors, and the HTML tag grammar. The output is compared with stock Lean's.
-/

open Lean.Markdown

/-! ## Rendering -/

/-- A subslice as its offsets. -/
def sub {s : String.Slice} (r : s.Subslice) : String :=
  s!"{r.startInclusive.offset.byteIdx}-{r.endExclusive.offset.byteIdx}"

def linesStr {s : String.Slice} (l : Lines s) : String :=
  ",".intercalate (l.toArray.map sub).toList

def destStr {s : String.Slice} (d : LinkDestination s) : String :=
  let a := match d.angles? with
    | some (o, c) => s!"<{sub o},{sub c}>"
    | none => ""
  s!"{a}{sub d.url}={repr d.text}|{sub d.extent}"

def titleStr {s : String.Slice} : Option (LinkTitle s) → String
  | none => "-"
  | some t => s!"{sub t.opener}[{linesStr t.content}]{sub t.closer}={repr t.text}"

def formStr {s : String.Slice} : ReferenceLinkForm s → String
  | .full o c => s!"full {sub o} {sub c}"
  | .collapsed o c => s!"collapsed {sub o} {sub c}"
  | .shortcut => "shortcut"

def refStr {s : String.Slice} : RefTarget s → String
  | .inDocument d =>
    s!"doc {sub d.openBracket}[{linesStr d.label}]{sub d.closeBracket}{sub d.colon} " ++
      s!"{destStr d.destination} {titleStr d.title?}"
  | .external r => s!"ext {repr r.destination} {repr r.title?} {r.overrideDocument}"

def targetStr {s : String.Slice} (t : LinkTarget s) : String :=
  let body := match t with
    | .inline o d c ti => s!"inline {sub o} {destStr d} {sub c} {titleStr ti}"
    | .reference r l f => s!"ref ({refStr r}) [{linesStr l}] {formStr f}"
  s!"{body} => {repr t.destination} {repr t.title?} {t.stop?.map (·.offset.byteIdx)} " ++
    s!"{(t.destinationSource?.map destStr)} {(t.titleSource?.map (titleStr ∘ some))}"

partial def inl {s : String.Slice} (i : Inline s) : String :=
  let body := match i with
    | .text r => s!"T{sub r}{repr r.copy}"
    | .code o c cl => s!"Code({sub o} [{linesStr c.lines}] {sub cl} {repr c.text})"
    | .italic o cs c => s!"Em({sub o} {inls cs} {sub c})"
    | .bold o cs c => s!"Strong({sub o} {inls cs} {sub c})"
    | .link o cs c t => s!"Link({sub o} {inls cs} {sub c} {targetStr t})"
    | .image b o cs c t => s!"Img({sub b} {sub o} {inls cs} {sub c} {targetStr t})"
    | .hardBreak m n => s!"HB({sub m} {sub n})"
    | .autolink o u c e => s!"Auto({sub o} {sub u} {sub c} {e})"
    | .math o c cl d => s!"Math({sub o} [{linesStr c.lines}] {sub cl} {d} {repr c.text})"
    | .html l => s!"Html[{linesStr l}]"
    | .softBreak r => s!"SB{sub r}"
    | .escape b c => s!"Esc({sub b} {sub c})"
    | .entity r v => s!"Ent({sub r} {repr v})"
  s!"{body}@{sub i.extent}"
where
  inls (cs : Array (Inline s)) : String := "[" ++ " ".intercalate (cs.toList.map inl) ++ "]"

/-! ## Paragraphs -/

/-- The lines of `s` without their line endings, as a block parser carves a paragraph. -/
def splitLines (s : String.Slice) : Lines s := Id.run do
  let mut out : Array s.Subslice := #[]
  let mut start := s.startPos
  let mut p := s.startPos
  while h : p ≠ s.endPos do
    match parseLineEnding? s.toSubslice p with
    | some q =>
      out := out.push (subsliceClamped start p)
      start := q
      p := q
    | none => p := p.next h
  out := out.push (subsliceClamped start s.endPos)
  return (out.extract 1 out.size).foldl Lines.push (Lines.singleton out[0]!)

/-- Parses `t`, in a slice that starts after its string's start, as one paragraph: its link
reference definitions first (the first definition of a label wins), then its inlines, with those
definitions and the external `Ext` reference. -/
def md (t : String) (latexMath := false) : IO Unit := do
  let s := (">>" ++ t).toSlice.drop 2
  let src := InlineSource.ofLines (splitLines s)
  let (defs, rest?) := extractRefDefs src
  let mut refs : RefTable s := {}
  for d in defs do
    if let .linkRefDef m := d then
      IO.println s!"def: {refStr (.inDocument m)}"
      refs := refs.insertIfNew (normalizeLabel m.label) (.inDocument m)
  refs := refs.insert (LinkLabel.ofString "Ext")
    (.external { destination := "https://ext.example", title? := some "E" })
  match rest? with
  | none => IO.println "(definitions only)"
  | some rest =>
    let inls := parseInlines refs rest { latexMath }
    IO.println (" ".intercalate (inls.toList.map inl))
    IO.println s!"plain {repr (Inline.plainText inls)} extent {(Inline.extentOf? inls).map sub}"

/-! ## Emphasis (CommonMark §6.2) -/

#eval md "*foo bar*"
#eval md "a * foo bar*"
#eval md "a*\"foo\"*"
#eval md "foo*bar*"
#eval md "_foo bar_"
#eval md "_ foo bar_"
#eval md "foo_bar_"
#eval md "пристаням_стремятся_"
#eval md "*(*foo*)*"
#eval md "_(_foo_)_"
#eval md "**foo bar**"
#eval md "__foo, __bar__, baz__"
#eval md "foo**bar**"
#eval md "*foo**bar**baz*"
#eval md "*foo**bar*"
#eval md "***foo** bar*"
#eval md "foo***bar***baz"
#eval md "foo******bar*********baz"
#eval md "**foo*"
#eval md "*foo**"
#eval md "***strong emph***"
#eval md "**foo \"*bar*\" foo**"
#eval md "*foo _bar* baz_"
#eval md "**a<http://foo.bar/?q=**>"
#eval md "*a `*`*"
#eval md "_a `_`_"
#eval md "*foo [bar](/url)*"
#eval md "*foo\nbar*"
#eval md "** is not an empty emphasis"
#eval md "__foo_ bar_"
#eval md "*é*~*ü*"

/-! ## Code spans (§6.1) -/

#eval md "`foo`"
#eval md "`` foo ` bar ``"
#eval md "` `` `"
#eval md "`  ``  `"
#eval md "` a`"
#eval md "` `\n`  `"
#eval md "``\nfoo\nbar  \nbaz\n``"
#eval md "`foo   bar \nbaz`"
#eval md "`foo\\`bar`"
#eval md "```foo``"
#eval md "`foo"
#eval md "`foo``bar``"
#eval md "`a` `` `b` `` ``c"
#eval md "x ``` y `` z ` w"

/-! ## Links (§6.3) -/

#eval md "[link](/uri \"title\")"
#eval md "[link](/uri)"
#eval md "[](./target.md)"
#eval md "[link]()"
#eval md "[link](<>)"
#eval md "[link](/my uri)"
#eval md "[link](</my uri>)"
#eval md "[link](foo\nbar)"
#eval md "[a](<b)c>)"
#eval md "[link](<foo\\>)"
#eval md "[link](\\(foo\\))"
#eval md "[link](foo(and(bar)))"
#eval md "[link](foo(and(bar))"
#eval md "[link](foo\\(and\\(bar\\))"
#eval md "[link](<foo(and(bar)>)"
#eval md "[link](foo\\)\\:)"
#eval md "[link](#fragment)"
#eval md "[link](\"title\")"
#eval md "[link](/url \"title\")\n[link](/url 'title')\n[link](/url (title))"
#eval md "[link](/url \"title \\\"&quot;\")"
#eval md "[link](/url\u00A0\"title\")"
#eval md "[link](   /uri\n  \"title\"  )"
#eval md "[link] (/uri)"
#eval md "[link [foo [bar]]](/uri)"
#eval md "[link] bar](/uri)"
#eval md "[link [bar](/uri)"
#eval md "[link \\[bar](/uri)"
#eval md "[link *foo **bar** `#`*](/uri)"
#eval md "[![moon](moon.jpg)](/uri)"
#eval md "[foo [bar](/uri)](/uri)"
#eval md "[foo *[bar [baz](/uri)](/uri)*](/uri)"
#eval md "*[foo*](/uri)"
#eval md "[foo *bar](baz*)"
#eval md "[foo <bar attr=\"](baz)\">"
#eval md "[foo`](/uri)`"
#eval md "[foo<http://example.com/?search=](uri)>"
#eval md "[a](/b (c(d)))"
#eval md "[a](/b \"c\" x)"
#eval md (String.join (List.replicate 33 "(") ++ "x" ++ String.join (List.replicate 33 ")")) 
#eval md ("[a](" ++ String.join (List.replicate 32 "(") ++ "x" ++ String.join (List.replicate 32 ")") ++ ")")
#eval md ("[a](" ++ String.join (List.replicate 33 "(") ++ "x" ++ String.join (List.replicate 33 ")") ++ ")")

/-! ## Reference links -/

#eval md "[foo]: /url \"title\"\n\n[foo]"
#eval md "[foo]: /url \"title\"\n[foo][]"
#eval md "[foo]: /url 'title'\n[Foo][FOO] and [foo] and [FOO][]"
#eval md "[bar]: /url \"title\"\n[foo][bar]"
#eval md "[ref]: /uri\n[link [foo [bar]]][ref]"
#eval md "[ref]: /uri\n[link \\[bar][ref]"
#eval md "[ref]: /uri\n[foo *bar [baz][ref]*][ref]"
#eval md "[ref]: /uri\n[foo][ref[]"
#eval md "[ref]: /uri\n[foo][ref[bar]]"
#eval md "[ref]: /uri\n[foo] [ref]"
#eval md "[ref]: /uri\n[foo]\n[ref]"
#eval md "[foo]: /url1\n[foo]: /url2\n[bar][foo]"
#eval md "[foo!]: /url\n[bar][foo\\!]"
#eval md "[ΑΓΩ]: /φου\n[αγω]"
#eval md "[Foo\n  bar]: /url\n[Baz][Foo bar]"
#eval md "[foo]: /url \"title\"\n[foo] \n[]"
#eval md "[ext] [Ext][] [x][EXT] ![ext]"
#eval md "[foo]: /url\n[foo](not a link)"
#eval md "[foo]: /url1\n[bar]: /url2\n[foo][bar][baz]"
#eval md "[foo]: /url1\n[baz]: /url3\n[foo][bar][baz]"
#eval md "[a]: <> \"t\"\n[b]: <x y> 't'\n[a] [b]"
#eval md "[x]:\n/u\n'title\nline' extra\n[x]"
#eval md "[x]: /u\n'unterminated\n[x]"
#eval md "[x]: /u 'a'b\n[x]"
#eval md "[x]:\n\n/u\n[x]"
#eval md "[]: /u\n[]"
#eval md "[ ]: /u\n[ ]"
#eval md "[a]: /u\n[b]: /v"
#eval md "[a]:/u \"t\"\n  rest of the paragraph"
#eval md "  [a]: /u\n[a]"
#eval md ("[" ++ "".pushn 'x' 999 ++ "]: /u\n[" ++ "".pushn 'x' 999 ++ "]")
#eval md ("[" ++ "".pushn 'x' 1000 ++ "]: /u\n[" ++ "".pushn 'x' 1000 ++ "]")

/-! ## Images (§6.4) -/

#eval md "![foo](/url \"title\")"
#eval md "![foo *bar*](train.jpg \"train & tracks\")"
#eval md "![foo ![bar](/url)](/url2)"
#eval md "![foo [bar](/url)](/url2)"
#eval md "[foo *bar*]: train.jpg \"train & tracks\"\n![foo *bar*][]"
#eval md "[FOOBAR]: train.jpg\n![foo *bar*][foobar]"
#eval md "![foo](<url>)"
#eval md "My ![foo bar](/path/to/train.jpg  \"title\"   )"
#eval md "[foo]: /url\n![foo] ![Foo][] ![bar][foo]"
#eval md "\\![foo](/url) !\\[foo](/url) ![x]"

/-! ## Autolinks (§6.5) -/

#eval md "<http://foo.bar.baz>"
#eval md "<https://foo.bar.baz/test?q=hello&id=22&boolean>"
#eval md "<irc://foo.bar:2233/baz>"
#eval md "<MAILTO:FOO@BAR.BAZ>"
#eval md "<a+b+c:d>"
#eval md "<made-up-scheme://foo,bar>"
#eval md "<localhost:5001/foo>"
#eval md "<http://foo.bar/baz bim>"
#eval md "<http://example.com/\\[\\>"
#eval md "<foo@bar.example.com>"
#eval md "<foo+special@Bar.baz-bar0.com>"
#eval md "<foo\\+@bar.example.com>"
#eval md "<>"
#eval md "< http://foo.bar >"
#eval md "<m:abc>"
#eval md "<foo.bar.baz>"
#eval md "<a@b-.c> <a@-b.c> <a@b.c-d.e> <a@b.>"
#eval md ("<x@" ++ "".pushn 'a' 63 ++ ".b> <x@" ++ "".pushn 'a' 64 ++ ".b>")
#eval md ("<" ++ "".pushn 'a' 31 ++ ":x> <" ++ "".pushn 'a' 32 ++ ":x>")

/-! ## Raw HTML (§6.6) -/

#eval md "<a><bab><c2c>"
#eval md "<a/><b2/>"
#eval md "<a  /><b2\ndata=\"foo\" >"
#eval md "<a foo=\"bar\" bam = 'baz <em>\"</em>'\n_boolean zoop:33=zoop:33 />"
#eval md "Foo <responsive-image src=\"foo.jpg\" />"
#eval md "<33> <__>"
#eval md "<a h*#ref=\"hi\">"
#eval md "<a href=\"hi'> <a href=hi'>"
#eval md "< a><\nfoo><bar/ >\n<foo bar=baz\nbim!bop />"
#eval md "<a href='bar'title=title>"
#eval md "</a></foo >"
#eval md "</a href=\"foo\">"
#eval md "foo <!-- this is a --\ncomment - with hyphens -->"
#eval md "foo <!--> foo -->\n\nfoo <!---> foo -->"
#eval md "foo <?php echo $a; ?>"
#eval md "foo <!ELEMENT br EMPTY>"
#eval md "foo <![CDATA[>&<]]>"
#eval md "foo <a href=\"&ouml;\">"
#eval md "foo <a href=\"\\*\">"
#eval md "<a href=\"\"\">"
#eval md "<!-- unterminated <!-- again <? also <?x ?> <![CDATA[ x <!D x"
#eval md "<a\n\n>"
#eval md "<a\n b\n c>"

/-! ## Entities, escapes and breaks (§2.4, §2.5, §6.7, §6.8) -/

#eval md "&nbsp; &amp; &copy; &AElig; &Dcaron;\n&frac34; &HilbertSpace; &DifferentialD;\n&ClockwiseContourIntegral; &ngE;"
#eval md "&#35; &#1234; &#992; &#0;"
#eval md "&#X22; &#XD06; &#xcab;"
#eval md "&nbsp &x; &#; &#x;\n&#87654321;\n&#abcdef0;\n&ThisIsNotDefined; &hi?;"
#eval md "&copy &MadeUpEntity; &#1114112; &#xD800;"
#eval md "\\!\\\"\\#\\$\\%\\&\\'\\(\\)\\*\\+\\,\\-\\.\\/\\:\\;\\<\\=\\>\\?\\@\\[\\\\\\]\\^\\_\\`\\{\\|\\}\\~"
#eval md "\\\t\\A\\a\\ \\3\\φ\\«"
#eval md "\\*not emphasized*\n\\<br/> not a tag\n\\[not a link](/foo)\n\\`not code`"
#eval md "foo\\\nbar"
#eval md "foo  \nbar"
#eval md "foo       \nbar"
#eval md "foo \nbar"
#eval md "foo\r\nbar\rbaz"
#eval md "foo\\"
#eval md "foo  "
#eval md "`code  \nspan`"
#eval md "<a href=\"foo  \nbar\">"
#eval md "foo\n \n  bar"

/-! ## LaTeX math -/

#eval md "$x^2$ and $$\\sum_i$$" (latexMath := true)
#eval md "$x^2$ and $$\\sum_i$$"
#eval md "price $5 and $6" (latexMath := true)
#eval md "$a $b$ c$" (latexMath := true)
#eval md "$$a$ b$$" (latexMath := true)
#eval md "$$$x$$$ $ $" (latexMath := true)
#eval md "*$a*b$*" (latexMath := true)
#eval md "($x$)" (latexMath := true)
#eval md "$x\n  y$ and $$\nz\n$$" (latexMath := true)
#eval md "a$x$b $[x]$, \\$x$" (latexMath := true)

/-! ## Inline cursors -/

/-- A paragraph with leading spaces, every kind of line ending and multi-byte characters. -/
def cs : String.Slice := ("> " ++ "ab*é\r\n  \t x\\yz\n\n→ w  ").toSlice.drop 2

def csrc : InlineSource cs := InlineSource.ofLines (splitLines cs)

def curStr {s : String.Slice} (c : InlineCursor s) : String :=
  s!"{c.line}:{c.startPos.offset.byteIdx}-{c.stopPos.offset.byteIdx}"

#eval csrc.lines.map sub
#eval Id.run do
  let mut c := csrc.cursor csrc.startPos csrc.stopPos
  let mut out := #[]
  for _ in [0:24] do
    out := out.push (curStr c, c.front?, c.front, c.isEmpty, c.charSubslice?.map sub,
      sub c.toSubslice, (c.parseLineEnding?.map fun (e, a) => (sub e, curStr a)))
    c := c.drop1
  return out
#eval (List.range 26).map fun i =>
  let c := csrc.cursor (cs.pos! ⟨i⟩) csrc.stopPos
  if c.startPos.offset.byteIdx != i then none else
  some (i, curStr (c.skipWhile (· != 'z')), curStr (c.skipWhile Char.isWhitespace),
    curStr (c.skipWhile fun _ => true), (c.parseChar? 'a').map fun (r, a) => (sub r, curStr a))
#eval ['a', 'b', '\n', ' '].map fun ch =>
  let (c, n) := (csrc.cursor csrc.startPos csrc.stopPos).takeSequence ch
  (curStr c, n)
#eval let (c, n) := (csrc.cursor (cs.pos! ⟨10⟩) csrc.stopPos).takeSequence ' '; (curStr c, n)
-- A cursor whose input ends inside the source, and one whose line index is past every line.
#eval let c := csrc.cursor (cs.pos! ⟨1⟩) (cs.pos! ⟨3⟩)
  (curStr c.drop1, curStr c.drop1.drop1, curStr c.drop1.drop1.drop1, curStr (c.skipWhile fun _ => true))
#eval let c : InlineCursor cs := { source := csrc, line := 7, startPos := cs.pos! ⟨1⟩, stopPos := cs.endPos }
  (curStr c.drop1, curStr (c.skipWhile fun _ => true), (c.takeSequence 'b').2)
#eval curStr (default : InlineCursor cs)
#eval (default : InlineCursor cs).source.lines.map sub

/-! ## Link syntax and labels -/

/-- `p` applied at byte `i` of `t` as a one-paragraph source. -/
def at? {α : Type} (t : String) (i : Nat) (p : {s : String.Slice} → InlineCursor s → Option (α × String)) :
    Option (α × String) :=
  let s := ("::" ++ t).toSlice.drop 2
  let src := InlineSource.ofLines (splitLines s)
  p (src.cursor (s.pos! ⟨i⟩) src.stopPos)

#eval at? "<a\\>b> x" 0 fun c => (parseLinkDestination? c).map fun (d, a) => (destStr d, curStr a)
#eval at? "a\\)b) x" 0 fun c => (parseLinkDestination? c).map fun (d, a) => (destStr d, curStr a)
#eval at? "(a(b)c)d) x" 0 fun c => (parseLinkDestination? c).map fun (d, a) => (destStr d, curStr a)
#eval at? "x\ny" 0 fun c => (parseLinkDestination? c).map fun (d, a) => (destStr d, curStr a)
#eval at? "<x\ny>" 0 fun c => (parseLinkDestination? c).map fun (d, a) => (destStr d, curStr a)
#eval at? "\"a \\\" b\" x" 0 fun c => (parseLinkTitle? c).map fun (t, a) => (titleStr (some t), curStr a)
#eval at? "'a\nb\\'c' x" 0 fun c => (parseLinkTitle? c).map fun (t, a) => (titleStr (some t), curStr a)
#eval at? "(a (b) c)" 0 fun c => (parseLinkTitle? c).map fun (t, a) => (titleStr (some t), curStr a)
#eval at? "(a \\(b\\) c) x" 0 fun c => (parseLinkTitle? c).map fun (t, a) => (titleStr (some t), curStr a)
#eval at? "x" 0 fun c => (parseLinkTitle? c).map fun (t, a) => (titleStr (some t), curStr a)
#eval at? "[foo\\]\n bar] x" 1 fun c => (parseLinkLabel? c).map fun (l, a) => (linesStr l, curStr a)
#eval at? "[ \n ] x" 1 fun c => (parseLinkLabel? c).map fun (l, a) => (linesStr l, curStr a)
#eval at? "[a\n\nb] x" 1 fun c => (parseLinkLabel? c).map fun (l, a) => (linesStr l, curStr a)
#eval at? "[a[b] x" 1 fun c => (parseLinkLabel? c).map fun (l, a) => (linesStr l, curStr a)
#eval at? "[x]: /u 't'\nrest" 0 fun c =>
  (parseLinkRefDef? c.source c.startPos).map fun (d, p) => (refStr (.inDocument d), toString p.offset.byteIdx)
#eval repr (LinkLabel.ofString "  Foo\tBAR \n  baz ")
#eval repr (LinkLabel.ofString "ẞ ΣΑΣ Ǆ")
#eval (LinkLabel.ofString "ẞ" == LinkLabel.ofString "ss", LinkLabel.ofString "a b" == LinkLabel.ofString "A  B")
#eval (hash (LinkLabel.ofString "x"), hash (LinkLabel.ofString ""), hash (LinkLabel.ofString "Foo Bar"))
#eval repr (normalizeLabel (splitLines (("<<" ++ " a\n  B  \n\nc ").toSlice.drop 2)))
#eval (default : Extensions).latexMath
#eval repr (default : ExternalRef).destination
#eval (({ destination := "u", title? := some "t", overrideDocument := true } : ExternalRef).overrideDocument)

/-! ## Inline helpers -/

def hs : String.Slice := ("--" ++ "a  b\n\t c d  \n e").toSlice.drop 2
#eval MathContent.text ⟨splitLines hs⟩
#eval MathContent.text ⟨Lines.singleton (hs.subslice! (hs.pos! ⟨0⟩) (hs.pos! ⟨4⟩))⟩
#eval InlineCodeContent.text ⟨splitLines hs⟩
#eval ["  ", " a ", " a", "  a  ", "   "].map fun t =>
  let s := t.toSlice
  InlineCodeContent.text ⟨Lines.singleton s.toSubslice⟩
#eval inl (default : Inline hs)
#eval targetStr (default : LinkTarget hs)
#eval refStr (default : RefTarget hs)
#eval formStr (default : ReferenceLinkForm hs)
#eval titleStr (some (default : LinkTitle hs))
#eval destStr (default : LinkDestination hs)
#eval linesStr (default : InlineCodeContent hs).lines
#eval linesStr (default : MathContent hs).lines
#eval (Inline.extentOf? (#[] : Array (Inline hs))).map sub
#eval Inline.plainText (#[] : Array (Inline hs))

/-! ## The HTML tag grammar and HTML blocks (§4.6) -/

def tags : List String := ["pre", "PRE", "Script", "style", "textarea", "texta", "div", "DIV",
  "h1", "h7", "search", "ul", "table", "TBody", "x", ""]

#eval tags.map fun t => (t, isRawTextTagName t.toSlice.toSubslice, isBlockTagName t.toSlice.toSubslice)
#eval [("<!-- x", "<!--"), ("<!-", "<!--"), ("<DIV", "<div"), ("ab", "")].map fun (t, n) =>
  (startsWithAscii t.toSlice.toSubslice n, startsWithAscii t.toSlice.toSubslice n (ignoreCase := true))

def kinds : List HtmlBlockKind :=
  [.rawText, .comment, .processingInstruction, .declaration, .cdata, .blockTag, .completeTag]

#eval kinds.map fun k => (repr k, k.endsAtBlankLine, k.interruptsParagraph, k == .comment)
#eval (default : HtmlBlockKind) == .rawText
#eval ["x </PRE> y", "</scripts>", "a --> b", "?>", "x > y", "]]>", "nothing", "</TextArea>"].map
  fun l => kinds.map fun k => k.endConditionMet l.toSlice.toSubslice

/-- `parseCompleteTagLine?` after the `<` of `t`. -/
def complete (t : String) : Option String :=
  let s := ("<" ++ t).toSlice.drop 1
  let src := InlineSource.ofLines (splitLines s)
  (parseCompleteTagLine? (src.cursor (s.pos! ⟨0⟩) src.stopPos)).map curStr

#eval ["div>", "div class=\"x\">  \t", "/div >", "/div  x>", "a b=c d='e' f>", "a/>", "a> x",
  "1a>", "/1>", "a b=>", "a\n b>", "x y=\"z\n\">", ""].map complete

/-- The HTML parsers after the `<` of `t`, each with a fresh memo. -/
def htmlAt (t : String) : List (Option String) :=
  let s := ("<" ++ t).toSlice.drop 1
  let src := InlineSource.ofLines (splitLines s)
  let c := src.cursor (s.pos! ⟨0⟩) src.stopPos
  let m : HtmlScanMemo s := {}
  [(parseOpenTag? c).map curStr, (parseClosingTag? c.drop1).map curStr,
   ((parseProcessingInstruction? c.drop1).run.run m).1.map curStr,
   ((parseMarkupDeclaration? c.drop1).run.run m).1.map curStr]

#eval ["a>", "/a>", "?x?>", "!--x-->", "![CDATA[x]]>", "!X y>", "!-->", "!--->", "!x", "?x"].map htmlAt

/-! ## Block-parser line cursors -/

def ls : String.Slice := ("|" ++ "\t  ab\tc  ").toSlice.drop 1

def cStr {s : String.Slice} (c : Cursor s) : String :=
  s!"{c.pos.offset.byteIdx}/{c.stop.offset.byteIdx} col {c.col.count} {c.partialTab}"

def vStr {s : String.Slice} (v : VerbatimLine s) : String := s!"{sub v.source}+{v.leadingSpaces}"

#eval Id.run do
  let mut c := Cursor.ofLine ls.toSubslice
  let mut out := #[]
  for _ in [0:11] do
    out := out.push (cStr c, c.front?, c.isEmpty, c.isBlank, sub c.toEol, vStr c.verbatimLine)
    c := c.next
  return out
#eval let c := (Cursor.ofLine ls.toSubslice).intoTab ⟨2⟩
  (cStr c, vStr c.verbatimLine, cStr (c.intoTab ⟨1⟩), vStr (c.intoTab ⟨1⟩).verbatimLine, cStr c.next)
#eval let (c, n) := (Cursor.ofLine ls.toSubslice).next.advanceWhile (· == ' '); (cStr c, n)
#eval let (c, n) := ((Cursor.ofLine ls.toSubslice).intoTab ⟨3⟩).advanceWhile (· == 'q'); (cStr c, n)
#eval let (c, n) := (Cursor.ofLine ls.toSubslice).advanceWhile (fun _ => true); (cStr c, n)
#eval (Cursor.ofLine (ls.subslice! (ls.pos! ⟨3⟩) (ls.pos! ⟨3⟩))).isBlank
