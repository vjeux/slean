# Chapter 2 — Parsing, macros and source locations

*From UTF-8 bytes to syntax trees, and from user notation to core syntax*

The parser is the first stage of Lean's pipeline. It receives the UTF-8 bytes of one command and the grammar that the environment currently defines. It produces a *syntax tree*: a tree of nodes that records every token, the byte range it came from and the kind of construct it belongs to.

Macro expansion then rewrites that tree. User notation becomes core syntax, and the result goes to the elaborator, which turns syntax into typed terms (Chapter 4). The grammar itself lives in the environment (Chapter 3), so a `notation` command changes how the next command is read.

## The syntax tree of a `def` command

```lean
-- Lean source
def two := 1 + 1
```

These sixteen bytes are all the parser receives. Stock Lean v4.36.0 turns them into this tree, printed with each token's half-open byte range:

```
-- Lean 4 (stock): the tree printed by runParserCategory, abridged
Command.declaration
  Command.declModifiers                      -- seven empty null nodes
  Command.definition
    atom "def"   [0,3)
    Command.declId
      ident two  [4,7)
    Command.optDeclSig                       -- two empty null nodes
    Command.declValSimple
      atom ":="  [8,10)
      «term_+_»
        num  atom "1"  [11,12)
        atom "+"       [13,14)
        num  atom "1"  [15,16)
```

Three kinds of node appear. An *atom* is a token taken literally, such as `def` or `+`. An *ident* is an identifier. A *node* has a *kind*, a name such as `Lean.Parser.Command.declValSimple`, an array of children, and a `SourceInfo` of its own. The parser leaves that `SourceInfo` empty on the nodes it builds, so positions live on the leaves, although quotations and the delaborator can attach information to nodes.

Optional parts that are absent, such as the type signature, become `null` nodes with no children. For most node kinds, the parser that builds the node fixes its number of children; `null` nodes, which group optional and repeated parts, vary, and so do `choice` nodes. The addition is a node of kind `«term_+_»`, a name generated from the notation that defines `+`.

**Figure 2.1 — Syntax tree of `def two := 1 + 1` with byte ranges**

Each token keeps the byte range it was read from; the inner nodes the parser built carry no position of their own.

<!-- figure-spec
kind: static
shows: the source string with byte offsets 0..16 above it; below, the tree of the listing above; a thin line from each atom/ident to its byte range.
data: "def" [0,3), "two" [4,7), ":=" [8,10), "1" [11,12), "+" [13,14), "1" [15,16); trailing whitespace of each token shaded lighter (one space after def, two, :=, 1, +).
check: the last "1" covers byte 15 only, and its trailing whitespace is empty because the input ends at 16.
-->

## Parser functions and the parser state

A Lean parser is a function from a context and a state to a new state:

```lean
-- Lean 4 (stock): src/Lean/Parser/Types.lean, abridged
structure ParserState where
  stxStack : SyntaxStack := .empty
  …
  lhsPrec  : Nat := 0
  pos      : String.Pos.Raw := 0
  cache    : ParserCache
  errorMsg : Option Error := none
  recoveredErrors : Array (String.Pos.Raw × SyntaxStack × Error) := #[]
…
@[expose] def ParserFn := ParserContext → ParserState → ParserState
```

The *context* does not change while a parser runs. It holds the input string and its line map, the environment and open namespaces, the token table, and a small *cacheable* part that combinators adjust on the way down: the current precedence, the quotation depth, a saved position and a set of forbidden tokens.

The *state* holds everything that changes. `pos` is the current byte offset. `stxStack` is a stack of finished syntax: each parser pushes the nodes it builds, and a node constructor pops its children from it. `lhsPrec` records the precedence of the last parsed left operand, and `cache` holds the memo tables described below.

A failure is part of the state, not an exception. A failing parser sets `errorMsg` and usually pushes a `missing` node in place of what it could not read. `missing` marks such gaps, but it is not a complete test for errors: some failures leave a full stack, and asking a node for a child it does not have also returns `missing`. Callers test `errorMsg` and decide whether to try something else.

A `Parser` pairs a `ParserFn` with static information: the tokens it needs, the node kinds it can produce, and the tokens it can start with. The last one lets a category look up candidate parsers by the next token instead of trying them all.

> **Core invariant:** a parser is a pure function of its context and state. Everything it learns, including its failures, travels in the returned state.

## Tokens without a lexer

Lean has no separate lexing pass. A parser that needs a token calls `tokenFn` at the current position, and the token is read on demand.

Each token consumes the whitespace and comments that follow it and records them as its *trailing* whitespace. Line comments `--` and nested block comments `/- … -/` count as whitespace; doc comments `/--` and `/-!` are tokens, because the grammar uses them.

`tokenFn` dispatches on the first character. A double quote starts a string literal, a single quote a character literal, and a digit a number (with `0x`, `0o` and `0b` prefixes). A backquote followed by an identifier starts a name literal, and an `r` followed by the start of a raw string starts a raw string literal. Anything else is matched against the *token table*, a trie of every symbol and keyword the grammar knows:

```lean
-- Lean 4 (stock): src/Lean/Parser/Basic.lean, tokenFnAux, abridged
  else
    let tk := c.tokens.matchPrefix c.inputString i c.endPos.byteIdx <| by
      …
    identFnAux i tk .anonymous (includeWhitespace := true) c s
```

`matchPrefix` walks the trie byte by byte and returns the longest token that is a prefix of the input. `identFnAux` then reads the longest identifier from the same position and compares the two lengths. The token wins when it is at least as long as the identifier.

So `fun x` starts with the keyword `fun`, while `funny` is an identifier, because five bytes of identifier beat three bytes of keyword. A keyword is just a token that is also a valid identifier.

The token table is part of the environment. When a `notation` command adds a new symbol, the next command is read with a new trie, so the set of keywords grows as a file is processed.

`tokenFn` keeps a one-entry *token cache*: the start position, end position and token of the last token it read. The cache matters because Lean parsers often read the same token twice. The Pratt loop peeks at the next token to choose a parser, and the chosen parser then reads it again; an alternative that fails without consuming input lets the next alternative re-read it too.

## Syntax categories and Pratt parsing

A *syntax category* is a family of parsers for one kind of construct: `term`, `command`, `tactic`, `level` and any category a library declares. Each category keeps tables of parsers indexed by their first token, plus unindexed lists for parsers whose first token is not known in advance, such as function application:

- *leading* parsers start a construct: an identifier, a number, `fun`, `(`;
- *trailing* parsers continue one that is already parsed, such as `+ b` after `a`.

A category is parsed by `prattParser`, after Vaughan Pratt's top-down operator precedence method. It runs one leading parser, then loops over trailing parsers as long as one applies:

```lean
-- Lean 4 (stock): src/Lean/Parser/Basic.lean, body of prattParser
  let s := leadingParser kind tables behavior antiquotParser c s
  if s.hasError then
    s
  else
    trailingLoop tables c s
```

Two numbers decide whether a parser may run. The context's precedence `c.prec` is the binding power required by whoever asked for this term. `s.lhsPrec` is the precedence of the parser that produced the current left operand.

```lean
-- Lean 4 (stock): src/Lean/Parser/Basic.lean, abridged
def checkPrecFn (prec : Nat) : ParserFn := fun c s =>
  if c.prec <= prec then s
  else s.mkUnexpectedError "unexpected token at this precedence level; consider parenthesizing the term"
…
def trailingNode (n : SyntaxNodeKind) (prec lhsPrec : Nat) (p : Parser) : TrailingParser :=
  checkPrec prec >> checkLhsPrec lhsPrec >> trailingNodeAux n p >> setLhsPrec prec
```

A trailing parser at precedence `prec` runs only if the caller accepts that precedence (`c.prec ≤ prec`) and the left operand was produced at a precedence of at least `lhsPrec`. Afterwards it records its own precedence in `lhsPrec`.

Lean names the common levels as constants:

| Level | Value | Typical use |
|---|---|---|
| `max` | 1024 | identifiers, numbers, parentheses |
| `arg` | 1023 | arguments of a function application |
| `lead` | 1022 | `let`, `have`, and application itself |
| `min` | 10 | a conventional low level for terms |

These are named conventions, not bounds. A term at the top of a command is parsed at precedence 0, below `min`.

`+` is declared with `infixl:65 " + "` and `*` with `infixl:70 " * "`. A left-associative operator at level p parses its left operand at p and its right operand at p + 1.

Here is `a * b + c`:

1. The leading parser reads `a`, an identifier, and sets `lhsPrec` to 1024.
2. The trailing loop sees `*`. Its checks pass (0 ≤ 70, 1024 ≥ 70), and it parses the right operand at precedence 71.
3. Inside that call, `b` is read. The loop then sees `+`, but `+` needs `c.prec ≤ 65`, and 71 > 65. The check fails without consuming input, so the inner loop stops and returns `b`.
4. `a * b` is complete, with `lhsPrec` = 70. The outer loop, at precedence 0, sees `+`: 0 ≤ 65 and 70 ≥ 65 both hold, so `+` takes `a * b` as its left operand.

In `a + b * c`, the right operand of `+` is parsed at precedence 66. There `*` passes its check (66 ≤ 70), so `b * c` groups first. Left associativity follows the same rule: in `a + b + c`, the inner call at 66 refuses the second `+`.

Function application is the trailing parser `app`, tried after every left operand. It requires `lhsPrec ≥ 1024`, so `f a` applies only to atomic heads; `(a + b) c` needs the parentheses.

**Figure 2.2 — Pratt parsing of `a * b + c` and `a + b * c`**

Flip the input and watch where the `+` and `*` nodes attach.

<!-- figure-spec
kind: interactive (control: one toggle between "a * b + c" and "a + b * c")
shows: the token row on top; below, the tree growing as the trailing loop runs; at the point where a check fails, the failing comparison drawn on the edge in rust ("71 ≤ 65 fails" for the first input).
data: + is trailingNode «term_+_» 65 65 with rhs term:66; * is trailingNode «term_*_» 70 70 with rhs term:71; top-level prec 0; identifiers set lhsPrec 1024.
check: for a * b + c the root is «term_+_» whose left child is «term_*_» a b; for a + b * c the root is «term_+_» whose right child is «term_*_» b c.
-->

## Alternatives, backtracking and choice nodes

Alternatives come in two forms. In the ordinary case, `p <|> q` tries `p`, and tries `q` only if `p` failed *without consuming input*; antiquotations follow a special merging rule. If `p` consumed input before failing, the failure stands. `atomic p` resets the position on failure, so `atomic p <|> q` backtracks fully.

This rule keeps error messages local. A parser that read `fun x =>` and then failed reports the error where it happened, instead of the parser falling back to an unrelated alternative at the start of the expression.

Parsers taken from a category table run differently, by *longest match*. Every candidate starts from the same position, and each result is scored by how far it got, whether it succeeded and its priority. The best score wins.

When two candidates succeed with the same length and priority, both results stay, wrapped in a `choice` node. Two declarations `syntax "foo!" : term` with different names make `foo!` parse as `(choice (fooB "foo!") (fooA "foo!"))`. The elaborator then tries both readings and keeps the ones that make sense.

## Memoizing category parsers

Longest match and backtracking re-run parsers at positions they have already seen. Lean memoizes the parsers of whole categories, the most expensive ones to re-run:

```lean
-- Lean 4 (stock): src/Lean/Parser/Types.lean, abridged
structure ParserCacheKey extends CacheableParserContext where
  parserName : Name
  pos        : String.Pos.Raw
  deriving BEq

instance : Hashable ParserCacheKey where
  …
  hash k := hash (k.pos, k.parserName)
```

The key is the parser's name, the position, and the cacheable part of the context, which includes the required precedence. An entry stores the single node the parser produced, the resulting `lhsPrec`, the end position and the error, if any; failures are memoized too.

A cached result must not depend on what came before it. The syntax stack therefore has an inaccessible prefix: while a cached parser runs, `withStackDrop` hides every element below the current height, so the parser cannot read them.

Two more conditions keep the memo sound. A memoized parser must push exactly one node, and any change to the non-cacheable context, such as `open … in`, runs with an empty cache. The cache lives for one command.

The hash function is part of the structure. `ParserState` and its `Std.HashMap` are ordinary Lean objects that user-written parsers read and write, so an entry must land in the bucket Lean's code expects: `hash (k.pos, k.parserName)`, where a position hashes as `mixHash 0 byteIdx` and a name contributes the hash it stores in itself (Chapter 3). Hashing the raw byte index would build a different map, and a lookup by Lean code would miss.

## Extending the grammar at elaboration time

Lean's grammar is data in the environment. A *parser extension* records four kinds of entries: tokens, node kinds, categories and parsers. Importing a module replays its entries, and each command can add more.

Notation commands are macros over more basic commands. `infixl:65 " + " => HAdd.hAdd` becomes a `notation` command, and `notation` produces three things:

1. a `syntax` declaration for the new node kind `«term_+_»`;
2. a `macro_rules` rule that rewrites `a + b` to `HAdd.hAdd a b`;
3. an unexpander that the pretty printer uses in the other direction.

`syntax` elaborates to a constant of type `ParserDescr`, a small tree that describes a parser. For an operator declared like `+`, it is a trailing node at precedence 65 that reads the symbol and then a term at precedence 66. `#print` shows the definition for an analogous `infixl:65 " +++ " => Nat.add`:

```lean
-- Lean 4 (stock): the output of #print «term_+++_»
meta def «term_+++_» : Lean.TrailingParserDescr :=
Lean.ParserDescr.trailingNode `«term_+++_» 65 65
  (Lean.ParserDescr.binary `andthen (Lean.ParserDescr.symbol " +++ ") (Lean.ParserDescr.cat `term 66))
```

The `term_parser` attribute compiles the description into ordinary parser combinators with `compileParserDescr`, adds the new tokens to the token table and inserts the parser into the category's tables. Command *n* can therefore change how command *n + 1* is tokenized and parsed. `scoped syntax` takes effect only while its namespace is open.

Lean's own grammar is written the same way, with parser definitions marked `@[builtin_term_parser]` and installed at startup. For parsers built from supported combinators, the parser compiler also derives a formatter and a parenthesizer, the two halves of the pretty printer that turns syntax back into text (the third deep dive).

## Source positions: `SourceInfo` and `FileMap`

Every atom and identifier carries a `SourceInfo`. A token read from the file is `original`: it records its start and end byte offsets and the exact whitespace around it, so the source can be printed back character for character. Syntax built by a macro is `synthetic`, with a byte range for error messages, or carries no position at all.

Editors want lines and columns, not byte offsets. A `FileMap` holds the byte offset at which each line starts, plus a final entry at the end of the text:

```lean
-- Lean 4 (stock): src/Lean/Data/Position.lean, FileMap.ofString, abridged
  let rec loop (i : String.Pos.Raw) (ps : Array String.Pos.Raw) : FileMap :=
    if i.atEnd s then { source := s, positions := ps.push i }
    else
      let c := i.get s
      let i := i.next s
      if c == '\n' then loop i (ps.push i)
      else loop i ps
  loop 0 #[0]
```

For the source `def x := 1⏎#eval y` (18 bytes), `positions` is `#[0, 11, 18]`: two line starts and the end of the text. The `y` is at byte 17. `toPosition` finds its line by binary search over `positions`, then counts characters from the line's start: line 2, column 6.

The language server protocol counts differently: lines from 0, and columns in UTF-16 code units. The same `y` is line 1, character 6. The units agree here because the text is ASCII.

They diverge with other characters. `∀` is 3 bytes in UTF-8, one character and one UTF-16 unit; an emoji is 4 bytes, one character and two UTF-16 units. A position therefore has three different column numbers, and Lean converts between them on every hover and diagnostic.

**Figure 2.3 — Byte offsets, Lean positions and LSP positions**

One line of text measured three ways: bytes, characters and UTF-16 units.

<!-- figure-spec
kind: static
shows: two rows of boxes for the line "#eval ∀ 😀 y": bytes (∀ as 3 boxes, 😀 as 4), and below them characters (one box each) and UTF-16 units (😀 as 2 boxes), with the column of y marked in each row.
data: positions #[0, 11, 18] for "def x := 1\n#eval y"; byte 17 → line 2, column 6; LSP line 1, character 6. For the variant line, compute: "#eval " is 6 bytes; ∀ 3 bytes; space 1; 😀 4 bytes; space 1; so y's byte column is 15, character column 10, UTF-16 column 11.
check: ASCII example gives column 6 in all three units.
-->

## Macro expansion and hygiene

A *macro* rewrites one syntax node into another before elaboration. Macros are registered by node kind; the elaborator, given a node, first tries the macros for its kind and elaborates the result instead. Expansion repeats until no macro applies.

Rewriting syntax creates a classic problem. Consider:

```lean
-- Lean source
def x : Nat := 42
macro "use_x" : term => `(x)
#eval let x := 1; use_x        -- prints 42

set_option hygiene false in
macro "use_x2" : term => `(x)
#eval let x := 1; use_x2       -- prints 1
```

The macro's author meant the global `x`. With hygiene switched off, as for `use_x2`, expansion pastes the identifier `x` in place of the macro call, the local `let x := 1` captures it, and the program prints 1.

Lean's macros are *hygienic* by default: identifiers introduced by a macro cannot capture or be captured by identifiers at the use site. Each expansion runs under a fresh *macro scope*, a number, and every identifier the macro creates is tagged with it. A name with a single macro scope has this shape:

```
-- Illustrative: the shape of a name with one macro scope
x._@.Mod.<uniq>._hygCtx._hyg.<scope>
```

Here `Mod` is the current module and `<uniq>` identifies the command in which the quotation was elaborated. In one run of this example, the expansion's identifier was `x._@.Ch2b.1600187258._hygCtx._hyg.155`; the two numbers are example values, not fixed ones. No local is called that, so the local `x` cannot capture it.

The tagged identifier also carries a pre-resolved list. When Lean elaborates the quotation `` `(x) `` inside the macro's definition, it resolves `x` against the global names visible there and stores the answers, here the declaration `x`, in the identifier. At the use site, the scoped name matches no local, and the pre-resolved global wins: the program prints 42.

**Figure 2.4 — Hygienic and unhygienic expansion of `use_x`**

Switch hygiene off and the macro's `x` is captured by the local binder.

<!-- figure-spec
kind: interactive (control: one toggle "hygiene on / off")
shows: the source line `#eval let x := 1; use_x`, the expansion below it, and an arrow from the expanded x to the binder it resolves to: the global `def x := 42` (on) or the local `let x := 1` (off, drawn in rust).
data: on: expanded ident x._@.Ch2b.1600187258._hygCtx._hyg.155 (example numbers) with preresolved [decl x]; result 42. off: the `set_option hygiene false` variant `use_x2`, plain x; result 1 (both checked with stock Lean v4.36.0).
check: the printed value flips between 42 and 1.
-->

## The design space of parsers and macros

A parser for an extensible language has to accept grammar changes while the file is being read. That rules out some common designs and shapes others.

- **LR and LALR parser generators** (yacc, bison, Menhir) compile a fixed grammar into tables ahead of time. Adding an operator in the middle of a file means regenerating the tables, and new rules can introduce conflicts that only a grammar author can resolve.
- **A lexer that tokenizes the whole file first** would be stale after the first `notation` command. A separate lexer could still work if it ran incrementally against the current token table; Lean instead reads each token inside the parser, on demand, against the table of the moment.
- **Parsing expression grammars** (Ford, 2004) define ordered choice, and **packrat parsing** (Ford, 2002) is the implementation strategy that memoizes every parser at every position. Lean's combinators are close to PEGs, but memoizing everything costs memory in proportion to input size times grammar size, so Lean caches only categories and unparameterized parsers.
- **Earley and GLR parsers** accept any context-free grammar and return all parses of an ambiguous input. Lean keeps parsing deterministic, and represents the rare genuine ambiguity with `choice` nodes.

Hygiene has its own design space. Earlier designs rename identifiers during expansion or attach environments to syntax. Racket's *sets of scopes* (Flatt, 2016) tag identifiers with scope sets and resolve by subset. Lean's macro scopes, described by Ullrich and de Moura (2020), are a simpler variant: one scope per expansion, plus pre-resolution of globals at quotation time.

## slean's parser

slean keeps Lean's parser data structures as Lean objects with Lean's exact layouts: the state, the context, the syntax stack, the caches and the parser extension. User-written parsers, compiled from Lean code, read and write these objects, so their layout is part of the interface.

Parsers are closures over Rust functions, built with the same combinator structure as Lean's, so the trees, positions and error messages come out identical. The built-in grammars of terms, commands, tactics and levels are generated as Rust functions from the parser definitions in Lean's `.olean` files and registered like `@[builtin_term_parser]` definitions.

Parsers added at run time by `syntax`, `macro` and `notation` take the same path as in Lean. `compileParserDescr` turns their `ParserDescr` into the same combinators, and the result enters the category's tables. There is no separate interpreter for descriptions.

The places where slean departs from a line-by-line reading of Lean's parser and its readers are about ownership and allocation: functional updates of the state done in place, token-trie walks that take no references, position tables built once per string, traversals that pop before they write, and per-pass memos of syntax ranges. The deep dives cover them.

## Deep dives

1. **[In-place updates of the functional parser state](01-parser-state-updates.md)** shows how a parser whose state is a value can still update that state without copying.
2. **[FileMap construction and position lookup](02-source-positions.md)** covers the line tables behind every position, and a quadratic case in documentation comments.
3. **[Formatter and parenthesizer combinators](03-pretty-printer-combinators.md)** covers the pretty printer: derived formatters and parenthesizers, the traverser, and name unresolution in the delaborator.
4. **[Range memos and stack search in the unused-variables linter](04-unused-variables-linter.md)** covers the repeated range queries a linter makes over one command's syntax.

## Sources

- Lean 4 v4.36.0:
  - [src/Lean/Parser/Types.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Parser/Types.lean): `ParserFn`, `ParserState`, contexts, `SyntaxStack`, `withCacheFn`, the cache key.
  - [src/Lean/Parser/Basic.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Parser/Basic.lean): whitespace, `tokenFn`, the token cache, `orelseFn`, `atomicFn`, `longestMatchFn`, `prattParser`, `trailingLoop`, `checkPrecFn`.
  - [src/Lean/Parser/Extension.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Parser/Extension.lean): the parser extension, `compileParserDescr`, parser attributes.
  - [src/Lean/Parser/Module.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Parser/Module.lean) (`parseCommand`) and [src/Lean/Parser/Term.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Parser/Term.lean) (`app`, `num`).
  - [src/Lean/Data/Trie.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Data/Trie.lean), [src/Lean/Data/Position.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Data/Position.lean) and [src/Lean/Data/Lsp/Utf16.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Data/Lsp/Utf16.lean).
  - [src/Init/Prelude.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean): `Syntax`, `SourceInfo`, `ParserDescr`, macro scopes and `addMacroScope`; [src/Init/Notation.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Notation.lean): precedence levels, `infixl:65 " + "`; [src/Init/Meta/Defs.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Meta/Defs.lean): `expandMacros`.
  - [src/Lean/Elab/Mixfix.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Elab/Mixfix.lean), [src/Lean/Elab/Notation.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Elab/Notation.lean), [src/Lean/Elab/Syntax.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Elab/Syntax.lean) and [src/Lean/Elab/BuiltinNotation.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Elab/BuiltinNotation.lean): from `infixl` to `ParserDescr`.
  - [src/Lean/Elab/Quotation.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Elab/Quotation.lean) (pre-resolution), [src/Lean/Elab/Command.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Elab/Command.lean) (quotation contexts, `elabCommand`), [src/Lean/Elab/Util.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Elab/Util.lean) (`expandMacroImpl?`) and [src/Lean/Elab/Term/TermElabM.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Elab/Term/TermElabM.lean).
  - [src/Lean/ParserCompiler.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/ParserCompiler.lean) and [src/Lean/Syntax.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Syntax.lean).
  - [src/Init/Data/String/Hashable.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Data/String/Hashable.lean) and [src/Std/Data/DHashMap/Internal/Index.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Std/Data/DHashMap/Internal/Index.lean): position hashing and bucket choice.
- slean:
  - [crates/slean-parser/src/safe/types.rs](https://github.com/vjeux/slean/blob/main/crates/slean-parser/src/safe/types.rs), [crates/slean-parser/src/safe/basic.rs](https://github.com/vjeux/slean/blob/main/crates/slean-parser/src/safe/basic.rs), [crates/slean-parser/src/safe/extension.rs](https://github.com/vjeux/slean/blob/main/crates/slean-parser/src/safe/extension.rs), [crates/slean-parser/src/safe/module.rs](https://github.com/vjeux/slean/blob/main/crates/slean-parser/src/safe/module.rs) and [crates/slean-parser/src/safe/entries2.rs](https://github.com/vjeux/slean/blob/main/crates/slean-parser/src/safe/entries2.rs) (the cache-key hash).
  - [crates/slean-grammar/src/lib.rs](https://github.com/vjeux/slean/blob/main/crates/slean-grammar/src/lib.rs) and [crates/slean-grammar/src/term.rs](https://github.com/vjeux/slean/blob/main/crates/slean-grammar/src/term.rs): generated built-in grammars.
  - [crates/slean-data/src/data/trie.rs](https://github.com/vjeux/slean/blob/main/crates/slean-data/src/data/trie.rs), [crates/slean-data/src/data/position.rs](https://github.com/vjeux/slean/blob/main/crates/slean-data/src/data/position.rs) and [crates/slean-data/src/data/lsp_utf16.rs](https://github.com/vjeux/slean/blob/main/crates/slean-data/src/data/lsp_utf16.rs).
  - [crates/lean-types/src/gen/init/prelude.rs](https://github.com/vjeux/slean/blob/main/crates/lean-types/src/gen/init/prelude.rs) (`Syntax` and `SourceInfo` views) and [crates/lean-containers/src/hash_map.rs](https://github.com/vjeux/slean/blob/main/crates/lean-containers/src/hash_map.rs) (bucket choice).
  - Commit [2ecfc1363](https://github.com/vjeux/slean/commit/2ecfc1363): the cache-key hash.
- Papers and projects:
  - Vaughan R. Pratt, *Top Down Operator Precedence*, POPL 1973, [reprinted at github.com/tdop/tdop.github.io](https://github.com/tdop/tdop.github.io).
  - Bryan Ford, [*Packrat Parsing: Simple, Powerful, Lazy, Linear Time*](https://arxiv.org/abs/cs/0603077), ICFP 2002, and [*Parsing Expression Grammars: A Recognition-Based Syntactic Foundation*](https://bford.info/pub/lang/peg.pdf), POPL 2004.
  - Matthew Flatt, *Binding as Sets of Scopes*, POPL 2016, [source of the paper at github.com/mflatt/scope-sets](https://github.com/mflatt/scope-sets).
  - Sebastian Ullrich and Leonardo de Moura, [*Beyond Notations: Hygienic Macro Expansion for Theorem Proving Languages*](https://arxiv.org/abs/2001.10490), IJCAR 2020.
