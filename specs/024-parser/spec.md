**ID**: `024-parser` · **Created**: 2026-12-08 · **Status**: Draft · **Decider**: vjeux · **Owner**: runtime · **Builds on**: spec 001, spec 002, spec 003

# The parser

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

`slean-parser` ports Lean v4.36.0's parser (`src/Lean/Parser`): the parser state and combinators, the built-in grammars, the parser extension, and later the pretty printer and linters (`slean-pp`, `slean-linter`). Everything downstream reads its output, `Syntax`: the elaborator, macros, the language server, error messages and their positions. So the port has to produce Lean's exact `Syntax` for every input, errors and positions included, and a ported parser must be indistinguishable from Lean's.

Code and data are ported differently (PORT-DESIGN.md, SAFETY.md §4). The combinators and the parser state are code: they're ported by hand from the Lean source, one function at a time. The built-in grammars (`Term`, `Command`, `Do`, `Tactic`, `Level`, `Attr`, `Syntax`) are data: each is generated, as safe calls to the ported combinators, from its definition in the .olean files. Lean's compiled form of a module is never translated into Rust.

## Terms

- **Combinator**: a function that builds or runs parsers (`andthen`, `orelse`, `many`, `symbol`, `leadingNode`, the Pratt loop), defined in `Parser.Types`, `Parser.Basic` and `Parser.Extra`.
- **Grammar definition**: a declaration whose value is a parser built from combinators, such as `Lean.Parser.Term.paren`, together with its formatter and parenthesizer.
- **Off**: a port disabled with `SLEAN_RUST`, so that Lean's compiled module runs instead.

## Requirements

- **FR1 — Identical Syntax.** For every input, the ported parser MUST produce Lean's `Syntax`, parse errors, positions and token table. A file's elaboration output, messages included, MUST be Lean's.
- **FR2 — Lean's layout.** The parser state, contexts, caches and token tables MUST keep Lean's object layout, through lean-abi's generated views, so compiled Lean code that reads them works unchanged.
- **FR3 — Combinators ported from source.** *(review)* Each combinator MUST be ported by hand from its Lean definition, naming its source file. No combinator may be generated from compiled code.
- **FR4 — Grammars generated from definitions.** Built-in grammar modules MUST be generated from their definitions in the .olean files, as calls to the ported combinators in tier-3 code, and generated in Lean's initialization order. Formatters and parenthesizers are generated the same way. Until a module is generated this way it MUST stay compiled. The IR MUST NOT be the source of any generated grammar.
- **FR5 — Extension entries in Lean's order.** Parser extension entries (tokens, kinds, categories, parsers) MUST be rebuilt at import in Lean's order, so token tables and category tables, and with them every longest-match and priority decision, are Lean's.
- **FR6 — Switchable.** Each ported module MUST be switchable off with `SLEAN_RUST`. With it on, off, or any one module off, outcomes MUST be identical.
- **FR7 — No unsafe.** `slean-parser` MUST compile under `#![forbid(unsafe_code)]` (spec 003 FR1).
- **FR8 — Every global initialized.** A ported module's initializers MUST set every global Lean's initializers of that module set, auto parameters' syntax included (`meta_initialize_*`). A global left unset is read as null by compiled code or the interpreter, and slean crashes.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `oracle lean-tests`; `oracle lean-bench` | integration |
| FR2 | `review: parser state types come from lean_abi::lean::parser::types` | review |
| FR3 | `review: each ported function's comment names its Lean source` | review |
| FR4 | TODO: the grammar generator and a test that it reads definitions, not IR | unit |
| FR5 | TODO: a test comparing the token and category tables after import with Lean's | unit |
| FR6 | `oracle lean-tests`; TODO: a test that runs a sample with the ports on, off and each one off | integration |
| FR7 | TODO: `xtask unsafe-report` with slean-parser on its forbid list | CI |
| FR8 | `oracle slean-tests` (tests/lean/parser/input_context_auto_param.lean); `oracle lean-tests` | integration |

## Decision log

### DEC-1 — Code by hand, data generated from definitions

Lean's parser modules hold two kinds of declarations: combinators, which are code, and grammars, which are data built by calling them. The coordinator's GO (Dec 8) assigned the parser to the runtime track: combinators ported one by one so `Syntax` comes out identical, built-in parser data generated. A first generator read the IR and emitted Lean's compiled form as Rust: 71k lines for `Parser.Term`, with raw pointers and manual reference counts (5687b50). SAFETY.md §4 rejected that, and it was reverted (83c5bfa). Grammars are generated from their definitions in the .olean files instead, as safe combinator calls. Dec 8, 2026.

### DEC-2 — A port sets the globals of every initializer phase

On Dec 8 a full Mathlib build segfaulted in four files (Mathlib.Tactic.Linter.Style, UnusedTactic, DocString, Batteries.Tactic.Trans) with the `Lean.Parser.Types` port alone. Lean's `meta_initialize_Lean_Parser_Types` sets the auto parameter of `InputContext.endPos_valid` (`by simp`) and `InputContext.mk._auto_1`. The port's meta initializer set nothing. Mathlib's linters build `InputContext`s without that field, so the elaborator evaluated the unset global through the interpreter. Lean's tests and lean-bench never do this. The port now sets both, and slean-tests holds a minimized file. The same gap in another port (`Lean.ScopedEnvExtension`'s two `Descr.name._autoParam`) was reported to its owner. Dec 8, 2026.
