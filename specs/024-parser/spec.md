**ID**: `024-parser` · **Created**: 2026-12-08 · **Status**: Draft · **Decider**: vjeux · **Owner**: runtime · **Builds on**: spec 001, spec 002, spec 003

# The parser

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

`slean-parser` ports Lean v4.36.0's parser (`src/Lean/Parser`): the parser state and combinators, the built-in grammars, the parser extension, and later the pretty printer and linters (`slean-pp`, slean-elab's `linter` module). Everything downstream reads its output, `Syntax`: the elaborator, macros, the language server, error messages and their positions. So the port has to produce Lean's exact `Syntax` for every input, errors and positions included, and a ported parser must be indistinguishable from Lean's.

Code and data are ported differently (SAFETY.md §4). The combinators and the parser state are code: they're ported by hand from the Lean source, one function at a time. The built-in grammars (`Term`, `Command`, `Do`, `Tactic`, `Level`, `Attr`, `Syntax`) are data: each is generated, as safe calls to the ported combinators, from its definition in the .olean files. Lean's compiled form of a module is never translated into Rust.

## Terms

- **Combinator**: a function that builds or runs parsers (`andthen`, `orelse`, `many`, `symbol`, `leadingNode`, the Pratt loop), defined in `Parser.Types`, `Parser.Basic` and `Parser.Extra`.
- **Grammar definition**: a declaration whose value is a parser built from combinators, such as `Lean.Parser.Term.paren`, together with its formatter and parenthesizer.

## Requirements

- **FR1 — Identical Syntax.** For every input, the ported parser MUST produce Lean's `Syntax`, parse errors, positions and token table. A file's elaboration output, messages included, MUST be Lean's.
- **FR2 — Lean's layout.** The parser state, contexts, caches and token tables MUST keep Lean's object layout, through lean-types' generated views, so compiled Lean code that reads them works unchanged.
- **FR3 — Combinators ported from source.** *(review)* Each combinator MUST be ported by hand from its Lean definition, naming its source file. No combinator may be generated from compiled code.
- **FR4 — Grammars generated from definitions.** Built-in grammar modules MUST be generated from their definitions in the .olean files, as calls to the ported combinators in tier-3 code, and generated in Lean's initialization order. Formatters and parenthesizers are generated the same way. A generated module calls each combinator through its port: grammar-gen reads its callees from the `#[lean_export]` functions of the output's crate and of the crates it depends on (a declaration two of them port is left out), lean-types' externs and those crates' `lean_globals` readers, writing each path as the output's crate reaches it (its own items as `crate::`, a dependency's by name). A written module is hand-maintained (Dec 17 2026: gen-check deleted): rerunning `cargo xtask grammar-gen` rewrites it, and the build catches a port it calls that moved. Until a module is generated this way it MUST stay compiled. The IR MUST NOT be the source of any generated grammar.
- **FR5 — Extension entries in Lean's order.** Parser extension entries (tokens, kinds, categories, parsers) MUST be rebuilt at import in Lean's order, so token tables and category tables, and with them every longest-match and priority decision, are Lean's.
- **FR6 — Switchable (retired Dec 16 2026).** *(review)* The port switch went with the hybrid build (spec 004 FR27): every port is always in use.
- **FR7 — No unsafe.** `slean-parser` MUST compile under `#![forbid(unsafe_code)]` (spec 003 FR1).
- **FR8 — Every global initialized.** A ported module's initializers MUST set every global Lean's initializers of that module set, auto parameters' syntax included (`meta_initialize_*`). A global left unset is read as null by compiled code or the interpreter, and slean crashes.
- **FR9 — Check mode agrees.** In check mode (spec 004 FR2), every ported parser function's results MUST compare with Lean's by value, with no mismatch. That includes the parsers they build: closures are compared by arity and fixed arguments, so a port builds the closures Lean's compiled code builds, with the same fixed arguments.
- **FR10 — Lean's formats and parentheses.** The ported formatter and parenthesizer (`slean-pp`: `Lean.PrettyPrinter.Formatter`, `Lean.PrettyPrinter.Parenthesizer`) MUST produce Lean's `Format` and Lean's parenthesized `Syntax` for every syntax tree (tokens, whitespace, comments, tags, groups, nesting; precedences and categories), and leave Lean's state, with backtracking restoring the state as `FormatterM.orElse`/`ParenthesizerM.orElse` do. Their functions that trace (`checkKind`, `symbolNoAntiquot`, `categoryFormatterCore`, `maybeParenthesize`, `format`, `parenthesize`), `parseToken` and the category parenthesizers stay compiled until traces are ported.
- **FR11 — Registries while importing.** The parser's global registries (`Parser.registerAliasCore` and the alias tables) MUST accept registrations exactly when Lean's `Lean.initializing` holds: `IO.initializing`, or the importing flag, which is set while imported modules' `initialize` declarations run (Mathlib registers parser aliases from `initialize`). Outside both, they MUST refuse with Lean's message.
- **FR12 — States stay exclusive.** A ported combinator MUST NOT keep the parser state, or a closure over it, alive while it runs an inner parser: compiled Lean consumes such a closure (`lean_apply_1`) before the inner parser runs, so the state is updated in place, and a port that keeps it shared copies the whole syntax stack and parser cache at every push and insert (`adaptCacheableContextFn` under `withPosition`, Dec 13: a list of n structure instances parsed in O(n²), 22.1 s for 4,000 against Lean's 0.53 s).
- **FR13 — Generated printers are written compactly.** A module grammar-gen writes with `--emit-pp` MUST define its items through the module's own declarative macros: its functions inside `pp_fns!`, its hoisted closures as `pp_closures!` entries (each the function of the handle and the persistent static `PP_C*` built from it), its name and string literals as `pp_names!`/`pp_strs!` entries; one item a line, broken after a `; ` or `, ` outside literals past 120 columns. The expansion MUST be the items the generator wrote before. Why: 73,149 lines of rustfmt-expanded printers, 20,375 written this way. A module grammar-gen writes with `--emit` (parsers) MUST likewise hold its functions inside its own `parser_fns!` invocation, laid out the same way (a break after an opening `(` too): 18,009 lines of rustfmt-expanded parsers, 9,514 written this way.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `oracle lean-tests`; `oracle lean-bench` | integration |
| FR2 | `review: parser state types come from lean_types::lean::parser::types` (slean-parser src/safe) | review |
| FR3 | `review: each ported function's comment names its Lean source` | review |
| FR4 | `cargo xtask grammar-gen` reads definitions from the .olean (Decoder, never the IR); `grammar_terms_become_safe_calls`, `signatures_and_names`, `formatters_become_handle_calls_and_closures`, `grammar_gen::tests::callees_follow_the_output_crate` (the callee table: own and dependency ports, externs, globals; a port two crates claim and an unreachable crate's left out), `gen_check::tests::grammar_modules_rerun_when_a_port_they_call_changes` (xtask; `grammar-gen --emit-pp` writes the parser modules' formatters and parenthesizers into slean-grammar's src/gen_pp); Lean.Parser.Level generated into slean-grammar (`#![forbid(unsafe_code)]`), its constants exported through export!'s `global` form and levelParser through a port entry: `oracle slean-tests` (tests/lean/parser/level_grammar.lean: the generated parsers' infos and the syntax each parses, read from outside the module); the built-in grammar modules Extra, Attr, Do, Syntax, Tactic and Module.Syntax generated the same way and switched on (point-free definitions eta-expanded from their types, compiled Lean's borrowed parameters taken by reference in `_entry` functions): `oracle lean-tests --landing-gate`; Term.Basic, Term and Command generated but off (`# pending` in ports.txt) until the constants their initializers compute that no generated definition covers are ported, which init! would otherwise run in slean-ir's interpreter; TODO: the module's own registrations reach the generated values (init!), formatters and parenthesizers generated (import!'s `pap`) | unit, integration |
| FR5 | `oracle slean-tests` (tests/lean/parser/token_and_category_tables.lean: the token table and every category's keys, parsers and priorities in order, after `import Lean`) | integration |
| FR6 | `review: retired with the port switch (spec 004 FR27)` | review |
| FR7 | `xtask unsafe-report`: slean-parser is on its forbid list (Lean.Parser.Types and Lean.Parser.Basic on lean-obj and lean-types; closures through import!'s `pap` form) | CI |
| FR8 | `oracle slean-tests` (tests/lean/parser/input_context_auto_param.lean); `oracle lean-tests` | integration |
| FR9 | `oracle lean-tests --landing-gate`: the safe port builds the closures compiled Lean builds (import!'s `pap` over the same functions and lambdas, with the same fixed arguments) | integration |
| FR10 | `oracle lean-tests --landing-gate`; `oracle lean-tests` | integration |
| FR11 | `oracle slean-tests` (tests/lean/parser/alias_registration_importing.lean: a registration under `withImporting` succeeds, one outside initialization and importing is refused with Lean's message) | integration |
| FR12 | `adapt_context_fns_release_their_function_before_the_parser` (slean-parser tests/safe_units.rs: while `p` runs, the object `f` captured has only the test's references) | unit |
| FR13 | xtask `grammar_gen_pp::wrap_tests::long_lines_break_outside_literals`; `cargo check --workspace`; the landing gate's formatter and parenthesizer tests | unit, integration |

## Decision log

### DEC-1 — Code by hand, data generated from definitions

Combinators and the parser state are code, ported by hand one function at a time so `Syntax` comes out identical. Grammars are data: generated as safe calls to the ported combinators from their definitions in the .olean files, where each grammar is a short spine of combinator applications. Rejected: generating grammars from the IR, which yields Lean's compiled form in Rust, with raw pointers and manual reference counting (SAFETY.md §4). Dec 8, 2026.

### DEC-2 — A port sets the globals of every initializer phase

A ported module's runtime and meta initializers set every global Lean's set, including the syntax of auto parameters (`by …` defaults), which only the meta initializer sets. Compiled code and the interpreter read globals by name, and structure instances that omit such a field make the elaborator evaluate it, so a global left unset reads as null and crashes slean. Rejected: running the original's initializer for those globals, which keeps compiled code in the port. Dec 8, 2026. Later on Dec 8, with export!'s module glue (spec 016; spec 002 DEC-8), a swapped module's own compiled initializers set the globals no port computes, and a port sets those it ports (export!'s `global` form).
