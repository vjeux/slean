# Chapter 0 — Introduction to the Lean compiler

*What happens to a Lean file, and what this book is about*

Lean is a programming language and a proof assistant. A Lean file mixes definitions, which are programs, with theorems, whose proofs the system checks. The program that reads such a file, the `lean` executable, is a compiler in the full sense: it parses, resolves names, infers types, searches for proofs, checks them, generates code, and writes a compiled module that other files import.

This book describes how that compiler works, stage by stage, for Lean v4.36.0. It also describes slean, a Rust implementation of the same compiler that aims to produce exactly the same results, and the engineering problems that aim creates. Each chapter covers one stage; each deep dive covers one problem in depth.

## One file, start to finish

Here is a complete Lean file:

```lean
-- Lean source
def two := 1 + 1
theorem two_eq : two = 2 := rfl
```

Two commands, one definition and one theorem. With `pp.explicit` on, stock Lean v4.36.0 prints the definition it built from the first line:

```
-- Lean 4 (stock): the output of #print two with pp.explicit
def two : Nat :=
@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
```

Everything in that term beyond `1 + 1` was reconstructed by the compiler. On its way there, the file goes through these steps:

1. **Imports.** The file has no `import` line, so it imports Lean's core library, `Init`. Lean maps the compiled modules of `Init` and assembles them into an environment: every declaration of the library, and the indexes that its tactics and notation keep ([Chapter 3](../03-environment/index.md)).
2. **Parsing.** Each command is read with the grammar the environment defines, into a syntax tree with byte positions ([Chapter 2](../02-syntax/index.md)). The file's import header is parsed first, before the imports are loaded. Notation such as `+` is expanded by macros, which run as the elaborator meets them.
3. **Elaboration.** The syntax becomes a typed term. The type of `two` was never written: the elaborator gives the literals a placeholder type and settles on `Nat` through the default instance for numerals ([Chapter 4](../04-elaboration/index.md)).
4. **Search.** The instances `instHAdd`, `instAddNat` and `instOfNatNat` were found by type class resolution, a search whose order is part of its result ([Chapter 5](../05-search/index.md)).
5. **Kernel checking.** The kernel, a small independent type checker, checks both declarations. For `two_eq`, it accepts `rfl` as a proof of `two = 2` by computing that both sides reduce to the same value ([Chapter 6](../06-kernel/index.md)).
6. **Compilation.** `two` is compiled, through Lean's intermediate representations, to code that can be run by the interpreter or compiled to native code ([Chapter 7](../07-execution/index.md)).
7. **Storage.** When `lean` is asked to write the module, as in a build, the declarations, the compiled code and every extension's entries go into the module's `.olean` file, which the next file to import it will map. This two-line file has no `module` header; a file that uses the module system is saved instead as separate parts, which can include separate `.ir` data (Chapters [7](../07-execution/index.md) and [8](../08-storage/index.md)).
8. **Builds and editors.** Lake decides which files to rebuild and in what order, and the language server runs the same pipeline incrementally while the file is edited ([Chapter 9](../09-workbench/index.md)).

Underneath every step is the runtime's representation of values: every syntax tree, term and environment is made of Lean objects with reference counts ([Chapter 1](../01-objects/index.md)). Chapter 1 is the substrate of all the other stages, not a step that runs before them.

## The pipeline

The book follows nine stages, one per chapter:

| Chapter | Stage | What enters | What leaves |
|---|---|---|---|
| 1 | Object representation and memory management | requests for values | heap objects, counts and regions that every stage uses |
| 2 | Parsing, macros and source locations | the bytes of one command, the current grammar | a syntax tree with positions, expanded into core syntax |
| 3 | Environments and module imports | a file's imports, the compiled modules on disk | one environment: declarations and extension states |
| 4 | Elaboration and metavariables | syntax, the environment | fully explicit, typed terms |
| 5 | Proof search and automation | goals and instance problems | instances and proofs |
| 6 | Kernel checking and normalization | declarations with their proofs | accepted declarations, added to the environment |
| 7 | Compilation and execution | definitions | intermediate code, native code, results of running it |
| 8 | Module formats and storage | a finished module | `.olean` files and other stored artifacts |
| 9 | Builds, language servers and the REPL | a project, an editor session | built modules, diagnostics, answers |

**Figure 0.1 — The pipeline, stage by stage**

Select a stage to see what it reads and writes for the two-line example.

<!-- figure-spec
kind: interactive (control: clicking one stage of a horizontal strip of nine stages, named exactly as the table's "Stage" column)
shows: below the strip, a panel that changes shape with the selected stage, using the example file: for stage 2, the syntax tree of `def two := 1 + 1` drawn as a tree; for stage 3, an environment lookup, the name `HAdd.hAdd` resolved to its constant; for stage 4, the explicit term printed above with its filled holes highlighted; for stage 6, the kernel's check of `two_eq` as the reduction of both sides to `2`; for stage 8, the module's files drawn as a file listing; each with a plain-text chapter reference.
data: the table above and the example file.
check: every stage has a reads box and a writes box, and the writes of stage 2 are the reads of stage 4's syntax input.
-->

## What is trusted

Of all these stages, only the kernel decides whether a theorem is accepted. The parser, the elaborator, tactics and the search procedures produce proof terms, and in an ordinary checked build the kernel checks each one independently when its module is built.

A bug in any of the other stages can make the system reject a correct proof or produce a wrong term, but not make the kernel accept a proof of a false statement, relative to the axioms in use and the imported environment it trusts. Importing a module trusts that its declarations were checked when it was built (Chapter 3).

The guarantee has limits a reader should know. The kernel checks that a proof proves the statement it was given; a frontend bug that produced a different, well-formed statement could still be proved correctly. And a proof can depend on more than the standard axioms: on axioms a library declares, on hypotheses admitted with `sorry`, or on the result of running compiled code, as `bv_decide` does when it checks a SAT solver's certificate ([Chapter 5](../05-search/index.md#grind-and-bv_decide)). Each of these appears in `#print axioms`; for `two_eq`, stock Lean v4.36.0 reports that it depends on no axioms.

## Where the time goes

For a large project, most of the compiler's time is not spent where a programmer might expect. In one measured profile of a 38,409-file formalization, 85 CPU-hours in all, the shares of CPU time were:

- importing: 42%;
- type class resolution: 19.5%;
- tactics: 11.5%;
- writing `.olean` files: 8.5%;
- interpreting library tactics: 6.6%.

These are shares of that one run's profile, not a universal cost model.

**Figure 0.2 — Shares of the CPU profile of a 38,409-file formalization**

The five measured shares, and what remains.

<!-- figure-spec
kind: static
shows: one horizontal bar for the whole profile, divided into segments for importing (42%), type class resolution (19.5%), tactics (11.5%), writing .olean files (8.5%), interpreting library tactics (6.6%) and the remainder (11.9%), labeled with their shares and titled as one measured run.
data: the five measured shares; the remainder is 100 − 88.1 = 11.9 percentage points.
check: the segments sum to 100%.
-->

Importing dominates because every process rebuilds the same environment from the same files, which is why Chapter 3 spends most of its length on it. Type class resolution and tactics are search, the subject of Chapter 5.

## slean: the same answers

slean is a Rust implementation of the Lean v4.36.0 compiler and its tools, built as a drop-in replacement. It aims for the same messages for the same input, the same declarations, and the same `.olean` files, byte for byte; these are goals that each change is measured against, not a claim about every input. That definition of compatibility constrains every optimization in this book:

1. **Order is output.** The order of imports, and with it every tie between equal-priority instances and `simp` lemmas, decides which candidates searches try first. Reversing just the ties breaks 86% of the files of a 794-file project ([Chapter 5](../05-search/01-ties.md)).
2. **Fresh names are output.** The name generator's counter reaches the bytes of `.olean` files, so a change that creates one name fewer can change the output, even when every returned value is the same ([Chapter 4](../04-elaboration/02-borrowing-hot-paths.md#fresh-names-during-discrimination-tree-lookup)).
3. **Sharing is structure.** Terms are DAGs, and a walk that treats them as trees is exponential in the depth of their sharing. Stock Lean v4.36.0's own `collectDeps` is such a walk: on a tower term it executes 19.22 G instructions at depth 22 and takes 12.8 s at depth 26 ([Chapter 4](../04-elaboration/01-sharing-aware-walks.md)).

Heartbeats are the one dimension slean does not yet match exactly. Lean's limits count allocations, and Lean's own counts vary from run to run: across 10 runs, 676 of 5,663 sampled commands changed their count, by up to 3,050. Where slean's Rust code does work that Lean does with allocations, it charges per step and stays below Lean's count for that work, so those paths cannot make a search reach its limit sooner than in stock Lean ([Chapter 5](../05-search/02-heartbeats.md)).

## How to read this book

Each chapter starts with a backbone that explains its stage from the beginning, then lists its deep dives, each a self-contained article on one problem: what makes it hard, the designs that fail, and the one that works, with measurements. The backbones can be read in order; the deep dives can be read in any order.

- **Code** is labeled with its origin: `Lean 4 (stock)` quotes Lean v4.36.0's source, `slean (Rust)` quotes slean, `Compiled IR` shows Lean's compiler output, `Lean source` is a program to run, and `Illustrative` marks code written for the explanation.
- **Figures** are static diagrams unless an interaction shows something a static picture cannot; an interactive figure usually has a single control.
- **Status lines** at the top of each deep dive say whether a mechanism is on by default, opt-in, proposed, or measured and not adopted.
- **The glossary** defines the Lean terms that recur across chapters.

## Sources

- Lean 4 v4.36.0: [src/Init/Prelude.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean) and [src/Init/Notation.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Notation.lean) (the definitions behind the example).
- slean:
  - [README.md](https://github.com/vjeux/slean/blob/main/README.md): what slean is.
  - [README.md at 2eeb24446](https://github.com/vjeux/slean/blob/2eeb24446/README.md): the CPU profile of a 38,409-file formalization.
  - [ARCHITECTURE.md](https://github.com/vjeux/slean/blob/main/ARCHITECTURE.md): the reversed-tie measurement.
  - [src/Lean/Meta/FunInfo.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Meta/FunInfo.lean) in Lean v4.36.0 and commit [356279dc9](https://github.com/vjeux/slean/commit/356279dc9): the tower-term measurements.
  - [specs/001-compatibility/spec.md](https://github.com/vjeux/slean/blob/main/specs/001-compatibility/spec.md): the definition of compatibility and the variation of Lean's own heartbeat counts.
