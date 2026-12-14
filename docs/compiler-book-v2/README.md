# The Lean compiler book

Start with the [Introduction](chapters/00-introduction/index.md). The book follows one Lean file through the stock Lean compiler, then compares implementation choices in slean. Each chapter has a backbone that introduces its stage, followed by worked examples and deeper articles. The [outline](OUTLINE-current.md) lists the articles and figures.

| Chapter | Subject |
| --- | --- |
| [0. Introduction](chapters/00-introduction/index.md) | Follow a source file through the pipeline. |
| [1. Objects](chapters/01-objects/index.md) | Representation, allocation, ownership and sharing. |
| [2. Syntax](chapters/02-syntax/index.md) | Parsing, source positions, macros and pretty-printing. |
| [3. Environment](chapters/03-environment/index.md) | Module imports, extension states and name resolution. |
| [4. Elaboration](chapters/04-elaboration/index.md) | From syntax to a term, with constraints and metavariables. |
| [5. Search](chapters/05-search/index.md) | Ordering, resource limits and indexes for proof search. |
| [6. Kernel](chapters/06-kernel/index.md) | Type checking, definitional equality and parallel checking. |
| [7. Execution](chapters/07-execution/index.md) | Interpreters, native compilation and the cost of each choice. |
| [8. Storage](chapters/08-storage/index.md) | The layout of a saved `Nat.add`, validation, storage formats and caches. |
| [9. Workbench](chapters/09-workbench/index.md) | Lake traces, edit-time reuse, scheduling and proof states. |

## Read or build

The Markdown is the authoring source. The offline HTML reader adds responsive teaching diagrams, light and dark themes, a searchable-in-page glossary, and chapter and section navigation. The stock implementation baseline is Lean v4.36.0; each chapter's [approval record](book-tools/approved/) binds its exact page hashes, slean review revision and citation evidence. An implementation proposal or a measurement at another revision is identified separately in the text.

See [build and verification](book-tools/README.md) for the assembler, source comparisons, real Chromium checks and publication gates. Build a local copy from this directory. After the Rust dependencies are available and the approved diagram first frames are present:

```text
cargo run --locked --offline --manifest-path book-tools/site/Cargo.toml -- build
cargo run --locked --offline --manifest-path book-tools/site/Cargo.toml -- check
```

Open `book-site/index.html`. Building locally does not publish the book.
