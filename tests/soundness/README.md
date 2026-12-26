# Adversarial Soundness Corpus (spec 014 FR1, FR15, FR20, FR31, FR41, FR42)

Permanent, self-contained adversarial soundness and `.olean` compatibility corpus
exercising the `lean` bridge path (`tests/soundness/lean/`, and
`tests/soundness/native/` for the files that need `native_decide`), the
standalone export path (`tests/soundness/ndjson/`) and whole Lake packages
(`tests/soundness/packages/`). Every landing waits for the files in `lean`, a release for the exports, too;
`native` and the packages are asked on `main` all the time (`When::Main` in `xtask/src/checks.rs`).

Run with:

```sh
cargo xtask oracle soundness-corpus --slean <slean-toolchain-dir> --stock <stock-lean-dir>
```

Continuous adversarial differential fuzz generators:

```sh
cargo xtask oracle soundness-fuzz --slean <slean-toolchain-dir> --stock <stock-lean-dir>
```

Each `.lean` file must exit and print as with stock Lean, and each export must have stock `leanchecker`'s
verdict, but for those that `EXPORTS_APART` in `xtask/src/soundness_corpus.rs` lists.

## Optional `.lean` header directives

- `-- min-lean: X.Y.Z why`: skip when the reference Lean version is older than `X.Y.Z` (the files of `tests/lean`
  too, in `slean-tests`).
- `-- repeat: N`: run `slean` `N` times with fresh environments (for race/speculation repros).
- `-- by-definition-before: X.Y.Z why`: stock Lean before `X.Y.Z` gives another value than the definition of a function that
  the case calls. The exit code and the output by the definition are in the `.out` file beside it: slean is held to them
  there, and stock Lean itself from `X.Y.Z` on. One that has a `main`, and `#eval main` as its last command, is made a program of as
  well, which must write the same.
- `-- by-definition: why`: the same for every version: stock Lean's answer isn't asked, and slean is held to the `.out` file.
- `-- skip-leanchecker`: skip official `leanchecker` `.olean` replay (for files that only run `#eval` meta probes).
- `-- strict-refuses: why`: neither stock Lean nor its `leanchecker` says what is wrong with the file: an `example` is in no
  module, and has no name that `#print axioms` could be asked about. slean's `verify-batch --strict` must refuse it. (It gets
  all the files in one batch, forward and backward, and must say `ok` of those that both accept and whose `#print axioms`
  lines name no axiom but Lean's three.)

## Packages (spec 040 FR95)

`packages/<name>/` is a Lake package that slean and stock Lean both run, each in a copy of its own:

1. `lake build` of its default targets.
2. Each `Warm*.lean`, three times, by `lake env lean`, in a language server and in slean's REPL.
3. `after/` is copied over the package, and `lake build` runs again.
4. Each `Check*.lean`, by `lake env lean`, by `lake build`, and in the same language server and REPL:
   the exit code and the `#print axioms` lines must be stock Lean's (for the REPL, stock `lean`'s).
   A check that begins with `-- slean-refuses-from: X.Y.Z (why)` has a theorem that stock Lean accepts from
   that version on; slean must refuse it in one of these ways at least.
5. `lake build` of each `Replay*.lean`, and `leanchecker` of its module: the exit code must be stock Lean's.
6. Each `Refused*.lean`, whose module stock `leanchecker` refuses once it's built: slean's `lake build` has to refuse it already, with the
   error on the file's line `-- says: ` (DIFFERENCES.md has the difference).

Use one for what a single file cannot reach: a library `lean` loads, or a module that changes between
two runs. `--filter packages/<name>` runs one alone.

## Attribution

`ndjson/conformance.tar.zst` contains the stock-aligned vectors from
`lean4-kernel-conformance` (Apache License 2.0; see `ndjson/LICENSE`).
