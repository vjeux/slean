# Chapter 9 — Builds, language servers and the REPL

*Rebuilding only what changed: for a whole library, for the file open in an editor, and for a machine prover's stream of attempts*

This chapter covers the work around a single file. The inputs are a workspace of thousands of modules, a stream of edits to the file open in an editor, and, for machine provers, a stream of proof attempts against one environment. The outputs are up-to-date module files (Chapter 8), diagnostics for the open file, and an answer to every attempt.

The goal is the same each time: the work should grow with what changed, not with the size of the library. Lean's tools reach it at the level of files and commands; slean's additions reach for single declarations, and keep processes warm between requests.

## Three workloads

Three numbers frame the problem:

| Workload | Measured cost in Lean v4.36.0 |
|---|---|
| A `lake build` of Mathlib with nothing to do | 18,249 jobs; 3.06–5.99 s on a 40-core machine |
| A one-line proof edit at the 63rd of 275 commands in `Mathlib/Order/Basic.lean` | 213 commands elaborated again by the language server |
| A pool of REPL processes checking proof attempts | one imported Mathlib in each process |

*From slean's incremental-compilation design, Lake notes and REPL specification, which record these measurements on Mathlib v4.36.0.*

Each row has its own mechanism in Lean: Lake's traces for builds, snapshots for the editor, and the REPL's environment ids for provers. Each avoids some repeated work, and each still repeats more than the change requires, for reasons the rest of this backbone explains.

## Lake's traces

Lake decides whether a module needs building by comparing *traces*. A trace is a hash with a caption and the traces it was computed from:

```lean
-- Lean 4 (stock): src/lake/Lake/Build/Trace.lean, BuildTrace
public structure BuildTrace where
  caption : String := ""
  inputs : Array BuildTrace := #[]
  hash : Hash
  mtime : MTime
  deriving Repr
```

A module's trace mixes the inputs Lake tracks: the hash of its source file, the Lean version, its options, its package, and, for each import, the provider's artifact trace selected for that edge and, mixed separately, the transitive import trace selected for that edge. For an ordinary import, the second is the trace of the public imports the provider re-exports.

The result is the module's `depHash`. Lake writes it, with the input tree and the hashes of the outputs, to a `.trace` file next to the outputs, and writes each output's hash to a `.hash` file beside it.

What an edge uses depends on how the importer imports. For a provider in Lean's module system, an ordinary import mixes the provider's public `.olean`; a `meta` import adds its IR signature and IR; an `import all` mixes the server and private parts and the IR too, with a transitive trace of its own. An importer outside the module system mixes all the import artifacts Lake selects for the provider.

Mixing uses Lean's 64-bit `mixHash`, and an input that contributes nothing, such as an empty list of options, has the nil hash 1,723, which the trace files print as `00000000000006bb`. A small workspace built with stock `lake` shows the shape. Its module `Demo.B` imports `Demo.A` with an ordinary `public import`, and its trace's inputs include:

| Input caption | Hash |
|---|---|
| `Demo.A:importArts` | `a9b605efd541b667` |
| `Demo.A transitive imports (public)` | `00000000000006bb` |
| `Lean 4.36.0, commit 611c117b…` | `bd5dd4b1191d6a49` |
| the source file `Demo/B.lean` | `d5b1066c6edab1b4` |
| `options` | `00000000000006bb` |
| `Module.name: Demo.B` | `cba837317005fb53` |

> **Figure 9.1 — How `Demo.B`'s trace sees its import** *(static)*
>
> - **Concept:** an ordinary importer's trace takes its import's own public `.olean` through one named input, and the imports that import re-exports through another; the private and server parts enter neither.
> - **Content:** a pruned tree of `Demo.B`'s trace with the root `depHash` `f43a88700c4b3e89`. One branch `deps` holds `imports`, which holds two leaves: `Demo.A transitive imports (public)` and `Demo.A:importArts`. Separate branches hold the Lean version, the source file, the options and the module's name; a note "other inputs omitted" marks the rest. Beside the `importArts` leaf, a callout shows how its hash was calculated: `mixHash` of the nil hash and `Demo.A.olean`'s hash. `Demo.A`'s private and server parts are drawn apart, with no edge into the tree.
> - **Caption:** An ordinary importer sees its import's public `.olean` and, separately, the public imports it re-exports.
> - **By hand:** the nil hash is 0x6BB = 6 × 256 + 11 × 16 + 11 = 1,723. `Demo.A.olean`'s hash is `87670c0858999d90`, and `mixHash(1723, 0x87670c0858999d90)` = `a9b605efd541b667`, the `importArts` input. The root `depHash` mixes this with every other input.

The `.trace` files make a no-op build a matter of reading files and recomputing hashes. Lake still runs one job per module and facet: a Mathlib build with nothing to do counts 18,249 jobs, two per module for 9,117 modules plus 15, and takes 3.06–5.99 s on 40 cores.

## Early cutoff

The mixing rule above is what makes Lake's early cutoff work: a rebuild stops at an importer when the inputs its edge uses, the provider's selected artifact trace and the transitive trace selected for that edge, are unchanged. For an ordinary import, the artifact trace Lake hands importers is that of the provider's public `.olean` file:

```lean
-- Lean 4 (stock): src/lake/Lake/Build/Module.lean, Module.computeExportInfo, abridged
def Module.computeExportInfo (mod : Module) : FetchM (Job ModuleExportInfo) := do
  (← mod.elabArts.fetch).mapM (sync := true) fun arts => do
    let input ← (← mod.input.fetch).await
    let importInfo ← (← mod.importInfo.fetch).await
    let artsTrace := BuildTrace.nil s!"{mod.name}:importArts"
    return {
      srcTrace := input.trace
      arts := ⟨#[#[arts.olean.path]]⟩
      artsTrace := artsTrace.mix arts.olean.trace
      transTrace := importInfo.transTrace
    }
```

In Lean's module system, theorem proofs live in `.olean.private`. So an edit that changes a proof, and nothing public in the module, rebuilds the edited module and leaves its ordinary importers' traces unchanged: Lake replays them instead of rebuilding. The small workspace shows it with stock `lake`, for successive versions of `Demo.A`'s one theorem, `two : 1 + 1 = 2`, and for two importers, one ordinary and one with `import all`:

| Proof of `two` | Public `.olean` hash | Rebuilt, ordinary importer | Rebuilt, `import all` importer |
|---|---|---|---|
| `rfl` | `2120eeb2e874dacc` | first build | first build |
| `Eq.refl 2` | `87670c0858999d90` | `Demo.A`, `Demo.B`, `Demo` | `Demo.A`, `Demo.B` |
| `by rfl` | `87670c0858999d90` | `Demo.A` | `Demo.A`, `Demo.B` |
| `by decide` | `87670c0858999d90` | `Demo.A` | `Demo.A`, `Demo.B` |

*Two separate workspaces, one per importer, built with stock Lake and Lean v4.36.0; `Demo.A`'s hashes are the same in both. In the second, `Demo.B` imports `Demo.A` with `import all`, which does not re-export it, so the root `Demo` sees only `Demo.B`'s public part, which these edits leave unchanged.*

The `import all` importer rebuilds whenever a part its edge uses changes, and each of these proof edits changed `Demo.A`'s private part. The cascade then stops at the root, whose edge to `Demo.B` uses `Demo.B`'s public part, unchanged, and no re-exported import.

In the ordinary workspace, `Demo.B`'s own public `.olean` keeps the hash `1785864c2a87b22b` in all four versions, yet the root rebuilds at `Eq.refl 2`. `Demo.B` re-exports `Demo.A` through `public import`, so the root's trace also mixes `Demo.B transitive imports (public)`, which moves from `0feab56ac59e82d7` to `097d07534d4af9ea` with `Demo.A`'s public part, while `Demo.B:importArts` stays `daa6ef0ab9831668`.

The second row is the other surprise. Lean infers the `@[defeq]` attribute for a theorem whose proof is syntactically `rfl`, when the attribute's checks succeed, as they do for `two`. The tag marks the theorem as a definitional equality that `dsimp` can use when the theorem is among its rewrite rules, and it is part of the public `.olean`. Lean's documentation of the attribute gives the escape: write `:= (rfl)` instead to suppress this.

> **Figure 9.2 — Proof edits and two kinds of importer** *(interactive)*
>
> - **Concept:** in this workspace, a proof edit rebuilds an importer exactly when it changes an input that importer's trace uses.
> - **Initial state:** `Demo.A`, an ordinary importer `Demo.B` and an `import all` importer `Demo.B′`, with the proof `rfl`, `Demo.A`'s public hash `2120eeb2…`, and a `@[defeq]` tag drawn in its public part.
> - **Control:** one slider over the four proofs, `rfl`, `Eq.refl 2`, `by rfl` and `by decide`. Each step shows `Demo.A`'s public and private hashes and marks each importer built or replayed: at `Eq.refl 2` the tag disappears, the public hash becomes `87670c08…`, and both importers rebuild; at the last two steps only the private hash changes, `Demo.B` is replayed and `Demo.B′` rebuilds.
> - **Caption:** Early cutoff follows the artifacts an edge uses: here, a public attribute for one importer and the private part for the other.
> - **By hand:** each build has 8 jobs, two per module plus the package's and the library's. At `by rfl` and `by decide`, the public hash stays `87670c08…` while the private hash changes, from `9945e603…` to `a26d21a8…` to `cb227660…`.

The same mechanism has a larger blind spot: a proof can add public constants. In one recorded experiment, a proof in `Mathlib/Order/Basic.lean` asked for the equation lemma `Ne.eq_def` of an imported definition, which Lean created on demand and the module then exported publicly. Statements-first scheduling, the fifth deep dive, runs into the same fact.

## The language server

Lean's language server is a *watchdog* process plus one *file worker* process per open file. The watchdog keeps each file's current text, forwards most requests to the file's worker, and restarts a worker that reports its imports changed, which also frees the imports the worker held. In a Lake project, a new worker asks `lake setup-file` for the file's imports, building them unless the server was told never to build dependencies, then imports them.

A worker keeps a tree of *snapshots*: the header, then the state after every command. After an edit, it reuses every snapshot before the first changed command and elaborates every command from there on.

Finding the first changed command takes care, since an edit can change how the commands before it parse. Lean's notes give examples, such as deleting a space after `private` so that it fuses with the next keyword. The worker therefore keeps a command's old snapshot without reparsing only when the parser position saved after the second following command, trailing whitespace included, still lies before the first changed character; otherwise it reparses the command and keeps the old result when the new syntax compares equal, positions included.

Inside a command, the elaborator reuses parts of a proof through promises. Lean's note on incremental elaboration describes the mechanism and its limit: reuse rests on syntactic checks, while "ideally we would decide what can be reused during command elaboration using strong hashes over the full state and inputs."

> **Figure 9.3 — Snapshots after an edit at command 62** *(static)*
>
> - **Concept:** the server reuses the commands before an edit and elaborates every command after it, whatever those commands read.
> - **Content:** a horizontal strip of the 275 command snapshots of `Mathlib/Order/Basic.lean`, numbered from 0, for one proof edit. Commands 0–59 drawn grey ("kept"), 60–61 hatched ("reparsed, unchanged"), command 62 in rust ("edited"), and 63–274 in slate ("elaborated again").
> - **Caption:** For this one-line proof edit, the server elaborates everything below it.
> - **By hand:** 60 kept + 2 reparsed and unchanged = 62 commands keep their elaboration; 275 − 62 = 213 are elaborated again, the edited command and the 212 after it.

The 212 commands after the edit are elaborated again although, as recordings of their reads show in the first deep dive, almost none of them read anything the edit changed.

## REPLs for machine provers

Machine provers drive Lean through the community REPL: a Lean program that reads JSON requests on its standard input and writes JSON responses. A request either runs a command, in a fresh environment or in one a previous response named, or runs a tactic on a proof state that a `sorry` left behind:

| Request | Response |
|---|---|
| `{"cmd" : "def f (x : Unit) : Nat := by sorry"}` | the `sorry` with `"proofState": 0` and its goal `x : Unit ⊢ Nat`, a warning, and `"env": 0` |
| `{"tactic": "apply Int.natAbs", "proofState": 0}` | `"proofState": 1` with the goal `x : Unit ⊢ Int` |
| `{"tactic": "exact -37", "proofState": 1}` | `"proofState": 2` with no goals |

Environments and proof states can be pickled to files and unpickled into another session. Prover harnesses keep pools of REPL processes and send each attempt to a free one. Each process holds its own elaboration state for its imported Mathlib, although processes can share the pages of mapped module files, and each checks one attempt at a time.

## The design space of incremental builds

Build tools differ in how they decide what is out of date, and in what they keep between runs.

- **Timestamps.** Make rebuilds a target older than an input. It is cheap, rebuilds needlessly when a file is touched without changing, and can miss a change whose file carries an older time.
- **Content hashes.** Lake and Shake compare hashes of inputs, so restoring a file's content restores its build (Mitchell, 2012).
- **Action graphs with remote caches.** Bazel keys each action by a digest of its inputs, and its remote cache keeps results in a content-addressable store, so machines share results.
- **Query-based incrementality.** Salsa, used by rust-analyzer, and Adapton record which queries a computation made and recompute only those whose inputs changed; *Build Systems à la Carte* classifies such systems by how they schedule and rebuild (Hammer and others, 2014; Mokhov, Mitchell and Peyton Jones, 2018).
- **Resident workers.** Bazel's persistent workers and Gradle's daemon keep a compiler process warm across builds, so start-up and imported state are paid once.
- **Interface-first compilation.** OCaml compiles a module's `.mli` file into a compiled interface that dependents type-check against, and GHC's `hs-boot` files give a module an interface written ahead of its implementation, which is how GHC breaks import cycles.

Lean's traces sit in the second group, at file granularity, and two common assumptions about them are wrong.

First, Lake's traces are not hermetic: they cover files and options, not environment variables, and code run during elaboration can read the environment. Mathlib's `says` tactic does:

```lean
-- Lean source: Mathlib v4.36.0, Mathlib/Tactic/Says.lean, the elaborator of `says`, abridged
  let verify := says.verify.get (← getOptions) ||
    !says.no_verify_in_CI.get (← getOptions) && (← IO.getEnv "CI").isSome
```

With both options at their defaults, setting `CI` makes `X says Y` also run `X` and check its suggestion. In one full build, 10 Mathlib modules that use `says` produced files that differed from Mathlib's CI-built cache, under identical traces.

Second, heartbeats depend on history. `maxHeartbeats` counts allocations, and a hit in the type class cache that persists across commands avoids the allocations of the search it replaces. So a command's heartbeat count depends on what earlier commands put in that cache, and a cached result must restore the cache state a clean build would have.

## Measured dead ends

Four shortcuts fail for measured reasons:

- **Reuse keyed on whole extensions.** Recording which environment extensions each command reads, and treating any write to one as a change, reports 62 commands reusable after the command-62 edit and the 212 after it invalidated, the same 212 that Lean's server elaborates again with the edited command. Every command reads about ten extensions whole, and a declaration with a namespace prefix pushes and pops a scope, which writes about a hundred scoped extensions without changing their contents.
- **Versions that count writes.** Giving an extension a new version per write, instead of per change of content, reported all 274 other commands reusable in one recording, and is unsound: two writers of the same count can leave different contents.
- **Skipping proofs at the file level.** In one experiment, elaborating `Mathlib/Order/Basic.lean` with its theorems' proofs replaced by `sorry` took 1.59 s instead of 1.99 s, but its public `.olean` held 385 constants instead of 386.
- **One daemon shared by several import sets.** A resident process that served files with two different import sets panicked in Mathlib: a process runs each imported module's initializers once, and an extension registered by one import is unknown to environments imported before it.

## Builds, daemons and the REPL in slean

slean keeps Lean's file formats, traces and protocols, and adds five mechanisms, each with its own status:

1. **Builds that match Lake's traces, where covered.** `slean build` and slean's native `lake` compute Lake's `depHash` bit for bit and write `.trace` files in Lake's format, so either tool sees the other's build as up to date; slean's `lake` hands what it does not cover to Lean's own Lake.
2. **A resident daemon, opt-in.** With `SLEAN_DAEMON=1`, a check of one file or a `lake build` goes to a warm process that keeps imports and snapshots between requests, and prints what a cold run prints.
3. **Recorded reads, an opt-in measurement.** Each command runs in a frame that records what it read, with fingerprints; the daemon's opt-in fast path uses the recordings to skip commands an edit cannot affect.
4. **A compatible REPL, and proof-state snapshots.** `slean repl` aims to answer exactly as the community REPL does, and checks independent requests in parallel; its extensions and slean's server's snapshot methods are opt-in additions.
5. **Statements-first scheduling, planned.** Starting dependents before their imports' proofs are done needs per-declaration outputs, which file-level tools cannot provide.

> **Core invariant:** each mechanism is required to give the result of doing the work again: a reused command, a served check and a no-op build must each match a clean run, and a mechanism that cannot tell declines and does the work.

## The deep dives in this chapter

1. **[Recorded reads](01-recorded-reads.md)**: frames, read kinds, keyed reads and content versions, and how far each kind of keyed read takes reuse on the command-62 edit.
2. **[The resident daemon](02-resident-daemons.md)**: one daemon per binary, Lean-relevant environment and file header; snapshots reused while imports keep their identity; the fast path; `lake build` through a warm process.
3. **[Builds that match Lake's traces](03-lake-exact-builds.md)**: `depHash` bit for bit, no-op and full Mathlib builds, byte-identical artifacts, and the critical-path scheduler.
4. **[The REPL and proof-state snapshots](04-snapshots-and-repl.md)**: the protocol, pipelined checks, and branching from a captured proof state.
5. **[Statements-first scheduling](05-statements-first.md)**: why proofs cannot simply be skipped, and what per-declaration scheduling would need.

## Sources

- Lean 4 v4.36.0:
  - [src/lake/Lake/Build/Trace.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/lake/Lake/Build/Trace.lean): `BuildTrace`, `Hash.nil` and mixing.
  - [src/lake/Lake/Build/Module.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/lake/Lake/Build/Module.lean): import traces for each kind of import (`ModuleImportInfo.addImport`), `computeExportInfo` and the module's parts.
  - [src/include/lean/lean.h](https://github.com/leanprover/lean4/blob/v4.36.0/src/include/lean/lean.h): `lean_uint64_mix_hash`.
  - [src/Lean/DefEqAttrib.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/DefEqAttrib.lean): `@[defeq]` and theorems proved by `rfl`.
  - [src/Lean/Server/Watchdog.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Server/Watchdog.lean) and [src/Lean/Server/FileWorker/SetupFile.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Server/FileWorker/SetupFile.lean): the watchdog, file workers and `lake setup-file`.
  - [src/Lean/Language/Lean.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Language/Lean.lean): the notes on incremental parsing and incremental command elaboration.
- Lean community:
  - [leanprover-community/repl, README.md](https://github.com/leanprover-community/repl/blob/1b9fdf8ab81e52ba8651207c07e405129de2ffbe/README.md), at the commit tagged v4.36.0: the REPL's protocol and pickles.
  - [mathlib4, Mathlib/Tactic/Says.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Tactic/Says.lean), at the commit tagged v4.36.0: `says` and the `CI` variable.
- slean:
  - [INCREMENTAL.md](https://github.com/vjeux/slean/blob/main/INCREMENTAL.md): Lean's incremental mechanisms, the read kinds and their measurements, the determinism contract, the Lake-compatible build and the daemon's measurements.
  - [LAKE.md](https://github.com/vjeux/slean/blob/main/LAKE.md): Lake's job count for a no-op Mathlib build.
  - [specs/030-incremental-build/spec.md](https://github.com/vjeux/slean/blob/main/specs/030-incremental-build/spec.md): recording, reuse and the daemon.
  - [specs/031-lake/spec.md](https://github.com/vjeux/slean/blob/main/specs/031-lake/spec.md): slean's `lake`.
  - [specs/034-repl-compat/spec.md](https://github.com/vjeux/slean/blob/main/specs/034-repl-compat/spec.md): REPL compatibility.
- Projects and papers:
  - Neil Mitchell, [*Shake before building*](https://api.crossref.org/works/10.1145/2364527.2364538), ICFP 2012; DOI 10.1145/2364527.2364538, linked to its Crossref bibliographic record.
  - Matthew A. Hammer, Khoo Yit Phang, Michael Hicks and Jeffrey S. Foster, [*Adapton: composable, demand-driven incremental computation*](https://api.crossref.org/works/10.1145/2594291.2594324), PLDI 2014; DOI 10.1145/2594291.2594324, linked to its Crossref bibliographic record.
  - Andrey Mokhov, Neil Mitchell and Simon Peyton Jones, [*Build systems à la carte*](https://api.crossref.org/works/10.1145/3236774), ICFP 2018; DOI 10.1145/3236774, linked to its Crossref bibliographic record.
  - [salsa-rs/salsa](https://github.com/salsa-rs/salsa/tree/5928b80363e73e0fdfd2020592e104a9ac1af594): Salsa.
  - [bazelbuild/bazel, site/en/remote/persistent.md](https://github.com/bazelbuild/bazel/blob/e7c1a162c818fb041b64a3531836813db48f5b77/site/en/remote/persistent.md): Bazel's persistent workers.
  - [gradle/gradle, gradle_daemon.adoc](https://github.com/gradle/gradle/blob/daece9dbc5b79370cc8e4fd6fe4b2cd400e150a8/subprojects/docs/src/docs/userguide/running-builds/gradle_daemon.adoc): Gradle's daemon.
  - [bazelbuild/remote-apis, remote_execution.proto](https://github.com/bazelbuild/remote-apis/blob/9e084d0e43e717128ee72b5be584a7ba33e8006b/build/bazel/remote/execution/v2/remote_execution.proto): Bazel's action cache and content-addressable storage.
  - [ocaml/ocaml, manual/src/cmds/comp.etex](https://github.com/ocaml/ocaml/blob/74a76cc2f2588eb18a443a60918f040838292ac7/manual/src/cmds/comp.etex): OCaml's compiled interfaces.
  - [ghc/ghc, docs/users_guide/separate_compilation.rst](https://github.com/ghc/ghc/blob/6d779c0fab30c39475aef50d39064ed67ce839d7/docs/users_guide/separate_compilation.rst): GHC's `hs-boot` files.
