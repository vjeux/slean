# Incremental compilation

The design of slean's incremental build: what each query records as read, fingerprints and early cutoff, outputs and replay, the store and the server. The contract is [spec 030](specs/030-incremental-build/spec.md) (Lake compatibility: [spec 031](specs/031-lake/spec.md)); where this document and the specs differ, the specs win. Section 13 records the decisions taken.

slean's build is an incremental compiler whose unit of work is a declaration, not a file:
- Work is redone only when something it actually read changed.
- Results persist on disk and are shared across machines.
- One resident engine serves the command line, the editor and CI.
- An incremental build always produces exactly what a clean build produces.

## 1. What Lean v4.36.0 already does

Everything below is in the `v4.36.0` sources and is the starting point, not something to reinvent.

| Mechanism | Where | What it gives | Limit |
|---|---|---|---|
| Command snapshots | `Language/Lean.lean`, Notes [Incremental Parsing] and [Incremental Command Elaboration] | The server keeps the state after every command and restarts at the first changed command (reparsing from two commands before the edit). | Everything after the edit point is redone, even when it read nothing that changed. Reuse inside a command rests on syntactic checks (`eqWithInfo`, which also compares positions); the note says reuse should ideally be decided "using strong hashes over the full state and inputs". |
| Tactic snapshots | `Elab/Tactic/BuiltinTactic.lean`, `Term.withNarrowedArgTacticReuse` | Promise-based snapshot trees inside proofs, for opted-in combinators. | Server only, in memory, same position required. |
| Parallel proofs | `Elab.async` (`CoreM.lean`), `Environment.addConstAsync`, `MutualDef.lean` `elabAsync` | A theorem's signature is committed first and its proof is elaborated and kernel-checked in a task. | Within one process and one file. |
| Per-command hygiene | `Elab/Command.lean` `withInitQuotContext` | The quotation context is `<module>.<hash of the command text>._hygCtx` and `nextMacroScope` restarts for every command, so hygienic names do not depend on earlier commands. | Collisions are resolved against `usedQuotCtxts`, a read of earlier commands. |
| Per-declaration aux names | `CoreM.lean` `DeclNameGenerator`, `withDeclNameForAuxNaming` | `_proof_1`, `match_1`, ... are numbered under the declaration's name, checked for conflicts against the environment. | The conflict check is an environment read (including negative lookups). |
| Recorded dependencies | `CoreM.lean` `RecordedDeps`, `recordExtGenAccess`, `getRecordedOption`; `Environment.lean` `isRecordingDeps`, `declChangeLog`, `logWrites`, `trackGen`; `Meta/SynthInstance.lean` | The type class cache persists across commands. A query records the options it read, the generation of each generation-tracked extension it read (instances, unification hints) and is validated against a log of declaration-keyed writes (reducibility, ...). Reads of anything else panic while recording. | In memory, one file. Coarse: any new instance invalidates every cached query. This is the closest prior art: slean generalizes it to keyed reads, content fingerprints and persistence. |
| Realized constants | `Environment.realizeConst`, `realizeValue`, `EnvExtension.replay?` | Equation lemmas, matchers etc. are created on demand in a context that makes the result independent of which branch asked first. Extensions touched inside a realization provide a `ReplayFn` that replays the change onto another environment. | In memory. |
| Module system | `.olean`, `.olean.server`, `.olean.private`, `.ir.sig`, `.ir`; `withExporting` | Statements and exposed definitions are separated from proofs. Declaration ranges are not exported (`declRangeExt`: `exported := #[]`). | Written once per file, at the end. |
| Lake early cutoff | `lake/Lake/Build/Module.lean` (`computeExportInfo`, `ModuleImportInfo.addImport`) | A module's trace mixes the hash of each import's public `.olean` (plus transitive traces), so a proof-only edit does not rebuild dependents. `.trace` files (`schemaVersion` `2025-09-10`) hold `depHash` and output hashes. | File granularity. A no-op `lake build` of Mathlib v4.36.0 takes 3.3 to 6.1 s on a 40-core machine (4 runs after `lake exe cache get`). |

Prior art outside Lean, and what slean takes from each:
- **rustc incremental:** fingerprints of query results, red-green marking, early cutoff, spans stored relative to their item so that moving an item does not invalidate it; `-Z incremental-verify-ich` re-runs cached queries to check them.
- **Salsa** (rust-analyzer): queries memoized with their dependencies, durability levels (library inputs change rarely and are validated in bulk), backdating when a recomputed result is unchanged.
- **Build Systems à la Carte / Shake:** verifying traces (a result is valid if every recorded dependency still has its recorded value) and constructive traces (cached results are found from their inputs, enabling shared caches).
- **Bazel:** an action cache (key to result digest) over a content-addressed store, remote execution and caching, hermetic actions.
- **Buck2 DICE:** a versioned computation graph shared by concurrent requests in one daemon; transactions see a consistent version.
- **Turbopack:** function-level persistent caching inside a resident engine.
- **Hack and Flow saved states:** download a state for a nearby revision, then recheck only what changed locally.

## 2. Model

The engine is a graph of **queries**. A query is a deterministic function of its **key** and of the values it **reads**. While a query runs it owns a **frame**; every read of shared state made in the frame is recorded with a **fingerprint** of the value seen. The frame ends with an **output** (the result and its effects) and the output's fingerprint.

A cached output is valid when every recorded read still has its recorded fingerprint ("verifying trace"). Reads are kept in the order they happened, deduplicated by read key (the first fingerprint wins, as in `recordExtGenAccess`), and validated in that order with early exit. Reads of state the frame wrote itself are not dependencies (as in `RecordedDeps.base`).

When a query is re-run and its output fingerprint is unchanged, its dependents stay valid (**early cutoff**, rustc's "green").

### Queries

| Query | Key | Output |
|---|---|---|
| `header(file)` | the header's syntax | imports, module flags |
| `imports(closure)` | the ordered import closure and each module's interface fingerprint | the imported environment (a slean-db image) |
| `parse(file, i)` | the text from the command's start, the parser-state fingerprint | the syntax of command `i`, its end, the next parser state |
| `command(file, i)` | the command's syntax (position-free, section 4), the scope (namespace, `open`s, options, universe names, `variable`s, section attributes), the module name | effects on the scope and the environment, messages |
| `statement(decl)` | as `command`, for the header part of a declaration | the signature (`ConstantVal`) and the effects of elaborating it |
| `body(decl)` | the statement's fingerprint and the body syntax | the value or proof, auxiliary declarations, messages |
| `realize(forConst, name)` | the constant it is realized for | the realized constants (equation lemmas, matchers, `_proof_` lemmas, ...) |
| `check(decl)` | the declaration's fingerprint | the kernel's verdict (a certificate) |
| `codegen(decl)` | the definition and the IR it reads | IR, C |
| `lint(linter, command)` | the command's syntax and info trees | messages |
| `export(module)` | the outputs of all its commands | `.olean` parts, `.ilean`, `.ir.sig`, `.ir` |

Non-declaration commands (`open`, `namespace`, `section`, `variable`, `set_option`, `attribute`, `notation`, `macro`, `syntax`, `#eval`, `#check`, ...) are `command` queries. A `mutual` block is one query. `statement` and `body` exist where Lean already separates them (`addConstAsync`: theorems today, every declaration kind eventually); elsewhere a declaration is a single `command` query.

## 3. Reads

Every read of shared state goes through a small set of **choke points**, each recording one read kind:

| Read | Key | Fingerprint | Choke points in Lean's code |
|---|---|---|---|
| `Const` | name, part (`exists`, `kind`, `interface`, `body`) | absent, or the hash of that part | `Environment.find?`, `findAsync?`, `findConstVal?`, `findTask`, `contains`, `containsOnBranch`, `isConstructor`, `hasExposedBody`, `getModuleIdxFor?` |
| `ConstSet` | scope (imported, local, prefix) | hash of the set of names | iteration: `Environment.constants`, `getLocalConstantInfos`, `const2ModIdx` |
| `Ext` | extension | the extension state's fingerprint | `EnvExtension.getState` (every extension read ends here) |
| `ExtKey` | extension, key | hash of the value found, or absent | `MapDeclarationExtension.find?`/`contains`, `TagDeclarationExtension.isTagged`, `ParametricAttribute.getParam?`, `EnumAttributes.getValue`, `KeyedDeclsAttribute.getEntries` (macros and elaborators keyed by syntax kind), aliases, reducibility status |
| `Index` | index, node path, key | Merkle hash of the child subtree, or absent | one trie step of `DiscrTree.getMatch`, `getUnify`, `getMatchWithExtra` (instances, simp lemmas, unification hints, `ext`, ...) |
| `IndexAll` | index, node path | Merkle hash of the node | a wildcard step that visits all children |
| `Option` | option name | the value, or absent | `getRecordedOption` (exists since v4.36.0 for type classes), `Option.get` |
| `Realized` | for-constant, name | the realized constants' hash | `realizeConst`, `realizeValue` |
| `TcCache` | the query's cache key | hit or miss | lookups in the type class cache that persists across commands (`Environment.synthCache`), and in any other cache that outlives a command |
| `Source` | file | the file's hash | `getFileMap`/input-string access outside the command's own text (module linters such as Mathlib's `longFile`) |
| `Position` | file | the command's absolute start (line, column) | absolute positions that flow anywhere other than the relocated outputs of section 4 |
| `FreshIdBase` | file | the name generator's counter at the command start | an `_uniq` number that reaches an output (an anonymous `?m.123` printed in a message) |
| `IoFile` | path | the content hash | `include_str`, file reads in `#eval` and elaborators |
| `IoEnv` | variable | the value | `IO.getEnv` |
| `Volatile` | | never matches | time, randomness, processes, network: the query is never cached |
| `Global` | `IO.Ref` id | write version | a write by one frame to a ref created outside it (initialize-time or by another frame), when another frame reads it |

Precision comes from keyed reads; **completeness comes from the choke points**. `Environment` has a private constructor and every extension read goes through `EnvExtension.getState`, so a read that has no keyed accessor still records `Ext` (the whole extension) and is correct, only coarser. Following Lean's own `isRecordingDeps`, a read inside a frame that bypasses recording is a bug that panics in debug builds, and the oracle's edit replay (section 10) is the backstop.

**Constant reads and proof edits.** Fields of a `ConstantInfo` are read by projection, which no hook can see, so the part recorded is decided at the lookup. Lean already separates the two kinds of lookup: type inference uses `findConstVal?` (`getConstVal`, signature only, which also avoids blocking on proofs still being elaborated), while `find?` (`getConstInfo`, 299 uses in Lean's sources) returns everything. `findConstVal?` records `Interface`. `find?` records `Body` for definitions, whose values the elaborator unfolds, and `Interface` for theorems: by proof irrelevance, elaboration does not look at proofs, except in readers such as `collectAxioms` (`#print axioms`) and `#print`, which record `Body` themselves. Without this, every later proof that mentions a lemma of the same file would depend on that lemma's proof, and editing a proof would re-elaborate most of the file. A tactic that reads another theorem's proof through `find?` is the risk, and the edit-replay oracle tests for it. Across modules the question does not arise: a public import does not even contain theorem proofs (the module system exports theorems as axioms).

**Measured read sets (Dec 8 2026).** The patched reference Lean with `slean-hooks` preloaded (`lean-patches/README.md`) records what each command of `Mathlib/Order/Basic.lean` reads: 275 commands, a median of 126 distinct reads per command (90th percentile 242, maximum 930), in all 15552 extension reads, 11763 existence checks (mostly name resolution trying each open namespace and macro scope), 5495 `find?`, 3990 `findConstVal?` and 3041 `findAsync?` lookups. 1005 of the constants read are imported theorems seen as axioms (the module system's public view), and 43 commands look a theorem up with `find?` (`@[to_dual]` translating a proof, for example). Two findings shape B2:
- Every command reads about ten extensions whole: the macro and command-elaborator tables, `declRangeExt`, the linters' state, Mathlib's tactic-analysis framework.
- A declaration whose name has a namespace prefix (`theorem Ne.lt_of_le`) is elaborated inside that namespace, and the scope's push and pop write all of the roughly 100 scoped extensions without changing what any of them contains.

So with whole-extension reads, a one-line proof edit at command 62 invalidates all 212 later commands, exactly the 213 that Lean's server re-elaborates (`slean-hooks-report --compare`). Precision needs keyed hooks in the accessors those reads go through, fingerprinting the entries found, which a scope's push and pop leave unchanged. Adding them round by round, each time to the accessors behind the most frequent first stale read (same edit, same file, Dec 8 2026):

| hooks added | reused | invalidated |
|---|---|---|
| whole-extension reads only | 62 | 212 |
| keyed reads: `KeyedDeclsAttribute.getEntries` (by syntax kind), `MapDeclarationExtension.find?`/`contains`, `TagDeclarationExtension.isTagged`, parametric attributes, `isReservedName` (by name) | 62 | 212 |
| IR declarations, extra module uses, namespaces, reducibility status | 62 | 212 |
| the write-once checks inside `insert`/`tag`/`setValue`, enum attributes, class and structure info | 67 | 207 |
| linters in a frame of their own (they only produce messages); a scope's push and pop as bookkeeping, neither read nor write | 107 | 167 |
| type class instances by query (`getInstances`, keyed by the query with free variables and metavariables numbered by appearance) | 112 | 162 |
| namespace activation as bookkeeping unless the namespace has scoped entries; unification hints by query | 128 | 146 |
| persistent extensions versioned by content (their entries for the module after each command) instead of by writer; a write that adds no entry still makes readers depend on its writer | 156 | 118 |
| `end_local_scope`'s `setDelimitsLocal` as bookkeeping; an `open` that activates scoped entries as a function of the namespace and the entries, not of the command's other inputs | 195 | 79 |
| keyed cache lookups (auxiliary lemmas by type, matchers by value, equation theorems, the code generator's caches and visibility sets, tags of local declarations); a module's imported entries not recorded, since they are the same on every elaboration | 270 | 4 |

From the 128 row on, the counts were checked against the commands' outputs (the constants each command adds, with their types and values, and its messages): every reused command produces the same outputs in both runs, and so does every invalidated one, so ideal reuse for this edit is 274.

Lean's server reuses 62. The last 4 recordings each hold a read the new run did not make (an IR declaration lookup that an earlier command's cache now answers), which the comparison cannot check; the engine validates a recording by redoing its reads against the current environment (section 10), which checks such reads directly. So for a proof edit, precise reads bring reuse close to its limit, where only the edited command reruns. Third-party extensions needed nothing special: Mathlib's `to_dual` translation table, a Batteries `NameMapExtension` that no Lean patch can key, stopped invalidating once extensions were versioned by content, which slean's frontend gets from its per-command entry deltas (section 5). Two lessons for slean's own recording: extensions can share a name (every extension made by `mkOrderedDeclSetExt` is named after it), so reads are keyed by extension index; and hooks must not change a function's ownership of its arguments (an identity hook on a borrowed `env` makes the caller's `env` owned, a different calling convention for already compiled code), which `lean-patches-check` catches.

**slean's own recording** (section 11: the Rust ports record, the command frames come from `lean-patches/0070`; `SLEAN_LOG=record`, `cargo xtask record-report`), on the same edit with a Mathlib built by the release toolchain (275 commands, 1 edited; Dec 8 2026):

| extension versions | reused | invalidated |
|---|---|---|
| by write count (unsound: a version must follow content) | 274 | 0 |
| by the writing command's inputs | 62 | 212 |
| by content: entries, state diffs, net no-op writes dropped | 70 | 204 |
| also for `sync` and `async` extensions, whose before-states the checked environment holds (they were versioned by inputs: every `section` and `open` wrote `macroAttribute`) | 118 | 156 |
| keyed declaration maps and tags (`MapDeclarationExtension.find?`/`contains`/`insert`, `TagDeclarationExtension.isTagged`/`tag`, in the Rust `Lean.EnvExtension`) | 269 | 5 |
| keyed compiler phase extensions (`Lean.Compiler.LCNF.PhaseExt`'s lookups and saves, measured with a patch held until SAFETY.md's generated export glue exists, since it is FFI code); a key's version follows its final value in the writing command (a declaration saved twice, the first time before its fresh ids are normalized) | 274 | 0 |

That is the ideal for this edit: only the edited command reruns. Local constants record their fingerprints (`const_added`, from the Environment port's `registerConstAdded`). On a 9-command file, inserting a comment at the top (every position moves) leaves all 9 reusable, and editing a definition invalidates exactly the theorem about it. Hygienic names contain the main module's name, so a file is only comparable with itself under the same module name.

**Order is part of what is read.** The values stored at a trie node are kept in the order the environment presents them, which in Lean is the depth-first post-order of the importing file's own import list (`importModulesCore`), then local insertion order; slean-db reproduces that order per environment. The Merkle hash covers the order, so an `Index` read captures the order of the candidates the lookup saw: reversing the tie order among equal-priority instances or simp lemmas breaks 86% of the files of a 794-file project, and with order in the fingerprint a cache entry is never reused where the order differs. Correctness does not depend on which order rule Lean or slean uses; sharing does: two files reuse each other's results for a lookup when the candidates it saw come out in the same order, which holds whenever their modules keep the same relative order. slean reproduces Lean's import order exactly (ARCHITECTURE.md); a canonical order would only be a later opt-in.

**Keys never contain process-local ids.** Names, not `ModuleIdx`; node paths as key sequences, not pointers; positions relative to the command.

Recording cost: one thread-local load and branch when no frame is active. Inside a frame, a read appends `(kind, key id, fingerprint)` to a per-thread buffer; fingerprints are precomputed and stored next to the data (constants, trie nodes, extension states), so recording never hashes on the hot path.

Frames follow tasks: when elaboration spawns a task (`Elab.async`, `wrapAsync`), the runtime gives the task the spawning frame, or the new frame of the proof query it starts.

## 4. Positions

Moving a declaration (editing the proof above it) must not invalidate it. Elaboration sees true absolute positions, exactly as in Lean; the cache stores outputs with positions **relative to the command start** and relocates them when replaying:
- message ranges (line delta; columns unchanged except on the command's first line, whose start column is part of the key)
- info trees and `.ilean` references (byte delta and line delta)
- `declRangeExt` entries
- labeled `sorry` tags (`Meta/Sorry.lean` `mkLabeledSorry` embeds line and column in a `Name` inside the term), rewritten in the output terms

These sinks call position conversion through an unrecorded entry point. Relocation happens on the structured data, before rendering: rendered message text embeds `file:line:col`. Every other use of `FileMap.toPosition`, `utf8PosToLspPos` or the input string records `Position` (or `Source`), so a query that really depends on its absolute position is keyed by it. A raw byte offset copied into a term without going through `FileMap` cannot be seen by the recorder; the oracle's shift test (section 10) looks for it.

Trailing whitespace and comments belong to the syntax of the preceding command. The `command` key hashes the syntax without trailing trivia (`unsetTrailing`, as Lean already does for the header); a query that inspects trivia (whitespace and command-start linters) records `Source`.

Fresh ids: `Command.State.ngen` is not reset per command, so `?m.123` in a message depends on how many ids earlier commands used. The pretty printer records `FreshIdBase` when it prints an anonymous metavariable or free variable number. Elaboration must not otherwise depend on absolute id values (for example by iterating a hash map keyed by `MVarId` in hash order); the oracle's shift test checks this too.

## 5. Outputs, deltas and replay

The output of a `command`, `statement` or `body` query is a **delta**:
- constants added (with their kernel certificates)
- extension entries added, per extension, in order, as olean entries (`α`): the same data `exportEntriesFn` and `toOLeanEntry` produce, so a delta is a fragment of an `.olean`
- scope changes (namespace, `open`s, options, `variable`s, section stack, scoped-extension activations)
- messages, info trees (optional), declaration ranges, all relocatable
- the entries the query added to caches that outlive a command (the type class cache), so that replay restores exactly the cache state a clean build would have

Replaying a cached command applies its delta to the environment: constants are added without re-checking, entries through `ofOLeanEntry` + `addEntry` (scoped extensions), `addEntryFn` (simple persistent extensions, where `α = β`), or an adapter. An extension that is modified but has no replay path makes its writers **non-replayable**: they are always re-elaborated (still correct). In a resident process, Lean's own `EnvExtension.replay?` (`ReplayFn`, used by `realizeConst`) replays in-memory changes for extensions that define it. The frontend publishes the list of extensions written by Lean and Mathlib with their replay status, and that list is where precision work goes.

A module's `.olean` parts are concatenations of its commands' public, server and private deltas, so `export` is cheap and its early cutoff is exact: a proof edit changes only private deltas, hence only `.olean.private`. (One exception exists today: a proof can realize a constant for an imported definition, such as `Ne.eq_def`, which the module then exports publicly; see section 9.)

**Extension inventory, first pass** (registrations in Lean v4.36.0 and in Mathlib v4.36.0 with its dependencies):
- Entry-based persistent extensions replay from their olean entries: simple persistent extensions (about 36 registrations in Lean, 9 in Mathlib and its dependencies), scoped extensions (42 and 17, through `ofOLeanEntry`), map and tag declaration extensions (32 in Lean), tag, parametric and enum attributes (37 and 12), and `KeyedDeclsAttribute` tables (macros and elaborators; `ofOLeanEntry` evaluates the declaration).
- General persistent extensions (about 41 and 6) need an adapter each, or their writers stay non-replayable.
- About 20 non-persistent extensions in Lean, 3 in Mathlib and its dependencies, fall into three groups. Registries filled from builtin references at initialization (pretty-printer functions, parser aliases, category parsers, reserved-name predicates) are not written by commands. Declaration-keyed maps that log their writes (`logWrites`: equation and match-equation tables, structure info, sparse `casesOn`) are part of deltas. Caches are the subtle group: `AuxLemma` and the matcher cache in `Match.lean` reuse an existing auxiliary lemma or matcher with the same type, so the names a command produces depend on what earlier commands put in them. They must be part of deltas too, or a re-elaborated command would choose different names than a clean build.

## 6. Fingerprints

- BLAKE3, truncated to 128 bits, for everything persisted or shared across machines, over a canonical serialization: names as strings, levels and expressions structurally, no ids or pointers. In-memory tables use fast non-cryptographic hashes. Lake's 64-bit hashes are kept only where Lake compatibility needs them (section 9).
- Constants: an `interface` hash and a `body` hash. A body belongs to the interface exactly when the module system exports it (exposed definitions, abbreviations and reducible definitions, instances, and whatever else v4.36.0 exports); otherwise statement and body are split, as for theorems. Dependents normally record only `interface`. The kernel can unfold a theorem's value during definitional-equality checks (theorems have a value and opaque hints, so they unfold last but do unfold), so a check that unfolds a theorem records `body` for it; only such dependents see a proof edit.
- Terms: slean-term hash-conses every expression with a cached 64-bit structural hash for its own tables. slean-db computes a 128-bit content hash for every imported term node at database build time (memoized per node, covering binder names, binder infos and metadata, which all change elaboration), and a generic structural hash of every olean object (tag, scalar bytes, child hashes), which gives every extension entry a canonical fingerprint without typed decoders. slean-build uses the same functions for local terms, memoized per term id.
- Extensions: an order-sensitive rolling hash of the entries added, updated on write; imported entries contribute per-module hashes in the environment's module order. Entries are hashed by their data and declaration names; closures inside entries (the values of `KeyedDeclsAttribute`) are identified by the declaration that defines them.
- Discrimination trees: every node stores a Merkle hash of its ordered values and children, updated along the path on insert.
- Outputs: the hash of the delta (positions relative).

## 7. Determinism contract

What a query does must be a function of its key and its recorded reads. Concretely:
- **Tie order** is whatever the environment presents (Lean's import order today), and is captured by `Index` fingerprints.
- **Heartbeats.** `maxHeartbeats` counts allocations, and in Lean v4.36.0 a hit in the type class cache that persists across commands is free, so how many heartbeats a command uses depends on what earlier commands put in that cache. Two invariants are fixed: slean's clean build gives the same verdicts as Lean v4.36.0, and an incremental build equals a clean build. So slean keeps Lean's semantics: a command's delta includes the cache entries it added, replay restores them, and every lookup in a cache that outlives a command is a recorded read (`TcCache`, hit or miss). A replayed command therefore saw exactly the cache state a clean build would give it. Heartbeat sub-budgets (Aesop's per-rule limits, for example) make this matter beyond the final verdict, which is why lookups are recorded rather than estimated. Charging hits their original cost would make cache state irrelevant, but it changes Lean's semantics; it is allowed only if the oracle shows zero verdict changes on Lean's tests, lean-bench, grh-compact and Mathlib.
- **Positions and fresh ids:** section 4.
- **I/O** is recorded (`IoFile`, `IoEnv`) or makes the query `Volatile`. `initialize` runs at import time, so its effects belong to the importing environment; `#eval` output is a message. This matters in practice: Mathlib's `X says Y` tactic reads the `CI` environment variable and, when it is set, runs `X` instead of `Y`, so 10 Mathlib modules get different proofs and `.ilean` files on CI than locally (section 9). Lake's traces do not include environment variables, so Lake's cache cannot tell the two builds apart; slean's cache keys include the `IoEnv` read.
- **Global mutable state:** writes to `IO.Ref`s that outlive the frame are recorded (`Global`) by the runtime; refs created inside the frame (`StateRefT` state) are free.
- **Parallelism:** results do not depend on scheduling. `Elab.async` already reports messages in snapshot-tree order.
- **Pointer-keyed structures** (`PtrMap`, `ptrAddrUnsafe`) may only affect speed, never results.

## 8. The store

The store lives in slean-db's mapped files; the build track owns its schema.
- **Content-addressed blobs:** deltas, certificates, IR, messages, keyed by output fingerprint.
- **Action cache:** query key fingerprint to a short list of `(recorded reads, output fingerprint)` entries. Several entries per key let a query keep results for several environments (two branches, two import orders).
- **Sharing:** blobs and action-cache entries are immutable and machine-independent, so a remote store is a plain key-value service, like Mathlib's cache but per declaration. A machine fetches only the entries whose reads validate locally. Library inputs (an imported Mathlib) validate in bulk through their interface fingerprints, Salsa-style durability.
- **Trust:** a downloaded delta contains constants; they are re-checked by the kernel unless their certificate was produced by a trusted builder, as Mathlib's cache trusts CI today. `slean check` can re-verify anything from the store.
- **Retention:** LRU by last validation, per machine.

## 9. B1: file-level builds, Lake-compatible

B1 delivers `slean build` before slean's frontend exists, running the reference `lean` per file.
- **Configuration:** `lakefile.toml` is read directly; `lakefile.lean` is translated once by the reference `lake` (`lake translate-config toml`, which keeps the declarative part) and cached by the lakefile's hash. Workspace and manifest semantics follow Lake: `lake-manifest.json`, `packagesDir`, `require` resolution in Lake's breadth-first order, library roots and globs, `leanOptions`, `moreLeanArgs`, `weakLeanArgs`, `platformIndependent`. A library whose `needs` or `extraDepTargets` name targets written in Lean (ProofWidgets' JavaScript build) gets that part of its trace from Lake: one module's `depHash` as Lake computes it (`lake query +M:depHash`) determines the unknown hash exactly, because `mixHash` is a bijection in each argument; the result is cached by the package's file metadata and checked against every other module of the library. Executables, `extern_lib`, `precompileModules`, dynlibs and the artifact cache are not supported yet and are refused, never approximated.
- **Traces:** slean computes Lake's `depHash` bit for bit (Lean's string hash and `mixHash`, applied in Lake's mixing order) and writes `.trace` and `.hash` files in Lake's format, so a build by either tool is a no-op for the other. Verified: slean computes the stored `depHash` of all 9117 modules of Mathlib v4.36.0 (`slean build --dry-run`), and `crates/slean-build/tests/lake_compat.rs` checks both directions on a workspace with module-system, non-module, `meta import`, `import all` and path-dependency cases.
- **Early cutoff:** as in Lake, a dependent's trace mixes the import's public `.olean` hash, so a rebuilt module whose public `.olean` is byte-identical stops the cascade.
- **No-op speed:** a no-op build stats and reads the sources, `.trace` and `.hash` files in parallel and recomputes every trace. Measured on Mathlib v4.36.0 (9117 modules, 40 cores, 5 interleaved runs): 0.38 to 0.40 s, against 3.06 to 5.99 s for `lake build`. A state file holding each module's source fingerprint (size, mtime, inode), parsed imports and last `depHash` can remove most of that I/O when needed; the resident server (B4) removes the rest.
- **Scheduler:** a DAG scheduler that starts the ready module with the longest remaining path first, weighting modules by their build time in the previous build (`.lake/slean/durations.json`), or by source size when unknown, with one `lean` process per job.
- **Full build (Dec 8 2026, 40 cores):** from Mathlib's dependencies already built, `slean build -j 40` builds the 8713 Mathlib modules in 11 min 19 s of wall time (6.7 CPU hours, 36 cores busy on average), with no failure, and `lake build --no-build` then reports everything up to date. `lake build` from the same state, run right after, takes 12 min 1 s with the same CPU time (one run each; slean's first build has no durations yet and schedules by source size). Of the 60991 artifacts (`.olean` parts, `.ilean`, `.ir`, `.c`), 60972 are byte-identical to Mathlib's CI-built cache, for both builds. The other 19 belong to 10 modules that use Mathlib's `says` tactic, which behaves differently when the `CI` environment variable is set (section 7); with `CI=1`, `Mathlib/Data/WSeq/Basic.lean` reproduces the cache's files exactly. Local builds are deterministic: that module gives identical files over 7 runs with 1 to 40 threads.
- **Where the full build's time goes:** a second `slean build`, scheduled by the first one's measured times, takes 11 min 13 s (673 s), 6 s less. `slean build --critical-path` explains why: weighted by the measured times, the longest chain of dependent modules is 672 s long (156 modules, from Mathlib's linters through analysis and number theory to the root module `Mathlib`), and all modules together take 25580 s, 640 s on 40 cores. The build runs at both bounds at once, so no file-level schedule can do much better; what remains is per-file speed (slean's frontend) and starting dependents before the proofs of their imports are done (statements first, B3), which shortens that chain.
- **Experiment, statements first at file level (measured Dec 7 2026, negative):** Lean's `debug.proofAsSorry` elaborates theorems with `sorry` proofs. If the public `.olean` of such a run were byte-identical to the real one, dependents could start on it while the proofs are checked. On `Mathlib/Order/Basic.lean` it is not: the run takes 1.59 s instead of 1.99 s, and its public `.olean` has 385 constants instead of 386. The missing one is `Ne.eq_def`, an equation lemma of an imported definition that `realizeConst` created while elaborating a proof and that the module then exports publicly. So proofs can add public constants, which also means a proof edit can change a public `.olean` and defeat Lake's early cutoff. Realized constants are functions of the constant they are realized for, so slean fingerprints them by content (`Realized` reads), not by the module that happened to realize them first; statements-first scheduling has to come from slean's frontend (B3), not from the reference `lean`.

## 10. Verification

All through the oracle track's harness:
- **Edit replay (B2 gate):** random edit sequences on a corpus (edit a proof, edit a statement, add or delete a declaration, insert blank lines, add an `open` or an instance, reorder imports, rename a file), each followed by an incremental build and a clean build. Everything is compared: `.olean` parts byte for byte, `.ilean`, `.ir`, messages with positions, and per-declaration exports.
- **Shift test:** insert blank lines and dummy commands before every declaration; outputs must be equal after relocation. Catches unrecorded position and fresh-id dependence.
- **Determinism:** build twice from scratch, with different thread counts, and compare.
- **Lake trace oracle (B1):** `depHash` equality with Lake on every Mathlib module; `lake build --no-build` succeeds after `slean build`, and the reverse.
- **Verify mode:** like rustc's `-Z incremental-verify-ich`, `slean build --verify` re-runs a sample of cache hits and compares outputs.
- **Read-set check (before F2):** slean's own recording (`SLEAN_LOG=record`, section 11) records every command's reads (first measured on the patched reference `lean` with the `slean-hooks` recorder, deleted on Dec 13). Run on a file before and after an edit, the commands whose recorded reads all kept their fingerprints are the ones B2 would reuse; their outputs (messages, added constants) must be unchanged too, or a read is missing from the hooks. This measures B2's reuse on real Mathlib edits and tests the hooks' coverage before slean's frontend exists.

## 11. Interfaces asked of each track

The read-recording API lives in `slean-build` (`slean_build::record`, implemented with an in-memory verifying-trace action cache):

```rust
pub type Fp = u128;
pub struct Frame; // per query; made current on a thread, shared with the query's tasks
pub enum ConstPart { Exists, Kind, Interface, Body }
pub enum Read {   // keys are content fingerprints, never process-local ids
    Const { name: Fp, part: ConstPart },
    ConstSet { scope: Fp },
    Ext { ext: Fp },
    ExtKey { ext: Fp, key: Fp },
    Index { index: Fp, path: Fp, key: Fp },
    IndexAll { index: Fp, path: Fp },
    Option { name: Fp },
    Realized { for_const: Fp, name: Fp },
    TcCache { key: Fp },
    Source, Position, FreshIdBase,
    IoFile { path: Fp }, IoEnv { name: Fp },
    Global { ref_id: u64 },
    Volatile,
}
/// Records a read in the current frame; a no-op when no frame is current.
pub fn record(read: Read, fp: Fp);
/// Marks state the current frame wrote, so that its own later reads are not dependencies.
pub fn wrote(read: Read);
/// Re-evaluates reads when validating a cached entry; implemented by whoever owns the data.
pub trait ReadSource { fn fingerprint(&self, read: &Read) -> Option<Fp>; }
```

Two ways reach that API, one per stage:

- **Measurement, against the reference** (Dec 8-13, deleted with `slean-hooks` on Dec 13): `lean-patches/recording/` (opt-in, `cargo xtask lean-build --recording`) added `@[extern "slean_hook_*"]` identities at the choke points of section 3 to Lean's own code; `libslean_hooks.so`, preloaded into the patched `lean`, recorded what each command read and wrote (section 3's measurements). The hooks pass existing values through and allocate nothing, but any hook changes the code the compiler generates around it (specializations included), so this set is never linked into slean: the default `lean-patches/` that slean links hold only function hooks, and `lean-patches-check --heartbeats --allocs` checks that set against the release. A patch must also not change the IR signature of any function, borrow annotations included (Mathlib's compiled IR calls Lean's functions by name, `_redArg` variants included); `lean-patches-check` compares every declaration's signature.
- **Production, on the ports**: the Rust ports of the choke-point modules call `slean_build::record` and `wrote` themselves (a thread-local check when no frame is current, no Lean allocation, so heartbeats are unaffected): `Lean.Environment` (`find?`, `findAsync?`, `findConstVal?`, `contains` → `Const`; `getState` → `Ext`, or `ExtKey` for the keyed accessors; `setState`/`modifyState` → `wrote`), then `EnvExtension`, `ScopedEnvExtension`, `KeyedDeclsAttribute` and `DiscrTree` (`Index`), options (`Option`), the runtime's I/O primitives, and the frontend's command driver for the frames. The build track proposes each module's calls as a small interface patch to its owner. The measurement set is the specification: the oracle runs the recorder on the reference and slean's recording on the ports over the same files and compares the per-command read and write sets, which must give the same reuse decisions (section 3's 270 of 275 on the `Order/Basic` edit).

**The recording contract of the Environment and extension ports** (`slean_record`; each call is one branch when recording is off). Versions are what make reuse precise: a command's writes move them by content, so a re-elaborated command that writes the same content invalidates nothing.
- Constants: `find?`/`findAsync?`/`findConstVal?`/`contains` of a local constant → `record_local(name_fp, part)`; `registerConstAdded` → `const_added(name_fp)` (its fingerprint is set from the defining command's inputs at the command's end).
- Whole-state reads (`getState` and everything that iterates a state) → `record_ext(ext_fp)`.
- Keyed reads, for accessors that look up one key (`MapDeclarationExtension.find?`/`contains` and its write-once check in `insert`, `TagDeclarationExtension.isTagged`, `ParametricAttribute.getParam?`, `EnumAttributes.getValue`) → `record_ext_key(ext_fp, key_fp)` instead of the whole-state read.
- Entry writes (`PersistentEnvExtension.addEntry`, and every inlined caller that adds one entry: `MapDeclarationExtension.insert`, `TagDeclarationExtension.tag`, `SimplePersistentEnvExtension.addEntry`) → `write_ext_entry(ext_fp, entry_fp(entry))`; for a keyed insert, `write_ext_key(ext_fp, key_fp, entry_fp(value))`, which also versions the whole state. The state write that implements it must not be recorded again.
- Other state writes (`modifyState`, `setState`, `modifyStateCore`) → `write_ext_state(ext_fp, idx, before)` with the state before the write: at the command's end slean_record versions it by `diff_fp(after, before)` (no difference: a net no-op; else by the difference's content). Only when the state is out of reach (an async branch) → `write_ext(ext_fp)`, versioned by the command's inputs.
- Positions: commands after an edit move, so anything a command stores with absolute positions (`declRangeExt`, messages, info trees) differs after a length-changing edit. The frontend's port keeps them command-relative (section 4) so their content, and versions, do not change.

- **Build track (owner of this document):** the `slean_build::record` API, the recorders and their interface patches to the ports; the inlining, allocation, heartbeat and signature checks; the extension replay inventory; the engine, the store and the scheduler.
- **Frontend** (agreed):
  - frames around `command`, `statement`, `body`, `realize` and `lint`
  - linking the build track's patch set (section 13) at the choke points of section 3, then recording natively as those parts move to Rust
  - relocatable sinks (section 4)
  - after F2, a per-command entry point over Lean's own `Elab.Command` functions: elaborate a command given a scope, an environment and its syntax, returning the delta (by diffing the environment: local constants, and per-extension entries via `exportEntriesFn`) and the messages
  - delta replay (section 5); the build track writes the inventory of extensions and their replay status, from the frontend's runtime list of registered extensions
- **Olean/db** (agreed):
  - 128-bit fingerprints for every imported term node, constant (interface and body) and extension entry, computed at database build time
  - Merkle-hashed index nodes, with values in the environment's own module order
  - storage for section 8: a memory-mapped append-only blob file and an action-cache file (open addressing on 128-bit keys, values are short entry lists), one writer and many readers under a file lock, crash-safe appends; the build track owns the schema
  - `.olean` parts assembled from per-command deltas
- **Kernel** (agreed):
  - `check` returns its read set: `Interface` for types, `Body` for every unfolding, including recursor, quotient and literal rules
  - check results as certificates keyed by the declaration's fingerprint and its read set
  - deterministic resource accounting
- **Runtime:**
  - the current frame propagated to spawned tasks
  - I/O primitives recording `IoFile`, `IoEnv` and `Volatile`
  - `IO.Ref` writes across frames recorded as `Global`
  - heartbeat counts identical to Lean's runtime, since verdicts at the limit depend on them
- **IR:** `codegen` reads (`.ir.sig` and inlined bodies) and deterministic output.
- **Oracle:** the harness of section 10.

## 12. Server

`slean serve` (B4) is one process per workspace holding the engine, the imported images and all caches. The command line and CI talk to it over a local socket; editors talk to it through Lean's language server protocol (including Lean's extensions: `$/lean/fileProgress`, `$/lean/plainGoal`, `$/lean/rpc/*`, so the VS Code extension works unchanged). An edit invalidates the edited file's parse and the queries whose reads changed; queries are prioritized by the cursor's position and by the files open in editors, Salsa-style cancellation stops work whose inputs changed again. Info trees and interactive data are kept for open files and recomputed on demand otherwise.

**First step (done):** Lean's server builds the imports of an opened file by running `$LAKE setup-file <file> -` with the file's header on stdin (`src/Lean/Server/FileWorker/SetupFile.lean`). `slean setup-file` implements that protocol with slean's builder, and `slean serve` starts the reference `lean --server` like `lake serve` does, with `LAKE` pointing at slean. So an editor pointed at `slean serve` already gets slean's import builds and its sub-second up-to-date checks. Tests: the setup JSON equals `lake setup-file`'s on module-system, non-module, `meta`/`import all`, stdin-header and lakefile cases, and an LSP session through `slean serve` builds an unbuilt import and elaborates the file without errors. The rest of B4 replaces the reference server's file workers with slean's engine. Prior art on the client side: lean-beam, bundled with the Lean v4.36.0 toolchain, which keeps Lean's language server running for scripted clients and agents (`run-at`, `goals`, `hover`, `sync`).

**Second step (done): the resident daemon for the command line** (spec 030 FR11-FR17, `crates/slean-build/src/daemon/`, Lean side in `crates/slean-driver/src/daemon.rs`). With `SLEAN_DAEMON=1` (or `slean --daemon File.lean`), `slean File.lean` sends its command line to `slean daemon` over a Unix socket, starting the daemon on first use; the daemon runs `runFrontend`'s steps with the file's previous snapshot as `old?`, as the language server's file worker does on an edit, so Lean's language processor reuses the imported environment and every command before the first change, and a new file with the same imports starts from another file's snapshot cut to its header. Its output is relayed to the client, which exits with the daemon's code; command lines the daemon does not serve (writing files, `--run`, `--stdin`, process limits, profiling) run cold, as does everything when no daemon can be reached. One daemon serves one slean binary and Lean-relevant environment; a changed module file among those any check read restarts it, since a process runs a module's initializers once. Measured Dec 11 2026 on a 30-core machine, Mathlib v4.36.0 with its cache and slean's import images warm, outputs byte-identical to cold runs at every step:

| file | cold `slean` | cold `lean` v4.36.0 | served, unchanged | served, one-line edit |
|---|---|---|---|---|
| `import Mathlib` and three theorems, editing the second's proof | 1.64–1.75 s | 4.48 s | 15 ms | 88–119 ms |
| `Mathlib/Order/Basic.lean` (275 commands), editing `Ne.lt_of_le`'s proof (command 62) | 3.51–3.61 s | 2.94–3.76 s | 26 ms | 2.16–2.23 s |

The second row is where declaration-level reuse comes in: Lean's own reuse stops at the edited command and re-elaborates the 213 after it, which section 3's recording shows would all be reusable.

**Third step (on by default, spec 006 FR9; off with `SLEAN_OFF=daemon-fast`): the fast path for edits the later commands do not see** (spec 030 FR18; decisions in `crates/slean-reuse/src/fast.rs`, Lean side in `crates/slean-reuse/src/lean.rs`, shared with the language server). The daemon collects every command's recording, the reads of the tasks it spawns included (slean-rt-core's task manager carries a task's creator's frame, and slean-record's collector keeps a command's frame until its tasks end). For an edit whose replaced commands (from the one holding its start to the first one starting at or after its end: inside one command, across several, or new and deleted commands) have commands after them, it elaborates the new text up to those commands alone, compares the command state it leaves with the previous run's after the replaced commands (the scopes, the name generators, the quotation contexts, the extension states and the constants the command added, by structure), and when no later command's recording read what changed, reports the later commands' messages from the previous run (moved by the lines the edit added or removed); with `SLEAN_TUNE=daemon-fast=full` the full check then runs in the background, and its report must equal the fast answer or the fast path turns off (by default it is deferred: see below). It compares states, not the recordings' versions, so the versions' run-to-run variation (FR9) does not matter; it needs the reads to be complete. On `Mathlib/Order/Basic.lean` with the `Ne.lt_of_le` edit (command 62, 211 later commands reused): 38 ms instead of 2.2 to 3.1 s, every answer verified by its full run. Two Mathlib patterns needed rules of their own: every command trades one quotation context for another (named after its text's hash; a later command's context moves only on a collision, which the daemon checks), and every command's linters read `declRangeExt` whole for the declarations at or after the command (so the edited command's own ranges are invisible to them).

**Deferred full runs (the default; spec 030 FR22).** A fast answer keeps the later commands of the last full run as the file's tail instead of elaborating them again: the next edit of the same commands (typing in one proof) answers from the tail again, its messages moved by every edit since, and any other edit is a full check from the new text up to the tail, which also compares the tail's commands it elaborates again before its edit with what the tail said (a difference turns deferring off). `cargo xtask edit-replay --same-proof 4 --back-to-back` (typing in proofs, each daemon checking a session back to back as an editor's quick edits reach it) on 7 Mathlib files of 1,200 to 1,500 lines: a `skip` added to a proof answered in 55 ms deferred against 1,099 ms with the full runs (each fast answer waited for the previous one's) and 976 ms through Lean's reuse alone, 2,038 ms cold; no difference from cold runs over about 1,400 random and typing edit versions of Mathlib and atlas-lean files.

**Fourth step (opt-in): `lake build` through a warm daemon** (spec 030 FR19; `crates/slean-driver/src/tools/lake/daemon.rs`, routing in `crates/slean-build/src/daemon/client.rs`). With `SLEAN_DAEMON=1`, slean's `lake build` of a workspace with its manifest and its dependencies present (configured by `lakefile.lean` or `lakefile.toml`, no artifact cache) goes to `lake --slean-daemon`, which initialized Lake's modules once. Each request loads the workspace with Lake's own loader in-process (its log kept), then either plans natively from lean-patches/0071's description (the log printed first) or lets Lake's own `build` go on with the loaded workspace, so nothing loads twice. Measured Dec 12 2026, same machine, `cargo xtask daemon-check --lake` (32 modules over a path dependency; served and cold runs byte-identical through edits, a type error, a new library and target forms): no-op `lake build` 0.019 s served (Lake's load 2–3 ms of it), 0.101 s cold on the native path, 0.191 s with `SLEAN_OFF=lake-native`. The daemon keeps the workspace it loaded while nothing its load read changed (each package's configuration, manifest, toolchain file and packages directory, the compiled configurations), so a `lakefile.lean` workspace is loaded once; Mathlib v4.36.0 (Dec 13, 166 cores, shared): no-op `lake build` 0.49–0.60 s served (the first request 1.9 s), 1.5–1.9 s cold (native since its custom targets are probed, spec 031 FR20), 4.7 s with Lean's own `lake`.

**Fifth step (on by default, spec 006 FR9; off with `SLEAN_OFF=server-fast`): the editor's fast report** (spec 030 FR24; `crates/slean-server/src/server/file_worker/fast_report.rs`, the decisions shared with the daemon in slean-reuse). The language server's file worker records every command's reads from its first change on (a worker that only opens its file pays nothing). On a change, a task compares the edited commands of the new version with the last version the worker reported to the end (FR18's decision); when no later command read what they changed, the reporter publishes the new commands' diagnostics with the later commands' diagnostics of that version, moved by the edit's lines, and reports the file processed, while Lean's processor still elaborates the later commands, so that hovers, goals and other requests answer from the new version; when that run ends, its diagnostics are published and any difference from the fast report turns the fast path off. Measured with `cargo xtask lsp-replay` (typing sessions in `Mathlib/Order/Basic.lean`, `Topology/Constructions.lean` and `Data/Set/Card.lean`, `-Dserver.reportDelayMs=0`, one machine): a `skip` added to a proof is processed in 251 ms instead of 861 ms, a failing tactic in 57 ms instead of 521 ms (20 of 24 edits reported fast; every version's diagnostics equal to stock Lean's server); opening a file costs nothing extra, since recording starts with the first change (whose version is kept, so the second change on is fast).

## 13. Decisions

Decided on Dec 7 2026:
1. **Hooks** are a small, listed patch set on Lean's sources, compiled by the frontend's build as a variant: `cargo xtask lean-build --patches lean-patches/` applies them to a v4.36.0 checkout without committing (so the githash stays `611c117b` and Mathlib's cache still loads). The unpatched build stays the oracle baseline, and the patched one must give identical outputs. The build track writes and owns `lean-patches/` and the Rust `slean_hook_*` recorders (section 11); the frontend owns the pipeline and links them in. (Most choke points are Lean functions, not externs, so C-level interception could not see them.)
   - **Inlining caveat:** a choke point that the compiler inlines into its callers bypasses the hook, and Mathlib's `.ir` and C were compiled against unpatched Lean. Every choke point must therefore be a function v4.36.0 never inlines (no `@[inline]`, `@[always_inline]`, `@[macro_inline]` or `@[specialize]`, not an instance, larger than the small-function inlining threshold) and that every `.ir`, Mathlib's included, calls by name. This is checked mechanically with slean-ir over all `.ir` files before a hook is relied on; where it fails, the hook moves to a callee that is never inlined. The interpreter calls compiled Lean functions by symbol, so interpreted Mathlib code sees the patched versions.
2. **Heartbeats** keep Lean's semantics (section 7): replayed deltas carry the cache entries their commands added, and cache lookups are recorded reads. Charging hits their original cost needs the oracle to show zero verdict changes first.
3. **Fingerprints:** BLAKE3-128 for anything persisted or shared; fast non-cryptographic hashes for in-memory tables only.
4. **Definitions** follow the module system's export rules exactly: a body is part of the interface if and only if the module system exports it; otherwise statement and body are split like theorems.
5. **Scope:** v1 keys commands on the whole scope (an added `open` invalidates the commands after it in the section); v2 records name-resolution results instead, after B2 works.
6. **Kernel:** `check` returns its read set (`Interface`, or `Body` on every delta unfolding, including theorems) instead of calling the recorder, so the kernel has no dependency on the build. Its resource budgets count deterministic steps and can only decline, never accept or reject. 128-bit fingerprints are computed by slean-build, memoized per term id; slean-term keeps its 64-bit node hashes.

## 14. Milestones

- **B1:** `slean build` with Lake-compatible traces, early cutoff, the critical-path scheduler, a no-op Mathlib build under 1 s, measured against `lake build`.
- **B2:** sections 2 to 7 on slean's frontend; the edit-replay oracle passes.
- **B3:** the persistent and shared store (section 8); statements-first scheduling across cores and machines.
- **B4:** the server (section 12).
