# Glossary B

Terms introduced in Chapters 6 to 9, for Lean 4 v4.36.0 and slean. Each entry matches the definition given where the term first appears.

### beta reduction

The rule that rewrites the application of a lambda, `(fun x => b) a`, to `b` with `a` substituted for `x`.

Aliases: beta

### constant-order table

In slean's evaluation-based kernel, a table shared by the parallel workers with one word per expression of the store: 0 until it is filled, otherwise at least one more than the largest order of any constant the expression names, and the maximum value when the expression names an unknown constant. A worker uses it to decide whether a declaration it checks out of order could name a constant that the declaration must not see.

### de Bruijn criterion

The principle that a proof assistant's correctness should rest on a checker small enough for a person to audit. Lean meets it with its kernel.

### decline

The third outcome of slean's evaluation-based kernel, besides accept and reject: it formed no verdict, because it reached a resource limit, met a case it does not handle, or lacked proof content it was not given. A declined declaration either goes to another checker or is reported as declined, never as accepted or rejected.

### delta reduction

The unfolding of a definition: replacing a constant by its definition's value, instantiated at the constant's universe levels.

Aliases: delta

### deterministic timeout

The failure of a kernel check whose tick count passes `maxHeartbeats` times 1,000. Ticks count kernel steps rather than time, so the same check times out at the same step on every run. With `maxHeartbeats` set to 0, the check has no tick limit.

### differential mode

slean's mode, enabled with `SLEAN_FAST_KERNEL_CHECK=1`, in which the exact kernel decides every declaration the elaborator adds while the evaluation-based kernel checks the same declaration beside it. A declaration that one kernel accepts and the other rejects is logged; resource outcomes such as timeouts are not compared.

### eta

The rule that makes `fun x => f x` definitionally equal to `f` when `x` does not occur in `f`.

### evaluation environment

In normalization by evaluation, the list of values given to a term's loose bound variables, innermost index first. slean's evaluation-based kernel hash-conses evaluation environments and trims them to the variables a term reads.

### evaluation-based kernel

slean's second kernel, in the `slean-kernel` crate, which checks declarations by normalization by evaluation over slean's hash-consed term store. It serves `slean check`, and serves `leanchecker` and `addDecl` under `SLEAN_KERNEL=nbe`.

### exact kernel

slean's line-by-line Rust rendering of Lean v4.36.0's kernel, `slean-kernel-lean`, over Lean's own objects. It counts ticks, raises errors and reports messages as Lean's kernel does, and it serves the elaborator by default.

### hash-consing

Building every term through a table that returns the existing copy of a structurally equal term, so that a store never holds two copies of one term. Structural equality then becomes a comparison of identifiers.

### iota reduction

The rule that reduces a recursor applied to a constructor by the recursor's matching computation rule.

Aliases: iota

### lazy delta reduction

The kernel's strategy for comparing two applications of definitions: unfold one definition at a time, the one with the greater height first. When both sides apply the same regular definition, it compares the arguments before unfolding either.

### Lean Kernel Arena

A collection of lean4export files with expected verdicts, run against independent Lean kernels. It includes an export of all of Mathlib.

### lean4export

The tool and file format that write Lean declarations as newline-delimited JSON, one object per line, each referring only to objects defined on earlier lines. Checkers written in other languages read it.

### linear probing

A hash table layout in which a lookup starts at the key's home slot and moves to the next slot until it finds the key or an empty slot.

### loose bound variable range

One more than the largest de Bruijn index that escapes a term, cached in every expression. A term whose range is 0 has no loose de Bruijn indices, though it may still contain free variables or universe parameters, and substitution skips any subterm whose range shows that no affected index occurs in it.

### major premise

The argument a recursor eliminates. The recursor reduces when its major premise is a constructor application.

### namespace order

The order of the work list from which slean's parallel kernel workers take declarations: grouped by the first two components of their namespace, the groups in order of first appearance, and file order within each group.

### neutral value

In normalization by evaluation, a value whose head is stuck for now, a constant, a free variable or a projection, applied to a spine of arguments that may be empty. A neutral value headed by a constant may still unfold.

### normalization by evaluation

A way to compute normal forms by evaluating terms into values, in which a lambda becomes a closure over an evaluation environment and a value is read back into a term only when a term is needed.

Aliases: NbE

### proof term

A term whose type is a proposition. Lean stores proofs as proof terms, so checking a proof is type checking.

### quotient package

The four constants `Quot`, `Quot.mk`, `Quot.lift` and `Quot.ind`, which Lean's kernel declares itself. They come with one reduction rule: `Quot.lift f h (Quot.mk r a)` reduces to `f a`.

### read back

In normalization by evaluation, to turn a value back into a term.

### reference checker

The checker in slean's `slean-kernel` crate that transcribes Lean's kernel algorithm onto slean's term store. The evaluation-based kernel hands it inductive blocks, the quotient package, unsafe and partial definitions, and, in `slean check`, the declarations it declines, except those declined for a saturated loose bound variable range, which are reported as declined.

### `ReducibilityHints`

The annotation on each definition that guides lazy delta reduction: opaque, an abbreviation, or regular with a height, one more than the greatest height among the definitions its body mentions.

### speculative environment

In slean's speculation engine, the latest checked environment plus declarations submitted since then, added without checking. When the engine rebuilds it on a newer checked environment, it re-adds at most 256 pending declarations. Speculative checks run against it.

### speculative check

A kernel check that slean computes ahead of time against the speculative environment, recording every lookup it makes. The real check uses its result only for the identical declaration, only if it accepted, and only when the limits agree and the real environment answers every recorded lookup the same way.

### structure eta

The rule that makes `⟨p.1, p.2⟩` definitionally equal to `p` for a structure that is not recursive.

### support mask

In slean's term store, a 32-bit mask kept in an expression node, with bit `i` set when the loose bound variable `#i` occurs in the term. A node that keeps no exact mask holds a sentinel there, all ones, which is not a set of variables; an open `let` instead uses that field for its body. The evaluation-based kernel uses masks to trim closures to the variables they read.

### SWAR

SIMD within a register: processing several small values at once, such as eight ASCII digits, with ordinary arithmetic on one 64-bit word.

### tick

One unit of the Lean kernel's thread-local step counter, which `check_system` advances at every call of `infer_type_core`, `whnf_core` and `is_def_eq_core`. This book uses the name to keep it apart from the allocation heartbeats of Chapter 1.

### unit-like type

A structure without fields, all of whose values are definitionally equal.

### work stealing

A scheduling scheme in which each worker takes tasks from its own part of the work and, when that part is empty, takes part of another worker's remaining work. slean's kernel workers steal the second half of another part, preferring parts whose second half lies after the last position they took, then the longest.

### zeta reduction

The rule that rewrites `let x := v; b` to `b` with `v` substituted for `x`.

Aliases: zeta

### A-normal form

A form of code in which every intermediate value is bound to a name, so that every argument of an operation is a variable or a constant. LCNF is an A-normal form with join points.

Aliases: ANF

### ahead-of-time library

In slean, the base library of a workspace: every module of its packages, compiled from IR with Cranelift and linked into one shared library, beside per-module objects and traces, with an overlay library after edits. slean loads it only while every imported member's IR hash matches the manifest's entry, and only when its seal holds.

Aliases: AOT library

### base phase

The first phase of Lean's LCNF compiler, in which code still has types and proofs. Simplification, specialization and the `@[implemented_by]` replacements happen here.

### `@[cpass]`

An attribute on a declaration of type `PassInstaller`, which adds or replaces compiler passes for the modules that import it.

### `@[csimp]`

An attribute on a theorem of the form `@f = @g` that makes the compiler use `g` wherever compiled code would use `f`. For example, `List.map_eq_mapTR` makes compiled code use `List.mapTR` for `List.map`.

### entry slot

In slean's JIT, one word per function that compiled code calls before the function itself is compiled: 0 while it runs in the interpreter, then its native address.

### erased value

A type, proof or other argument that compiled code never observes, written `◾` in LCNF's mono phase and in Lean's IR.

### impure phase

The last phase of Lean's LCNF compiler, in which memory is explicit: reset and reuse, borrowed parameters, boxing and reference counts are inserted here.

### IR

Lean's intermediate representation after LCNF, the λRC language: first-order code over typed variables with explicit reference counting. Lean's interpreter runs it, and it is saved with each module.

Aliases: λRC

### JIT compiler

A compiler that translates code to machine code while the program runs. slean's starts compiling an IR function with Cranelift when the function's run count reaches the threshold, 4,096 by default; a function can also be compiled earlier, as a callee in another function's batch.

Aliases: just-in-time compiler

### JIT batch

In slean's JIT, the functions compiled together: the function whose count reached the threshold, and its callees, transitively, that the interpreter resolved and ran and that have no native code yet, each with its `_boxed` wrapper when that declaration exists. The search stops adding callees once the list reaches 4,096 functions.

### lazy slot

In slean's ahead-of-time libraries, one word per symbol of another module of the same library, filled with the symbol's address by a lookup at its first use. The loader binds none of these references when the library loads.

### LCNF

Lean Compiler Normal Form: the A-normal form in which the passes of Lean v4.36.0's compiler work, in a base, a mono and an impure phase.

### module initializer

The function `initialize_<Module>` that compiled code calls once per process. It initializes the module's imports, computes the module's constants and runs its `[init]` declarations.

### mono phase

The middle phase of Lean's LCNF compiler, in which types and proofs are erased and functions lose the arguments that only carried them.

### overlay library

In slean, a small library holding the objects that changed since the base ahead-of-time library was linked. It is loaded before the base, so its symbols interpose.

### `precompileModules`

A Lake option that compiles a package's modules to a native shared library, which Lean loads when an importer is elaborated.

### seal

A keyed BLAKE3 hash of a cached library's bytes under a per-user secret, stored next to the library. slean loads a cached library only when its seal matches its bytes; a seal authenticates the bytes under that key, not the compiler that built them or the correctness of their code.

### shim

A shared library slean compiles from IR to define the functions that a plugin or an ahead-of-time library calls and slean's binary lacks.

### SONAME stub

An empty shared library carrying the SONAME of one of Lean's own libraries. slean loads it so that a plugin's needs bind to it instead of to Lean's runtime.

### specialization

The compiler pass that copies a function for a particular argument, typically a function or a type class instance, so that the copy can use that argument directly.

### stub closure

A native closure whose code re-enters the interpreter. The interpreter hands one to native code in place of an interpreted function.

### undo trail

A record of the entries a pass added to a set inside a scope, used to restore the set when the scope ends, instead of copying the set at every binder.

### base address

The address an `.olean` file was compacted for, stored in its header and derived from a hash of the save key, for a module its name. It is the preferred address: a version-2 region mapped there, with its dependency regions at their own base addresses, is used without translating any pointer.

### CDN channel

In slean's CDN, the objects built by one Lean build in one format: the Lean version and githash, the database format version and the value store's layout. Each channel is one GitHub release with one index, which records the full githash a fetcher must match.

### compactor

The runtime component that copies an object graph into a compacted region, writing each object after the objects of the region it points to, storing each pointer as the address its target will have at the region's base address, and merging constructors, arrays, strings and the like whose compacted bytes are equal.

### content addressing

Naming an object by a cryptographic hash of its bytes, so that a reader can check the object against its name alone.

### content hash

In Lake, the 64-bit hash of a file's bytes, computed with MurmurHash64A, that names cached artifacts and checks downloads. It is not a cryptographic hash.

### asset digest

In slean's CDN, the 32-byte BLAKE3 hash of a whole `.slean` file, which names the file and against which a fetcher checks it, relative to an index it trusts.

### module id

In slean, the 16-byte BLAKE3 hash of a module's parts, each with its chain, place and length, the same in every store that holds the module. The region cache files modules by it.

### store id

In slean, the 16-byte BLAKE3 hash that identifies a value store: its object count, block size, base for a delta, module table and three raw columns. Compression of the columns does not change it.

### data policy

The rule under which slean's validator checks `.olean` files and other data regions: closures, thunks, tasks, references, promises and version-3 regions are refused.

### delta store

A value store written against a base store: the base's objects keep their numbers, and only the objects the base lacks are stored. It can be decoded only over that base, which it names by store id and object count.

### dependency region

A region whose objects another region's pointers may refer to, such as the `.olean` part that a module's `.olean.server` part points into. The reader is given the dependency regions before the region that depends on them.

### file identity

A file's device, inode, size, and modification and change times. On an ordinary file system, a write or a rename gives a file a new identity, which slean uses to record which file versions passed validation.

### hydration

Re-creating module files from a value store, byte for byte, by decoding its objects and compacting them again.

### message authentication code

A short value computed from data and a secret key, which shows that someone holding the key produced the data. slean's records and caches use HMAC-SHA256 and keyed BLAKE3, two such codes.

Aliases: MAC

### move-to-front rank

For an item of a sequence, the number of distinct items used since it was last used. slean's value store codes a reference by its rank when no prediction fits.

### proof-term cache

In slean, an opt-in cache of theorem proof terms, keyed by the theorem's closed type, its proof's syntax and the elaboration scope. In the normal prechecked mode, a cached term is used only after checks that include a kernel check on a scratch environment; in every mode, the declaration is then checked by the kernel in its real environment, as usual.

### range coding

An entropy-coding method that narrows an interval by the probability of each symbol, so that a symbol costs close to its information content in bits. slean's value store codes references with a binary range coder.

### region cache

In slean, a per-user directory of regions written from `.slean` files, one entry per module named by its module id, which later processes of the user map while the entry stays in the cache.

### relocation

Translating the stored pointers of a region that was mapped or loaded away from its base address, or that points into a dependency region that moved: each pointer moves by the displacement of the region its target lies in. Lean's reader writes the translated fields into the process's own memory, a heap buffer or private copy-on-write pages, and returns the translated root.

### `.slean` file

slean's native module format: a container of sections holding a value store and, in a database, other tables. slean's `lean` reads modules from it directly.

### validation record

In slean, the per-user log and sorted index of the file identities whose regions passed validation, each entry sealed with HMAC-SHA256, each entry a structural result learned from a walk or registered when slean constructed the file. A lookup tries the process's own set, then the log, then the index; recording is best effort, so a file version is walked again when its record is missing.

### value store

In slean, a closure of modules stored as one pointer-free, hash-consed object graph in three columns, lengths, bodies and references, from which every module file is re-created byte for byte.

### build trace

In Lake, a hash with a caption and the traces it was computed from. A module's trace mixes its source, the Lean version, its options and package, and, for each import, the artifacts that import edge uses, which depend on the kind of import; Lake writes it to a `.trace` file beside the outputs.

### `depHash`

The hash of a module's build trace, which Lake compares with the stored one to decide whether the module needs building.

### early cutoff

Stopping a rebuild cascade at an importer when the inputs its import edge uses come out unchanged. In Lake, an ordinary importer uses its import's public `.olean` and, separately, the public imports that import re-exports, so a change to a re-exported module can rebuild it even when its import's own public `.olean` is unchanged; an `import all` importer also uses the private part, and rebuilds when that changes.

### watchdog

The process of Lean's language server that talks to the editor, keeps each open file's text, forwards requests to the file's worker, and restarts a worker that reports its imports changed.

### file worker

The process of Lean's language server that elaborates one open file and keeps its snapshots: the header, then the state after every command.

### command snapshot

The state Lean's language server keeps after a command, from which elaboration restarts when a later command changes.

### verifying trace

A record of the values a computation read, each with a fingerprint; the result stays valid while every recorded read would still see its fingerprint.

### recording frame

In slean, the recording of one command: the reads it made, with fingerprints, the state it wrote, and the constants it added.

### keyed read

In slean's recording, a lookup of one key of a map-like extension, recorded as that key, so that it depends on writes to that key and on writes to the extension that are not key by key.

### extension version

In slean's recording, the fingerprint of an environment extension's state, or of one key of it, after a command, derived from the content the command wrote where that content is visible; a net no-op write leaves it unchanged, and a write whose earlier state is out of reach is versioned by the command's inputs instead.

### resident daemon

In slean, an opt-in process that keeps imported environments and file snapshots between requests and answers a single-file check, or a `lake build`, with what a cold run of the same command line is required to print.

### import set

The modules a file imports. slean keys its `lean` daemons by the file's header, its ordered imports with their flags and its module mode, so files with different import sets get different daemons: a process runs each imported module's initializers once.

### edit fast path

In slean's daemon, an opt-in answer to a check that elaborates only the commands an edit replaced, when no later command's recorded reads touch what they changed and its other guards pass; otherwise it declines and the daemon falls back to Lean's snapshot reuse. In the normal fast mode, the full check then runs in the background, and a disagreement, possibly after the fast answer was delivered, turns the fast path off; a separate deferred mode postpones the full check.

### proof state

In the community REPL, a saved context left by a `sorry` or by a tactic, possibly holding several goals, named by an id that later tactic requests refer to.

### pickle

In the community REPL, an environment or proof state saved to a file, which another session can load.

### pipelining

In `slean repl`, checking requests that depend on no pending request in parallel on the task pool, with at most one job per core running and at most 128 per core started ahead and not yet answered, while responses and ids follow input order.

### snapshot branching

In slean's language server, running several candidate tactics in parallel on one captured proof state; a candidate that leaves goals becomes a snapshot of its own unless the request turns that off. A closed candidate's kernel check is reported separately, as `kernelChecked`.

### critical path

The longest chain of dependent jobs in a build, weighted by their durations. With those durations fixed, no schedule can finish the build sooner, however many cores it has.

### statements-first scheduling

A planned build schedule across modules in which a module's dependents start once its statements are known, while its proofs are checked elsewhere; Lean already separates statements and proofs within a file.
