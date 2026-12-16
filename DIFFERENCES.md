# Differences from Lean 4

slean is a drop-in replacement for Lean `v4.36.0`. On valid Lean programs it gives the same results as stock Lean: the same accepted and rejected declarations, the same messages and the same build outputs. An oracle checks this against stock Lean on every change, over Lean's own test suite, benchmarks and all of Mathlib.

This page lists every intentional difference. Any other difference from stock Lean is a bug: please [report it](https://github.com/vjeux/slean/issues).

## Loading files never runs code from them

Files slean loads from disk are data, never code: loading a file cannot lead to arbitrary code execution. [SECURITY.md](SECURITY.md) has the details.

- **Validated `.olean` files.** Stock Lean maps an `.olean` file and follows the pointers stored in it. slean checks every region structurally before reading through it (pointer bounds, alignment, object tags and sizes, big numbers, strings and arrays). A malformed file is refused with an error, never a crash.
- **No native code from files.** A pure-Lean library built with `precompileModules` runs through slean's own Cranelift JIT/AOT compiler. Stock Lean instead compiles it to a shared library and loads that library with `dlopen`.
- **Downloaded build archives keep no native code.** When Lake fetches a package's prebuilt build archive (a GitHub release, including with `preferReleaseBuild`, or Reservoir), slean deletes every native binary in it (shared libraries, object files, executables). Lake then rebuilds from the package's sources whatever needs native code.
- **Authenticated caches.** The caches slean reads back (import images, its record of validated files, the libraries its compiler built) are sealed with a per-user key. Write access to a cache directory is not enough to make slean trust a file.

This is not a sandbox. As with stock Lean, building a project runs its code: `lakefile.lean`, metaprograms, tactics, `#eval` and `initialize` blocks run with your permissions.

## File formats and caches

- **`.slean` module files.** For each module, Lake writes one `.slean` file, where stock Lean writes `.olean`, `.olean.server`, `.olean.private`, `.ir.sig` and `.ir`. The parts inside a `.slean` file are byte for byte the files stock Lean writes. With `SLEAN_OLEAN=1`, slean reads and writes `.olean` files as stock Lean does: use it for tools or scripts that open `.olean` files directly.
- **Lake's artifact cache holds `.slean` files.** With Lake's artifact cache on (`enableArtifactCache`, `LAKE_ARTIFACT_CACHE`), slean's `lake build` saves a module kept natively (spec 038) as its own `.slean` file, named by its `.olean` part's hash, where stock Lake saves `.olean` files. When slean restores such a module, it copies the `.slean` and the module's other artifacts into the build directory, as `restoreAllArtifacts` does, where stock Lake by default keeps them in the cache and points importers at them: slean reads a module where its library directory holds it. With `.olean` files (`SLEAN_OLEAN=1`), slean caches and restores as Lake does. So stock Lake rebuilds from a cache entry that slean wrote (it finds no `.olean`), and slean restores stock Lake's entries (`.olean` files), which its native mode reads.
- **The core library as one store.** A release ships the Lean core (`Init`, `Std`, `Lean`, `Lake`) as a single pointer-free store, `lib/lean/.store.slean`, read in place, instead of thousands of `.olean` files. Code that looks for a core module's files at their usual paths (`findOLean`) still finds them: `IO.FS.realPath`, `IO.FS.metadata` and `pathExists` report them as present (a regular file, of the part's size, with the store's modification time) and `readModuleData` reads them from the store, in `lean` and in programs built against slean's library. Opening one, reading its bytes or listing its directory finds no file.
- **Proof-term cache.** Batch elaboration (`lean` on a file, `lake build`) keeps the kernel-checked proof of each theorem in `~/.cache/slean/proofs`, and reuses it when the same theorem elaborates again in the same context. `SLEAN_PROOF_CACHE=0` or `--no-proof-cache` turns it off, and `SLEAN_PROOF_CACHE=<dir>` moves it.
- **Lake reads Git dependencies' `HEAD` without running git.** Each time it loads a workspace, Lake asks every Git dependency for its `HEAD` revision (`git rev-parse HEAD`). slean's `lake` reads it from the dependency's `.git` directory when the directory holds it plainly, and runs git otherwise. The revision is git's, so the only visible difference is that a load whose dependencies are already checked out no longer needs a `git` executable for that question.
- **Import images.** After a run imports a set of modules (such as `import Mathlib`), slean saves a snapshot of the imported environment and maps it on later runs, so the import takes a fraction of the time. `lake` does the same for a `lakefile.lean` configuration's imports (`import Lake`), which every command of such a workspace loads. `SLEAN_IMAGES=0` turns them off.
- **One cache budget.** slean's caches under `~/.cache/slean` share a 25 GiB budget, least recently used entries going first. `SLEAN_TUNE=cache-max-gb=<GiB>` changes it, and `slean gc` trims every cache to its budget right away.
- **Prebuilt Mathlib from slean's CDN.** `lake` fetches compact `.slean` stores of Mathlib and its dependencies from [vjeux/slean-cdn](https://github.com/vjeux/slean-cdn), in place of `lake exe cache get`'s `.olean` archives. It is on by default, and `SLEAN_CDN=0` turns it off.

## Module files are equivalent, not identical

The `.olean` files slean writes hold the same module as stock Lean's: the same declarations, types, definitions' values and extension entries. Their bytes can differ: objects can be laid out or shared differently (slean writes a big number once where it occurs several times), and theorem proofs can differ (below). Stock Lean reads them and stock `leanchecker` accepts them. `.ilean` and `.ir` files are byte for byte stock Lean's.

## Opt-in proof shortcuts

- **omega case-split pruning.** With `SLEAN_TUNE=omega-pruning=on`, `omega` in a theorem's proof does not explore the other branch of a case split when one branch proves the goal without its case hypothesis, where stock Lean explores both. The theorems are the same, with the same statements and axioms, but their proofs, and the `.olean` files holding them, can differ, and the unused-variables linter can report a hypothesis that only the skipped branch used.

## Kernel

- **Same verdicts.** slean's kernel accepts and rejects exactly the declarations stock Lean's kernel accepts and rejects, except for the unsound ones of the next item.
- **No proofs of `False` through look-alike constants.** Stock Lean's kernel trusts some constants by name. slean refuses what that lets through:
  - **Literals need the real `Nat` and `String`.** In a `prelude` file that declares its own `Nat` or `String` (a proposition, an `unsafe` type), stock Lean types a literal of it, so `unsafe def String : Prop := False` makes `theorem bad : False := "x"` pass. `slean check` rejects such a literal, and computes `Nat.succ` and the `Nat` operations on literals only for the built-ins (`lean` keeps stock's verdict, which its port of Lean's kernel gives).
  - **The quotient package's names in `slean check`.** In an export that holds the quotient package, a constant named `Quot`, `Quot.mk`, `Quot.lift` or `Quot.ind` that is not the package's is rejected. Lean cannot produce such an environment, since it adds the four at once.
  - **The anonymous name never resolves in `slean check`.** The checker's placeholder for an unused variable is the constant of the anonymous name, so a constant of that name (Lean's parser recovery makes one) is checked as stock Lean checks it, but a later declaration that names it is rejected (stock Lean accepts one, which only metaprograms can write), and an inductive type, constructor or recursor of that name is rejected. On `addDecl`, the kernel decodes that constant under a name of its own and resolves it as stock Lean does.
  Files that import `Init` are unaffected.
- **A faster kernel.** A faster kernel checks definitional equality by evaluation. A declaration it rejects is reported as stock Lean reports it: slean's port of Lean's type checker checks it again and raises the same exception, with the same terms and local context. That port also decides inductive types, the quotient package, every declaration under `diagnostics` (counting unfoldings as stock Lean does) and whatever the faster kernel declines, and answers `Kernel.whnf`, `Kernel.isDefEq` and `Kernel.check`.
- **Terms slean's kernel cannot hold.** slean's kernel refuses, with an error that names the declaration (`(kernel) slean: unsupported: slean-kernel cannot check '…' (…)`, so that the oracle declines a test that meets one), a declaration whose terms hold what only a metaprogram can write and its terms cannot represent: a natural number literal holding a negative number (an `Int` cast to `Nat` by `unsafeCast`, with which stock Lean proves `False`), a name with a number past 2^64, a constant named `\0anonymous` (the name it gives the constant of the anonymous name), or a reduction that makes a projection of index 2^32 or more; `Kernel.whnf`, `Kernel.isDefEq` and `Kernel.check` likewise refuse terms that hold a metavariable. Stock Lean checks them. None of Lean's tests or library adds one.
- **Kernel messages and timeouts.** The wording of a kernel error (`(kernel) …`) can differ from stock Lean's, and so can the point at which a long kernel check hits its deterministic timeout.
- **`Bool.true` with universe levels.** Stock Lean's kernel takes a proof by reflection to `Bool.true` whatever the universe levels of the constant named `Bool.true`, so a file without `Init` that declares a universe-polymorphic `Bool.true.{u}` can prove `False`. slean's kernel takes only `Bool.true` with no universe levels, and rejects such a proof.

- **Lean 4.38's exports.** `slean check` also reads the exports of Lean 4.38 (lean4export 3.1 and 3.2), whose inductive types declare `isImpredicative`, `isK`, `hasProjections`, `hasEta` and `hasLargeElim`, and checks them as Lean 4.38's kernel does: the flags are checked against each declaration and obeyed (projections, eta and large elimination only where declared), and a structure whose fields are all propositions or unit-like is unit-like, as on Lean's master. Stock Lean v4.36 cannot read these files. Exports from Lean v4.36 are checked as before.

## Heartbeats

`maxHeartbeats` counts are approximate. Allocations charge heartbeats as they do in stock Lean, and slean's own loops that allocate no Lean objects charge per step, so a runaway computation still hits its limit. The counts are not exactly stock Lean's, though: a command close to its limit can run out of heartbeats in one and not in the other. Raise `maxHeartbeats` for such a command. The replay memos of `whnf` and unification on terms with free variables (spec 027 FR12, FR13) charge a replayed call the heartbeats its recorded run took; under a limit they replay only while at least an eighth of it is left, so near the limit real work decides where it is hit (`SLEAN_TUNE=whnf-memo-limited=0` keeps them to commands without a limit). A candidate simp theorem that simp's exact rejection rules out before the unifier (spec 022 FR16) charges a fixed 4 heartbeats, not the allocations of the failed unification it skips.

## `bv_decide` proofs past 32-bit sizes

`bv_decide`'s proof check (`Std.Tactic.BVDecide.Reflect.verifyBVExpr`, `verifyCert` and `LRAT.check`) rejects what slean-sat's flat buffers cannot hold: an expression with a width, length, count or variable index past 2^32, an LRAT problem with an atom beyond 2^31 − 2, or 2^32 clauses, words or RAT hint groups. Stock Lean tries such an input, building a node per bit or an assignment per atom, and needs tens of GiB of memory for it. Every other input gets stock Lean's verdict (spec 028 FR3).

## Errors in interpreted code called from compiled code

Release builds are compiled with `panic = "abort"`. An interpreter error (a `sorry`, an unknown declaration, an incomplete `case`) reaches its handler as in stock Lean: `#eval` and `native_decide` report it. One case differs: when the error happens inside an interpreted closure that compiled code called (a library function such as `List.map` applying an interpreted function), stock Lean's C++ exception unwinds through that compiled code to the handler, while a release build of slean reports the error and ends the process. Without any handler, both end the process.

## Packaging and tools

- **One binary.** A single multi-call binary provides `lean`, `lake`, `leanc`, `leanchecker`, `leanexport` and `leanir`, as well as `cadical`, the SAT solver `bv_decide` calls.
- **A built-in REPL.** `lake env lean repl` speaks the JSON protocol of the [community Lean REPL](https://github.com/leanprover-community/repl). It adds proof-state snapshots and a `--serve` mode, where several clients share one imported environment.
- **Rust runtime libraries.** On Linux, a toolchain's Lean libraries are slean's own: `lib/lean/libleanshared.so` and the static runtime `lib/lean/libslean_rt_static.a`, with no stock Lean C++ runtime, GMP or libuv. Programs compiled with `leanc` or Lake link against them. On Windows, `bin/libleanshared.dll` holds all of slean's code, and `libInit_shared.dll`, `libleanshared_1.dll`, `libleanshared_2.dll` and `libLake_shared.dll` only re-export the functions it has no room for (a DLL exports at most 65,535 symbols): a function is imported from another DLL than stock Lean's, so a program must be linked against the toolchain's own import libraries (`lib/lean/*.dll.a`), as `leanc` and Lake do.
- **No bundled C compiler on Linux and macOS.** Stock Lean's toolchains bundle clang, lld, llvm-ar, glibc link stubs and a C++ runtime, so `leanc` and Lake compile and link C (executables, `extern_lib` and other FFI code) with nothing else installed. slean's Linux and macOS releases bundle none of them (vjeux, Dec 15 2026). `leanc` and Lake run the host's C compiler, `CC` or else `cc` on the path, or the one `LEAN_CC` names, against the host's C library, as Lean's own builds without a bundled LLVM do. Building an executable or C code needs a C compiler installed (clang or gcc), and a program links against the host's glibc, so it runs on that glibc or a newer one. Elaborating, `#eval` and `precompileModules` need no C compiler. Windows releases still bundle LLVM-MinGW.
- **No stock third-party tools.** Stock Lean's toolchains also bundle `lean4lean`, `nanoda_bin`, `lean-beam`, `lean-beam-mcp`, `beam-daemon`, `con-leche`, `con-ron` and `leanchecker-paranoid`. slean's releases leave them out.
- **Version.** `lean --slean-version` prints slean's release, and `lean --version` prints the Lean version slean implements.
- **Reading exports.** `leanchecker --from-export` reads a lean4export file with slean's own reader of the format, the one `slean check` uses. Every export `leanexport` writes reads as in stock Lean. A malformed file's error is worded differently; a record with a field the format does not have is refused, where stock Lean ignores the field; and a `letE` without `nondep`, an `mdata` without `data` and a natural number literal written as a JSON number are accepted, where stock Lean refuses them.
- **Executables need their own `main`.** Stock Lean's `leanc` links every program against `libLeanExport.a`, the library behind `leanexport`, which defines a `main`. So an executable whose root module defines no `main` (an empty `Main.lean`, say) links in stock Lean, and running it runs `leanexport`. slean does not link that library: such a link fails with `undefined symbol: main`.
- **Lake as a plugin next to precompiled libraries.** A module elaborated with Lake's shared library as a plugin (`--plugin <sysroot>/lib/lean/libLake_shared.so`, which verso-manual's lakefile passes so that Lake's builtin attributes are available) that imports precompiled libraries (Verso's use `precompileLibrary`) fails in stock Lean with `invalid environment extension, 'Lake.packageAttr' has already been used`, because Lake's initializers run twice in the process. slean runs precompiled libraries through its own compiler instead of loading their native code, and such modules elaborate.
- **`lake serve` with a `lakefile.lean` that fails to load.** Like stock Lake, `lake serve` prints the load's errors, warns that it falls back to a plain `lean --server`, and passes the failure to the server in `LAKE_INVALID_CONFIG`, which `lake setup-file` reports to the editor. Stock Lake's `LAKE_INVALID_CONFIG` holds the load's whole log. slean's holds its last line, "error: <lakefile>: package configuration has errors": its loader has already printed the log.

## Environment variables

slean reads its settings from `SLEAN_*` variables, which stock Lean ignores:

- **Single settings:** `SLEAN_OLEAN`, `SLEAN_PROOF_CACHE`, `SLEAN_CDN`, `SLEAN_IMAGES`, `SLEAN_JIT` and `SLEAN_REPL_SERVER`.
- **Lists, comma-separated:**
  - `SLEAN_OFF=<feature>` turns off an optimization.
  - `SLEAN_LOG=<area>[=<file>]` writes a log for an area.
  - `SLEAN_TUNE=<key>=<value>` sets a tuning value.
  - `SLEAN_DEBUG=<flag>` enables a debugging check.

Lean v4.37's experimental `LEAN_EXPERIMENTAL_CHECK_FOR_MEMORY_BACKED_ILEANS=true` (the language server reads memory-backed `.ilean.mmap` files) is not supported: the server reads each `.ilean` itself, with the same references, and prints no summary of failed memory-backed loads.

slean's Lean v4.33 and v4.34 toolchains elaborate `do` blocks with v4.35's rules for the experimental intrinsic-verification syntax: the loop clauses (`invariant`, which v4.35 renamed `doLoopInvariant` and extended with `decreasing`) and v4.35's `erased` mutable variables. Ordinary `do` blocks elaborate as in those versions.

slean's Lean v4.33–v4.35 toolchains elaborate opt-in Verso doc strings (`set_option doc.verso true`) with v4.36's Verso doc-string elaborator and attributes (`doc_role`, `doc_directive`, `doc_code_block`, `doc_command` and their suggestion and builtin forms), which v4.36 rewrote over its new Verso parser. Markdown doc strings, the default, are unaffected.
