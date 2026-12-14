**ID**: `031-lake` · **Created**: 2026-12-08 · **Status**: Active · **Decider**: vjeux · **Owner**: build · **Builds on**: spec 001

# Lake: native commands, identical to Lean's Lake

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

slean's `lake` runs the commands its Rust implementation covers on slean-build's engine (`lake build`, `lake setup-file` and `lake env`, in workspaces configured by `lakefile.toml`, or by `lakefile.lean` through Lake's own loader) and hands every other invocation to Lean v4.36.0's compiled Lake, linked in the same binary. Someone switching to slean's `lake` sees exactly what Lean's Lake prints and writes, faster where the Rust path runs. PORT-DESIGN.md and LAKE.md describe the structure; this spec states what must hold.

## Terms

- **Native**: run by the Rust path (`lake::native`), logged as `native:` in `SLEAN_LAKE_NATIVE_LOG`.
- **Delegated**: handed to the compiled Lake, logged as `delegated (reason):`.

## Requirements

- **FR1 — Identical output.** For every native invocation, stdout and stderr MUST be byte-identical to Lean v4.36.0's Lake's for the same invocation, except job times.
- **FR2 — Identical exit codes.** A native invocation MUST exit with the code Lean's Lake gives (a failed build 1, a child's code for `lake env cmd`, 255 when it cannot run, 128 plus the signal).
- **FR3 — Identical files.** The files a native invocation writes MUST be byte-identical to Lake's: traces (except the toolchain path in the logged `lean` command line), module setups, `lake-manifest.json`, and the build outputs themselves; it MUST NOT write any other file in the workspace.
- **FR4 — Delegation is complete and early.** An invocation the native path does not cover MUST run the compiled Lake with its original arguments, and the native path MUST NOT have printed or written anything for it.
- **FR5 — `lakefile.toml` as Lake reads it.** The Rust decoder MUST accept and reject exactly the `lakefile.toml` files Lake does, with Lake's error messages.
- **FR6 — Imports with several providers go to Lake.** A build whose imports resolve to modules in several packages MUST be delegated: Lake builds every provider and compares their disambiguation hashes (tests/pkg/mod_clash).
- **FR7 — Other default facets go to Lake.** A library target whose `defaultFacets` are not `leanArts` MUST be delegated (tests/pkg/user_plugin, which builds shared libraries).
- **FR8 — Lake's job accounting.** The native build MUST count and number jobs as Lake's monitor does: each package's `extraDep`, two jobs per module, a `default` job per library target and none per module target. Verbose (`-v`), it MUST show every job as Lake does: the job computation (`[0/N]`), each package's `extraDep` in the order Lake registers them, each module's job (a module skipped after a failed import as run) followed by its `irArts` job, and each library target's `default` job.
- **FR9 — Lake's command line.** Options MUST be read as Lake reads them: leading options before and after the command, then, for commands that process them all (`build`, `setup-file`; not `env` or `exe`), every option among the arguments wherever it is; inline and separate option arguments; the last of `-q` and `-v` winning; empty arguments skipped.
- **FR10 — `lake env` as Lake computes it.** Variables MUST have Lake's values and order, paths joined with Lake's `joinRelative`, and a variable Lake leaves unset MUST be removed from a command's environment (and printed empty).
- **FR11 — The gate.** A change to the Lake path MUST pass Lean's `tests/lake` and `tests/pkg` with slean's toolchain before it lands.
- **FR12 — `lake setup-file` as Lake runs it.** The native `setup-file` MUST report its jobs on stderr, print the file's module setup as compressed JSON on stdout, exit 2 silently without a configuration, and read a header only as Lean's derived `FromJson` does; when it has read the header from stdin (`-`) and then hands the invocation to Lake, it MUST pass that line as the argument instead.
- **FR13 — Failures and `--no-build`.** The failures a build lists MUST be the jobs that logged an error, in the order they finished, not the modules skipped after a failed import. Under `--no-build`, an out-of-date module's job MUST fail with Lake's `target is out-of-date and needs to be rebuilt` and the run MUST exit 3.
- **FR14 — Lake's loader for `lakefile.lean` (the describe protocol, lean-patches/0071).** For a workspace the Rust decoder cannot load itself (a `lakefile.lean` at the root or in a dependency), slean's `lake` MUST run itself (as `lake`: the `lake` beside the multi-call binary, spec 004 FR26) as a child with `--slean-describe=<dir>` and nothing else changed, so that the processes Lake starts never inherit the request. The child, Lean's compiled Lake, MUST describe the workspace (writing it and waiting for a verdict) only when every package declares only targets a `lakefile.toml` can express or custom `target`s (FR20), and MUST exit with 254 only on the `native` verdict. On any other verdict, and when it does not describe the workspace, the child runs the command, and its run (output, files, exit code) MUST be the result. slean MUST give the `native` verdict only for a workspace it plans, and it MUST NOT print or write anything before the verdict.
- **FR15 — What else goes to Lake.** These MUST go to Lake: a plan whose imports form a cycle (a module importing itself included), which Lake reports in the module's job; a dependency that prefers its cloud release (`preferReleaseBuild`) and has no build directory, whose release Lake fetches in the package's `extraDep` job first (`Package.maybeFetchBuildCache`, unless `LAKE_NO_CACHE`; once built or fetched, nothing is fetched and slean builds it); a dependency required with scope `leanprover` or `leanprover-community` that has no build directory, whose Reservoir build Lake fetches there first (`Package.maybeFetchBuildCache`, unless `LAKE_NO_CACHE`; corpus: medovina/natural's aesop); a library with `precompileLibrary`, whose shared library Lake builds for importers; a module with an artifact archive (`.ltar`), which Lake unpacks when the module's artifacts are missing; a build while Lake's artifact cache is written (`LAKE_ARTIFACT_CACHE`) or holds artifacts in the cache directory Lake reads, which Lake restores instead of building; and a library whose options set `compiler.postponeCompile`, whose modules Lake compiles without `-c` and then through `leanir` in their `irArts` jobs (tests/lake/tests/badImport, noRelease, precompileLink and ltar).
- **FR16 — The toolchain matches the tree's lean-patches.** `cargo xtask lean-build` MUST record the patch set it built with (names and a fingerprint of their contents) in the Lean build directory, and `cargo xtask slean` MUST refuse a Lean build whose record is missing or differs from the tree's `lean-patches/*.patch`, and copy the record into the toolchain it assembles. The oracle MUST refuse a `--slean` toolchain from this repository's `target/` whose record is missing or differs. Each refusal MUST say to run `cargo xtask lean-build`.
- **FR17 — Executables.** A `lean_exe` target MUST build natively as Lake builds it: its root module with the executable as its library (`LeanExeConfig.toLeanLibConfig`); an object file job (`M:c.o`, ` (with exports)` when verbose) for the root and each of its transitive imports, compiling the module's C file to `.c.o.export` with the toolchain's C compiler and Lake's arguments (`-DLEAN_EXPORTING` on those objects only); and the executable's job (`exe:exe`), linking the objects in Lake's order through a response file (`.rsp`); with Lake's traces, `.hash` files, logs and job numbers. These MUST go to Lake: executables outside Linux, a `LEAN_CC` compiler, a toolchain without its C compiler, the LLVM backend, an executable whose library would need other targets (`needs`, `extraDepTargets`, its package's `extraDepTargets`), and a root module that the plan also builds as a library's module (through a library target or an import).
- **FR18 — Downloaded build archives bring no native code (spec 003 FR14).** Unpacking a downloaded build archive into a package's build directory (a Reservoir barrel, a GitHub release for `preferReleaseBuild`, `lake build :cache`) MUST remove the archive's native binaries (shared and static libraries, object files) and mark the directory (`.slean-archive`, holding the URL), so that none of its native code is loaded or linked: extern libraries and configured dynlibs are rebuilt from the package's sources, and the Lean libraries of a marked package contribute no `--load-dynlib`/`--plugin` library (their IR runs in the interpreter and JIT, and the archive's generated C is never compiled into a library slean loads). This deviates from Lake's traces and command lines for modules importing a precompiled library of such a package (FR1, FR3) on purpose. Explicit `--load-dynlib`/`--plugin` arguments and libraries built from local sources load as Lake loads them.
- **FR19 — The toolchain's version is asked once.** *(review)* The native lake path (slean-build) MUST keep `lean --version`'s line (version, target, commit: the build context's Lean trace) in the user's cache directory under the lean binary's identity (device, inode, size, modification and change times), and start `lean` for it only when no entry matches: a cold no-op `lake build` spent most of its time starting `lean` for that line (78-88 ms of 0.10 s, perf-daemon, Dec 12). A rebuilt or replaced binary has another identity, so it is asked again.
- **FR20 — Custom targets: Lake's probe, slean's build.** When a plan has libraries that need targets only Lake evaluates (custom `target`s, through their `needs`, their `extraDepTargets` or their package's), slean MUST ask the Lake that loaded the workspace to probe exactly those libraries (the verdict `probe`, with `probe.txt` in and `probes.json` out, FR14; in-process for the warm daemon, spec 030 FR19), never a library the plan does not need, since a custom target's fetch may do anything. The probe of a library of a package that is the root or has a build directory MUST be its `extraDep` fetched as `Workspace.checkNoBuild` fetches a build (a job queue of its own, `noBuild`, nothing printed): the `extraDep` trace's hash and every job the fetch registered (caption, `JobAction.verb`, log); any other library's probe is stale. A native build MUST mix that hash into the library's modules' `depHash` as Lake does, count each probed job once (by caption, the packages' `extraDep` jobs left out as counted already) and report them as Lake's monitor does; when a probe is stale (a target that needs building, or any failure), the verdict MUST be Lake's own build. A target that only Lake evaluates, named on the command line or as a default target, MUST go to Lake.
- **FR21 — Ported Lake updates in place where Lake does.** A ported Lake function MUST update an exclusive argument in place where Lake's compiled code does, never copying an array it only grows: `BuildTrace.mix` pushes onto the first trace's `inputs`, `JobState.merge` appends to the first state's log and mixes into its trace, `Module.addImport` mixes into the import info's traces. A fold of `zipWith (sync := true)` steps over jobs (`fetchImportInfo`'s imports, `Job.mixArray`, `Job.collectArray`) MAY run as one job that waits for every job and folds the steps in order in one closure, its result the steps' (a failed job: an error at position 0, every state merged), so that the accumulator stays exclusive however the jobs finish. (Copies there made slean's own `lake build` of Mathlib, a no-op, take 8.2–9.0 s against stock's 4.0–4.6 s: 40k copies of 361M elements.)

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `oracle lean-tests` (tests/lake and tests/pkg); `setup_file_matches_lake` | integration |
| FR2 | `oracle lean-tests` | integration |
| FR3 | `package_ids_print_as_lean_prints_options`; `as_lake_writes_them`; `lake_and_slean_agree`; `oracle lean-tests` | unit, integration |
| FR4 | `what_lake_reports_itself`; `oracle lean-tests` | unit, integration |
| FR5 | `toml_test_suite_matches_lake`; `lakefile_toml_errors_match_lake` | unit |
| FR6 | `imports_provided_by_several_packages_go_to_lake`; `oracle lean-tests` | unit, integration |
| FR7 | `libraries_with_other_default_facets_go_to_lake`; `oracle lean-tests` | unit, integration |
| FR8 | `job_counts_are_lakes`; `oracle lean-tests` (the verbose builds of tests/lake) | unit, integration |
| FR9 | `options_before_and_after_the_command`; `what_lake_reports_itself` | unit |
| FR10 | `join_relative_as_lake`; `env_to_bool_as_lake`; `oracle lean-tests` | unit, integration |
| FR11 | `oracle lean-tests` | integration |
| FR12 | `setup_file_headers_as_lake_reads_them`; `oracle lean-tests` (tests/lake/tests/setupFile and the setup-file runs of other tests) | unit, integration |
| FR13 | `no_build_failures_are_lakes`; `oracle lean-tests` | unit, integration |
| FR14 | `the_offer_is_an_argument_not_inherited`; `the_child_is_started_as_lake`; `described_workspaces_build_natively_on_the_verdict`; `lake_runs_what_slean_does_not_build`; `undescribed_workspaces_are_lakes_run`; `oracle lean-tests` (the lakefile.lean workspaces of tests/lake and tests/pkg, both verdicts) | unit, integration |
| FR15 | `import_cycles_go_to_lake`; `release_builds_go_to_lake`; `reservoir_builds_go_to_lake`; `precompiled_libraries_and_archives_go_to_lake`; `artifact_caches_go_to_lake`; `postponed_compilation_goes_to_lake`; `oracle lean-tests` | unit, integration |
| FR16 | `patch_records_follow_every_patch`; `stale_lean_builds_are_refused` | unit |
| FR17 | `executable_traces_hash_as_lakes`; `executable_commands_are_lakes`; `executables_plan_as_lake_does`; `oracle lean-tests` (tests/lake executables); `xtask corpus` (the executables of Batteries, lean4lean and REPL) | unit, integration |
| FR18 | `unpacked_archives_lose_their_native_binaries` (shared libraries, versioned ones, static libraries and objects removed, other artifacts kept, a symbolic link removed without following it, the marker written); `xtask lake-archive-check` (a precompiled path dependency: its library is a plugin of the root module built from sources, neither plugin nor dynlib once its build directory is marked, the root module's eval right each time); `oracle lean-tests` (tests/lake: precompiled libraries built from local sources still load) | unit, integration |
| FR19 | `the_version_line_is_kept_by_the_binary_identity` | unit |
| FR20 | `probed_jobs_count_once`; `probe_answers_parse`; `monitor_durations_are_not_compared`; `xtask daemon-check --lake --custom` (slean's lake against Lean's in a lakefile.lean workspace whose library needs a custom target: identical output through a first build, no-ops (native, verbose included) and an edited input (Lake's verdict)); Mathlib v4.36.0 with its cache: no-op lake build native with Lean's output (18249 jobs), verbose identical up to job order; `oracle lean-tests` (tests/lake, tests/pkg) | unit, integration |
| FR21 | `mixing_into_an_exclusive_trace_reuses_its_inputs`; `collected_jobs_fold_in_order` | unit |

## Decision log

### DEC-1 — Takeover by command

The Rust path takes over Lake command by command, each only when its output is Lake's; everything else, and any load or configuration error, goes to the compiled Lake, which prints its own messages. It is on by default; `SLEAN_LAKE_NATIVE=0` turns it off. Rejected: a separate `slean lake` command, which users would have to switch to. Dec 8, 2026.

### DEC-2 — The gate includes tests/pkg

Lake's own suite (tests/lake) does not run tests/pkg, whose packages exercise what the native path must leave to Lake (a module several packages provide, shared libraries), so every change to the Lake path runs both (coordinator). Dec 8, 2026.

### DEC-3 — Terminals go to Lake

On a terminal Lake draws an ANSI progress line instead of job lines, which the native report does not draw, so a build on a terminal is delegated; verbose builds, whose job lines are Lake's, run natively. Rejected: reproducing the progress line, whose redraws depend on timing. Dec 8, 2026.

### DEC-4 — `setup-file` natively, relaying a consumed header

The Lean server runs `lake setup-file <file> -` for every file it opens, so the native path covers it with the build's engine and Lake's monitor on stderr. The header line it reads from stdin cannot be put back for Lake; a delegated run passes it as the header argument, which Lake parses exactly as it parses the line. Rejected: delegating every `-` invocation (the server's only form), and imitating Lake's JSON error messages. Dec 8, 2026.

### DEC-5 — `lakefile.lean` through Lake's loader in a child, until `export!`

Lake itself loads `lakefile.lean` workspaces (elaboration, dependency resolution, manifest), so their load output and files are Lake's, and the loaded workspace reaches the Rust build as JSON from a child run (FR14), which needs no FFI and no `unsafe` (agreed with the coordinator). Rejected: a request in an environment variable, which the processes Lake starts would inherit; a child that exits right after describing, which would make Lake load the workspace twice when slean refuses the plan. The child moves in-process once SAFETY.md's export glue exists. Dec 8, 2026.

### DEC-6 — Pure-Lean `precompileModules` on Cranelift; native C toolchain stays bundled

vjeux, Dec 13, 2026: "This is sketchy to download from leanc no?" and "Yes for the cranelift". `leanc` MUST NOT silently download executables over the network; `clang` and the native build libraries stay bundled in the release archive (explicit install-time opt-in only if ever split). Meanwhile, pure-Lean `precompileModules` libraries (no external C/C++ FFI) move onto slean's built-in Cranelift JIT/AOT (spec 015 FR21) instead of invoking `clang` to build `.so` plugins, keeping `clang` strictly for C/C++ FFI (`extern_lib`), standalone `lean_exe`, and native `static` libraries (`cedar-spec`), and keeping `SLEAN_PRECOMPILE_CLANG=1` for exact Lake `.so`/trace parity. Dec 13, 2026.

## Open questions

- **OQ1 — `lakefile.lean` workspaces in-process.** FR14's child run costs a process start; once SAFETY.md's generated export glue exists, slean can call the patch's description in-process, with the same JSON.
- **OQ2 — Custom targets.** Workspaces with custom `target`s (ProofWidgets', hence Mathlib's) are not described, so Lake builds them. The described child could build such targets on request.
