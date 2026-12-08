**ID**: `031-lake` · **Created**: 2026-12-08 · **Status**: Active · **Decider**: vjeux · **Owner**: build · **Builds on**: spec 001

# Lake: native commands, identical to Lean's Lake

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

slean's `lake` runs the commands its Rust implementation covers on slean-build's engine (`lake build` of `lakefile.toml` workspaces, `lake env`) and hands every other invocation to Lean v4.36.0's compiled Lake, linked in the same binary. Someone switching to slean's `lake` sees exactly what Lean's Lake prints and writes, faster where the Rust path runs. PORT-DESIGN.md and LAKE.md describe the structure; this spec states what must hold.

## Terms

- **Native**: run by the Rust path (`lake::native`), logged as `native:` in `SLEAN_LAKE_NATIVE_LOG`.
- **Delegated**: handed to the compiled Lake, logged as `delegated (reason):`.

## Requirements

- **FR1 — Identical output.** For every native invocation, stdout and stderr MUST be byte-identical to Lean v4.36.0's Lake's for the same invocation, except job times.
- **FR2 — Identical exit codes.** A native invocation MUST exit with the code Lean's Lake gives (a failed build 1, a child's code for `lake env cmd`, 255 when it cannot run, 128 plus the signal).
- **FR3 — Identical files.** The files a native invocation writes MUST be byte-identical to Lake's: traces (except the toolchain path in the logged `lean` command line), module setups, `lake-manifest.json`, and the build outputs themselves.
- **FR4 — Delegation is complete and early.** An invocation the native path does not cover MUST run the compiled Lake with its original arguments, and the native path MUST NOT have printed or written anything for it.
- **FR5 — `lakefile.toml` as Lake reads it.** The Rust decoder MUST accept and reject exactly the `lakefile.toml` files Lake does, with Lake's error messages.
- **FR6 — Imports with several providers go to Lake.** A build whose imports resolve to modules in several packages MUST be delegated: Lake builds every provider and compares their disambiguation hashes (tests/pkg/mod_clash, a regression of Dec 8).
- **FR7 — Other default facets go to Lake.** A library target whose `defaultFacets` are not `leanArts` MUST be delegated (tests/pkg/user_plugin, which builds shared libraries, a regression of Dec 8).
- **FR8 — Lake's job accounting.** The native build MUST count and number jobs as Lake's monitor does: each package's `extraDep`, two jobs per module, a `default` job per library target and none per module target.
- **FR9 — Lake's command line.** Options MUST be read as Lake reads them: leading options before and after the command, then, for commands that process them all (`build`, `setup-file`; not `env` or `exe`), every option among the arguments wherever it is; inline and separate option arguments; the last of `-q` and `-v` winning; empty arguments skipped.
- **FR10 — `lake env` as Lake computes it.** Variables MUST have Lake's values and order, paths joined with Lake's `joinRelative`, and a variable Lake leaves unset MUST be removed from a command's environment (and printed empty).
- **FR11 — The gate.** A change to the Lake path MUST pass Lean's `tests/lake` and `tests/pkg` with slean's toolchain before it lands.
- **FR12 — `lake setup-file` as Lake runs it.** The native `setup-file` MUST report its jobs on stderr, print the file's module setup as compressed JSON on stdout, exit 2 silently without a configuration, and read a header only as Lean's derived `FromJson` does; when it has read the header from stdin (`-`) and then hands the invocation to Lake, it MUST pass that line as the argument instead.
- **FR13 — Failures and `--no-build`.** The failures a build lists MUST be the jobs that logged an error, in the order they finished, not the modules skipped after a failed import. Under `--no-build`, an out-of-date module's job MUST fail with Lake's `target is out-of-date and needs to be rebuilt` and the run MUST exit 3 (a regression of Dec 8: the native build exited 1, listing skipped modules too).
- **FR14 — Lake's loader for `lakefile.lean` (the describe protocol, lean-patches/0071).** For a workspace the Rust decoder cannot load itself (a `lakefile.lean` at the root or in a dependency), slean's `lake` MUST run itself as a child with `--slean-describe=<dir>` and nothing else changed, so that the processes Lake starts never inherit the request. The child, Lean's compiled Lake, MUST describe the workspace (writing it and waiting for a verdict) only when every package declares only targets a `lakefile.toml` can express, and MUST exit with 254 only on the `native` verdict. On any other verdict, and when it does not describe the workspace, the child runs the command, and its run (output, files, exit code) MUST be the result. slean MUST give the `native` verdict only for a workspace it plans, and it MUST NOT print or write anything before the verdict.
- **FR15 — What else goes to Lake.** A plan whose imports form a cycle (a module importing itself included), and a dependency that prefers its cloud release (`preferReleaseBuild`), MUST go to Lake: it reports the cycle in the module's job and fetches the release in the package's `extraDep` job (tests/lake/tests/badImport and noRelease, regressions of Dec 8 once `lakefile.lean` workspaces became native).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `oracle lean-tests` (tests/lake and tests/pkg); `setup_file_matches_lake` | integration |
| FR2 | `oracle lean-tests` | integration |
| FR3 | `as_lake_writes_them`; `lake_and_slean_agree`; `oracle lean-tests` | unit, integration |
| FR4 | `what_lake_reports_itself`; `oracle lean-tests` | unit, integration |
| FR5 | `toml_test_suite_matches_lake`; `lakefile_toml_errors_match_lake` | unit |
| FR6 | `imports_provided_by_several_packages_go_to_lake`; `oracle lean-tests` | unit, integration |
| FR7 | `libraries_with_other_default_facets_go_to_lake`; `oracle lean-tests` | unit, integration |
| FR8 | `job_counts_are_lakes` | unit |
| FR9 | `options_before_and_after_the_command`; `what_lake_reports_itself` | unit |
| FR10 | `join_relative_as_lake`; `env_to_bool_as_lake`; `oracle lean-tests` | unit, integration |
| FR11 | `oracle lean-tests` | integration |
| FR12 | `setup_file_headers_as_lake_reads_them`; `oracle lean-tests` (tests/lake/tests/setupFile and the setup-file runs of other tests) | unit, integration |
| FR13 | `no_build_failures_are_lakes`; `oracle lean-tests` | unit, integration |
| FR14 | `the_offer_is_an_argument_not_inherited`; `described_workspaces_build_natively_on_the_verdict`; `lake_runs_what_slean_does_not_build`; `undescribed_workspaces_are_lakes_run`; `oracle lean-tests` (the lakefile.lean workspaces of tests/lake and tests/pkg, both verdicts) | unit, integration |
| FR15 | `import_cycles_go_to_lake`; `release_builds_go_to_lake`; `oracle lean-tests` | unit, integration |

## Decision log

### DEC-1 — Takeover by command

The Rust path takes over Lake command by command, each only when its output is Lake's; everything else, and any load or configuration error, goes to the compiled Lake, which prints its own messages. On by default since 53f3bde, with `SLEAN_LAKE_NATIVE=0` turning it off. Dec 8, 2026.

### DEC-2 — The gate includes tests/pkg

The first native `lake build` passed Lake's own 95 tests but broke tests/pkg/mod_clash and tests/pkg/user_plugin, which Lake's suite does not run (coordinator, Dec 8 10:32). Both are now refused at plan time (c56127a), and every change to the Lake path runs tests/lake and tests/pkg together. Dec 8, 2026.

### DEC-3 — Verbose builds and terminals go to Lake

Lake's verbose monitor shows every job in completion order, and on a terminal it draws an ANSI progress line instead of job lines; the native report covers neither yet, so both are delegated (eb0a7ab). Dec 8, 2026.

### DEC-4 — `setup-file` natively, relaying a consumed header

The Lean server runs `lake setup-file <file> -` for every file it opens, so the native path covers it with the build's engine and Lake's monitor on stderr. The header line it reads from stdin cannot be put back for Lake; a delegated run passes it as the header argument, which Lake parses exactly as it parses the line. Considered and rejected: delegating every `-` invocation (the server's only form) and imitating Lake's JSON error messages. Dec 8, 2026.

### DEC-5 — `lakefile.lean` through Lake's loader in a child, until `export!`

Agreed with the coordinator, Dec 8: Lake itself loads `lakefile.lean` workspaces (elaboration, dependency resolution, manifest), so their load output and files stay Lake's, and the loaded workspace reaches the Rust build as JSON from a child run (FR14), which needs no FFI and no `unsafe`. A request in an environment variable was rejected: the processes Lake starts would inherit it. A verdict after the description (rather than the child exiting right away) lets slean refuse a plan without Lake loading the workspace twice. The child moves in-process once SAFETY.md's export glue exists. Dec 8, 2026.

## Open questions

- **OQ1 — `lakefile.lean` workspaces in-process.** FR14's child run costs a process start; once SAFETY.md's generated export glue exists, slean can call the patch's description in-process, with the same JSON.
