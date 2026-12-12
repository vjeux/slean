# Lake, the server and widgets in Rust

The build track's part of the Rust port ([PORT-DESIGN.md](PORT-DESIGN.md), agreed Dec 8; method in
[PORTING.md](PORTING.md)): Lake (`src/lake`, 166 modules), `Lean.Server` (45) and `Lean.Widget`
(10), 221 modules and 30.8k code lines (`cargo xtask porting --owner build` lists them in import
order), on top of `slean build` and the incremental engine ([INCREMENTAL.md](INCREMENTAL.md)).

## The structure (PORT-DESIGN.md, applied to Lake)

- **Plain Rust, on slean-build's engine:** the scheduler, the trace store, the CLI, the
  manifest, dependency resolution and git. Their data never escapes to Lean code.
- **Lean's layout (generated views):** what lakefiles build and receive: the configuration
  structures (`PackageConfig`, `LeanLibConfig`, ...), `Job`, traces, and the monads custom
  targets, facets and scripts run in (`FetchM`, `JobM`, `ScriptM`). Lake's engine calls those
  Lean functions and they call Lake's API back.
- **`lakefile.toml` is pure Rust**, with Lake's exact messages. **`lakefile.lean`** is elaborated
  by slean's frontend in process (Lake's DSL macros and elaborators run there), and its configs are
  read through the views.
- **Output is text-identical:** job lines (`✔ [i/N] Built M (198ms)`, `ℹ`, `⚠`, `✖`, `Replayed`,
  `Ran`), the summary (`Build completed successfully (N jobs).` on stdout), error formats, exit
  codes, `lake-manifest.json`. Lake's 95 tests are the bar.
- **Takeover by command:** slean's `lake` binary runs a command natively when the Rust path covers
  it and hands everything else to Lean's compiled Lake, including any configuration error, until the
  Rust path prints that error itself.

## Where it stands (Dec 8 2026)

- slean's toolchain has its own `lake` (crate `slean-lake`): Lean's Lake compiled to C, linked with
  slean's runtime and interpreter; `cargo xtask oracle lean-tests --slean ... --filter lake`: 95 of
  95 pass.
- **`lakefile.toml`, all in Rust** (`slean-build/src/lake/toml/`): the grammar with the error
  behavior of Lean's parser framework, the elaboration to TOML values, and the decoding of every
  configuration field (`Lake.Toml.*`, `Lake.Load.Toml`, about 2,400 Lean lines). Against Lean
  v4.36.0's Lake (`tests/toml_golden.rs`): all 450 UTF-8 files of the toml-test suite give the
  same outcome (248 parse errors and 46 elaboration errors identical in position and message, 156
  files load), and 32 bad `lakefile.toml` files covering every decoder print the same messages as
  `lake env true`. `slean build` loads `lakefile.toml` with it.
- First-attempt ports (Lean's calling convention, by hand): `Lake.Util.Casing`, `String`, `Name`,
  `FilePath`, `Exit`, `Error`, `Opaque`, `NativeLib`, `Date`, `Lake.Build.Trace`, `Key`,
  `Lake.Config.Defaults`, `Kinds`, `Lang`. They are restyled when touched.

## Native today (spec 031)

slean's `lake` runs these natively and hands everything else to the compiled Lake
(`SLEAN_LAKE_NATIVE_LOG` names each run `native:` or `delegated (reason):`):
- The CLI front (`Lake.CLI.Main`): leading options before and after the command, then every
  option among the arguments for the commands that process them all, `-x=arg`, `"-x arg"`,
  `--long=arg`.
- `lake env` (`Lake.Config.Env`, `Workspace.augmentedEnvVars`).
- `lake build` of library, module and executable targets in `lakefile.toml` workspaces, with
  Lake's job accounting: the package's `extraDep`, two jobs per module (`Built M` and
  `M:irArts`), a `default` job per library target, and for an executable an object file job
  per linked module (`M:c.o`, the C file compiled with Lake's `leanc` arguments) and its link
  job (`exe:exe`, through Lake's response file); `[0/N] Ran job computation` is not
  counted. A no-op Mathlib build counts 18,249 jobs (2 × 9,117 modules + 15) and takes 4.1 s
  with Lean's `lake` against 0.41 s for `slean build`.
- `lake setup-file`, which the Lean server runs for every file it opens: jobs on stderr, the
  setup as compressed JSON, the stdin header relayed to Lake when delegating.
- `lakefile.lean` workspaces through Lake's own loader (lean-patches/0071, spec 031 FR14): a
  child run of the compiled Lake loads the workspace and describes it as JSON, then exits on
  slean's verdict or runs the command itself. Mathlib is not described yet: ProofWidgets
  declares custom `target`s (its JavaScript bundle), so Lake builds it.

In the tests/lake and tests/pkg gate, 207 of 1,249 runs are native (87 through Lake's loader).

## Next

1. Lake's verbose monitor and its ANSI progress line on terminals (both delegated now).
2. Shared libraries, static libraries and other facets on the build engine.
3. Custom targets (ProofWidgets', hence Mathlib's builds): the described child could build them
   on request, then custom facets through the views. In-process loading once SAFETY.md's
   export glue exists.
4. `Lean.Server` after the frontend's language driver and info trees; `Lean.Widget` last. The
   incremental engine's resident server (B4) is built here.

## Bars

- Lake's tests (95) and lean-bench identical with the Rust paths on.
- For the build: Mathlib built by slean's `lake` gives the same artifacts as Lean's (as
  `slean build` already does: all but the 10 modules that read `CI`), and `lake build --no-build`
  of the reference agrees that everything is up to date.
