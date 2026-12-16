# Lake, the server and widgets in Rust

Lake (`src/lake`, 166 modules), `Lean.Server` (45) and `Lean.Widget` (10), 221 modules and 30.8k
code lines, ported to Rust as [PORT-DESIGN.md](PORT-DESIGN.md) describes (crates `slean-lake` and
`slean-server`; method in [PORTING.md](PORTING.md)), plus native paths on `slean build`'s engine
and the incremental engine ([INCREMENTAL.md](INCREMENTAL.md)). The contract is
[spec 031](specs/031-lake/spec.md); where this document and the spec differ, the spec wins.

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
- **Takeover by command:** slean's `lake` binary runs a command natively when the native path
  covers it and hands everything else to Lake's own implementation (its Rust port: the binary
  links none of Lean's compiled code, [spec 002](specs/002-port-structure/spec.md) FR28),
  including any configuration error, until the native path prints that error itself.

## Native paths (spec 031)

slean's `lake` runs these natively and hands everything else to Lake's own implementation
(`SLEAN_LOG=lake-native` names each run `native:` or `delegated (reason):`):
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
  child `lake` run loads the workspace with Lake's loader and describes it as JSON, then exits on
  slean's verdict or runs the command itself. Mathlib is not described yet: ProofWidgets
  declares custom `target`s (its JavaScript bundle), so Lake builds it.

In the tests/lake and tests/pkg gate, 207 of 1,249 runs are native (87 through Lake's loader;
December 2026).

## Bars

- Lake's tests (95) and lean-bench identical with the Rust paths on.
- For the build: Mathlib built by slean's `lake` gives the same artifacts as Lean's (as
  `slean build` already does: all but the 10 modules that read `CI`), and `lake build --no-build`
  of the reference agrees that everything is up to date.
