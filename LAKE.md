# Lake, the server and widgets in Rust

The build track's part of the Rust port ([PLAN.md](PLAN.md), "The Rust port"; method in
[PORTING.md](PORTING.md)): Lake (`src/lake`, 166 modules), `Lean.Server` (45) and `Lean.Widget`
(10), 221 modules and 30.8k code lines (`cargo xtask porting --owner build` lists them in import
order), on top of `slean build` and the incremental engine ([INCREMENTAL.md](INCREMENTAL.md)).

## Where it stands (Dec 8 2026)

- slean's toolchain has its own `lake` (crate `slean-lake`): Lean's Lake, its Lean code compiled
  to C by Lean, linked with slean's runtime and IR interpreter like `slean` links Lean's.
  `cargo xtask slean` installs it as `target/slean-toolchain/bin/lake`; it elaborates
  `lakefile.lean` in process, builds, links and runs executables.
- `cargo xtask oracle lean-tests --slean target/slean-toolchain/bin/lean --filter lake` runs
  Lean's Lake tests with slean's `lake` and `lean`: 95 items (the 2 disabled upstream with an
  early `exit 0` are left out on both sides), 95 pass.
- Ported (slean-leanobj's framework: `port::object`/`scalar`, `module_init!`,
  `port::without_heartbeat_budget`): `Lake.Util.Casing`, `Lake.Util.String`, `Lake.Build.Trace`.
  Each passes the Lake tests by default, under `SLEAN_RUST_CHECK=<module>` with no mismatch, and
  with `SLEAN_RUST=none`, and a deliberately broken port is caught in both modes. Instances that
  are static objects in Lean are the original's objects (`aliases`); results that are closures
  or monadic actions are not cross-checked.

## What constrains a port

Lean code calls into most of this, so most modules keep their C symbols and Lean data layouts:

- `lakefile.lean` imports `Lake`: the DSL's commands and macros run while it elaborates, the
  configuration structures (`PackageConfig`, `LeanLibConfig`, ...) are what it builds, and custom
  targets, facets and scripts are Lean functions in Lake's monads (`FetchM`, `JobM`, `ScriptM`)
  that Lake's build engine calls and that call Lake's API back (`Job`, traces, `buildFileUnlessUpToDate`,
  `proc`, ...).
- Mathlib and its dependencies use the server's RPC and widget API (`@[server_rpc_method]`,
  `Lean.Widget`, ProofWidgets), and Lean's own request handlers are registered from Lean code.
- The drivers (`Lake.CLI`, the watchdog's and file worker's main loops) are only reached from
  `lake`'s and `lean --server`'s `main`, so they have the most freedom, but they are ported by the
  same rules: whole modules, every required symbol.

## Order

1. The framework for Lake ports: `cargo xtask stdlib` replaces ported modules in the `lake` link
   too (the `Lake` package, symbols defined by `slean-lake`'s crate closure), and
   `--slean-ported` lists Lake's modules.
2. `Lake.Util` and `Lake.Toml` (layers 1 to 90): small, mostly pure; the TOML parser and
   `Lake.Util.Version` are the bulk.
3. The build core, where Lake spends a no-op build (Mathlib: 3.1 to 6.0 s for `lake build`, 0.4 s
   for `slean build`): `Lake.Build.Trace` (hashes, modification times, trace files),
   `Lake.Build.Key`/`Data`/`Job`, then `Lake.Build.*`, with `slean-build`'s Rust (Lake-exact traces
   and hashes, the scheduler) as the reference for the algorithms.
4. `Lake.Config` and `Lake.Load` (workspace, manifest, materialization, resolution), then
   `Lake.CLI`, then `Lake.DSL` (macros over syntax, after the frontend's parser and quotation
   support).
5. `Lean.Server` after the frontend's language driver (`Lean.Language`), which the server drives;
   `Lean.Widget` last. The incremental engine's resident server (B4) is built here.

Within that order, a module whose port pays off sooner (a hot spot in a profile of `lake build` on
Mathlib) can go first: its imports can stay Lean, since a port calls them through their symbols.

## Bars

- Per module: PORTING.md's gate (Lean's tests and lean-bench identical with the port and under
  `SLEAN_RUST_CHECK`), which includes the Lake tests above.
- For the build: Mathlib built by slean's `lake` gives the same artifacts as Lean's (as
  `slean build` already does: all but the 10 modules that read `CI`, which matches once `CI` is
  fixed), and `lake build --no-build` of the reference agrees that everything is up to date.
- After the faithful ports, `slean build`'s engine can serve `lake build` as a fast mode for
  workspaces whose configuration runs no custom Lean code, graduating when outcomes match.
