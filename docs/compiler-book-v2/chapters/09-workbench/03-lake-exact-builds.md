# Builds that match Lake's traces

*Chapter 9, deep dive 3. Status: on for the workspaces it covers. slean's `lake` runs `lake build`, `lake setup-file` and `lake env` natively, on slean's build engine, and hands every other invocation to Lean's own Lake, compiled into the same binary; `SLEAN_LAKE_NATIVE=0` sends everything to Lean's Lake. `slean build` is slean's own command on the same engine.*

## A second implementation of Lake

The backbone measured the cost of a no-op Lake build of Mathlib: 18,249 jobs and several seconds, before any module is compiled. A faster build tool is easy to write. A faster one that people can switch to without noticing is harder: it must print what Lake prints, exit as Lake exits, and write the files Lake writes, so that either tool sees the other's build as up to date.

slean's native `lake` is specified to that contract. Its input is a Lake command line and a workspace; its output is required to be Lake's output for the same command, byte for byte except for job times, Lake's exit code, and Lake's files: traces, except the toolchain path in the logged `lean` command line, module setups, the manifest and the build outputs themselves. It writes no other file in the workspace.

> **Core invariant:** a native invocation is required to print, exit and write as Lean's Lake does for the same invocation, with one deliberate exception for downloaded archives, described under the limits; an invocation the native path does not cover reaches Lean's Lake before the native path has printed or written anything.

## Native or delegated

The native path covers library, module and executable targets in workspaces configured by `lakefile.toml`, which slean decodes itself, accepting and rejecting exactly the files Lake does. A workspace configured by `lakefile.lean` is loaded by Lake's own loader: slean runs Lean's compiled Lake as a child that describes the workspace as JSON when every package declares only targets slean can plan, then waits for slean's verdict.

Everything else goes to Lake whole, among it:

- builds in which one imported module is provided by several packages, so that Lake must compare the providers, or whose imports form a cycle;
- dependencies that prefer a cloud release, Reservoir builds and artifact archives, which Lake fetches or unpacks itself;
- libraries with `precompileLibrary` or postponed compilation, and other default facets;
- builds while Lake's artifact cache is being written or holds the artifacts.

Custom targets defined in Lean, such as a package's JavaScript bundle, are evaluated by Lake: slean asks the Lake that loaded the workspace to probe exactly the libraries that need them, mixes the probe's hash into those libraries' modules' traces as Lake does, and lets Lake build when a probe finds work to do.

## `depHash`, bit for bit

The trace of a module is Lake's `depHash`: Lean's string hash and `mixHash`, applied in Lake's order to the module's inputs, as the backbone showed for `Demo.B`. slean computes it bit for bit and writes `.trace` and `.hash` files in Lake's format. On Mathlib v4.36.0, slean's dry run computes the stored `depHash` of all 9,117 modules.

Two consequences follow. A build by either tool is a no-op for the other, in both directions. And early cutoff works as in Lake: an importer's trace mixes the provider's artifact trace selected for its import edge and, separately, the transitive trace selected for that edge, for an ordinary import the provider's public `.olean` and its public re-exports, so a rebuilt module whose used inputs come out byte-identical stops the cascade at that edge.

## The no-op build

A no-op build stats and reads the sources and the `.trace` and `.hash` files in parallel and recomputes every trace. On Mathlib v4.36.0, with 9,117 modules on a 40-core machine, five interleaved runs of a no-op `slean build` each took 0.38 to 0.40 s, against 3.06 to 5.99 s for stock `lake build`.

Two costs that looked small were not:

1. **Asking the toolchain its version.** The trace of every module includes `lean --version`'s line. A cold no-op build spent 78–88 ms of its 0.10 s starting `lean` for that line, so slean keeps the line in the user's cache under the `lean` binary's file identity and asks again only when the binary changes.
2. **Copying arrays Lake only grows.** Lake's compiled code updates an exclusive trace array in place when it mixes in another trace. Ported code that copied the array instead made slean's own no-op build of Mathlib take 8.2–9.0 s against stock Lake's 4.0–4.6 s: 40 thousand copies of 361 million elements in all.

The port therefore updates in place wherever Lake's compiled code does: `BuildTrace.mix` pushes onto the first trace's inputs, and a fold over the jobs of an import runs as one job, so that its accumulator stays exclusive however the jobs finish.

## A full build

From Mathlib's dependencies already built, `slean build -j 40` built Mathlib's 8,713 modules in 11 min 19 s of wall time, 6.7 CPU hours with 36 cores busy on average, and `lake build --no-build` then reported everything up to date. `lake build` from the same state, run right after, took 12 min 1 s with the same CPU time. Each was run once, and slean's first build had no recorded durations yet, so it scheduled by source size.

Of the 60,991 artifacts the build wrote, the `.olean` parts, `.ilean`, `.ir` and `.c` files, 60,972 were byte-identical to Mathlib's CI-built cache, for both tools. The other 19 belong to the 10 modules that use Mathlib's `says` tactic, whose behavior depends on the `CI` variable; rebuilt with `CI=1`, one of them, `Mathlib/Data/WSeq/Basic.lean`, reproduced the cache's files exactly. In a determinism check, that module gave identical files in 7 runs with 1 to 40 threads.

## The scheduler

slean's scheduler runs a module once its imports are built, and among ready modules starts the one with the longest remaining path first. A module's cost is its build time in the previous build, or an estimate from its source size when unknown. `slean build` keeps the times in the workspace's `.lake/slean` directory, and the native `lake` in the user's cache, under a key derived from the workspace's path:

```rust
// slean (Rust): crates/slean-build/src/dag.rs, critical_path, abridged
pub fn critical_path(deps: &[Vec<usize>], cost: &[u64]) -> Vec<u64> {
    …
    let mut len = vec![0u64; n];
    while let Some(i) = stack.pop() {
        len[i] = cost[i] + rdeps[i].iter().map(|&r| len[r]).max().unwrap_or(0);
        for &d in &deps[i] {
            remaining[d] -= 1;
            if remaining[d] == 0 {
                stack.push(d);
            }
        }
    }
    len
```

A module's priority is its own cost plus the longest priority among the modules that import it, computed from the sinks backward. Starting the longest chain first keeps the critical path moving while short side branches fill idle cores.

> **Figure 9.8 — Longest remaining path first** *(interactive)*
>
> - **Concept:** with spare cores scarce, starting the module on the longest chain first shortens the build.
> - **Initial state:** an illustrative graph of five modules with build times: `A` (1), then `B` (4), `C` (1) and `D` (1), all importing `A`, and `E` (1) importing `B`. Two workers; a Gantt chart scheduled by longest remaining path: `A`, then `B` and `C` together, `D` after `C`, `E` after `B`; the build ends at time 6.
> - **Control:** one toggle, "start `C` and `D` first". On, `C` and `D` run after `A`, `B` starts at time 2, `E` at time 6, and the build ends at time 7.
> - **Caption:** The scheduler starts the module whose chain is longest.
> - **By hand:** priorities are cost plus the longest importer's priority: E = 1, B = 4 + 1 = 5, C = D = 1, A = 1 + 5 = 6. Longest first: A ends at 1, B at 5, E at 6. The other order: C and D end at 2, B at 6, E at 7.

## The critical path and the work bound

A second build, scheduled by the first one's measured times, took 11 min 13 s, 673 s, only 6 s less. slean's critical-path report explains why. Weighted by the measured times, the longest chain of dependent modules is 672 s long: 156 modules, from Mathlib's linters through analysis and number theory to the root module `Mathlib`. All modules together take 25,580 s, which is 640 s of work per core on 40 cores.

> **Figure 9.9 — Mathlib's two bounds** *(static)*
>
> - **Concept:** with fixed module durations, a file-level build cannot finish before its longest chain of modules, or before its total work divided by its cores.
> - **Content:** a horizontal time axis from 0 to 700 s with three marks: the work bound at 640 s, the critical path at 672 s, and the measured build at 673 s. Below, the 156-module chain drawn as a bar of segments, labelled at its start with Mathlib's linters and at its end with the root module.
> - **Caption:** The measured build ends 1 s after its longest chain and about 5% after its work bound.
> - **By hand:** 25,580 s / 40 cores = 639.5 s ≈ 640 s. The measured 673 s is 1 s above the 672 s chain, and 673 / 639.5 ≈ 1.05, about 5% above the work bound.

With these module durations fixed, no file-level schedule can finish before 672 s, so a better order could save at most about 1 s. What remains is per-file speed, and starting dependents before the proofs of their imports are done, which the fifth deep dive takes up.

## Limits

- **Coverage is partial.** Workspaces and targets outside the native path, listed above, are built by Lean's Lake, at its speed.
- **Traces are Lake's, with Lake's blind spots.** Matching Lake bit for bit also means matching what its traces leave out, such as the environment variables Mathlib's `says` reads.
- **The schedule is only as good as last time's durations.** A first build schedules by source size.
- **Downloaded build archives lose their native code.** Unpacking a Reservoir or release archive removes its shared and static libraries and object files and rebuilds them from source, a deliberate difference from Lake's traces for modules that import such a package's precompiled library.

## Sources

- slean:
  - [specs/031-lake/spec.md](https://github.com/vjeux/slean/blob/main/specs/031-lake/spec.md): identical output, exit codes and files; delegation; Lake's loader and custom targets; the cached version line; updates in place; archives without native code.
  - [INCREMENTAL.md](https://github.com/vjeux/slean/blob/main/INCREMENTAL.md): `depHash` bit for bit on Mathlib, the no-op and full build measurements, byte-identical artifacts, determinism, the scheduler and the critical path.
  - [LAKE.md](https://github.com/vjeux/slean/blob/main/LAKE.md): the native and delegated paths and Lake's job accounting.
  - [crates/slean-build/src/dag.rs](https://github.com/vjeux/slean/blob/main/crates/slean-build/src/dag.rs): `critical_path` and the parallel executor.
  - [crates/slean-build/src/lake/build.rs](https://github.com/vjeux/slean/blob/main/crates/slean-build/src/lake/build.rs): where each command keeps its durations, and the estimated costs.
- Lean 4 v4.36.0:
  - [src/lake/Lake/Build/Trace.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/lake/Lake/Build/Trace.lean): traces, hashes and `mix`.
  - [src/lake/Lake/Build/Module.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/lake/Lake/Build/Module.lean): module traces and import information.
- Lean community:
  - [mathlib4, Mathlib/Tactic/Says.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Tactic/Says.lean), at the commit tagged v4.36.0: the `says` tactic and the `CI` variable.
