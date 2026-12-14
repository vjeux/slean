# Bulk verification in `leanchecker` with the evaluation-based kernel

*Chapter 6, deep dive 6. Status: opt-in with `SLEAN_KERNEL=nbe`. Without it, slean's `leanchecker` replays modules exactly as stock Lean's does.*

## Replaying Mathlib through Lean's kernel

The backbone of this chapter introduced `leanchecker`, Lean's tool for sending the constants stored in `.olean` files through the kernel again. It has two modes, and both are slow on a large library.

```lean
-- Lean 4 (stock): src/LeanChecker.lean, abridged
unsafe def replayFromImports (module : Name) : IO Unit := do
  …
  let (_, s) ← importModulesCore mod.imports |>.run
  let env ← finalizeImport s mod.imports {} 0 false false (isModule := true)
  let mut newConstants := {}
  -- Collect constants from last ("most private") part, which subsumes all prior ones
  for name in parts[parts.size-1].1.constNames, ci in parts[parts.size-1].1.constants do
    newConstants := newConstants.insert name ci
  discard <| env.toKernelEnv.replay newConstants
  env.freeRegions

unsafe def replayFromFresh (module : Name) : IO Unit := do
  Lean.withImportModules #[{module}] {} fun env => do
    discard <| (← mkEmptyEnvironment).toKernelEnv.replay env.constants.map₁
```

Without `--fresh`, each target module runs `replayFromImports` in a task of its own. The task imports the module's whole closure, finalizes an environment from it, replays the module's own constants into that environment, and frees the imported regions. A prefix such as `Mathlib` names 8,713 modules, so it imports 8,713 closures.

With `--fresh`, one module's entire closure is replayed into an empty environment, on one thread. For `Mathlib` that is about 790,000 declarations, each checked by Lean's kernel in turn.

The measurements show both costs:

- `leanchecker --fresh Mathlib` took 2,010 s, 33.5 minutes, with a peak of 8.2 GB.
- `leanchecker Init`, 668 modules, took 17.9 s of wall time and 85 s of user time.

*One machine with 40 threads, wall times unless stated, as reported in slean's change records.* For larger prefixes, such as `Std`, `Mathlib.Logic` or all of `Mathlib`, the records give no stock time to compare with.

## One decoded closure, checked in parallel

With `SLEAN_KERNEL=nbe`, slean's `leanchecker` tries a *fast path* first. It does the work of all the per-module replays at once:

1. Open the targets' import closure, reading every module's files the way Lean's search path finds them.
2. Decode the closure's constants once, into one slean term store.
3. Order the declaration records so that each refers only to earlier ones.
4. Check, on the evaluation-based kernel and in parallel, exactly the declarations the reference would check.

Without `--fresh`, step 4 covers the targets' own declarations, in an environment that holds the whole closure. With `--fresh`, it covers every declaration of the one target's closure.

Without `--fresh`, the proofs of imported theorems are not decoded up front. Only the targets' proofs are checked, so an import's proof is decoded only when a check unfolds it, from that module's image into the checking worker's overlay. With `--fresh`, every proof of the closure is checked, so every proof is decoded up front.

The driver keeps the reference's control flow around the fast path:

```rust
// slean (Rust): crates/slean-leanchecker/src/driver.rs, check_olean, abridged
        if fast_path(&sp, &target_modules, true) {
            for m in &target_modules {
                if verbose {
                    println(&format!("replaying {} with --fresh", name_str(m)), silent)?;
                }
            }
            return Ok(0);
        }
        for m in &target_modules {
            if verbose {
                println(&format!("replaying {} with --fresh", name_str(m)), silent)?;
            }
            replay_from_fresh(m.clone())?;
        }
```

When the fast path accepts, the run ends as the reference's accepting run ends: the same `replaying` lines and exit code 0. When it does not, the reference's replay runs. That replay uses the exact kernel alone, so any failure, its message included, is the reference's own.

> **Figure 6.19 — Per-module replays against one decoded closure** *(static)*
>
> - **Concept:** the reference rebuilds an environment per target; the fast path decodes one closure and checks every target's declarations against it in parallel.
> - **Content:** left, stock `leanchecker Mathlib.Logic`: 47 task boxes, each with its own "import closure, finalize, replay, free" pipeline. Right, the fast path: one "open and decode closure" box, one "order records" box, then a row of 40 worker lanes drawing from a shared list of declarations. A dashed arrow from the fast path back to the stock pipeline is labelled "any rejection, decline or difference: replay as the reference does".
> - **Caption:** One closure decoded once replaces one import per target module.
> - **By hand:** 47 targets mean 47 closure imports for the reference and 1 for the fast path.

## Conditions for one environment to match per-module replays

The fast path's environment is not the reference's. Without `--fresh`, the reference checks each module against the environment of that module's imports, while the fast path checks everything against one environment that holds the whole closure. The two give the same answers only under conditions the fast path checks before it trusts its own verdict.

**The files must be the ones Lean reads.** Lean's `findOLean` takes a module from the first search directory that holds its package. Each part's header must be one slean's reader accepts, and the IR parts that `importModulesCore` reads at the private level must open. Without `--fresh`, a target's parts must be the ones `replayFromImports` reads.

**Without `--fresh`, every reference must be visible to the reference.** The fast kernel sees every earlier record, imported or not, while the reference sees only the declaring module and its imports. So the fast path verifies that every declaration refers only to constants its own module's environment holds.

A literal is a reference too. A natural-number literal's type is `Nat`, declared in `Init.Prelude`, so a declaration with a literal is accepted only in a module that imports `Init.Prelude`.

With `--fresh`, the reference also replays the whole closure into one environment, so module boundaries play no part. The one condition there is that the closure holds `Init.Prelude`, which literals need.

**Duplicate theorems must be one theorem.** Under Lean's module system, the same private theorem can appear in several modules. The reference accepts that when the copies agree, as `replay`'s source explains:

```lean
-- Lean 4 (stock): src/Lean/Replay.lean, replayConstant, abridged
        | .thmInfo    info =>
          -- Ignore duplicate theorems. This code is identical to that in `finalizeImport` before it
          …
          if let some (.thmInfo info') := (← get).env.find? ci.name then
            if info.name == info'.name &&
              info.type == info'.type &&
              info.levelParams == info'.levelParams &&
              info.all == info'.all
            then
              return
```

The fast path requires every constant that several modules declare to be such a theorem: the same name, type, universe parameters and block in each copy. Which copy an environment holds then matters only if a check unfolds the proof.

- If every copy has the same proof, the first copy's check covers them all: the same terms, with every constant they name visible from each module. A copy whose proof was not decoded counts as one with a different proof.
- If the proofs differ, the environment holds the theorem without a value, so a check that would unfold it declines. Every copy the reference checks is then checked in a pass of its own, with the copies before it left out.

**The quotient package stays put.** Without `--fresh`, no target with imports may declare the quotient constants. `finalizeImport` takes the quotient package as already declared when a module has imports, so `replay`'s quotient declaration adds nothing there.

> **Core invariant:** the fast path answers only when its answer must be the reference's. Every other run, whether a rejection, a decline or one of the conditions failing, replays as the reference does.

The fast path's own rejection is never reported. A rejection sends the run to the reference's replay, and the user sees the reference's verdict and message. Only a fast acceptance can end a run early, which is a narrower policy than the `addDecl` bridge's of the fifth deep dive.

## Visibility as bit sets of imports

The visibility condition needs one question answered for every constant every declaration names: does the declaring module's environment hold it? The fast path answers it with a bit set per module, the module's transitive imports over the closure's modules:

```rust
// slean (Rust): crates/slean-leanchecker/src/fast.rs, Reach, abridged
        for (m, is) in imports.iter().enumerate() {
            let (done, rest) = bits.split_at_mut(m * words);
            let mine = &mut rest[..words];
            for &i in is {
                let i = i as usize;
                …
                for (d, s) in mine.iter_mut().zip(&done[i * words..(i + 1) * words]) {
                    *d |= *s;
                }
                mine[i / 64] |= 1 << (i % 64);
            }
        }
        …
        m == d || self.bits[m as usize * self.words + d as usize / 64] >> (d % 64) & 1 == 1
```

Modules are numbered in Lean's import order, the depth-first post-order of Chapter 3, so every import comes before its importer. A module's set is then the union of its direct imports' sets, plus one bit for each direct import, computed in a single pass. A module sees a constant when the constant's module is itself or has its bit set.

> **Figure 6.20 — Import bit sets for a five-module closure** *(static)*
>
> - **Concept:** each module's row of bits marks every module its environment holds, and one bit test answers a visibility question.
> - **Content:** Chapter 3's walk, roots `[B, C]` with `B → A`, `C → A, D`, `A → Init`, and the stipulation `D → Init`, numbered `Init`=0, `A`=1, `B`=2, `D`=3, `C`=4. A 5 × 5 grid of bits, one row per module: `Init` 00000, `A` 00001, `B` 00011, `D` 00001, `C` 01011 (bit 0 on the right). An arrow from a declaration in `C` naming a constant of `B` points at row `C`, column 2, which is 0 and drawn in rust: "not visible to the reference: replay".
> - **Caption:** A declaration in `C` that names `B`'s constant fails one bit test, so the run replays.
> - **By hand:** `C`'s row is `0b01011` = 11, and bit 2 of 11 is 0.

The cost is small next to the closure itself. A closure of 4,599 modules, the size of `Mathlib.Analysis.SpecialFunctions.Gamma.Basic`'s, needs ⌈4,599 / 64⌉ = 72 words per module, so 4,599 × 72 × 8 bytes ≈ 2.6 MB in all.

The same test checks a proof loaded on demand. An imported theorem's proof, decoded only when a check unfolds it, must refer only to constants its own module's environment holds, exactly like the records' terms. Otherwise the check declines, and the run replays.

## Measured runs

| Command | Stock v4.36.0 | `SLEAN_KERNEL=nbe` |
|---|---|---|
| `leanchecker --fresh Init` (64,718 declarations) | 58.0 s | 2.1 s |
| `leanchecker --fresh Std` | 88.8 s | 3.1 s |
| `leanchecker --fresh Mathlib.Data.Nat.Factorial.Basic` | 98.7 s | 3.6 s |
| `leanchecker --fresh Mathlib.Logic.Relation` (136,172 declarations) | 70.5 s | 3.7 s |
| `leanchecker --fresh Mathlib` (789,565 declarations) | 2,010 s, peak 8.2 GB | 17.6 s |
| `leanchecker Init` (668 modules) | 17.9 s | 2.2 s |
| `leanchecker Std` | — | 2.6 s |
| `leanchecker Mathlib.Logic` (47 modules) | — | 2.8 s |
| `leanchecker Mathlib.Order` (335 modules) | — | 6.9 s |
| `leanchecker Mathlib` (8,713 modules) | — | 20.5 s |

*Wall time on one machine with 40 threads, as reported in slean's change records and fast-kernel specification; a dash marks a run with no stock time to compare. For `leanchecker Init`, the fast path's standard output is byte-identical to stock's.*

For the whole of Mathlib with `--fresh`, the ratio is 2,010 s / 17.6 s ≈ 114. In a separate run recorded in slean's performance table, the same stock command took 1,845.41 s.

> **Figure 6.21 — `leanchecker --fresh` wall times on a logarithmic scale** *(static)*
>
> - **Concept:** the gap spans two orders of magnitude, which a logarithmic axis shows without hiding either side.
> - **Content:** a paired dot plot of the five `--fresh` rows of the table: one row per command, a grey dot for stock and a slate dot for the fast path, joined by a line, on a horizontal logarithmic axis labelled 1 s, 10 s, 100 s and 1,000 s.
> - **Caption:** Every `--fresh` run is one to two orders of magnitude faster on the fast path.
> - **By hand:** 58.0 / 2.1 ≈ 28 for `Init`; 2,010 / 17.6 ≈ 114 for `Mathlib`.

## Trust in the fast path

The trust trade-off is separate from speed. The evaluation-based kernel decides definitional equality by a different algorithm from Lean's kernel, which is the point of a second checker. It still hands inductive blocks and the quotient package to a transcription of Lean's own algorithm.

It also depends on slean's `.olean` decoder to present each declaration faithfully, and on the conditions above being checked correctly. That is why the fast path is opt-in: slean's specification keeps it off by default until its outcomes match the reference's across Lean's tests and Mathlib.

## Single-module runs and memory

The fast path decodes every imported constant's type and definition before checking anything. Stock Lean maps the imports and reads only what the replay touches. For one module at the end of a large closure, that difference decides:

| `leanchecker` of one module | Stock v4.36.0 | `SLEAN_KERNEL=nbe` |
|---|---|---|
| `Mathlib.Analysis.SpecialFunctions.Gamma.Basic` (4,599 modules in its closure) | 2.8 s, 2.9 GB | 4.4 s, 9.9 GB |
| `Mathlib.Order.Basic` | 1.4 s | 2.0 s |

*One machine with 40 threads, wall time and peak memory, as reported in slean's change records and list of performance opportunities.*

Memory follows the same pattern under `--fresh`. `leanchecker --fresh Mathlib.Logic.Relation` peaks at 4.26 GB on 40 threads, 3.66 GB on 16 and 3.29 GB on 8, against stock's 1.06 GB. About 2.8 GB of it is the decoded closure, every term with every proof, and each thread's checker adds about 30 MB.

Two designs would close this gap, and neither is built: decoding a constant when a check first names it, or, for few targets, checking through the per-declaration `addDecl` bridge, which decodes only what each declaration needs.

With the closure decoded up front, the choice is a matter of scale. Decoding the closure once pays when the targets cover much of it, as for `Init` at 2.2 s against 17.9 s; for a single module at the end of a large closure, stock `leanchecker` is faster and uses less memory.

## Sources

- slean:
  - [crates/slean-leanchecker/src/fast.rs](https://github.com/vjeux/slean/blob/main/crates/slean-leanchecker/src/fast.rs): `enabled`, `check`, the conditions it compares, theorem copies and on-demand proofs.
  - [crates/slean-leanchecker/src/driver.rs](https://github.com/vjeux/slean/blob/main/crates/slean-leanchecker/src/driver.rs): `check_olean`, `fast_path` and the fallback replay.
  - [crates/slean-kcheck/src/olean_check.rs](https://github.com/vjeux/slean/blob/main/crates/slean-kcheck/src/olean_check.rs): `check_records`.
  - [crates/slean-kernel-lean/src/nbe_bridge.rs](https://github.com/vjeux/slean/blob/main/crates/slean-kernel-lean/src/nbe_bridge.rs): `use_reference_kernel`.
  - [specs/014-fast-kernel/spec.md](https://github.com/vjeux/slean/blob/main/specs/014-fast-kernel/spec.md): `leanchecker` on the fast kernel, theorem values outside the store, and the measured runs.
  - [perf/OPPORTUNITIES.md](https://github.com/vjeux/slean/blob/main/perf/OPPORTUNITIES.md): one module of a large closure, and memory under `--fresh`.
  - [perf/README.md](https://github.com/vjeux/slean/blob/main/perf/README.md): the separate stock `--fresh Mathlib` run.
  - Change records: [142aba4d9](https://github.com/vjeux/slean/commit/142aba4d9) (the fast path and its measurements) and [989fd6247](https://github.com/vjeux/slean/commit/989fd6247) (imports' proofs decoded on demand).
- Lean 4 v4.36.0:
  - [src/LeanChecker.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/LeanChecker.lean): `replayFromImports`, `replayFromFresh` and `checkOlean`.
  - [src/Lean/Replay.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Replay.lean): `replay` and duplicate theorems.
