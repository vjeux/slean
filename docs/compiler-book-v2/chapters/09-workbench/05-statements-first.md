# Statements-first scheduling

*Chapter 9, deep dive 5. Status: planned. Starting a module's dependents in other modules once its statements are known, before its proofs are checked, needs per-declaration outputs from slean's frontend; Lean already does the within-file version.*

## The critical path of a file-level build

The third deep dive ended at two bounds. With Mathlib's measured module durations, the longest chain of dependent modules takes 672 s, and the total work takes 640 s per core on 40 cores, so the measured 673 s build is within about 1 s of what any file-level schedule could reach. Going under the chain means cutting its links.

A link exists because a module cannot be compiled until its imports are. But an importer often needs only part of an import to start: the statements of its theorems and the definitions it may unfold, not the proofs. If dependents could start as soon as their imports' statements were known, while the proofs were still being checked, the chain would shrink toward a chain of statements plus the longest proof.

> **Figure 9.12 — File-level and statements-first schedules** *(static)*
>
> - **Concept:** when dependents wait only for statements, a chain of modules costs a chain of statements plus one proof.
> - **Content:** an illustrative graph of six modules: a chain `A` → `B` → `C` → `D`, and modules `E` and `F` that import `B`. The figure assumes every module takes the same 1 s for its statements and 4 s for its proofs, enough workers for every ready job, and dependents that need only their imports' statements. Two Gantt charts: file by file, each module starts when its imports have finished, and the build ends at 20 s; statements first, each module starts when its imports' statements are done, its proofs run beside its dependents, and the build ends at 8 s.
> - **Caption:** Under these assumptions, statements-first scheduling turns a chain of whole modules into a chain of statements.
> - **By hand:** file by file, the chain `A`–`D` takes 4 × (1 + 4) = 20 s, and `E` and `F` end at 10 + 5 = 15 s. Statements first, `D`'s statements are done at 4 × 1 = 4 s and its proofs at 4 + 4 = 8 s; `E` and `F` end at 2 + 5 = 7 s.

A dependent that needs more than statements, such as an import's private part through `import all`, its IR through a `meta` import, or a public fact that a proof creates, waits for that part, and the schedule above stretches accordingly.

## Statements and proofs inside one file

Inside one file, Lean v4.36.0 already works this way. With `Elab.async`, which the language server and the command line turn on, a theorem's signature is committed to the environment first, and its proof is elaborated and checked by the kernel in a task, while the commands after it go on. Its messages are still reported in the order of the file's snapshot tree.

The module system separates the two in files too: statements and exposed definitions go to the public `.olean`, and proofs to `.olean.private`. That is what lets Lake's early cutoff skip ordinary importers after an edit that leaves the public part unchanged. A natural first step would be to build the public part of every module first and let dependents start from it.

## Public constants created by proofs

One recorded experiment tested that step on `Mathlib/Order/Basic.lean`: it elaborated the file with every theorem's proof replaced by `sorry` and compared the public `.olean` with a normal build's. The run took 1.59 s instead of 1.99 s, but its public `.olean` held 385 constants instead of 386.

The missing one was `Ne.eq_def`, an equation lemma of an imported definition, which `realizeConst` created on demand while a proof was being elaborated, and which the module then exported publicly. So in this file, a proof added a public constant, and the module's public part was not known until its proofs had run.

The same fact limits early cutoff. A proof edit that changes which constants get realized can change the public `.olean`, and with it the traces of the module's ordinary importers.

> **Core invariant:** a dependent may start from an import's statements only when those statements are the ones the full elaboration would export; anything a proof adds to the public interface must be known, or the dependent must wait.

## Attributes inferred from proofs

The realized equation lemma is one route from a proof to an importer. The backbone's small workspace showed another, with stock `lake`: Lean inferred `@[defeq]` for a theorem proved by `rfl`, so changing its proof to `Eq.refl 2` changed the public `.olean` and rebuilt both importers. Lean's documentation of the attribute names the escape: write `:= (rfl)` to suppress the inference.

Both routes have the same shape. A fact that importers can observe, a realized constant or a tag on a theorem, is decided while the proof is elaborated. A statements-first schedule has to treat such facts as part of the statement's output, produced early or waited for.

## What slean's design needs

Three pieces of slean's incremental design make statements-first scheduling across modules possible, and none of them can come from running Lean's own `lean` per file:

1. **Statement and body as separate queries.** slean's design splits a declaration into a `statement` query, whose output is the signature and the effects of elaborating it, and a `body` query, whose output is the value or proof and its auxiliary declarations, wherever Lean already separates them, as it does for theorems.
2. **Realized constants keyed by content.** A realized constant is a function of the constant it is realized for, not of the module that happened to ask first. slean records it as a `Realized` read, keyed by that constant, so a dependent can obtain it from the definition instead of waiting for a proof that happens to realize it.
3. **Interfaces by the module system's rules.** A definition's body is part of the interface exactly when the module system exports it; otherwise statement and body are split, as for theorems, and dependents normally read only the interface.

With those, a module's statements produce a delta that dependents can import while its bodies are checked on other cores, or other machines. The incremental design schedules it with the persistent, shared store as its third milestone, after the per-declaration engine of the first deep dive.

A proof that fails after its dependents started makes every result computed from the speculative statements unusable unless the failed module itself later checks, with the statements its dependents used unchanged; otherwise those results are discarded and recomputed, and none is reported as a build's outcome before then.

## Limits and open questions

- **Not built.** No measurement of a statements-first schedule on Mathlib exists yet; the 672 s chain is the file-level bound it would have to beat.
- **Public facts decided in proofs.** Realized constants and inferred attributes must be produced from statements or waited for; each such fact found in Mathlib narrows the gain.
- **Definitions that must be unfolded.** A dependent that unfolds an imported definition needs its body, so exposed definitions stay on the chain.
- **Errors arrive later.** A failure discovered after dependents started leaves everything computed from the unchecked statements unusable until the failed module itself checks with the same statements.

## Sources

- slean:
  - [INCREMENTAL.md](https://github.com/vjeux/slean/blob/main/INCREMENTAL.md): Lean's parallel proofs and module system, the statement and body queries, realized constants, the module-system rule for interfaces, the experiment with every proof replaced by `sorry`, the critical path, and the milestones.
- Lean 4 v4.36.0:
  - [src/Lean/DefEqAttrib.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/DefEqAttrib.lean): `@[defeq]` and theorems proved by `rfl`.
  - [src/Lean/CoreM.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/CoreM.lean): the `Elab.async` option.
  - [src/Lean/Environment.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Environment.lean): `addConstAsync`, `realizeConst` and the module system's parts.
  - [src/lake/Lake/Build/Module.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/lake/Lake/Build/Module.lean): import traces for each kind of import.
