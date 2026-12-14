# Speculative kernel checks and the evaluation-based kernel on `addDecl`

*Chapter 6, deep dive 5. Status: speculative checks on by default, off with `SLEAN_PAR_KERNEL=0`. The evaluation-based kernel on `addDecl` is opt-in with `SLEAN_KERNEL=nbe`, and the differential mode with `SLEAN_FAST_KERNEL_CHECK=1`.*

## The chain of kernel checks in one file

When the elaborator finishes a declaration, `addDecl` hands it to the kernel. Stock Lean v4.36.0 does this asynchronously, but not in parallel:

```lean
-- Lean 4 (stock): src/Lean/AddDecl.lean, addDeclCore, abridged
  if Elab.async.get (← getOptions) then
    let cancelTk ← IO.CancelToken.new
    let checkAct ← Core.wrapAsyncAsSnapshot (cancelTk? := cancelTk) fun _ => doAddAndCommit
    let t ← BaseIO.mapTask checkAct env.checked
```

The check is a task mapped over `env.checked`, the kernel environment that the previous check produces. Each check waits for the one before it, so the checks of a file run one after another, however many proofs elaborate in parallel.

On a file full of theorems the chain shows. slean's change records report `Init/Data/BitVec/Lemmas.lean` at 7.03–7.26 s of wall time with speculation off, against 4.92–5.08 s with it on. For `Init/Data/BitVec/Bitblast.lean` the figures are 3.06–3.21 s and 2.12–2.27 s. Both were measured on one machine with saved import images off, with three runs each for speculation on.

The backbone of this chapter explains why slean does not check against an environment of unchecked predecessors, as Lean's pull request 16343 does: it changes outcomes. slean computes checks early and keeps a result only when it provably equals the real check's.

## Checking ahead against a speculative environment

As soon as `addDecl` has created the check task, a hook hands the declaration to slean's *speculation engine*. An engine thread keeps a *speculative environment*: the latest checked environment it has seen, plus the declarations still pending since then, added without checking.

A worker thread runs the declaration's check against that environment at once. While it runs, every answer the environment gives is recorded:

- each constant the check looks up by name, with the `ConstantInfo` object found, or the fact that there was none;
- whether the quotient package is initialized, if the check asks.

Not every declaration is speculated. Axioms, theorems, opaque constants and definitions that are not unsafe are; inductive types, the quotient package and mutual definitions are not, because the environment adds them in other ways. The engine also takes only declarations that are already shared between threads.

The workers number half the CPUs, between one and eight, and start only as jobs wait. In a batch elaboration, each submitted declaration is frozen first, so that workers and the elaborating thread stop writing to the same reference counts, as the second deep dive of Chapter 1 describes.

> **Figure 6.16 — The chain of checks with and without speculation** *(interactive)*
>
> - **Concept:** with speculation, the checks of a file are computed in parallel ahead of time, and the chain shrinks to a series of validations.
> - **Initial state:** a timeline of six declarations of stipulated check costs 4, 1, 3, 1, 2 and 1 units, submitted at times 0 to 5. With speculation off, six bars in one lane, each starting when the previous ends.
> - **Control:** one toggle, speculation on or off. On, the long bars move up into four worker lanes starting at their submission times, and the main lane shows short validation ticks.
> - **Caption:** The checks end at time 6 instead of 12, before one short validation each.
> - **By hand:** speculation off: 4 + 1 + 3 + 1 + 2 + 1 = 12 units. On: the checks finish at 0 + 4, 1 + 1, 2 + 3, 3 + 1, 4 + 2 and 5 + 1, that is 4, 2, 5, 4, 6 and 6, so the last at 6.

## Validating a speculation

When the real check task reaches the kernel, it takes the declaration's slot and asks whether the speculation can stand in for the check:

```rust
// slean (Rust): crates/slean-kernel-lean/src/spec.rs, consume, abridged
    if !same_tk
        || slot.max_heartbeat != max_heartbeat
        || slot.max_rec_depth != max_rec_depth
        || crate::interrupt::cancel_requested()
        || crate::interrupt::ticks() != 0
        || crate::interrupt::stack_available() < spec.stack.saturating_add(STACK_SLACK)
    {
        …
        return None;
    }
    …
    let env = kenv.add(d, false).ok()?;
    add_heartbeats(spec.allocs);
    crate::interrupt::set_ticks(spec.ticks);
```

The speculation is used only if every one of these holds:

1. The slot holds this very declaration object: a speculation is only ever for the identical declaration.
2. The speculation accepted the declaration.
3. The cancellation token and the limits are the real call's, and the token is not set.
4. The real call's tick count starts at zero, as the worker's did.
5. The real call has the stack the worker allowed the check, plus a slack of 256 KiB.
6. Kernel diagnostics are off.
7. The real environment answers every recorded lookup the same way and, if the check read it, agrees on whether the quotient package is initialized.

Then the real call adds the declaration without checking it, charges the speculation's allocations to its own thread's heartbeats, and sets the tick count where the check would have left it. The validation's own lookups are not charged.

The lookup comparison uses object identity, not structural equality:

```rust
// slean (Rust): crates/slean-kernel-lean/src/spec.rs, reads_match
fn reads_match(reads: &[Read], mut lookup: impl FnMut(&Read) -> Option<usize>) -> bool {
    reads.iter().all(|r| {
        let found = lookup(r);
        match (found, &r.found) {
            (None, None) => true,
            (Some(a), Some(f)) => a == f.get().addr(),
            _ => false,
        }
    })
}
```

A checked declaration is its own `ConstantInfo` object. A speculative environment that added a different version of a declaration, or lacked one that the real environment has, fails the comparison, whatever the two versions contain.

> **Figure 6.17 — A speculation's read log against the real environment** *(static)*
>
> - **Concept:** a speculation stands only if every name it looked up resolves to the same object, or to nothing, in the real environment.
> - **Content:** a table of three recorded reads: `Nat.succ` → object at address A, `List.map` → object at address B, `foo` → none. Beside it, two real environments. The first answers A, B and none: every row ticked, labelled "add without checking". The second answers A, C and none: the second row in rust, labelled "run the check".
> - **Caption:** One differing object sends the declaration back to a normal check.
> - **By hand:** 3 reads, all of which must match: 3 of 3 in the first environment, 2 of 3 in the second.

> **Core invariant:** a check by the exact kernel is a function of the declaration, the limits and the answers its environment gives. When all of those are the same, the real check would repeat the speculation step for step: the same kernel ticks, the same allocations, charged as heartbeats, and the same verdict.

The kernel's caches live for one check and its name generator restarts per check, so nothing else feeds into it. Rejections are never reused: every kernel error message comes from a check against the real environment.

## Bounded bookkeeping in the engine

The engine rebuilds its speculative environment whenever a newer checked environment arrives, re-adding every pending declaration. That cost must stay bounded per submission, and abandoned elaboration branches threaten it.

A deriving handler, or structural recursion trying one argument after another, may submit declarations that it then abandons. They never reach the checked environment, so without care they stay pending forever, and every rebuild re-adds them.

A rebase therefore drops two kinds of pending declaration:

1. those the checked environment now has;
2. those whose real check has already started, while the checked environment lacks them and holds a declaration submitted after them.

A declaration whose check has not started stays pending, however late: a theorem elaborated in parallel is submitted when its proof is done, after declarations the chain checks later. The pending list kept for the next rebuild is also capped at 256 entries.

The effect shows on a deriving-heavy file of 22,000 submissions, a quarter of them abandoned:

| Speculation | Instructions | CPU time | Wall time | Checks that used a speculation |
|---|---|---|---|---|
| off | 120.7 G | 35.4 s | not reported | none |
| on, abandoned declarations kept pending | 212.8 / 215.1 G | 54.6 / 55.8 s | 22.0–22.5 s | 3,858 of 22,000 |
| on, abandoned declarations dropped | 121.6 / 121.7 G | 37.6 / 38.3 s | 22.0–22.5 s | 15,207 of 22,000 |

*A file of 200 inductives and 200 structures with derived instances, saved import images off, two runs each, as reported in slean's change record.*

With the abandoned declarations kept, the pending list grew to 4,000 and the engine made 5,700 rebuilds that re-added 12.5 M declarations: far more instructions and CPU time than no speculation at all, for the same wall time. With them dropped, the pending list never passed 25 entries.

## The evaluation-based kernel behind `addDecl`

The same entry point can hand a declaration to slean's evaluation-based kernel instead. A mode chosen once per process decides who answers:

- **Off**, the default: the exact kernel decides, through a valid speculation or its own check.
- **Shadow**, with `SLEAN_FAST_KERNEL_CHECK=1`: the exact kernel decides, and the evaluation-based kernel checks the same declaration beside it. A declaration that one kernel accepts and the other rejects is logged; resource outcomes, such as the exact kernel's timeouts, are not compared.
- **Nbe**, with `SLEAN_KERNEL=nbe`: the evaluation-based kernel decides wherever it can.

> **Figure 6.18 — Decision tree of `SLEAN_KERNEL=nbe` for one declaration** *(static)*
>
> - **Concept:** the fast kernel's acceptance stands, its rejection is confirmed by the exact kernel, and everything else goes to the exact kernel.
> - **Content:** a decision tree. Root: "diagnostics on, or cancellation requested?" yes → exact kernel. No → "valid speculation?" yes → add. No → evaluation-based kernel, with three branches: accept → add without a second check; reject → exact kernel, whose rejection and message are reported, and if it accepts instead, the fast kernel's rejection stands and is logged; decline or unsupported → exact kernel.
> - **Caption:** Only an acceptance skips the exact kernel.
> - **By hand:** of the three outcomes of the fast kernel, 1 skips the exact kernel.

```rust
// slean (Rust): crates/slean-kernel-lean/src/nbe_bridge.rs, add_checked, abridged (comments omitted)
        Mode::Nbe => {
            if env.get_diag().is_enabled() || crate::interrupt::cancel_requested() {
                return reference();
            }
            if let Some(e) = speculated() {
                return Ok(e);
            }
            …
            match r {
                Ok(r) => r,
                Err(Some(m)) => rejected(m, &run),
                Err(None) => run(),
            }
        }
```

When both kernels reject, the user sees the exact kernel's exception and message. When the exact kernel accepts a declaration the fast kernel rejected, the fast kernel's rejection stands, with its own message, and the disagreement is logged. An acceptance by the fast kernel is final: the exact kernel does not check it again.

Two more cases go to the exact kernel. With `diagnostics` on, Lean counts the kernel's unfoldings, which only the exact kernel can reproduce. A declaration whose terms nest past half the exact kernel's recursion budget goes there too, so that a `deepRecursion` error comes from the kernel that defines it.

Under this mode, speculation runs the evaluation-based kernel too, and validates it against the real environment exactly as above.

### Decoding Lean objects into a term store

The evaluation-based kernel works on slean's term store, not on Lean's objects. For each declaration, the bridge decodes the declaration and the constants it needs: those its terms name, transitively through types, definitions' values, recursors' rules and inductive blocks.

Each thread that adds declarations keeps what it decoded, in a cache called `Known`:

1. The term store stays frozen between checks, and is thawed only to decode more.
2. A kernel environment holds every decoded constant at order 0.
3. The declaration's own constants are added at orders 1 and up for the check only, then hidden again.

The imports a file's declarations name are therefore decoded once per thread, not once per declaration.

Theorems' values are left out of the store, since a check rarely unfolds one. But Lean's kernel does unfold theorems, so a rejection reached without some theorem's value could be wrong. The bridge checks any rejection a second time, once and from scratch, with every theorem's value decoded.

For inductive blocks and the quotient package, the bridge uses the term-store reference checker inside `slean-kernel`. It checks the block and generates its constants, types, constructors, recursors and auxiliary recursors, handing the term checks within the block to the evaluator. The constants are encoded back into Lean objects and must equal the exact kernel's exactly, binder names and binder information included. In shadow mode the bridge compares the two sets and logs any difference.

`leanchecker` frees each module's imported regions between modules, and the cache's objects can point into those regions. The cache therefore records how many times regions have been freed when it was made. When that count has moved, the next check starts a new cache, and the old one forgets its objects instead of releasing them.

## Cost per declaration

Per declaration, the fast kernel costs more than the reference on small declarations. On lean-bench's `core/ParserMacro`, 2,207 small declarations all checked synchronously in shadow mode with speculation off, the evaluation-based kernel took 661 ms in total against the reference's 260–300 ms. Its median per declaration was 0.265 ms against 0.108 ms, and decoding took 369 of the 661 ms.

Under `SLEAN_KERNEL=nbe`, speculation runs these checks ahead of the elaborator on worker threads, where they overlap with elaboration instead of lengthening the chain of checks.

## Limits of speculation and of the bridge

- **Speculation can only confirm.** A speculation that rejected, saw a different environment, or ran under other limits is discarded, and the real check runs at full cost after it.
- **Heartbeats under `SLEAN_KERNEL=nbe` are not Lean's.** A declaration near `maxHeartbeats` can be accepted where Lean times out, a different outcome from Lean's. The exact kernel, the default, keeps parity.
- **Small declarations pay for decoding.** The bridge must translate Lean objects into slean terms, which costs more than checking a small declaration.
- **The bridge trusts slean's decoder.** The evaluation-based kernel checks what the decoder produced from Lean's objects, so a decoding bug could hide a declaration's real content. Shadow mode compares verdicts, and the constants generated for inductive types, but not decoded terms.

The defaults follow from those limits. Speculation by the exact kernel is on, because it reuses only results the real check would repeat. The evaluation-based kernel behind `addDecl` is opt-in, because it can change heartbeats and timeouts.

## Sources

- slean:
  - [crates/slean-kernel-lean/src/spec.rs](https://github.com/vjeux/slean/blob/main/crates/slean-kernel-lean/src/spec.rs): eligibility, workers, the speculative environment, recorded reads, `consume`, `validate`, `reads_match` and `kept_at_rebase`.
  - [crates/slean-kernel-lean/src/nbe_bridge.rs](https://github.com/vjeux/slean/blob/main/crates/slean-kernel-lean/src/nbe_bridge.rs): the three modes, `add_checked`, the `Known` cache, decoding and the region epoch.
  - [crates/slean-kernel-lean/src/ffi.rs](https://github.com/vjeux/slean/blob/main/crates/slean-kernel-lean/src/ffi.rs): where `addDecl` reaches speculation and the bridge.
  - [specs/013-exact-kernel/spec.md](https://github.com/vjeux/slean/blob/main/specs/013-exact-kernel/spec.md): speculative checks and the reasons not to check against unchecked predecessors.
  - [specs/014-fast-kernel/spec.md](https://github.com/vjeux/slean/blob/main/specs/014-fast-kernel/spec.md): the fast kernel on `addDecl` and its exactness requirements.
  - Change records: [9ba2bc14f](https://github.com/vjeux/slean/commit/9ba2bc14f) (bounded rebuilds, BitVec timings), [c93c58874](https://github.com/vjeux/slean/commit/c93c58874) (the bridge and the differential mode), [8d4338386](https://github.com/vjeux/slean/commit/8d4338386) (the exact kernel's message when both kernels reject), [b3a51d1c4](https://github.com/vjeux/slean/commit/b3a51d1c4) (generated constants and speculation under `SLEAN_KERNEL=nbe`), [619488cf5](https://github.com/vjeux/slean/commit/619488cf5) (per-declaration cost) and [8ed27fbaf](https://github.com/vjeux/slean/commit/8ed27fbaf) (freed regions).
- Lean 4 v4.36.0:
  - [src/Lean/AddDecl.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/AddDecl.lean): the check task mapped over `env.checked`.
  - [src/kernel/environment.cpp](https://github.com/leanprover/lean4/blob/v4.36.0/src/kernel/environment.cpp): `lean_add_decl` and its limits.
  - [leanprover/lean4 pull request 16343](https://github.com/leanprover/lean4/pull/16343): parallel kernel checking against unchecked predecessors.
