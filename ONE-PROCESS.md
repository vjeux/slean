# One process per module (measured Dec 21, 2026; not adopted)

vjeux, Dec 21: "we built .slean and parallel execution for a reason, we're not going back to the same slow
architecture as stock lean". This branch keeps the change and its numbers as the target to beat. Never merge it.

`PD_SPAWN=1 SLEAN_PACK=0 lake build`: every module in a `lean` of its own, modules kept as `.olean` files.
Cold Mathlib v4.36.0, one run each unless said:

| 174 cores | time | private memory at its peak | CPU |
|---|---|---|---|
| one process per module, `.olean`, at most 62 at once | 461 s | 34 GB | 6.8 core-hours |
| the same, up to 174 at once | 487 s | 55 GB | 7.4 core-hours |
| one process per module, packs, at most 62 at once | 750 s | 57 GB | 10.8 core-hours |
| sessions in Lake and its workers, packs (main) | 468 s | 162 GB | 7.8 core-hours |
| stock Lean 4.36.0 (3 runs) | 477 s | 14 GB | 7.2 core-hours |

| 32 GB (simulated), 16 threads | time | private memory at its peak | CPU |
|---|---|---|---|
| one process per module, `.olean`, 16 at once | 883 s | 11.4 GB | 6.1 core-hours |
| stock Lean 4.36.0 (2 runs) | 1028 s, 1030 s | 5.8 GB | 6.0 core-hours |
| sessions in Lake and its workers, packs (main) | 1581 s | 26.5 GB | 5.9 core-hours |
