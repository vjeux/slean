# Chapter 9 stock build witness — normal and wide imports

This is a positive control using stock Lake 5.0.0-src+611c117 / Lean v4.36.0, isolated packages, no external dependencies or downloaded build caches. `book-tools/.build/referee/lake-trace/` builds the three ordinary modules under four well-typed proof terms. It computes `mixHash` with unsigned 64-bit wrapping operations from `lean_uint64_mix_hash`, then compares it to the trace from the independent compiler. Full outputs and trace trees: `book-tools/.build/referee/stock-lake-traces/verified/observations.json`, SHA-256 `2fed965d7285656b01743f0cc54122bf5599a48c64d0af44b20d85e9ca0253b2`.

| Proof in A | A public hash | A private hash | B depHash, normal `public import Demo.A` | B depHash, `import all Demo.A` |
|---|---|---|---|---|
| `rfl` | `2120eeb2e874dacc` | `dfbf951a098846ea` | `e6f93b6e28f9c973` | `07c8f7acb18262bf` |
| `Eq.refl 2` | `87670c0858999d90` | `9945e603c099a27e` | `f43a88700c4b3e89` | `c2db45e2fc206774` |
| `by rfl` | `87670c0858999d90` | `a26d21a8bad89dd7` | `f43a88700c4b3e89` | `f139526dc545da5b` |
| `by decide` | `87670c0858999d90` | `cb2276609a0d879a` | `f43a88700c4b3e89` | `c384bdf71bf1df97` |

Normal scope: the four transitions built A+B+root, A+B+root, A only, A only. Lake counted eight jobs in every run. B's import branch was `[Demo.A transitive imports (public), Demo.A:importArts]`; `mixHash(1723, 0x87670c0858999d90) = 0xa9b605efd541b667`, **not** the whole B `depHash`. With the wide import, A's public hash remained identical over the last three terms but B rebuilt on both changes. Its tree instead named `transitive imports (all)` and `importAllArts`. This is stock behavior, not a hypothetical caveat. Durations from this tiny experiment are not used as benchmark numbers.
