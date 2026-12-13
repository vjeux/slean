# slean

A Rust implementation of the [Lean 4](https://github.com/leanprover/lean4) compiler and toolchain (`lean`, `lake`, `leanc`, `leanchecker`, `leanexport`, `leanir`, `repl`), built as a drop-in replacement for Lean `v4.36.0`.

Every compiler subsystem — parser, environment, elaborator, type-class search, `simp`, `grind`, `bv_decide`, LCNF/IR compiler, bytecode interpreter, Cranelift JIT/AOT, Lake, language server, REPL, and kernel — is implemented in Rust inside a single multi-call binary.

## Install

Pre-built Linux (`x86_64`) and macOS Apple Silicon (`darwin_aarch64`) PGO toolchains are published on [GitHub Releases](https://github.com/vjeux/slean/releases). Every release tag names its exact Lean version (`v<lean>-slean.<major>.<minor>.<patch>`).

### With `elan` (recommended)

```bash
elan toolchain install vjeux/slean:v4.36.0-slean.1.2.0
```

### Standalone bootstrapper (without `elan`)

Download `slean-install-linux` or `slean-install-darwin_aarch64` (~1.2 MB) from the [v4.36.0-slean.1.2.0 release](https://github.com/vjeux/slean/releases/tag/v4.36.0-slean.1.2.0) and run:

```bash
./slean-install-linux --tag v4.36.0-slean.1.2.0
```

It verifies the release archive against `SHA256SUMS` and installs the toolchain into your `elan` toolchain directory.

## Use on an existing Lean `v4.36.0` project

`slean` ships drop-in `lean`, `lake`, `leanc`, `leanchecker`, `leanexport`, and `leanir` binaries.

- **Run one command without touching your project:**
  ```bash
  elan run vjeux/slean:v4.36.0-slean.1.2.0 lake build
  ```
- **Set a local directory override (does not edit `lean-toolchain`):**
  ```bash
  elan override set vjeux/slean:v4.36.0-slean.1.2.0
  lake build
  ```
- **Or pin directly in `lean-toolchain`:**
  ```text
  vjeux/slean:v4.36.0-slean.1.2.0
  ```
- **Verify `slean` is active:**
  ```bash
  lean --slean-version
  ```

## Built-in features

- **Built-in REPL (`lake env lean repl`):** 100% JSON-compatible with the [community Lean `repl`](https://github.com/leanprover-community/repl), plus proof-state snapshots, pipelined lookahead, multi-client `--serve` sharing one imported environment, and pointer-free `.slean` pickles.
- **Compact `.slean` CDN (`SLEAN_CDN=1 lake build`):** downloads compact, pointer-free `.slean` Mathlib delta stores from [vjeux/slean-cdn](https://github.com/vjeux/slean-cdn) instead of `lake exe cache get`.
- **Bulk NbE kernel checker (`SLEAN_KERNEL=nbe lake env leanchecker --fresh <Module>`):** parallel Normalization-by-Evaluation checker reading `.olean`/`.slean` files directly (no `lean4export` / NDJSON step), verifying all 789,565 declarations of `Mathlib` in **17.6 s** vs. stock `leanchecker`'s **2,010 s (33.5 min)**.
- **Sound proof-term cache (`SLEAN_PROOF_CACHE=<dir> lake build`):** content-addressed per-theorem proof-term replay verified through the Lean kernel on every hit (silently falls back to normal elaboration on any mismatch or deprecation).
- **Safe disk loading (no arbitrary code execution):** structural validation of `.olean` regions (pointer bounds, alignment, tags, bignums), pointer-free `.slean` module stores, and Cranelift JIT/AOT execution for pure-Lean `precompileModules` libraries without downloading or `dlopen`-ing untrusted `.so` plugins.

## Performance

All numbers below compare `slean` against stock Lean `v4.36.0` on the same machine and identical inputs.

- **[vjeux/lean-bench](https://github.com/vjeux/lean-bench) v3 (29 benchmarks, PGO release build):**
  - **All 29 benchmarks (geomean):** **1.97× faster** (`0.506×` time), **−17.3% peak RSS** (`0.827×`).
  - **Everyday compilation (25 programs, including `core/native-runtime`):** **1.71× faster** (`0.586×` time), **−13.2% peak RSS** (`0.868×`).
- **Full-closure `.olean` verification (`leanchecker --fresh`, identical `.olean` inputs, no NDJSON export):**
  - **`Init`:** **3.4 s** vs. stock **75 s** (**22× faster**).
  - **`Lean`:** **4.8 s** vs. stock **181 s** (**38× faster**).
  - **`Mathlib` (789,565 declarations):** **17.6 s** vs. stock **2,010 s (33.5 min)** (**114× faster**).
- **Real-world `v4.36.0` corpora (PGO clean builds vs. stock `v4.36.0`):**
  - Mega repos (`TauCeti`, `google-deepmind/formal-papers`, `atlas-lean`): **1.86× geomean** (`TauCeti` **2.46×**, `formal-papers` **1.66×**, `atlas-lean` **1.57×**; `atlas-lean` reaches **4.0× wall / 7.3× CPU** with `SLEAN_PROOF_CACHE` + `SLEAN_KERNEL=nbe`).
  - Programming-language verification (`cedar-spec`, `iris-lean`, `Aeneas`, `veil`, `physproof`): **1.62× build geomean**, **2.67× no-op rebuilds** (`cedar-spec` `Datetime.Lemmas`: **5.5×**).
  - AI proof search (PutnamBench, 672 problems × 8 tactics = 5,376 attempts): **22.5× faster** pipelined (`1,569 s → 69.7 s`).
  - Independent kernel ([Lean Kernel Arena](https://arena.lean-lang.org/), identical NDJSON export): **#4 overall (`98/150/30`)**, **70.7 s** virtual CPU, **4.6 GB** RAM.

## Architecture & Development

- [ARCHITECTURE.md](ARCHITECTURE.md) — system overview
- [PLAN.md](PLAN.md) — roadmap and track ownership
- [specs/](specs/README.md) — specifications and verification contracts
- [SAFETY.md](SAFETY.md) — tier-1 `unsafe` audit rules (`#![forbid(unsafe_code)]` everywhere else)
- [AGENTS.md](AGENTS.md) — contributor workflow (`cargo xtask ...`)

## License

Apache 2.0, like Lean 4. Parts of `slean` are ports of Lean 4 code (Copyright Microsoft Corporation and the Lean FRO contributors); see [NOTICE](NOTICE).
