# slean

A Rust implementation of the [Lean 4](https://github.com/leanprover/lean4) compiler and toolchain (`lean`, `lake`, `leanc`, `leanchecker`, `leanexport`, `leanir`, `repl`), built as a drop-in replacement for Lean `v4.36.0`.

Every compiler subsystem — parser, environment, elaborator, type-class search, `simp`, `grind`, `bv_decide`, LCNF/IR compiler, bytecode interpreter, Cranelift JIT/AOT, Lake, language server, REPL, and kernel — is implemented in Rust inside a single multi-call binary.

## Install

Pre-built Linux (`x86_64`, PGO) and macOS Apple Silicon (`darwin_aarch64`, LTO) toolchains are published on [GitHub Releases](https://github.com/vjeux/slean/releases). Every release tag names its exact Lean version (`v<lean>-slean.<major>.<minor>.<patch>`).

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
- **Safe disk loading (no arbitrary code execution):** structural validation of `.olean` regions (pointer bounds, alignment, tags, bignums), pointer-free `.slean` module stores, and Cranelift JIT/AOT execution for pure-Lean `precompileModules` libraries without downloading or `dlopen`-ing untrusted `.so` plugins.

## Benchmarks

- **Full toolchain benchmark suite:** raw per-benchmark timings, memory measurements, commits, and reproduction commands live in [vjeux/lean-bench](https://github.com/vjeux/lean-bench).
- **Independent kernel verification:** live results for `slean` on the [Lean Kernel Arena](https://arena.lean-lang.org/).

## Architecture & Development

- [ARCHITECTURE.md](ARCHITECTURE.md) — system overview
- [PLAN.md](PLAN.md) — roadmap and track ownership
- [specs/](specs/README.md) — specifications and verification contracts
- [SAFETY.md](SAFETY.md) — tier-1 `unsafe` audit rules (`#![forbid(unsafe_code)]` everywhere else)
- [AGENTS.md](AGENTS.md) — contributor workflow (`cargo xtask ...`)

## License

Apache 2.0, like Lean 4. Parts of `slean` are ports of Lean 4 code (Copyright Microsoft Corporation and the Lean FRO contributors); see [NOTICE](NOTICE).
