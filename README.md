<p align="left">
  <img src="assets/logo.svg" alt="slean logo" width="120" />
</p>

# slean

**A faster, drop-in [Lean 4](https://github.com/leanprover/lean4) toolchain across every version — it just works.**

> **$100 Soundness Bug Bounty ($2,000 pool):** Find a standalone Lean file where the latest `slean` release lets you prove `False` (or hides a cheat axiom) when official Lean 4 rejects it — get **$100** per distinct root cause (up to 20 bugs). See **[BOUNTY.md](BOUNTY.md)** for the rules.

A pure-Rust drop-in replacement for `lean`, `lake`, `leanc`, `leanchecker`, `leanexport`, `leanir`, and `repl` across Lean `v4.33.1`, `v4.34.1`, `v4.35.0`, `v4.36.0`, and `v4.37.0`.

Every compiler subsystem — parser, environment, elaborator, type-class search, `simp`, `grind`, `bv_decide`, LCNF/IR compiler, bytecode interpreter, Cranelift JIT/AOT, Lake, language server, REPL, and kernel — is implemented in Rust inside a single multi-call binary, built with zero stock-Lean bootstrap.

## Install

Pre-built toolchains for Linux (`x86_64`, `aarch64`), macOS (`darwin_aarch64`, `darwin`), and Windows (`x86_64`) are published on [GitHub Releases](https://github.com/vjeux/slean/releases). Every release tag names its exact Lean version (`v<lean>-slean.<major>.<minor>.<patch>`).

### With `elan` (recommended)

```bash
elan toolchain install vjeux/slean:v4.36.0-slean.1.20.0
```

### Standalone bootstrapper (without `elan`)

Download `slean-install-<platform>` (~1.2 MB) from the [v4.36.0-slean.1.20.0 release](https://github.com/vjeux/slean/releases/tag/v4.36.0-slean.1.20.0) and run:

```bash
./slean-install-linux --tag v4.36.0-slean.1.20.0
```

It verifies the release archive against `SHA256SUMS` and installs the toolchain into your `elan` toolchain directory.

### Supported platforms

| Platform | elan target | Release build |
|---|---|---|
| Linux x86_64 | `linux` | PGO |
| Linux ARM64 | `linux_aarch64` | PGO |
| macOS Apple Silicon | `darwin_aarch64` | PGO |
| macOS Intel | `darwin` | LTO |
| Windows x86_64 | `windows` | LTO |

## Use on an existing Lean `v4.36.0` project

`slean` ships drop-in `lean`, `lake`, `leanc`, `leanchecker`, `leanexport`, and `leanir` binaries.

- **Run one command without touching your project:**
  ```bash
  elan run vjeux/slean:v4.36.0-slean.1.20.0 lake build
  ```
- **Set a local directory override (does not edit `lean-toolchain`):**
  ```bash
  elan override set vjeux/slean:v4.36.0-slean.1.20.0
  lake build
  ```
- **Or pin directly in `lean-toolchain`:**
  ```text
  vjeux/slean:v4.36.0-slean.1.20.0
  ```
- **Verify `slean` is active:**
  ```bash
  lean --slean-version
  ```

[DIFFERENCES.md](DIFFERENCES.md) lists every intentional difference from stock Lean 4.

## Built-in features

- **Built-in REPL (`lake env lean repl`):** 100% JSON-compatible with the [community Lean `repl`](https://github.com/leanprover-community/repl), plus proof-state snapshots, commands and tactics checked side by side when a request lists them, multi-client `--serve`, and pointer-free `.slean` pickles.
- **Compact `.slean` CDN (on by default; `SLEAN_CDN=0` turns it off):** downloads compact, pointer-free `.slean` package packs of Mathlib from [vjeux/slean-cdn](https://github.com/vjeux/slean-cdn) instead of `lake exe cache get`.
- **Module files are data:** nothing in one is run as machine code; the structure of `.olean` files is checked (pointer bounds, alignment, tags, big numbers), and `.slean` packs hold no pointers. A pure-Lean `precompileModules` library runs in the process that elaborates the file which needs it, interpreted at first and compiled just in time (Cranelift) once it's used often. slean builds and loads a shared library only where C code is involved, or where the lakefile has `lean` load one.

## Benchmarks

**slean 1.20.0** against stock Lean, one run each on Linux `x86_64` with `SLEAN_CDN=0`. The machines (AMD EPYC 9D25 with `160` CPUs) were shared with other work, so go by the ratios.

- **[`AxiomMath/lean-openssl`](https://github.com/AxiomMath/lean-openssl)** (`v4.35.0`, `226` modules, `-j 40`): **`1m 45s` vs `6m 08s` (`3.50×` faster)**. The build's processes together take `25.7 GiB` of memory at most, stock Lean's `36.0 GiB`.
- **[`vjeux/lean-bench`](https://github.com/vjeux/lean-bench)** (`v4.36.0`, `67` benchmarks): **`4m 21s` vs `8m 55s` (`2.05×` faster sum / `1.63×` geomean)**, `1.69×` less CPU. [Every benchmark](https://github.com/vjeux/lean-bench/tree/main/results/v4.36.0-slean.1.20.0).
- **[`lsernau/grh-lean`](https://github.com/lsernau/grh-lean)** (`v4.35.0`, `803` modules, `-j 64`): **`6m 10s` vs `12m 00s` (`1.95×` faster)**, `74.6 GiB` vs `24.9 GiB`.
- **[`ImperialCollegeLondon/FLT`](https://github.com/ImperialCollegeLondon/FLT)** (`v4.36.0`, `261` modules, `-j 16`): **`1m 12s` vs `2m 21s` (`1.94×` faster)**, `11.7 GiB` vs `6.7 GiB`.
- **Projects that compile a program** (measured with slean 1.18.0): [`emberian/graphplay`](https://github.com/emberian/graphplay) `47.5s` vs `1m 42s` (`2.14×` faster), [`evengrey/canadian-tax-lean`](https://github.com/evengrey/canadian-tax-lean) `15.7s` vs `32.9s` (`2.10×`), [`knowsys/CertifyingDatalog`](https://github.com/knowsys/CertifyingDatalog) `14.3s` vs `23.9s` (`1.67×`).
- **Single files:** `omega` on [`core/Omega.lean`](https://github.com/vjeux/lean-bench/blob/1b6cab2/core/Omega.lean) `2.9s` vs `15.9s` (`5.6×` faster; slean 1.19.0 `3.7s`), `grind` on the file of [#50](https://github.com/vjeux/slean/issues/50) `2.4s` vs `3.7s` (slean 1.19.0 `5.1s`), with `721 MB` vs `599 MB`; with one thread `2.9s` vs `3.7s` (`5.2s`).
- **Against slean 1.19.0,** each beside it on the same machine: all four take as long as with it: OpenSSL `105.4s` to `106.0s`, [the benchmark suite](https://github.com/vjeux/lean-bench/blob/main/results/v4.36.0-slean.1.20.0/README.md#against-1190) `261.3s` to `261.7s`, FLT `72.4s` to `71.0s`, grh-lean `370.0s` to `373.5s`. Of lean-bench's rows, `cb-select` and `kernel-reduce` are `4%` slower and `cb-qsort` `3%` (the fastest of five runs each).
- **Slower than stock Lean:** `6` of lean-bench's `67`, by up to `37%` in one run each:
  - `import Mathlib` from its `.olean` files, the very first time, when slean checks each of them once: `2.9s` and `3.0s` vs `2.2s` and `2.4s`. lean-bench has an empty home for each run, so both of its rows are first ones; every later import takes `2.0s`, stock Lean's `2.4s` (medians of nine, measured with 1.18.0).
  - `100` short proofs in a file that imports Mathlib, when it's that first import: `3.7s` vs `2.7s`; in five runs `3.1s` vs `2.6s`.
  - Three compiled programs, by `5%` to `14%`: constant folding, one with a red-black tree, and `select`.
- **Slower than slean 1.12.0** (measured with 1.16.0, not again since): eight that we know of took `2%` to `14%` longer, among them those for `simp`, `grind`, structures and recursive functions.
- **How to run them:** the exact commits and commands are in [the report on 1.7.0](https://gist.github.com/vjeux/0243701854a690a087515732e89ea5a2).
- **Full toolchain benchmark suite:** runner, benchmark definitions, and comparison tooling live in [vjeux/lean-bench](https://github.com/vjeux/lean-bench).
- **Independent kernel verification:** live results for `slean` on the [Lean Kernel Arena](https://arena.lean-lang.org/).

## Building from source

Requirements: Rust (stable; `rust-toolchain.toml` selects it), clang, and git (no stock Lean toolchain required).

```bash
git clone https://github.com/vjeux/slean && cd slean
cargo xtask slean --lto  # builds the multi-call binary and stdlib in target/slean-toolchain
elan toolchain link slean target/slean-toolchain
```

Without `--lto` the build is faster (no cross-crate LTO); `--pgo` builds the profile-guided toolchain the Linux and Apple Silicon releases ship. [AGENTS.md](AGENTS.md) describes the development workflow (`cargo xtask full-check`, the oracle).

## Architecture & Development

- [specs/](specs/README.md) — specifications and verification contracts
- [SAFETY.md](SAFETY.md) — tier-1 `unsafe` audit rules (`#![forbid(unsafe_code)]` everywhere else)
- [DIFFERENCES.md](DIFFERENCES.md) — every intentional difference from stock Lean 4
- [SECURITY.md](SECURITY.md) — reporting vulnerabilities, and what slean treats as untrusted
- [AGENTS.md](AGENTS.md) — contributor workflow (`cargo xtask ...`)

## Contributing

Pull requests are welcome — including AI-generated pull requests! `slean` itself is built with AI coding agents under human guidance. See [AGENTS.md](AGENTS.md) for the workflow (`cargo xtask ...`), specs, and verification gates (compat checks via `slean-oracle`, before/after numbers for perf changes, and tests cited from [specs/](specs/README.md)).

## License

Apache 2.0, like Lean 4. Parts of `slean` are ports of Lean 4 code (Copyright Microsoft Corporation and the Lean FRO contributors); see [NOTICE](NOTICE).
