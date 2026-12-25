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
elan toolchain install vjeux/slean:v4.36.0-slean.1.18.0
```

### Standalone bootstrapper (without `elan`)

Download `slean-install-<platform>` (~1.2 MB) from the [v4.36.0-slean.1.18.0 release](https://github.com/vjeux/slean/releases/tag/v4.36.0-slean.1.18.0) and run:

```bash
./slean-install-linux --tag v4.36.0-slean.1.18.0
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
  elan run vjeux/slean:v4.36.0-slean.1.18.0 lake build
  ```
- **Set a local directory override (does not edit `lean-toolchain`):**
  ```bash
  elan override set vjeux/slean:v4.36.0-slean.1.18.0
  lake build
  ```
- **Or pin directly in `lean-toolchain`:**
  ```text
  vjeux/slean:v4.36.0-slean.1.18.0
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

**slean 1.18.0** against stock Lean, one run each on Linux `x86_64` with `SLEAN_CDN=0`. The machines (AMD EPYC 9D64 with `174` CPUs, for lean-bench a 9D25 with `160`) were shared with other work, so go by the ratios.

- **[`AxiomMath/lean-openssl`](https://github.com/AxiomMath/lean-openssl)** (`v4.35.0`, `226` modules, `-j 40`): **`1m 56s` vs `6m 10s` (`3.19×` faster)**. The build's processes together take `25.4 GiB` of memory at most, stock Lean's `35.4 GiB`.
- **[`vjeux/lean-bench`](https://github.com/vjeux/lean-bench)** (`v4.36.0`, `67` benchmarks): **`3m 58s` vs `8m 11s` (`2.07×` faster sum / `1.64×` geomean)**, `1.70×` less CPU. [Every benchmark](https://github.com/vjeux/lean-bench/tree/main/results/v4.36.0-slean.1.18.0).
- **[`ImperialCollegeLondon/FLT`](https://github.com/ImperialCollegeLondon/FLT)** (`v4.36.0`, `261` modules, `-j 16`): **`1m 16s` vs `2m 35s` (`2.03×` faster)**, `11.6 GiB` vs `7.0 GiB`.
- **[`lsernau/grh-lean`](https://github.com/lsernau/grh-lean)** (`v4.35.0`, `803` modules, `-j 64`): **`6m 59s` vs `12m 29s` (`1.79×` faster)**, `79.9 GiB` vs `27.3 GiB`.
- **Projects that compile a program:** [`emberian/graphplay`](https://github.com/emberian/graphplay) `47.5s` vs `1m 42s` (`2.14×` faster), [`evengrey/canadian-tax-lean`](https://github.com/evengrey/canadian-tax-lean) `15.7s` vs `32.9s` (`2.10×`), [`knowsys/CertifyingDatalog`](https://github.com/knowsys/CertifyingDatalog) `14.3s` vs `23.9s` (`1.67×`). slean 1.17.0 took `3m 45s`, `42.6s` and `31.4s`: longer than stock Lean.
- **Against slean 1.17.0,** each beside it on the same machine: lean-openssl, FLT and grh-lean take as long as with it (`1m 52s`, `1m 16s`, `6m 58s`), lean-bench `4m 08s`. `big-proof` (3,200 large proofs that a program hands to the kernel) takes `10.7s`, 1.17.0 `18.0s`, stock Lean `39.6s` (medians of three).
- **Slower than stock Lean:** `7` of lean-bench's `67`, by up to `23%`:
  - `import Mathlib` from its `.olean` files, the very first time, when slean checks each of them once: `2.6s` vs `2.4s` (medians of nine). Every later one takes `2.0s`, stock Lean's `2.4s`. (lean-bench has an empty home for each run, so both of its rows are first ones: `2.7s` vs `2.4s` and `2.9s` vs `2.4s`.)
  - Four compiled programs, by `1%` to `17%`: one with a red-black tree, one with hash maps, `select` and constant folding.
  - `100` short proofs in a file that imports Mathlib, by `15%` when it's that first import.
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
