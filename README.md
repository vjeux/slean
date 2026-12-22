<p align="left">
  <img src="assets/logo.svg" alt="slean logo" width="120" />
</p>

# slean

**A faster, drop-in [Lean 4](https://github.com/leanprover/lean4) toolchain across every version — it just works.**

> **$100 Soundness Bug Bounty ($1,000 pool):** Find a standalone Lean file where the latest `slean` release lets you prove `False` (or hides a cheat axiom) when official Lean 4 rejects it — get **$100** per distinct root cause (up to 10 bugs). See **[BOUNTY.md](BOUNTY.md)** for the rules.

A pure-Rust drop-in replacement for `lean`, `lake`, `leanc`, `leanchecker`, `leanexport`, `leanir`, and `repl` across Lean `v4.33.1`, `v4.34.1`, `v4.35.0`, `v4.36.0`, and `v4.37.0`.

Every compiler subsystem — parser, environment, elaborator, type-class search, `simp`, `grind`, `bv_decide`, LCNF/IR compiler, bytecode interpreter, Cranelift JIT/AOT, Lake, language server, REPL, and kernel — is implemented in Rust inside a single multi-call binary, built with zero stock-Lean bootstrap.

## Install

Pre-built toolchains for Linux (`x86_64`, `aarch64`), macOS (`darwin_aarch64`, `darwin`), and Windows (`x86_64`) are published on [GitHub Releases](https://github.com/vjeux/slean/releases). Every release tag names its exact Lean version (`v<lean>-slean.<major>.<minor>.<patch>`).

### With `elan` (recommended)

```bash
elan toolchain install vjeux/slean:v4.36.0-slean.1.9.0
```

### Standalone bootstrapper (without `elan`)

Download `slean-install-<platform>` (~1.2 MB) from the [v4.36.0-slean.1.9.0 release](https://github.com/vjeux/slean/releases/tag/v4.36.0-slean.1.9.0) and run:

```bash
./slean-install-linux --tag v4.36.0-slean.1.9.0
```

It verifies the release archive against `SHA256SUMS` and installs the toolchain into your `elan` toolchain directory.

**Windows without administrator rights:** both ways fail for releases up to `1.9.0` (`os error 1314`). Turn on Developer Mode first (Settings → System → For developers), or use the workaround in [#29](https://github.com/vjeux/slean/issues/29).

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
  elan run vjeux/slean:v4.36.0-slean.1.9.0 lake build
  ```
- **Set a local directory override (does not edit `lean-toolchain`):**
  ```bash
  elan override set vjeux/slean:v4.36.0-slean.1.9.0
  lake build
  ```
- **Or pin directly in `lean-toolchain`:**
  ```text
  vjeux/slean:v4.36.0-slean.1.9.0
  ```
- **Verify `slean` is active:**
  ```bash
  lean --slean-version
  ```

[DIFFERENCES.md](DIFFERENCES.md) lists every intentional difference from stock Lean 4.

## Built-in features

- **Built-in REPL (`lake env lean repl`):** 100% JSON-compatible with the [community Lean `repl`](https://github.com/leanprover-community/repl), plus proof-state snapshots, commands and tactics checked side by side when a request lists them, multi-client `--serve`, and pointer-free `.slean` pickles.
- **Compact `.slean` CDN (on by default; `SLEAN_CDN=0` turns it off):** downloads compact, pointer-free `.slean` package packs of Mathlib from [vjeux/slean-cdn](https://github.com/vjeux/slean-cdn) instead of `lake exe cache get`.
- **Safe disk loading (no arbitrary code execution):** structural validation of `.olean` regions (pointer bounds, alignment, tags, bignums), pointer-free `.slean` packs, and no native code from a download: a package's `precompileModules` libraries are compiled on your machine, by slean's own Cranelift compiler, and a `.so` that came in an archive is never loaded.

## Benchmarks

- **[`slean 1.7.0` full reproducible benchmark report (Gist)](https://gist.github.com/vjeux/0243701854a690a087515732e89ea5a2)** — Linux `x86_64` PGO vs stock Lean 4 (3-run alternating ABBA, cold builds, `SLEAN_CDN=0`, exact commits, hardware, CPU, RAM, caveats, and copy-paste commands):
  - **[`vjeux/lean-bench`](https://github.com/vjeux/lean-bench)** (`v4.36.0`, `43/43` benchmarks): **`3m 49s` vs `9m 03s` (`2.37×` faster sum / `2.23×` geomean)**, `2.45×` less CPU, `1.08×` peak RSS.
  - **[`AxiomMath/lean-openssl`](https://github.com/AxiomMath/lean-openssl)** (`v4.35.0`, `226` modules, `-j 40`): **`2m 52s` vs `5m 58s` (`2.08×` faster)**, `2.67×` less CPU, **`55.3%` less peak anon RAM**.
  - **[`ImperialCollegeLondon/FLT`](https://github.com/ImperialCollegeLondon/FLT)** (`v4.36.0`, `261` modules, `-j 16`): **`1m 10s` vs `2m 22s` (`2.03×` faster)**, `27.7%` less CPU.
  - **[`lsernau/grh-lean`](https://github.com/lsernau/grh-lean)** (`v4.35.0`, `803` modules / `477k` lines, `-j 64`): **`6m 57s` vs `12m 06s` (`1.74×` faster)**, `39.0%` less CPU.
- **Full toolchain benchmark suite:** runner, benchmark definitions, and comparison tooling live in [vjeux/lean-bench](https://github.com/vjeux/lean-bench).
- **Independent kernel verification:** live results for `slean` on the [Lean Kernel Arena](https://arena.lean-lang.org/).

## Building from source

Requirements: Rust (stable; `rust-toolchain.toml` selects it), clang, and git (no stock Lean toolchain required).

```bash
git clone https://github.com/vjeux/slean && cd slean
cargo xtask slean --lto  # builds the multi-call binary and stdlib in target/slean-toolchain
elan toolchain link slean target/slean-toolchain
```

Without `--lto` the build is faster (no cross-crate LTO); `--pgo` builds the profile-guided toolchain the Linux and Apple Silicon releases ship. [AGENTS.md](AGENTS.md) describes the development workflow (`cargo xtask submit`, the gates, the oracle).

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
