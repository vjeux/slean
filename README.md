# slean

A Rust implementation of the [Lean 4](https://github.com/leanprover/lean4) compiler and toolchain (`lean`, `lake`, `leanc`, `leanchecker`, `leanexport`, `leanir`, `repl`), built as a drop-in replacement for Lean `v4.37.0` on this branch (`lean-4.37.0`; `main` targets `v4.36.0`). This branch has no release yet: the installers below install the latest release, which is built from `main` for Lean `v4.36.0`, so build this branch from source (below) for `v4.37.0`.

Every compiler subsystem — parser, environment, elaborator, type-class search, `simp`, `grind`, `bv_decide`, LCNF/IR compiler, bytecode interpreter, Cranelift JIT/AOT, Lake, language server, REPL, and kernel — is implemented in Rust inside a single multi-call binary.

## Install

Pre-built Linux (`x86_64`, PGO) and macOS Apple Silicon (`darwin_aarch64`, LTO) toolchains are published on [GitHub Releases](https://github.com/vjeux/slean/releases). Every release tag names its exact Lean version (`v<lean>-slean.<major>.<minor>.<patch>`).

### With `elan` (recommended)

```bash
elan toolchain install vjeux/slean:v4.36.0-slean.1.5.0
```

### Standalone bootstrapper (without `elan`)

Download `slean-install-linux` or `slean-install-darwin_aarch64` (~1.2 MB) from the [v4.36.0-slean.1.5.0 release](https://github.com/vjeux/slean/releases/tag/v4.36.0-slean.1.5.0) and run:

```bash
./slean-install-linux --tag v4.36.0-slean.1.5.0
```

It verifies the release archive against `SHA256SUMS` and installs the toolchain into your `elan` toolchain directory.

### Supported platforms

| Platform | elan target | Release build |
|---|---|---|
| Linux x86_64 | `linux` | PGO |
| macOS Apple Silicon | `darwin_aarch64` | LTO |

Windows and Linux ARM64 toolchains are not shipped yet.

## Use on an existing Lean `v4.36.0` project (the latest release)

`slean` ships drop-in `lean`, `lake`, `leanc`, `leanchecker`, `leanexport`, and `leanir` binaries.

- **Run one command without touching your project:**
  ```bash
  elan run vjeux/slean:v4.36.0-slean.1.5.0 lake build
  ```
- **Set a local directory override (does not edit `lean-toolchain`):**
  ```bash
  elan override set vjeux/slean:v4.36.0-slean.1.5.0
  lake build
  ```
- **Or pin directly in `lean-toolchain`:**
  ```text
  vjeux/slean:v4.36.0-slean.1.5.0
  ```
- **Verify `slean` is active:**
  ```bash
  lean --slean-version
  ```

[DIFFERENCES.md](DIFFERENCES.md) lists every intentional difference from stock Lean 4.

## Built-in features

- **Built-in REPL (`lake env lean repl`):** 100% JSON-compatible with the [community Lean `repl`](https://github.com/leanprover-community/repl), plus proof-state snapshots, pipelined lookahead, multi-client `--serve` sharing one imported environment, and pointer-free `.slean` pickles.
- **Compact `.slean` CDN (on by default; `SLEAN_CDN=0` turns it off):** downloads compact, pointer-free `.slean` Mathlib delta stores from [vjeux/slean-cdn](https://github.com/vjeux/slean-cdn) instead of `lake exe cache get`.
- **Safe disk loading (no arbitrary code execution):** structural validation of `.olean` regions (pointer bounds, alignment, tags, bignums), pointer-free `.slean` module stores, and Cranelift JIT/AOT execution for pure-Lean `precompileModules` libraries without downloading or `dlopen`-ing untrusted `.so` plugins.

## Benchmarks

- **[v4.36.0-slean.1.5.0 results](https://github.com/vjeux/lean-bench/tree/main/results/v4.36.0-slean.1.5.0):** `2.72×` faster and `21%` less peak RAM across all 29 `lean-bench` benchmarks; `1.90×` faster wall time (`1.46×` fewer instructions) across `industry20`; `226/226` adversarial kernel vectors rejected.
- **Full toolchain benchmark suite:** raw per-benchmark timings, memory measurements, commits, and reproduction commands live in [vjeux/lean-bench](https://github.com/vjeux/lean-bench).
- **Independent kernel verification:** live results for `slean` on the [Lean Kernel Arena](https://arena.lean-lang.org/).

## Building from source

Requirements: Rust (stable; `rust-toolchain.toml` selects it), clang, git and elan.

```bash
git clone https://github.com/vjeux/slean && cd slean
elan toolchain install leanprover/lean4:v4.37.0   # the Lean release slean builds from (no Lean build)
cargo xtask slean --lto  # the multi-call binary and a toolchain in target/slean-toolchain
elan toolchain link slean target/slean-toolchain
```

Without `--lto` the build is faster (no cross-crate LTO); `--pgo` builds the profile-guided toolchain the Linux releases ship. [AGENTS.md](AGENTS.md) describes the development workflow (`cargo xtask submit`, the gates, the oracle).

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
