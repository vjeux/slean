**ID**: `035-release-packaging` · **Created**: 2026-12-12 · **Status**: Draft · **Decider**: vjeux · **Owner**: perf-db · **Builds on**: spec 001, spec 006

# Release packaging

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Lean users install and switch toolchains through `elan`. slean publishes immutable tags `v4.36.0-slean.1`, `v4.36.0-slean.2`, and so on as GitHub Releases directly on `vjeux/slean` (overridable via `--repo` if a separate per-Lean-version release repository is ever added). Users who want a reproducible pin name `vjeux/slean:v4.36.0-slean.N`; users who want the latest build name `vjeux/slean:stable`, which `elan` resolves to the newest release tag. Releases are built and published from our own machines (Linux devservers for `linux`, vjeux's Apple Silicon MacBook for `darwin_aarch64`) through `cargo xtask release`, never through GitHub Actions.

## Requirements

- **FR1 — Local Rust driver.** Packaging and publishing MUST run through `cargo xtask release` (Rust, spec 006), never through GitHub Actions or shell scripts. Building an archive (`cargo xtask release build`) MUST make no writes to GitHub; publishing (`cargo xtask release publish`) MUST run only when explicitly invoked, defaulting `--repo` to `vjeux/slean`.
- **FR2 — Immutable versioned tags.** Every published release tag MUST follow `v<lean-version>-slean.<N>` (e.g. `v4.36.0-slean.1`). Publishing MUST refuse to overwrite or delete an existing tag or release asset, unless an asset for a new platform is being attached to a draft release before publication.
- **FR3 — Elan archive format.** Each platform archive MUST be a `.tar.zst` file whose name contains `<informal_target>.` (`linux.` for x86_64 Linux, `darwin_aarch64.` for Apple Silicon macOS, `linux_aarch64.` for ARM64 Linux), matching `elan`'s asset matcher. Its entries MUST share one top-level directory (which `elan` strips on unpack), MUST contain no hard links (which `elan` rejects), and MUST contain no symlinks pointing outside the toolchain directory.
- **FR4 — Self-contained toolchain.** Each archive MUST contain slean's release/PGO-built binaries (`lean`, `lake`, `leanc`, `leanchecker`, `leanexport`, `leanir`) together with the matching stock Lean v4.36.0 `Init`/`Std` libraries, headers, helper tools (`clang`, `ld.lld`, `llvm-ar`, `leantar`, `leanmake`) and licenses, with no reference to any build machine path or host-specific symlink.
- **FR5 — Reproducible verification before publish.** Before any archive is published, `cargo xtask release verify` MUST unpack the archive into a fresh temporary directory the way `elan` does (stripping the leading directory), run a smoke check (`lean --version`, elaborating a file, `lake --version` and a small `lake build`) with no access to the build tree, and verify its SHA-256 checksum file.
- **FR6 — Multi-platform assembly.** `cargo xtask release publish` MUST support creating a draft release from one machine (e.g. x86_64 Linux), attaching another platform's archive (e.g. `darwin_aarch64` built on vjeux's MacBook) plus combined `SHA256SUMS`, and publishing the release as latest once all intended platforms are attached.
- **FR7 — Darwin arm64 support.** slean MUST build, pass smoke and unit tests, and produce a verified `darwin_aarch64` release archive on Apple Silicon macOS without requiring `sudo`.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | TODO | unit |
| FR2 | TODO | unit |
| FR3 | TODO | unit, integration |
| FR4 | TODO | integration |
| FR5 | TODO | integration |
| FR6 | TODO | unit |
| FR7 | TODO | integration |

## Decision log

### DEC-1 — Immutable tags on vjeux/slean, locally driven

vjeux, Dec 12: "A release-only repo per Lean version that publishes immutable tags v4.36.0-slean.1, .2, .3, … Let's use this one. Can you set up a way to package this, not using github actions. I want us to drive it. Please use my macbook for darwin." When asked for the repository name: "just vjeux/slean". Why: `elan` caches explicit tags forever and resolves `:stable` to a repository's latest GitHub release, so immutable `v4.36.0-slean.N` tags directly on `vjeux/slean` give users both exact pins (`vjeux/slean:v4.36.0-slean.N`) and a floating channel (`vjeux/slean:stable`) with zero extra repositories, while `--repo` stays configurable if a per-Lean-version repository is ever needed later. Locally driven packaging via `cargo xtask release` avoids GitHub Actions and builds `linux` on devservers and `darwin_aarch64` on vjeux's MacBook. Rejected: GitHub Actions release workflows; overwriting a single `v4.36.0` tag (leaves existing `elan` users stuck on stale binaries). Dec 12, 2026.
