**ID**: `038-slean-native-format` · **Created**: 2026-12-13 · **Status**: Draft · **Decider**: vjeux · **Owner**: olean/db, perf-db, perf-daemon, runtime · **Builds on**: spec 003, spec 011, spec 017, spec 018, spec 031, spec 034, spec 035, spec 037

# `.slean` as the native format across the entire toolchain

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

`.slean` (spec 018) is slean's own pointer-free, content-addressed, compact binary format. It exists to be used everywhere across slean — not merely as a transport layer that unpacks back into multi-gigabyte raw-pointer `.olean` files on disk. Because slean rebuilds the whole toolchain (`lean`, `lake`, `leanc`, `leanexport`, `leanchecker`, `leanir`, `kcheck`, `repl`, `slean-cdn`, and `slean-image`), every tool MUST read and write `.slean` natively by default, keeping `.olean` behind an explicit compatibility flag for stock Lean interop and differential oracle verification (DEC-1).

## Terms

- **Native `.slean` mode**: the default mode of slean's toolchain, in which module artifacts, toolchain core libraries, CDN package archives, REPL pickles, and import snapshots use the `.slean` container and pointer-free object encoding directly without writing `.olean` files to disk.
- **`.olean` compatibility mode**: opt-in mode (`--olean` / `SLEAN_OLEAN=1` or explicit `-o *.olean` / `*.olean` input paths) that reads and writes stock Lean `.olean` files byte for byte for external tool interop and oracle parity checks.
- **Local fast profile**: a `.slean` file whose sections use raw (`codec 0`) or fast compression instead of Brotli q11, trading file size for minimal encode/decode latency on local ephemeral writes (per-module builds, REPL pickles, local import images) while preserving the exact same pointer-free `.slean` format and zero-ACE validation guarantees.

## Requirements

- **FR1 — Direct `.slean` module read and write in `lean`.** `lean` MUST read imported modules directly from `.slean` files (single-module `.slean` files or multi-module `.slean` stores such as `slean-core.slean` and CDN delta stores) without writing `.olean` files into the project or toolchain `lib/lean`, and MUST emit `.slean` module artifacts by default when compiling a `.lean` file. On warm local machines, decoded module regions MAY be cached in a purely machine-local, ephemeral, HMAC-sealed `mmap` cache keyed by module content ID under `~/.cache/slean/regions/<content-id>` (never in the project or release archive, DEC-2) so parallel `lean` workers share one OS page-cache copy and keep sub-second startup; cold or read-only systems decode directly in memory. An explicit `.olean` output path (`-o Foo.olean`), `--olean`, or `SLEAN_OLEAN=1` MUST emit stock-compatible `.olean` files byte for byte; an existing `.olean` input MUST still be readable through `.olean` compatibility mode when `.slean` is absent or `--olean` is set.
- **FR2 — Zero-hydration toolchain and Lake/CDN `.slean` builds.** A slean release archive's `lib/lean` ships `slean-core.slean` directly with no `.olean` hydration at install or first run. `lake build` and `slean-build` MUST plan, trace, fetch from `slean-cdn`, build, and cache `.slean` module and package artifacts natively by default (zero `.olean` unpack step), keeping `--olean` / `SLEAN_OLEAN=1` for stock Lean interop and oracle corpus byte-comparison runs.
- **FR3 — Every rebuilt tool speaks `.slean` by default.** `leanchecker`, `leanexport`, `kcheck`, `leanir`, and `repl` (including `pickleTo` / `unpickle` state snapshots, spec 034) MUST read and write `.slean` natively by default, accepting `.olean` inputs or `--olean` when explicitly requested.
- **FR4 — Proof-lazy `.slean` imports.** Reading a `.slean` module or store during `importModules` SHOULD materialize only interface objects (types, exposed definitions, tactics, environment extensions) into RAM and leave theorem proof bodies unloaded until demanded (kernel checking, `#print`, export).
- **FR5 — Unified `slean-image` on `.slean`.** Import images (spec 011) MUST use `.slean`'s pointer-free container and object representation (local fast profile) rather than a separate raw-pointer `CompactedRegion` format, and MUST key their cache directly on `.slean` content IDs rather than `.olean` file paths and mtimes. Any warm-load latency delta against raw-pointer images MUST be measured and reported on `import Lean` and `import Mathlib` before retiring the raw-pointer image path.
- **FR6 — Sound kernel-verified proof-term cache.** `.slean` MAY store a content-addressed proof-term cache mapping `(theorem_type_fp, proof_script_fp)` to a compressed pointer-free kernel proof term. On a cache hit during elaboration, `lean` skips tactic execution and proof elaboration and submits the cached proof term directly to `slean-kernel` (NbE) against the current theorem type; if `slean-kernel` rejects it for any reason, `lean` silently falls back to normal tactic elaboration so soundness depends solely on the kernel (vjeux, Dec 13, 2026).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `xtask slean-format-check` (the writer: `lean -o M.slean` writes one one-module value store whose files, rebuilt, are what `lean -o M.olean` writes, byte for byte, for a `module` file and a plain one; `SLEAN_OLEAN=1` writes the `.olean` files); slean-db `a_module_given_as_bytes_encodes_like_its_files` and `a_local_slean_file_round_trips_with_its_modules_ids` (a module's parts given as bytes encode to the store its files make; a module's own `.slean` under the local profile, every section raw, round-trips); TODO: unit and integration tests for the zero-`.olean` `importModules` round-trip (`oracle lean-tests` + Mathlib sample in native `.slean` mode vs `--olean`) | unit, integration, corpus |
| FR2 | slean-db `a_local_slean_file_round_trips_with_its_modules_ids` (a module's content id is the same in its own `.slean`, in a shipped file and in a store of many: Lake's trace hash); TODO: `xtask release verify` (zero `.olean`s in installed `lib/lean`) + `xtask lake-cdn-check` (zero `.olean` hydration on Mathlib consumer build) | integration, corpus |
| FR3 | TODO: `leanchecker`, `leanexport`, `kcheck`, `leanir`, and `repl` pickle tests running over `.slean` inputs/outputs with zero `.olean` files present | integration |
| FR4 | TODO: `import Mathlib` memory measurement confirming proof bodies stay unloaded until demanded | integration |
| FR5 | TODO: `slean-image` save/hit tests over `.slean`-format images + `import Lean` and `import Mathlib` warm-load A/B vs stock | unit, integration |
| FR6 | TODO: unit and integration tests confirming cached proof terms bypass tactic elaboration, pass `slean-kernel`, and fall back cleanly to elaboration when stale or tampered | unit, integration |

## Decision log

### DEC-1 — `.slean` is the default native format across every slean tool

vjeux, Dec 13, 2026: "The whole point of building a new file format is to use it everywhere. Not just as a compatibility layer. As for the different tools reading it, we rebuilt all these tools. Let's make them use .slean by default and have an extra flag to output/read from .olean." Using `.slean` only as a compressed archive that hydrates back into 10 GB of raw-pointer `.olean` files on disk keeps three overlapping formats (`.olean`, `.slean`, and raw-pointer `slean-image`), wastes local disk and unpack time, and leaves raw-pointer files on disk. Moving every rebuilt tool (`lean`, `lake`, `leanchecker`, `leanexport`, `kcheck`, `leanir`, `repl`, `slean-image`, `slean-cdn`) onto `.slean` by default — while keeping `--olean` / `SLEAN_OLEAN=1` for stock interop and byte-identical oracle tests — gives one pointer-free, zero-ACE format end to end. Dec 13, 2026.

### DEC-2 — Ephemeral local `~/.cache/slean/regions/<content-id>` `mmap` cache

vjeux, Dec 13, 2026: "Yes for the cache". Pure per-process decode of `import Mathlib` (156 M objects) from pointer-free `.slean` costs ~300 CPU-s and ~5 GB of private unshared RAM per parallel `lean` worker. Keeping `.slean` as the sole artifact and distribution format everywhere (toolchain `lib/lean`, project `.lake/build`, CDN, REPL pickles) while storing validated `mmap`-able regions in a purely machine-local, ephemeral, content-addressed cache under `~/.cache/slean/regions/<content-id>` (populated on first use, automatically rebuilt if evicted, never distributed, and never placed inside a project or toolchain) keeps warm startups at ~0.17 s and shares one copy across all parallel `lean` processes in the OS page cache. Cold or read-only systems fall back cleanly to the in-memory decoder. Dec 13, 2026.
