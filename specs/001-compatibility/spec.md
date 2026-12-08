**ID**: `001-compatibility` · **Created**: 2026-12-08 · **Status**: Active · **Decider**: vjeux · **Owner**: coordinator, oracle · **Builds on**: —

# Compatibility with Lean

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

slean is a drop-in replacement for Lean v4.36.0: any project that builds with Lean builds with slean, with the same messages, the same declarations and the same files. Speed comes from how slean does the work, never from changing the results. Anything that would change results is an opt-in mode, off by default, until the oracle shows identical outcomes.

## Terms

- **Reference**: the release `lean` and `lake` of Lean v4.36.0 (lean4 tag `v4.36.0`), with Mathlib tag `v4.36.0`. The reference moves to v4.37.0 when that is released.
- **Outcome**: a command's messages (text, severity, position), whether a file is accepted, and the declarations added to the environment, values included. Proofs of theorems are exempt (FR2).
- **Fast mode**: any slean behavior that can change an outcome or a heartbeat count compared with the reference: native code (JIT, AOT), alternative kernels in the elaborator, language changes, reordered or cached lookups.

## Requirements

- **FR1 — Same messages.** For every command of every file, slean MUST produce the reference's messages: same text, severity, position and order.
- **FR2 — Same declarations.** The declarations slean adds MUST equal the reference's, by name, kind, type and value. Theorem proofs MAY differ only in a fast mode that has passed FR8.
- **FR3 — Same files.** The .olean, .olean.server, .olean.private, .ilean and .ir files slean writes MUST be byte-identical to the reference's for the same sources at the same paths.
- **FR4 — Same verdicts.** Every kernel check slean performs MUST accept and reject exactly what the reference kernel accepts and rejects, including deterministic timeouts and recursion limits at the same settings.
- **FR5 — Heartbeats (deferred).** Until the heartbeat phase that follows the port, slean uses a cheap heuristic: allocations through Lean's allocator charge as they do in Lean, and Rust code that loops without allocating Lean objects MUST charge per step, so a runaway computation still hits its limit. Parity with the reference's counts is deferred: the oracle reports per-command differences without failing, and a test whose outcome differs only because of a heartbeat count is tracked on a deferred list instead of blocking FR1.
- **FR6 — Same traces.** Trace output (`set_option trace.… true`) MUST be identical to the reference's, node for node, wherever Lean's tests check it.
- **FR7 — Same order.** Import order (each file's depth-first post-order of its imports), tie-breaks among equal-priority instances and simp lemmas, iteration orders of shared hash maps and the order in which type class resolution produces answers MUST be the reference's.
- **FR8 — Fast modes are opt-in.** A fast mode MUST be off by default. It MAY become the default only after the oracle shows identical outcomes (FR1, FR2, FR4) with it on, over Lean's tests, lean-bench and Mathlib. Heartbeat counts are reported but are not part of that bar.
- **FR9 — Lean's own nondeterminism.** Where the reference itself varies between runs (heartbeats charged by timing-dependent task work), slean MUST stay within the reference's observed range, and checks MUST compare against that range, not against one run.
- **FR10 — Same tools.** `slean`'s `lake` MUST accept the reference's command lines and produce the reference's output text, exit codes and build outputs.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `oracle lean-tests`; `oracle lean-bench`; `oracle mathlib-modules`; `oracle edits` | integration, corpus |
| FR2 | `oracle lean-bench`; `oracle mathlib`; `outputs_compare_by_name_and_hash` | integration, corpus |
| FR3 | `oracle lean-tests`; `oracle lean-bench`; `oracle slean-tests` | integration |
| FR4 | `oracle arena`; `oracle lean-core`; `oracle mathlib` | corpus |
| FR5 | `oracle heartbeats`; `oracle lean-tests` | integration |
| FR6 | `oracle tc-unifier-traces`; `oracle lean-tests` | integration |
| FR7 | `oracle lean-tests`; `oracle mathlib-modules`; `import_keys_ignore_library_order` | integration, corpus |
| FR8 | `oracle lean-bench`; `oracle mathlib-modules` | integration, corpus |
| FR9 | `stable_commands_exact_varying_within_range`; `oracle heartbeats` | unit, integration |
| FR10 | `oracle lean-tests`; `oracle lean-bench` | integration |

## Decision log

### DEC-1 — Lean v4.36.0 is the reference

slean targets the latest release, not master, so the reference is stable and users can compare against a toolchain they have. It moves to v4.37.0 at its release. Rejected: tracking master (a moving target that no project builds against). Dec 7, 2026.

### DEC-2 — Results first, speed through how the work is done

Language changes that would allow faster designs (a canonical module order, step-counted limits, a mandatory module system, pure elaboration) are possible opt-in modes, never defaults, until FR8 holds. Reversing tie-breaks breaks 86% of the files of a 794-file project, so order is part of compatibility. Dec 7, 2026.

### DEC-3 — Heartbeats: never more than Lean, exact where outcomes depend on it (superseded by DEC-5 and DEC-6)

Exact heartbeat parity everywhere forced porters to mirror Lean's compiled C, at 18–100 lines an hour. Charging no more than Lean on stable commands, and matching outcomes wherever a limit decides them, keeps every timeout behaving the same without that cost. Lean's own counts vary between runs, so checks use the reference's observed range (FR9). Dec 8, 2026.

### DEC-4 — Proofs may differ only in a fast mode

A theorem's proof doesn't change what depends on it, so a fast mode may produce different proofs once outcomes match. Definitions' values must always match, because later files compute with them. Dec 7, 2026.

### DEC-5 — Heartbeats: one guard, no precision work

vjeux, Dec 8: "I feel like we're overdoing it with the heartbeat." Heartbeats decide an outcome only for a proof close to its limit, and the reference's own counts vary between runs (676 of 5,663 sampled commands across 10 runs, by up to 3,050). The only heartbeat check is the automated per-command gate: never more than the reference on reference-stable commands (spec 004 FR11). Undercharging is accepted. Per-call matching and allocation mirroring are not required, and DEC-3's "exact where outcomes depend on it" is replaced by FR1's outcome comparison. Dec 8, 2026.

### DEC-6 — Heartbeat parity deferred until the port is done

vjeux, Dec 8: "Can we continue the migration and just use a cheap heuristic for heartbeat and when we're done with everything then focus on heartbeat parity. This is not worth our time and budget right now when we haven't proven that the architecture will work for the entire project." FR5 becomes the cheap heuristic above, and the gate of DEC-5 becomes report-only. Heartbeat parity is its own phase after the port. Dec 8, 2026.
