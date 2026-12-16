**ID**: `009-panics` · **Created**: 2026-12-08 · **Status**: Active · **Decider**: vjeux · **Owner**: frontend · **Builds on**: spec 003

# Panics and diagnostics

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

A Rust panic inside slean is never silent. Unwinding cannot cross Lean's C frames (the runtime then dies with `failed to initiate panic, error 5` and the message is lost), so every panic is reported with what is needed to route the bug, then ends the process deliberately; only code that catches panics on purpose sees them unwind.

## Terms

- **The hook**: `slean_panic::install_hook`, the process-wide panic hook.
- **A deliberate catch**: `slean_panic::catching(f)`, `catch_unwind` for code that recovers on purpose (a compiler worker reporting a failed module).

## Requirements

- **FR1 — Reported.** A panic MUST write to stderr the thread's name, the panic's message and location, and a backtrace captured at the panic, before any unwinding.
- **FR2 — Deliberate abort.** *(review)* Outside a deliberate catch, the hook MUST abort the process after the report; a panic MUST NOT unwind into C (spec 003 FR9).
- **FR3 — Deliberate catches unwind.** Inside `catching`, the hook MUST report and let the panic unwind to the catch, in the profiles that unwind: dev (and so test), gate and xtask. A release build (`[profile.release]` and those inheriting it: `--lto`, `--pgo`, release-debug, dist) MUST be built with `panic = "abort"` (DEC-2): there every panic aborts after the report, inside `catching` too.
- **FR4 — Installed first.** *(review)* slean's `main` and slean's lake MUST install the hook before anything else runs.
- **FR5 — Lean's own errors stay Lean's.** *(review)* An interpreter error with no enclosing Lean catch MUST be raised as Lean's C++ exception, so the process prints and exits as Lean does (IR's interpreter; not a Rust panic).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `the_hook_reports_message_location_and_backtrace` | unit |
| FR2 | `review: the hook calls std::process::abort when not inside catching` | review |
| FR3 | `catching_lets_the_panic_unwind`; `release_aborts_and_the_iterating_profiles_unwind` | unit |
| FR4 | `review: slean-cli's main and slean's lake call install_hook first` | review |
| FR5 | `review: slean-ir's uncaught interpreter errors throw lean::exception` | review |

## Decision log

### DEC-1 — Abort with a report rather than unwind

Unwinding through Lean's C frames is impossible (the runtime dies with `failed to initiate panic, error 5` and the message is lost), so the hook reports at the panic site and aborts; the few places that recover on purpose say so with `catching`. Dec 8, 2026.

### DEC-2 — Release builds abort on a panic

vjeux, Dec 14-15, 2026 (opportunity 5B, relayed by the coordinator): `panic = "abort"` in `[profile.release]` only; dev, test, gate and xtask keep unwinding while we iterate. The hook already ends every panic outside a deliberate catch with an abort (DEC-1), and the interpreter's errors return to their catch as values (spec 015 FR29), so a release build changes only two things: a panic inside `catching` (the AOT build's failed module, an AOT library's worker, the JIT's declined batch, spec 015 FR11) ends the process after the report instead of being reported and skipped; and an interpreter error raised in an interpreted closure that compiled code called ends the process after the report instead of unwinding to its catch (DIFFERENCES.md). In exchange the release binary carries no landing pads or exception tables: 15.6% smaller, 2.2 to 2.8% fewer instructions (Dec 15).
