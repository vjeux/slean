**ID**: `015-interpreter-jit-aot` · **Created**: 2026-12-08 · **Status**: Draft · **Decider**: vjeux · **Owner**: IR · **Builds on**: spec 001

# The IR interpreter, JIT and AOT

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

slean-ir runs compiled Lean IR in place of Lean's C++ interpreter (`ir_interpreter.cpp`): `#eval`, `[init]` declarations, macros and elaborators defined in the file being elaborated, Lake's lakefiles. A JIT (Cranelift) and ahead-of-time libraries can run the same IR as native code. Users see the interpreter only through results and error messages, so those must be Lean's. The JIT and AOT are speed options and must never change what a program prints.

## Terms

- **Interpreter mode**: the default; slean-ir interprets IR bodies and calls native code for compiled declarations.
- **JIT**: `SLEAN_JIT=1`; hot declarations are compiled with Cranelift (`SLEAN_JIT_THRESHOLD` calls, default as documented in slean-ir).
- **AOT library**: a shared library of compiled modules built by slean-build, loaded with `SLEAN_AOT=1`.

## Requirements

- **FR1 — Lean's results and errors.** In every mode, evaluation MUST produce the results, output and error messages that Lean's C++ interpreter produces, including its messages for missing native implementations (`Could not find native implementation of external declaration '<name>'`).
- **FR2 — Heartbeats.** The interpreter MUST charge heartbeats where Lean's does, and Rust-native state MUST be charged explicitly, never more than Lean charges.
- **FR3 — JIT is opt-in.** The JIT MUST run only when `SLEAN_JIT=1`. With it on, every result MUST be what interpreter mode gives (FR1).
- **FR4 — AOT is opt-in.** AOT libraries MUST be loaded only when `SLEAN_AOT=1`.
- **FR5 — JIT constants by reference.** A constant the JIT loads from the interpreter's environment MUST be taken as a new reference and marked multi-threaded, never marked persistent: marking a shared object persistent while another thread holds it deadlocked (7fc642f).
- **FR6 — Extern constants without a C entry.** A call of a nullary extern declaration that has no C entry for the native backend (an `[init]` or `meta` declaration) MUST go through the interpreter's constant evaluation, as interpreter mode does (a37d367; tests/pkg/user_attr).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `oracle lean-tests` | integration |
| FR2 | `oracle heartbeats` | integration |
| FR3 | TODO: a unit test that the JIT stays off without `SLEAN_JIT`; `oracle lean-tests` with `SLEAN_JIT=1 SLEAN_JIT_THRESHOLD=1` | unit, integration |
| FR4 | TODO: a unit test of slean-build's AOT loading with and without `SLEAN_AOT` | unit |
| FR5 | TODO: a unit test in which two threads use a JIT-loaded constant while another loads it | unit |
| FR6 | `oracle lean-tests` (tests/pkg/user_attr, with `SLEAN_JIT=1 SLEAN_JIT_THRESHOLD=1`) | integration |

## Decision log

### DEC-1 — JIT and AOT are opt-in

Interpreter mode is the reference behavior. The JIT and AOT libraries change timing and memory sharing, so they stay off by default and are validated against interpreter mode on lean-tests (4,562/0/1 in both on Dec 8). 2026-12-08.

### DEC-2 — Unsafe stays only where machine code is involved

Under SAFETY.md, the interpreter and the C API move onto lean-obj's safe API and tier-2 glue. Only the JIT/AOT code paths and one tier-1 primitive (calling a native symbol with a signature known at run time) keep `unsafe`. 2026-12-08.
