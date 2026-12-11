**ID**: `013-exact-kernel` · **Created**: 2026-12-08 · **Status**: Active · **Decider**: vjeux · **Owner**: kernel · **Builds on**: spec 001, spec 002

# The elaborator's exact kernel

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

When slean elaborates a file, every declaration goes through a kernel check (`addDecl`). That kernel is `slean-kernel-lean`, a line-by-line port of Lean v4.36.0's C++ kernel (`src/kernel`, with the runtime pieces it calls, such as `sharecommon` and the interrupt checks). It has to be exact rather than just correct: a file that times out, hits the recursion limit or is rejected under Lean must do the same under slean, at the same point and with the same message, because tests and Mathlib files depend on those outcomes (spec 001 FR4, FR5). The fast kernel for standalone checking (`slean-kernel`, NbE) is not covered by this spec.

## Terms

- **Tick**: one count of the kernel's deterministic-timeout counter, the thread-local of Lean's `runtime/interrupt.cpp` that `check_system` increments; `maxHeartbeats` (in thousands) limits it.
- **Heartbeat**: one small allocation, as `IO.getNumHeartbeats` counts them; a command's heartbeats include the kernel's allocations.
- **Crosscheck**: `SLEAN_CROSSCHECK=1`, which runs Lean's C++ kernel and the port on every kernel call and aborts slean on any difference in result.

## Requirements

- **FR1 — Same verdicts.** For every declaration the elaborator adds, the port MUST accept exactly when the C++ kernel accepts, and MUST reject with the same `KernelException` constructor and payload, so the same message is shown.
- **FR2 — Same deterministic timeouts.** The port MUST count ticks at the C++ kernel's `check_system` points and MUST raise `deterministicTimeout` on the first tick past the limit, so a check times out exactly when Lean's does, after the same work.
- **FR3 — Same recursion limits.** The port MUST raise `deepRecursion` at the C++ kernel's limits: its recursion depth (`maxRecDepth` times the kernel's factor) and its stack check (Lean's stack buffer below the thread's stack).
- **FR4 — Same heartbeats.** A kernel check MUST allocate the Lean objects the C++ kernel allocates, so commands report the reference's heartbeats wherever the reference's count is stable (spec 001 FR9). The kernel keeps this parity although spec 001 FR5 defers heartbeat parity for the rest of slean (spec 001 DEC-4; DEC-4 below).
- **FR5 — Tick count resets where Lean's does.** The tick counter MUST restart at zero wherever Lean's task manager resets its own: when a task starts running on a thread, inline `(sync := true)` tasks included (lean-patches/0060's hook). Without that patch it MUST fall back to resetting when a checking entry point's cancellation token changes.
- **FR6 — Same iteration orders.** Where the C++ kernel's result depends on the iteration order of a libstdc++ `std::unordered_map` or `unordered_set`, the port MUST iterate in libstdc++'s order, rehash points included (spec 001 FR7).
- **FR7 — Interrupts at the same points.** The port MUST check the cancellation token where the C++ kernel calls `check_interrupted`, and MUST raise `interrupted` there.
- **FR8 — Crosschecked before landing.** *(review)* A change to `slean-kernel-lean` MUST land only after Lean's tests pass with the crosscheck on, besides the plain gate of spec 004 FR2.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `oracle lean-tests`; `oracle lean-bench`; `oracle mathlib-modules` | integration, corpus |
| FR2 | `timeout_fires_on_the_first_tick_past_the_limit`; `oracle heartbeats`; `oracle lean-tests` | unit, integration |
| FR3 | `oracle lean-tests`; `oracle heartbeats` | integration |
| FR4 | `oracle heartbeats` | integration |
| FR5 | `runtime_reset_restarts_the_tick_count`; `oracle heartbeats` | unit, integration |
| FR6 | `matches_libstdcxx`; `rehash_points`; `chain_order` | unit |
| FR7 | `oracle lean-tests` | integration |
| FR8 | `review: the landing commit message cites a lean-tests run with --slean-env SLEAN_CROSSCHECK=1` | review |

## Decision log

### DEC-1 — Port the C++ kernel line by line for the elaborator

The elaborator's kernel must reproduce outcomes that depend on how much work a check does (timeouts, recursion limits, heartbeats), not only its verdict. A faster kernel (NbE, `slean-kernel`) reaches the same verdicts by other work, so it is a fast mode (spec 001 FR8) and checks exports standalone. The exact port keeps the C++ structure, its caches and their libstdc++ containers. Dec 8, 2026.

### DEC-2 — Reset the tick count through a runtime hook

Lean's task manager resets the C++ tick counter when a task starts on a thread, which Rust code cannot observe. Resetting when the cancellation token changes covers asynchronous checks but not a synchronous check that follows an inline task (tests/elab/kernel_maxheartbeats.lean times out at a different point under that rule), so lean-patches/0060 makes `reset_heartbeat` call a weak hook that the port defines, and the token rule remains only as the fallback without the patch. Rejected: counting tasks from Rust (tasks started by compiled C code are invisible). Dec 8, 2026.

### DEC-3 — Crosscheck every kernel call

Lean's tests exercise the kernel through elaboration, where a wrong verdict can be masked by an earlier error. The crosscheck compares every call's result with the C++ kernel's, so a difference fails the test that caused it. Dec 8, 2026.

### DEC-4 — The kernel keeps heartbeat parity

Spec 001 DEC-4 defers heartbeat parity until after the port, for code being ported. The exact kernel already matches the C++ kernel's allocations and is validated against them (`oracle heartbeats`), and timeouts inside kernel checks depend on them, so it keeps FR4. New code is not held to this standard. Dec 8, 2026.
