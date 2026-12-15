**ID**: `013-exact-kernel` · **Created**: 2026-12-08 · **Status**: Active · **Decider**: vjeux · **Owner**: kernel · **Builds on**: spec 001, spec 002

# The elaborator's exact kernel

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

When slean elaborates a file, every declaration goes through a kernel check (`addDecl`). By default, slean checks declarations with the fast NbE kernel (`slean-kernel`, spec 014) — which does not match stock Lean's kernel heartbeat counts (DEC-1, spec 001 FR5) — and falls back silently to `slean-kernel-lean` (a line-by-line port of Lean v4.36.0's C++ kernel) on rejections, unsupported cases, or when `SLEAN_KERNEL=ref` is explicitly set. This spec governs `slean-kernel-lean` under `SLEAN_KERNEL=ref` and the fallback/speculation invariants.

## Terms

- **Tick**: one count of the kernel's deterministic-timeout counter, the thread-local of Lean's `runtime/interrupt.cpp` that `check_system` increments; `maxHeartbeats` (in thousands) limits it.
- **Heartbeat**: one small allocation, as `IO.getNumHeartbeats` counts them; a command's heartbeats include the kernel's allocations.

## Requirements

- **FR1 — Same verdicts.** For every declaration the elaborator adds, the port MUST accept exactly when the C++ kernel accepts, and MUST reject with the same `KernelException` constructor and payload, so the same message is shown.
- **FR2 — Same deterministic timeouts.** The port MUST count ticks at the C++ kernel's `check_system` points and MUST raise `deterministicTimeout` on the first tick past the limit, so a check times out exactly when Lean's does, after the same work.
- **FR3 — Same recursion limits.** The port MUST raise `deepRecursion` at the C++ kernel's limits: its recursion depth (`maxRecDepth` times the kernel's factor) and its stack check (Lean's stack buffer below the thread's stack).
- **FR4 — Same heartbeats under `SLEAN_KERNEL=ref` only.** Default `lean` uses the fast NbE kernel (`slean-kernel`, spec 014) and MUST NOT be held to stock kernel heartbeat counts or exact kernel heartbeat-timeout boundaries (DEC-1, spec 040 FR45). When `SLEAN_KERNEL=ref` is set, `slean-kernel-lean` MUST allocate the Lean objects the C++ kernel allocates so commands report the reference's heartbeats wherever the reference's count is stable (spec 001 FR9).
- **FR5 — Tick count resets where Lean's does.** The tick counter MUST restart at zero wherever Lean's task manager resets its own: when a task starts running on a thread, inline `(sync := true)` tasks included (lean-patches/0060's hook). Without that patch it MUST fall back to resetting when a checking entry point's cancellation token changes.
- **FR6 — Same iteration orders.** Where the C++ kernel's result depends on the iteration order of a libstdc++ `std::unordered_map` or `unordered_set`, the port MUST iterate in libstdc++'s order, rehash points included (spec 001 FR7).
- **FR7 — Interrupts at the same points.** The port MUST check the cancellation token where the C++ kernel calls `check_interrupted`, and MUST raise `interrupted` there.
- **FR8 — Parity before landing.** *(review)* A change to `slean-kernel-lean` MUST land only after `oracle lean-tests`, `oracle heartbeats` (FR4) and `oracle mathlib-modules` give stock Lean v4.36.0's outcomes, besides the plain gate of spec 004 FR2.
- **FR9 — Speculative checks stand in only for identical checks.** Unless `SLEAN_OFF=par-kernel` (on by default since Dec 12, 2026: Lean's tests, slean's tests and all of Mathlib give the same outcomes with it on as off, spec 001 FR8), a check that `addDecl` runs in a task MAY be computed ahead of it, on a worker thread, against a speculative environment. The real check MUST use the speculation's result only when the speculation accepted the declaration, every constant lookup and quotient test it made gets the same answer from the real environment (the same `ConstantInfo` object, or none), its limits and cancellation token are the real call's, the token is not set, the real call's tick count is zero, kernel diagnostics are off and the real call's stack has at least the room the speculation allowed itself. It then MUST add exactly what the successful check adds, charge the speculation's allocations to its thread's heartbeats and set the tick count the check would have left. In every other case, rejections included, the check MUST run as without speculation. The speculation engine's bookkeeping MUST stay bounded per submission: a declaration that will never reach the checked environment (its check started, the environment lacks it and has one submitted after it: an abandoned elaboration branch or a failed check) leaves the speculative environment at its next rebuild, and at most a fixed number of pending declarations are added again by a rebuild. In a batch elaboration (`slean_rt::init::batch_elaboration`, spec 010 FR17), and unless `SLEAN_OFF=spec-freeze`, a submitted declaration MUST be frozen (`lean_obj::Shared::freeze`) before a worker sees it: its objects take the sticky count, so the workers and the elaborating threads stop updating the same counts (on a structure of dependent fields, 8 workers retired 0.2 G instructions in 24 G cycles). A batch elaboration keeps its declarations to its end, so this frees nothing it would have freed, except the declarations of abandoned elaboration branches (+0.25% max RSS on a deriving-heavy file of 22,000 submissions, a quarter of them abandoned; none measurable on Init.Data.BitVec.Lemmas). Their objects were thread-shared already, so they were never exclusive and no update becomes a copy: allocations and heartbeats are unchanged. A long-lived process MUST NOT freeze.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `oracle lean-tests`; `oracle lean-bench`; `oracle mathlib-modules` | integration, corpus |
| FR2 | `timeout_fires_on_the_first_tick_past_the_limit`; `oracle heartbeats`; `oracle lean-tests` | unit, integration |
| FR3 | `oracle lean-tests`; `oracle heartbeats`; `a_threads_stack_low_end_is_below_its_locals` (slean-rt-core) | integration |
| FR4 | `oracle heartbeats` | integration |
| FR5 | `runtime_reset_restarts_the_tick_count`; `oracle heartbeats` | unit, integration |
| FR6 | `matches_libstdcxx`; `rehash_points`; `chain_order` | unit |
| FR7 | `oracle lean-tests` | integration |
| FR8 | `review: the landing commit message cites oracle lean-tests, oracle heartbeats and oracle mathlib-modules runs against stock Lean v4.36.0` | review |
| FR9 | `reads_must_all_match`; `take_spec_states`; `rebase_drops_abandoned_declarations`; `workers_from_the_switch`; `oracle lean-tests` and `oracle mathlib-modules` (speculation on by default; SLEAN_OFF=par-kernel for the comparison) | unit, integration |

## Decision log

### DEC-1 — Fast NbE kernel is the default for `lean`; `slean-kernel-lean` serves fallback and `SLEAN_KERNEL=ref`

vjeux, Dec 13, 2026: "I said that we should NOT match it. There was even a workstream about it" (following "Can you update the lean test suite for kernels to not be sensitive to error message and heartbeats?", spec 040 FR45, and "Why would we build things off by default", spec 006 FR9). Default `lean` checks declarations with the fast NbE kernel (`slean-kernel`, spec 014) with cancellation and runaway-step guards, without matching stock kernel heartbeat counts or exact heartbeat-timeout boundaries. `slean-kernel-lean` remains as the silent replay fallback for exact rejection error messages and unsupported cases, and under explicit `SLEAN_KERNEL=ref` when exact kernel heartbeat parity is requested. Dec 13, 2026.

### DEC-2 — Reset the tick count through a runtime hook

Lean's task manager resets the C++ tick counter when a task starts on a thread, which Rust code cannot observe. Resetting when the cancellation token changes covers asynchronous checks but not a synchronous check that follows an inline task (tests/elab/kernel_maxheartbeats.lean times out at a different point under that rule), so lean-patches/0060 makes `reset_heartbeat` call a weak hook that the port defines, and the token rule remains only as the fallback without the patch. Rejected: counting tasks from Rust (tasks started by compiled C code are invisible). Dec 8, 2026.

### DEC-3 — Parity against stock Lean before landing

Lean's tests exercise the kernel through elaboration, where a wrong verdict can be masked by an earlier error, so a kernel change is held to stock Lean v4.36.0's outcomes on three corpora: Lean's tests (outputs and diagnostics), the heartbeat oracle (the objects each command allocates, FR4) and Mathlib (every module's results). No build links the C++ kernel, so these comparisons are the reference. Dec 12, 2026.

### DEC-4 — Exact kernel heartbeat parity lives under `SLEAN_KERNEL=ref` only

Default elaboration uses the fast NbE kernel (`slean-kernel`), which allocates no Lean objects and does not match stock kernel heartbeats (DEC-1, spec 040 FR45). Exact kernel heartbeat tests (such as `tests/lean/elab/kernel_speculation.lean`'s `maxHeartbeats 264/265` boundary) run under `SLEAN_KERNEL=ref`, where `slean-kernel-lean` keeps FR4 parity. Dec 13, 2026.

### DEC-5 — Parallel checks by speculation, validated by what each check read

Lean checks a file's asynchronously added declarations one after another: each check task waits for the kernel environment the previous check produces. Upstream's parallel checking (`leanprover/lean4#16343`, not in v4.36) checks against an environment where earlier declarations are added unchecked and theorems stand as axioms, which changes outcomes: a theorem using a rejected declaration no longer becomes an axiom, helpers of a theorem's proof are not visible to later declarations, and the v4.36 kernel does unfold theorems. Instead, slean computes each check ahead on a worker, records the answers it got from its environment, and lets the real check use the result only if the real environment gives the same answers (FR9). The kernel's work depends on nothing else (its caches are per check, its name generator restarts per check), so a valid speculation is the real check's computation, tick for tick: verdicts, messages, timeouts and recursion limits cannot differ. Its allocations are the real check's too, up to the reference's own timing-dependent sharing (spec 001 FR9). Rejections are never reused, so every kernel message comes from a check against the real environment. Rejected: comparing environments object by object (a speculative environment never is the real one), and reusing results by declaration alone. Dec 12, 2026.
