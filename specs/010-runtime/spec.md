**ID**: `010-runtime` · **Created**: 2026-12-08 · **Status**: Active · **Decider**: vjeux · **Owner**: runtime · **Builds on**: spec 001, spec 003

# The runtime: object model, allocator and debug mode

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

`slean-rt` is Lean v4.36.0's runtime (`src/runtime`) in Rust: objects and reference counting, the allocator, closures, thunks, tasks, bignums, strings, arrays and IO. It is binary-compatible with Lean's `lean.h`, so the C that Lean's compiler generates (Lean's own library, Mathlib's native code, plugins) links against it, and C and Rust share one heap. Compiled Lean code can't tell the difference: arithmetic, printing and allocation behave as in Lean, and heartbeats follow spec 001 FR5. [plan.md](plan.md) moves everything but SAFETY.md's tier-1 core (allocator, headers, layouts, closure application, thunks, tasks, libuv edges) onto the safe API.

The runtime also has a debug mode (`cargo xtask slean --memcheck`) that turns memory errors into reports. Memory errors are use-after-free, double frees and writes after free, in Lean objects and in Rust's own heap blocks. This is the check spec 003 FR10 runs on every landed batch.

## Terms

- **Persistent object**: an object with reference count 0, from an .olean region, an image or `lean_mark_persistent`; never freed.
- **Poisoned block**: a freed block in the debug mode: filled with `0xDB`, with the header count `0x0DB0DEAD` and tag 255, which no live object has.
- **Quarantine**: the queue of poisoned blocks the debug mode keeps out of reuse until newer frees push them out (`SLEAN_MEMCHECK_QUARANTINE` MiB, default 256).

## Requirements

- **FR1 — Lean's ABI.** `include/lean/lean.h` MUST keep Lean v4.36.0's object layouts, constants and inline functions, and slean-rt MUST define every out-of-line function it declares with Lean's semantics. Lean's test suite then runs on slean-rt with Lean's results.
- **FR2 — Lean's arithmetic.** `Nat` and `Int` operations MUST return Lean's results for every input, small and big (Lean computes big ones with GMP), and bignum objects MUST have Lean's sizes, so heartbeats agree.
- **FR3 — Lean's floats.** Float operations, conversions and printing MUST match Lean's (the C library's `printf` and `frexp`, and C++ stream output with a precision).
- **FR4 — The allocator.** Every small object size MUST map to a size class that holds it. Blocks freed by another thread, and the heaps of exited threads, MUST be reclaimed correctly. Fully freed segments MUST be reusable.
- **FR5 — Closure application.** Applying a closure to fewer, exactly as many, or more arguments than it needs MUST behave as Lean's `lean_apply_*`, for every arity.
- **FR6 — Reference counting a freed object is reported.** In the debug mode, an increment or decrement of a freed object MUST abort with a report naming the operation and the object. With `SLEAN_MEMCHECK_SITES=1` the report also gives where the block was allocated and freed. The check covers slean-rt's reference counting, compiled C (through `lean.h`) and the IR interpreter's own copies.
- **FR7 — Double frees are reported.** In the debug mode, freeing a freed block MUST abort with a report.
- **FR8 — Writes after free are reported.** In the debug mode, a write to a quarantined block MUST be reported, with its offset, when the block leaves the quarantine.
- **FR9 — No false reports.** In the debug mode, reference counting live objects MUST never be reported, quarantined blocks MUST come back to the allocator, and Lean's smoke tests MUST pass.
- **FR10 — Free when off.** *(review)* Without the debug mode, the runtime MUST NOT pay for it. slean-rt compiles the checks only with its `memcheck` feature, and `lean.h`'s check is an empty inline function unless `SLEAN_MEMCHECK` is defined.
- **FR11 — Lean's strings.** String operations MUST return Lean's results at every position: valid ones, positions inside a character, past the end, and positions too big for a machine word. That covers get, get?, next, prev, isValid, extract, set, push, append, comparisons, hashing and UTF-8 conversion. slean-rt-std implements them on lean-obj's safe API and exports them under the runtime's C names ([plan.md](plan.md)). Their results at those positions are recorded and MUST stay the same.
- **FR12 — Runtime messages through Lean's stderr stream.** A message the runtime prints (a panic's, an uncaught error's, a deadlock report) MUST be written as `IO.eprintln` writes it: the line and a newline through the `putStr` of the thread's current stderr stream (`IO.getStderr`), so that a redirected stream (`IO.setStderr`, `withIsolatedStreams`) receives it, without calling Lean's `Init` (unit tests link without it); when the runtime's streams are not set up, to the process's stderr.
- **FR13 — Exiting threads leave their heaps to later threads.** A thread's heap MUST be abandoned when the thread exits, after its thread-local destructors (which may allocate: the runtime is slean's global allocator), and a later thread MUST adopt an abandoned heap before mapping new segments: a process whose threads come and go (a daemon's build workers, a server's request threads) maps no new segments once its heaps settle, whichever thread allocated and whichever freed.
- **FR14 — Out of memory ends the process at once.** An allocation the system refuses (the runtime's segments, its large objects, and Rust's allocations from the runtime's heaps) MUST end the process at once with status 1 after writing Lean's `INTERNAL PANIC: out of memory` to file descriptor 2, without allocating, taking a lock or unwinding on the way: never through Rust's allocation error handler, whose report takes std's backtrace lock, which the thread itself may hold while it prints a panic's backtrace (builds under `ulimit -d` then hung for good, every other thread waiting on the task manager's lock that thread held).
- **FR15 — Standard error writes keep their order with standard output.** What the runtime writes to the process's standard error where Lean's runtime writes to `std::cerr` (the cumulative profiling times, an uncaught exception, `INTERNAL PANIC`) MUST first flush the C library's `stdout`, as `std::cerr`'s tie to `std::cout` (which shares `stdout`'s buffer) does: in output merged from both streams, what was written to standard output before comes first.
- **FR16 — Heaps give back what other threads freed into them.** A thread's heap MUST give back the memory it holds but no longer uses (the blocks other threads freed into its pages, which only its own thread collects; its empty pages; its empty segments, which go to a pool that every heap takes from before it maps a new segment) when its thread adopts it, when its thread exits, before it maps a new segment (at most once per eighth of its size), when a task manager worker has been idle for 100 ms after running tasks, when `task::collect_all` asks every task manager worker to (each between its tasks), and when its thread calls `alloc::collect`: a heap does not keep the memory of the heaviest work its threads have done, and a pool of threads whose results other threads free maps no new segments once a round of work has its memory.
- **FR17 — Thread-shared graphs can be frozen.** `object::freeze_shared` (and `lean_obj::Shared::freeze`) MUST give every object reached from a thread-shared value through constructor fields, closure arguments and array elements whose count is a live multi-threaded one the sticky count, with one compare-and-swap per object: the object is never freed, and taking or dropping a reference to it updates no count. This MUST hold while other threads take and drop references to the same objects (an update that read the count before the swap stays within the sticky range's margin). Mutable cells (references, thunks, tasks, promises) and external objects MUST be frozen without being traversed, and persistent, sticky and single-threaded objects MUST be left as they are. `init::batch_elaboration` MUST be true only in a process whose `lean_main` runs the frontend on a file: neither `--server` nor `--worker` nor `--run`, and never in a program that does not call `lean_main`.
- **FR18 — Idle heaps give their free pages' memory back.** When a thread goes idle (`alloc::collect`: an idle task manager worker, a daemon's workers after a request) or exits, the memory of its heap's free pages and of the segment pool's empty segments MUST go back to the system (`MADV_DONTNEED` on Linux), past each segment's header; a page assigned again faults back in. A heap that grows MUST NOT give pages back, nor a thread adopting a heap: they are about to use them, and a purge splits a segment's transparent huge pages. Without it the process kept the sum of its threads' peaks (an LSP file worker held 142 MiB of free pages over a flat 170 MiB live heap).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `oracle lean-tests`; `oracle lean-bench`; `arrays_match_the_recorded_results` (tests/golden/arrays.txt), `byte_array_eq_matches_the_runtime`, `marks_reach_every_heap_object`, `multi_threaded_references_exclude_and_stay_alive`, `a_dedicated_tasks_thread_runs_its_finalizers_at_its_end`, `lean_finalize_thread_runs_the_threads_finalizers`, `waiting_for_one_task_among_many`, `tasks_dropped_while_they_finish`, `sync_maps_read_the_finished_value` (slean-rt-std) | integration, unit |
| FR2 | `karatsuba_matches_schoolbook`; `arithmetic`; `heap_mpz_sizes_like_lean`; `recursive_division_matches_schoolbook`, `recursive_division_recovers_quotient_and_remainder`, `three_halves_by_two_with_equal_top_digits` (slean-rt-core); `nats_match_the_recorded_results` (tests/golden/nats.txt); `nat_ops_match_big`; `int_ops_match_big`; `overflow_mul_matches_big`, `negative_int_cast_to_nat_truncates_signed` (slean-rt-std); `oracle slean-tests` (tests/lean/runtime/int_cast_to_nat.lean) | unit |
| FR3 | `floats_print_like_ostream_with_precision`; `decimal_roundtrip`; `frexp_matches_c`; `floats_match_the_recorded_results` (tests/golden/floats.txt; slean-rt-std) | unit |
| FR4 | `bins_cover_sizes`; `churn_single_thread`; `cross_thread_frees`; `thread_exit_and_adoption`; `segments_full_free_full` | unit |
| FR5 | `every_arity_and_split`; `exact_partial_oversaturated` | unit |
| FR6 | `inc_of_a_freed_object_aborts_with_a_report` | unit |
| FR7 | `double_free_aborts_with_a_report` | unit |
| FR8 | `write_after_free_is_reported_when_the_block_leaves_the_quarantine` | unit |
| FR9 | `live_objects_pass_and_freed_blocks_are_reused_after_the_quarantine`; `checks_configured_from_the_environment` (slean-rt-core, run with --features memcheck); `oracle lean-tests-smoke` (run with the toolchain of cargo xtask slean --memcheck) | unit, integration |
| FR10 | `review: the memcheck code in slean-rt, slean-ir and lean.h is behind the memcheck feature or SLEAN_MEMCHECK` | review |
| FR11 | `strings_match_the_recorded_results` (tests/golden/strings.txt); `set_writes_in_place_when_exclusive` (slean-rt-std) | unit |
| FR12 | `runtime_messages_go_to_the_current_stderr_stream` (slean-rt-core's tests/eprintln.rs, linked without Init); `oracle lean-tests` (panics inside evaluated commands and the language server's isolated streams, compared with the reference) | unit, integration |
| FR13 | `exiting_threads_leave_their_heaps_to_later_threads` (slean-rt-core's tests/heap_reuse.rs: rounds of eight threads that allocate, free locally, hand blocks to another thread and exit, some allocating from their thread-local destructors) | unit |
| FR14 | `out_of_memory_ends_the_process_at_once` (slean-rt-core's tests/oom.rs: a child limited to 1 GiB of data asks for 4 GiB through the runtime's Rust allocator) | unit |
| FR15 | `cerr_writes_flush_stdout_first` (slean-rt-core's tests/cerr_order.rs: a line buffered in the C library's stdout, then INTERNAL PANIC, both streams into one pipe) | unit |
| FR16 | `workers_give_back_what_other_threads_freed` (slean-rt-core's tests/heap_collect.rs: 64 workers that stay, heavy work moving between them, freed by the main thread; the positive control without collect maps about 190 more segments); `collect_all_reaches_the_task_manager_s_workers` (slean-rt-std's tests/task_heaps.rs: rounds of tasks on the task manager, freed by the main thread, collect_all after each; the positive control without it maps 69 segments instead of 5) | unit |
| FR17 | `freezing_makes_the_immutable_shared_graph_sticky`; `freezing_is_safe_while_other_threads_count` (slean-rt-core's tests/freeze.rs); `oracle lean-tests` with speculative checks freezing their declarations | unit, integration |
| FR18 | `idle_heaps_give_free_pages_back` (slean-rt-core's tests/heap_purge.rs: 128 MiB of small blocks freed but one per MiB, then all; the resident set after each collect; the positive control without purging stayed at its peak) | unit |

## Decision log

### DEC-1 — Lean's runtime in Rust, binary-compatible with lean.h

Compiled Lean code (Lean's library, Mathlib's native code, plugins) is C written against `lean.h`. Keeping that ABI lets slean link all of it unchanged, and lets C and Rust share objects without conversion. Rejected: a Rust-native object model behind a conversion layer, which would cost time and object identity at every crossing (SAFETY.md §2). Dec 8, 2026.

### DEC-2 — The debug mode lives in the allocator

The debug mode poisons and quarantines at the block allocator rather than in a separate tool. slean-rt is the allocator of Lean objects and of Rust's heap, so this catches use-after-free in both, and it runs on stable Rust without instrumentation. A freed object is told by its poison, not its count, because Lean's count 0 means persistent. AddressSanitizer complements it, with the quarantine poisoned in ASan's shadow memory (SAFETY.md §5). Dec 8, 2026.
