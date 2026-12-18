//! `cargo xtask unsafe-report [--files] [--json] [--check] [CRATE...]`: the `unsafe` code of the porting
//! crates (the subsystem crates by default), per crate and per kind of operation,
//! for the memory-safety work: every `unsafe { }` block and `unsafe fn`, each block classified
//! by what it does (raw field access, reference counts, handles from or to raw pointers, calls
//! of compiled Lean, building objects, closures, state cells, globals, runtime/IO). Generated
//! code (`src/gen/`) and the first attempt's files (`src/legacy/`) are counted apart.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

/// The porting crates.
const PORTING_CRATES: &[&str] = &["slean-lean", "slean-lake", "slean-oracle"];

/// The kinds of operation, in classification priority (a block's kind is its first match).
const KINDS: &[(&str, &[&str])] = &[
    (
        "compiled call",
        &["l_", "original", "slean_lean_", "lean_apply_"],
    ),
    ("state cell", &["lean_st_ref_", "StateRef", ".st."]),
    ("global", &["static mut", "addr_of", "&raw "]),
    (
        "field access",
        &[
            "lean_ctor_get",
            "lean_ctor_set",
            ".field",
            "lean_ctor_num_objs",
            "lean_obj_tag",
            "lean_ptr_tag",
            "lean_ctor_obj_cptr",
            "lean_ctor_scalar_cptr",
            "lean_get_",
        ],
    ),
    (
        "build object",
        &[
            "lean_alloc_ctor",
            "lean_alloc_closure",
            "Obj::ctor",
            "lean_mk_",
            "lean_box",
            "lean_alloc_",
            "lean_array_",
            "lean_string_",
        ],
    ),
    ("closure", &["lean_closure", "closure"]),
    (
        "reference count",
        &[
            "lean_inc",
            "lean_dec",
            "forget(",
            "inc_ref",
            "dec_ref",
            "lean_mark_persistent",
        ],
    ),
    (
        "raw handle",
        &[
            "from_raw",
            "into_raw",
            "as_raw",
            "transmute",
            "as *const",
            "as *mut",
            "&*(",
        ],
    ),
    ("runtime/IO", &["lean_io_", "lean_", "dlsym", "libc::"]),
];

#[derive(Default, Clone)]
struct Counts {
    blocks: usize,
    unsafe_fns: usize,
    kinds: BTreeMap<String, usize>,
}

impl Counts {
    fn add(&mut self, o: &Counts) {
        self.blocks += o.blocks;
        self.unsafe_fns += o.unsafe_fns;
        for (k, n) in &o.kinds {
            *self.kinds.entry(k.clone()).or_default() += n;
        }
    }
}

/// The text of the block whose `{` is at byte `open` (braces matched outside strings, chars and
/// comments).
fn block_at(text: &str, open: usize) -> &str {
    let b = text.as_bytes();
    let (mut depth, mut i) = (0usize, open);
    while i < b.len() {
        match b[i] {
            b'/' if b.get(i + 1) == Some(&b'/') => {
                while i < b.len() && b[i] != b'\n' {
                    i += 1;
                }
            }
            b'/' if b.get(i + 1) == Some(&b'*') => {
                i += 2;
                while i + 1 < b.len() && !(b[i] == b'*' && b[i + 1] == b'/') {
                    i += 1;
                }
                i += 1;
            }
            b'"' => {
                i += 1;
                while i < b.len() && b[i] != b'"' {
                    if b[i] == b'\\' {
                        i += 1;
                    }
                    i += 1;
                }
            }
            b'\''
                if b.get(i + 2) == Some(&b'\'')
                    || (b.get(i + 1) == Some(&b'\\') && b.get(i + 3) == Some(&b'\'')) =>
            {
                i += if b.get(i + 1) == Some(&b'\\') { 3 } else { 2 };
            }
            b'{' => depth += 1,
            b'}' => {
                depth -= 1;
                if depth == 0 {
                    return &text[open..=i];
                }
            }
            _ => {}
        }
        i += 1;
    }
    &text[open..]
}

fn kind_of(block: &str) -> &'static str {
    KINDS
        .iter()
        .find(|(_, pats)| pats.iter().any(|p| block.contains(p)))
        .map_or("other", |(k, _)| k)
}

/// The `unsafe` code of one file. Doc and line comments are skipped by matching on code lines
/// only.
fn scan_file(text: &str) -> Counts {
    let mut c = Counts::default();
    let mut offset = 0;
    for line in text.split_inclusive('\n') {
        let code = line.split("//").next().unwrap_or("");
        let mut search = 0;
        while let Some(p) = code[search..].find("unsafe") {
            let at = search + p;
            let rest = code[at + 6..].trim_start();
            let before_ok = at == 0
                || !code.as_bytes()[at - 1].is_ascii_alphanumeric()
                    && code.as_bytes()[at - 1] != b'_';
            if before_ok {
                if rest.starts_with('{') {
                    c.blocks += 1;
                    let open = offset + at + 6 + (code[at + 6..].len() - rest.len());
                    *c.kinds
                        .entry(kind_of(block_at(text, open)).to_string())
                        .or_default() += 1;
                } else if rest.starts_with("fn")
                    || rest.starts_with("extern \"C") && rest.contains("fn ")
                {
                    c.unsafe_fns += 1;
                }
            }
            search = at + 6;
        }
        offset += line.len();
    }
    c
}

fn rust_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    for e in rd.flatten() {
        let p = e.path();
        if p.is_dir() {
            rust_files(&p, out);
        } else if p.extension().is_some_and(|x| x == "rs") {
            out.push(p);
        }
    }
}

/// Which part of a crate a file is in: `gen` (generated), `legacy` (first attempt) or `ported`.
fn part(path: &Path) -> &'static str {
    let s = path.to_string_lossy();
    if s.contains("/src/gen/") {
        "generated"
    } else if s.contains("/src/legacy/") {
        "legacy"
    } else {
        "ported"
    }
}

/// Tier-1 crates outside the object core (SAFETY.md, spec 003 FR2), with their budgets: the
/// `unsafe` blocks each may hold. Their `unsafe` is region and arena reads, allocation and
/// mapped files. Raising a budget is a reviewed change.
pub(crate) const TIER1_BUDGETS: &[(&str, usize)] = &[
    // +1 (kernel perf, Dec 15, coordinator's OK): `alloc::trim_system_heap`'s `malloc_trim(0)` after a
    // heavy declaration's session (spec 014 FR28).
    ("slean-kernel", 12),
    // +1 (Dec 14, perf-kernel; spec 014 FR8): `chunked::null_table`, the chunk-pointer tables allocated
    // zeroed (a null `AtomicPtr` is all zero bits) rather than written, so untouched pages stay out of
    // memory.
    // -1 (olean/db, Dec 15, vjeux's unsafe cleanup): the bulk writes behind `BulkWriter` and `Held`
    // (slean-ndjson forbids unsafe code), the tests' raw writes no longer `unsafe`.
    ("slean-term", 37),
    // +2 (Dec 10, frontend's OK): the builtin registry's section read and declaration closure
    // (spec 002 FR19).
    // +4 (Dec 11, frontend's OK): the executable's GNU hash table (`lean_obj::dynsym`, spec 002
    // FR22), moved from slean-leanobj's 6 blocks.
    // +1 (Dec 12, coordinator's OK: reset/reuse setTag): `CtorMut::set_tag`, the tag of an
    // exclusive cell reused for a constructor of its own layout (checked).
    // +1 (Dec 12, IR, the coordinator's FR19 registration assignment): `builtin::decl_global`,
    // a parser constant's global read by its symbol for `#[builtin_parser]`'s registration.
    // -3 (Dec 12, spec 003 DEC-4): `LArray::as_slice` reads an array's slots once (`len`, `get`
    // and `iter` on it), and `Obj::rc` (public, 0 for a scalar) serves `is_exclusive` and two
    // test-only reads.
    // +1 (Dec 12, runtime, Phase 2, coordinator-approved): `ArrayMut::as_mut_slice`, whose
    // `rotate_right` makes `ArrayMut::insert` one memmove (DiscrTree insertion at import).
    // +7 (Dec 12, coordinator's OK, frontend's review): `lean_obj::external`, Rust values owned
    // by external objects, one class per type, with the replacement a compactor writes in their
    // place (spec 003 FR15). -1 (Dec 13, frontend, PLAN Phase 1 #4): `closure::is_rust_closure`,
    // check mode's recognizer of Rust closures, deleted with check mode.
    // +1 (Dec 13, runtime, spec 010 FR17, pending the coordinator's OK): `Shared::freeze` over
    // slean-rt-core's `freeze_shared`.
    // +2 (Dec 14, spec 036 FR4): `Thunk::pure` and `Thunk::get` (v4.37 `ConstTrie` / `ConstMap`
    // thunked entries).
    // +1 (runtime, spec 010 FR26): Obj::freeze_persistent, the safe entry to freeze_persistent.
    // +2 (windows-port, spec 035 FR11): COFF `.slean$m` pointer-table Sync impl and slice walk.
    // (perf-jit, spec 002 FR30, DEC-15: B0's ffi::null_global_filler, which called slean-ir's filler
    // by its symbol, is deleted with B0: -1.)
    // +3 (runtime, spec 011 FR19): the exported slots' walk (dynsym::object_slots), an object
    // global's value (dynsym::slot_obj) and the recorded cells handed over (init_snapshot::stop).
    // -6 (runtime, vjeux's Dec 15 ask to shrink the budgets): LString's size and capacity read in one
    // helper, copy_nonlinear and LScalarArray::from_slice through the functions that
    // already do the same, and the array builder's push through LArray::push.
    // +2 (runtime, spec 011 FR19): graph::with_fields, the shallow copies (a constructor's and a
    // closure's) through which an import image's initializers' state refers to older objects.
    // +3 (Dec 16, frontend, spec 003 FR13, spec 006 FR13): a zero-sized Rust closure's Lean
    // closure, made by `from_fn` and its siblings with no external object or box: its
    // allocation, its trampolines' body (one macro) and its entry's conjuring of the closure.
    // +1 (Dec 16, frontend, spec 003 FR8): `Obj::make_mut` makes a multi-threaded object it holds
    // the only reference to single-threaded (its count set to 1) before updating it in place.
    // +1 (runtime, Dec 17, spec 011 FR34): dynsym::slot_word, the word an exported 8-byte slot
    // holds, for the initializers' state on macOS and Windows (Linux reads it from the ELF table).
    ("lean-obj", 155),
    // perf-sat (Dec 12, coordinator's OK): CaDiCaL in process for bv_decide (spec 028 FR5): the
    // solver's C++ API and libc's memory streams.
    ("slean-cadical", 47),
    // spec 003 DEC-4 (Dec 12, coordinator's decision): the call of Lean's C++ shell main
    // (`lean_main`, 1), C FFI.
    // -8 (frontend, Dec 18, elaborator core's OK): `Lean.Dynlib` (`cpp::dynlib`) moves to
    // slean-ir-capi with its 7 blocks (the eighth was unused budget), so slean-lean's callers
    // link below slean-frontend.
    ("slean-frontend", 1),
    // spec 003 DEC-4 (Dec 12, coordinator's decision): the runtime export!'s generated glue calls
    // (port.rs: compiled originals called by address, local ELF symbols, module initializers and
    // their static aliases; statics.rs: static Lean objects in Rust memory), kept apart from
    // lean-obj's object core. 62 -> 21 (Dec 13, frontend, PLAN Phase 1 #4): check mode's
    // run-both driver (crosscheck, crosscheck_m) and port.rs's comparisons deleted; -1, ObjOnce's
    // adoption of an original's closed term (check mode's once aliases).
    // +1 (perf-jit, spec 002 FR30): port::original returns a no-op initializer for a module whose
    // original the all-Rust binary lacks. (DEC-15: the IR-compiled originals and B0's resolver, which
    // port::static_initialize_original, port::original, port::resolve and b0_resolve called by
    // address, are deleted: -4.)
    // 21 -> 7 (Dec 17, IR, spec 002 FR28/FR30): the compiled originals' machinery deleted
    // (port::original/original_cached/original_global/set_original_global and the `original!`
    // and `forward!` macros, module_init!'s alias and global sharing, the no-op initializer).
    ("slean-leanobj", 7),
    // spec 003 DEC-4 (Dec 12, the coordinator's sweep; perf-daemon's go-ahead): the raw recording
    // readers, without lean-obj (entry and diff fingerprints, slean-hooks' until its deletion on
    // Dec 13; a command's syntax fingerprint, the command hooks); the dead raw state path
    // (StateFns, write_ext_state, drop_noop_writes, obj_eq) deleted for keyed's typed one.
    ("slean-record", 25),
    // spec 003 DEC-4 (Dec 12, olean/db's OK): region archives' system calls (the tables' private
    // read-only mapping, a region mapped at its base address, `copy_file_range`, two `FICLONE`
    // ioctls) and image.rs's file mapping; stat/pread/pwrite went to std. Dec 13 (the coordinator's
    // OK): `archive::map_readonly`, spec 017 FR22's validated-record index mapped rather than read
    // by every process.
    // +5 (windows-port, spec 035 FR11): #[cfg(windows)] VirtualAlloc/CreateFileMappingW/
    // MapViewOfFileEx/VirtualQuery/UnmapViewOfFile region mapping and Win32 process-exit check.
    // +3 (olean/db, Dec 15, vjeux's unsafe cleanup): slean-db's 4 moved here and slean-db forbids
    // unsafe code: `plain::bytes_of` and `plain::view` (plain `#[repr(C)]` records read and written
    // in place, declared with `plain_record!`), `ReadOnlyMap::release` (`MADV_DONTNEED`); its file
    // mapping is `archive::map_readonly`.
    ("slean-olean", 15),
    // spec 003 DEC-4 (Dec 12, perf-jit's OK): the IR interpreter's and JIT's object handling and
    // native calls (SAFETY.md tier 1: JIT/AOT execution).
    // (perf-jit, spec 002 FR30, DEC-15: the cold tail's trace hook, capi::slean_cold_tail_hit, and its
    // one block are deleted with the cold tail: -1.)
    // +7 (windows-port, spec 035 FR11): Win32 LoadLibraryW/GetProcAddress/GetModuleHandleExW/
    // GetModuleInformation/GetCurrentThreadStackLimits and RtlAddFunctionTable SEH JIT unwind.
    // (perf-jit, spec 002 FR30, DEC-15: B0's resolver is deleted, capi::slean_resolve_stub and
    // slean_b0_resolve, abi's two IR-compiled float conversions and resolve.rs's three: -7.)
    // +1 (IR, spec 015 FR29, opportunity 5B, coordinator-approved): Interp::apply reads a stub
    // closure's fields and runs it in place, so that its errors return without unwinding.
    // +1 (IR, spec 015 FR30, runtime's ask): set_init_global marks a restored `[init]` value
    // persistent, as run_init does.
    // +1 (perf-daemon, Dec 15, vjeux's unsafe cleanup): abi::initialize_runtime_module, the safe
    // call of the idempotent runtime initialization, which was slean-build's one block.
    // -16 (runtime, Dec 17, spec 004 FR36): the C entry points (capi.rs) move to slean-ir-capi
    // with their 16 blocks.
    ("slean-ir", 81),
    // spec 004 FR36 (Dec 17, runtime, coordinator-approved build-perf lever): slean-ir's C entry
    // points (lean_eval_const, lean_run_init, ...), moved out of slean-ir with their 16 blocks
    // unchanged: their arguments and results, closure contexts and stub declarations (tier 1:
    // JIT/AOT execution).
    // +7 (frontend, Dec 18, elaborator core's OK): `Lean.Dynlib`'s dlopen/dlsym/dlclose and
    // module-initializer call, moved from slean-frontend's `cpp::dynlib` with their 7 blocks
    // unchanged (the native code `lean_run_init`'s siblings load and run).
    ("slean-ir-capi", 23),
    // spec 003 DEC-4 (Dec 12, runtime's OK): image mapping and relocation (tier 1: region mapping).
    // +1 (Dec 13, runtime, coordinator-approved, spec 011 FR15): the fork that saves an image in
    // the background, Linux-only, with every other thread known to hold nothing.
    // +2 (runtime, spec 011 FR19): the initializers' state: slean-ir's `[init]` values as objects, and
    // a saved global's cell on restore.
    // +2 (perf-snapshot, Dec 15, runtime-reviewed, spec 011 FR10, FR22): the `flock` of a key's
    // `.saving` lock, and `sysconf(_SC_CLK_TCK)` for the Lake build's start time.
    // +1 (runtime, spec 011 FR19): slean_import_image_init_end_skipping borrows the environment.
    // +3 (perf-snapshot, Dec 16, spec 011 FR31): the base image an import extends, loaded with its
    // key's files checked and its references into the import's regions; an extended import without
    // the walk: the manifest written from the walk's regions (their roots and buffer offsets), and
    // the regions mapped as it says, rebuilt as the walk made them, with the base image loaded.
    // +1 (runtime, Dec 17, spec 011 FR34): init_state::own_slots reads the words of the exported
    // data symbols' slots on macOS and Windows (lean-obj's slot_word).
    ("slean-image", 22),
    // spec 003 DEC-4 (Dec 12, perf-rt and frontend): the runtime core (SAFETY.md tier 1: object
    // layouts, the allocator, tasks, IO, the lean.h mirrors, the libuv port), every block under a
    // SAFETY comment or its function's `# Safety` contract. 938 -> 873 on the way: -17 perf-rt
    // (memcheck folds, task.rs atomics), -48 frontend (42 dead lean.h mirrors deleted, safe UTF-8
    // helpers, the DNS queue on the locked loop, `io_active` by reference, group lookups); +1
    // runtime (Dec 13, the coordinator's leak fix): the heap-abandoning thread-specific data key
    // (spec 010 FR13); +1 runtime (Dec 13): out of memory written and ended without a lock (spec 010
    // FR14); +2 runtime (Dec 13): a heap's sweep and `alloc::collect`, which give back what other
    // threads freed into it (spec 010 FR16).
    // +1 runtime (Dec 13, coordinator-approved): `freeze_shared`, thread-shared graphs frozen
    // sticky (spec 010 FR17); +2 runtime (Dec 13, coordinator-approved, spec 011 FR15):
    // `alloc::fork_with_allocator` and `task::with_workers_parked`, an image saved by a child
    // process with every other thread known to hold nothing.
    // +1 runtime (Dec 13, coordinator-approved, spec 010 FR19): `alloc::trim_system_heap`, glibc's
    // `malloc_trim(0)` once per `task::collect_all`.
    // +3 multi-version (Dec 13, spec 036 FR4): v4.33/v4.34's C runtime functions their compiled
    // code calls (`lean_copy_byte_array`, `lean_copy_float_array`, `lean_st_ref_set`), built only
    // there (`if_lt_4_35!`).
    // +27 runtime/step2-cabi (Dec 13-14, spec 036 FR3): v4.37 C ABI (alloc +2, init +1, io +5,
    // lean_data +3, lean +2, process +6 incl. coordinator-approved +2 reap/finalize, uv/system +5,
    // uv/tcp +4; -1 from b1ab08d81 mi_malloc_small on main).
    // +1 (perf-jit, spec 010 FR25): lean_h_exports.rs, lean.h's inline functions as symbols for
    // the IR-compiled Init/Std (two macro blocks cover its 275 functions; one fit the old budget).
    // +5 (runtime, spec 010 FR26, FR27): freeze_persistent and its external-object callback, fork_runtime's
    // fork and child-side reset, TaskManager::forget_threads.
    // +3 (runtime, spec 010 FR27, FR28): fork_runtime's flush, redirect_stdio's flush and dup2.
    // +2 (runtime, spec 010 FR29): the thread pointer read (x86-64 and AArch64 Linux), for the free
    // path's owner check.
    // +5 (runtime, spec 010 FR31): give_back's madvise (Linux, macOS), purge_segment, trim_pool and
    // after_declaration, out of sweep_heap's block.
    // +94 (windows-port, spec 035 FR11): #[cfg(windows)] Win32 FFI blocks across alloc, mutex,
    // stack_overflow, os, io, process, memcheck, and uv (WSAPoll/WinSock2/sys).
    // +6 (runtime, spec 010 FR33): the fork server's halves of lean_main (init_fork_server,
    // run_shell, shell), the command-line parser (shell_args, and its test), the inherited task
    // manager's limit.
    // +2 (runtime, spec 010 FR34): heap_stats' walk of the segments and glibc's mallinfo2.
    // +8 (runtime, spec 010 FR35): the reference-count census: its sampled object header read, the
    // unwinder (backtrace), its exit report's registration (atexit) and the loader's symbol names
    // (dladdr, twice), and its test's object.
    // +2 (runtime, spec 011 FR19): the reference-cell write barrier's references to the cells and
    // values it notes, and its test's cells.
    // -2 (runtime, spec 010 FR37): the task manager's state behind its lock as proof
    // (TaskManager::locked, one block) instead of three blocks of their own.
    // -31 (runtime, vjeux's Dec 15 ask to shrink the budget): the constructors of objects from plain
    // values are safe functions (lean_box_uint64 and the other boxings, lean_usize_to_nat and its
    // kin, lean_int64_to_int, lean_mk_empty_array, mk_string, mk_string_from_bytes, big_to_nat,
    // big_to_int, alloc_mpz, io_result_mk_error_str, the uv results), so their callers need no
    // block of their own.
    // +1 (runtime, spec 010 FR38): glibc's heap tuned with mallopt.
    // -3 (runtime): get_stream is safe.
    // +1 (runtime): obj_exports! keeps its block, which b08a144fa removed as unnecessary for one
    // expansion (a constructor) when every other expansion needs it.
    // +1 (runtime, spec 011 FR19): init_snapshot's producer test; ratcheted to the count.
    // -24 (runtime, spec 003 FR19): `#[abi(frame)]` entries over safe frame types (frame.rs: 4
    // blocks), mutex.rs rewritten over atomics and std parking (27 blocks to 0).
    // -8 (runtime, spec 003 FR19): IO's file-system and environment entries over the frame.
    // -18 (runtime, spec 003 FR19): libuv's system entries (uv/system.rs) over the frame.
    // -10 (runtime, spec 003 FR19): Std.Net's address entries and conversions over the frame.
    // -2 (runtime, spec 003 FR19): realPath and the profiler's name printing over the frame.
    // +1 (runtime, Dec 17, spec 011 FR33): os::process_symbol_table, Windows: the in-process
    // symbol table read whole, which an import image's save names closure code from.
    // -26 (lean-4.35.0, multi-version and runtime, Dec 17): v4.35.0 has no `close`,
    // `waitAcceptable`, receive-size or send-buffer checks, buffered signals or async-waker
    // accounting (the 4.36 and 4.37 machinery, removed from this branch).
    ("slean-rt-core", 918),
    // spec 003 DEC-4 (Dec 12, olean/db's OK, frontend): the .olean reader, writer and import maps
    // (SAFETY.md tier 1: region mapping, object layouts), every block under a SAFETY comment or
    // its function's `# Safety` contract. +1 (Dec 12, coordinator's OK: AlreadyImported for Rust
    // callers); +1 (Dec 12, coordinator's OK: spec 017 FR22's object starts of a dependency
    // validated in an earlier process, walked on demand). +2 (Dec 12, coordinator's OK, olean/db's):
    // the compactor writes an external object as its value's replacement (an external child's tag
    // read, `compact_as_raw`; spec 003 FR15). +2 (Dec 13, coordinator's OK, olean/db's): a region read
    // from bytes in memory (spec 017 FR44: `reader::read_bytes_with` and its extern
    // `slean_compacted_region_read_bytes`). +1 (Dec 13, runtime, spec 036 FR3): `save_part` over
    // `save_part_as`, which lays out format 4 or 3.
    // +1 (windows-port, spec 035 FR11): #[cfg(windows)] EnumProcessModules/GetModuleFileNameW.
    // -1 (runtime): io_result_mk_error_str is safe.
    ("slean-olean-abi", 65),
];

/// Crates with `unsafe` not yet audited to the tier-1 standard (no SAFETY comment required yet),
/// and the porting crates migrating onto lean-types: budgets that may only go down (spec 003 FR2,
/// FR1). A crate leaves this list for TIER1_BUDGETS once audited, or for FORBID once at zero.
/// Empty since Dec 13 (spec 003 DEC-4: slean-hooks, the last entry, was deleted): every crate is
/// tier 1 with an audited budget, or forbids unsafe code.
pub(crate) const PENDING_BUDGETS: &[(&str, usize)] = &[];

/// Tier-3 crates: their lib.rs (a bin-only crate's main.rs) MUST say `#![forbid(unsafe_code)]`
/// (spec 003 FR1).
pub(crate) const FORBID: &[&str] = &[
    // spec 016: what #[lean_export]'s macro and xtask share (parsing, mangling, the port
    // block an attribute stands for): no unsafe code.
    "lean-abi",
    // The `slean` binary (Dec 15, vjeux's unsafe cleanup): its global allocator is slean-rt's, its
    // library setup entry a lean-obj-macros `#[c_entry]`.
    "slean-cli",
    // perf-jit: environment variables, cache directories and the per-user secret (spec 007).
    "slean-base",
    // The shared hash functions (Lean's mixHash and String.hash, FNV-1a): a leaf crate.
    // olean/db: omega's elimination over flat integers (spec 001 FR2).
    "slean-omega",
    // olean/db: the knowledge database (Dec 15: its mapping and in-place records went to slean-olean).
    "slean-db",
    // perf-kernel: the slean pack, the pointer-free storage format (spec 017 DEC-9): every
    // reference checked where it is read, no unsafe code.
    "slean-pack",
    // olean/db: the lean4export NDJSON codec and reader (Dec 15: its bulk expression writes go
    // through slean-term's `BulkWriter` and `Held`).
    // Init and Std in Rust (spec 002 FR29): ported code, on lean-types.
    "slean-init",
    // perf-db: the CDN fetcher and the bootstrapper (spec 035).
    "slean-install",
    "slean-lean",
    "lean-types",
    "slean-rt",
    "slean-oracle",
    "slean-sat",
    "slean-sat-lean",
    "slean-driver",
    // Dec 15 (vjeux, through the coordinator): its last block, the thread stack-bounds read of the
    // kernel's stack check, is slean-rt-core's `init::current_thread_stack_low`, and the runtime's
    // heartbeat-reset hook a registered function instead of an exported symbol.
    "slean-kernel-lean",
    // spec 003 DEC-4: no hand-written unsafe, forbid(unsafe_code) already in their lib.rs
    "slean-lake",
    // spec 003 DEC-4 (Dec 12): every crate is on a list. These already said
    // forbid(unsafe_code) (now checked), and slean-panic, slean-rt-macros and lean-obj-macros do now
    // (the proc-macro crates' own code is safe; the `unsafe` in their expansions belongs to the crate
    // they expand in).
    // Lean's constructor layout for #[lean_struct]/#[lean_enum] (spec 016): arithmetic only.
    "lean-obj-macros",
    "slean-leanexport",
    // Lake's module archive tool (leangz 0.1.20's port): files read whole, not memory-mapped.
    "slean-rt-static",
    // perf-sat: the adversarial suites of the untrusted-input readers (spec 003 FR18).
    "slean-fuzz",
];

/// Tier-2 glue crates: files of lean-obj macro invocations only (spec 003).
pub(crate) const GLUE: &[&str] = &["lean-glue"];

/// The crate roots of `crate_dir` that must say `#![forbid(unsafe_code)]`: `src/lib.rs`, and the
/// binaries' roots (`src/main.rs` and `src/bin/*.rs`, unless the manifest says `autobins = false`,
/// and the `path` of each `[[bin]]`).
fn crate_roots(crate_dir: &Path) -> Vec<PathBuf> {
    let src = crate_dir.join("src");
    let manifest = std::fs::read_to_string(crate_dir.join("Cargo.toml")).unwrap_or_default();
    let mut roots = Vec::new();
    if src.join("lib.rs").exists() {
        roots.push(src.join("lib.rs"));
    }
    if !manifest.lines().any(|l| l.trim() == "autobins = false") {
        if src.join("main.rs").exists() {
            roots.push(src.join("main.rs"));
        }
        let mut bins = Vec::new();
        if let Ok(rd) = std::fs::read_dir(src.join("bin")) {
            for e in rd.flatten() {
                if e.path().extension().is_some_and(|x| x == "rs") {
                    bins.push(e.path());
                }
            }
        }
        bins.sort();
        roots.extend(bins);
    }
    for l in manifest.lines() {
        if let Some(p) = l.trim().strip_prefix("path = \"") {
            let p = crate_dir.join(p.trim_end_matches('"'));
            if p.starts_with(&src)
                && !roots.contains(&p)
                && p.extension().is_some_and(|x| x == "rs")
            {
                roots.push(p);
            }
        }
    }
    roots
}

/// spec 003 FR1: the crates (directory names under crates/) on none of the lists, or on more
/// than one: each crate is tier 1 (TIER1_BUDGETS), pending its audit (PENDING_BUDGETS), tier 3
/// (FORBID) or glue (GLUE), so that a new crate cannot skip the forbid check.
fn unlisted<'a>(crates: &[&'a str]) -> Vec<(&'a str, usize)> {
    crates
        .iter()
        .map(|&c| {
            let n = TIER1_BUDGETS.iter().filter(|(t, _)| *t == c).count()
                + PENDING_BUDGETS.iter().filter(|(t, _)| *t == c).count()
                + FORBID.iter().filter(|t| **t == c).count()
                + GLUE.iter().filter(|t| **t == c).count();
            (c, n)
        })
        .filter(|&(_, n)| n != 1)
        .collect()
}

/// The lines (1-based) of `unsafe` blocks and `unsafe impl`s in `text` with no `SAFETY:`
/// comment (or `# Safety` doc) on their line or in the 8 lines before.
fn undocumented(text: &str) -> Vec<usize> {
    let lines: Vec<&str> = text.lines().collect();
    let mut out = Vec::new();
    for (i, line) in lines.iter().enumerate() {
        let code = line.split("//").next().unwrap_or("");
        let is_unsafe = code.match_indices("unsafe").any(|(at, _)| {
            let before_ok = at == 0 || {
                let c = code.as_bytes()[at - 1];
                !c.is_ascii_alphanumeric() && c != b'_'
            };
            let rest = code[at + 6..].trim_start();
            before_ok && (rest.starts_with('{') || rest.starts_with("impl"))
        });
        if is_unsafe
            && !lines[i.saturating_sub(8)..=i]
                .iter()
                .any(|l| l.contains("SAFETY") || l.contains("# Safety"))
        {
            out.push(i + 1);
        }
    }
    out
}

/// `--check`: every tier-1 crate within its budget, every block documented.
/// The crates SAFETY.md's tier-1 list names (the first backticked word of each row between its
/// `tier1-crates` markers), or `None` when the markers are missing.
fn tier1_doc_crates(doc: &str) -> Option<Vec<String>> {
    let begin = doc.find("<!-- tier1-crates:begin -->")?;
    let end = begin + doc[begin..].find("<!-- tier1-crates:end -->")?;
    Some(
        doc[begin..end]
            .lines()
            .filter_map(|l| l.trim().strip_prefix("| `"))
            .filter_map(|l| l.split('`').next())
            .map(str::to_string)
            .collect(),
    )
}

/// What SAFETY.md's tier-1 list gets wrong about `budgets` (spec 003 FR2): a crate missing from
/// it, or one it names that is not tier 1.
fn tier1_doc_errors(doc: &str, budgets: &[(&str, usize)]) -> Vec<String> {
    let Some(listed) = tier1_doc_crates(doc) else {
        return vec!["SAFETY.md: no tier-1 crate list (its tier1-crates markers)".to_string()];
    };
    let mut errors = Vec::new();
    for &(c, _) in budgets {
        if !listed.iter().any(|l| l == c) {
            errors.push(format!(
                "SAFETY.md: tier-1 crate {c} (TIER1_BUDGETS) is missing from its tier-1 crate list"
            ));
        }
    }
    for l in &listed {
        if !budgets.iter().any(|&(c, _)| c == l) {
            errors.push(format!(
                "SAFETY.md: its tier-1 crate list names {l}, which has no tier-1 budget (xtask/src/unsafe_report.rs)"
            ));
        }
    }
    errors
}

#[cfg(test)]
mod tier1_doc_tests {
    use super::*;

    /// spec 003 FR2: SAFETY.md's tier-1 crate list names exactly the crates with a tier-1 budget,
    /// so that the documented safety claim matches the code: a crate missing from either side is
    /// an error, and the repository's own SAFETY.md passes.
    #[test]
    fn safety_md_lists_exactly_the_tier1_crates() {
        let doc = "x\n<!-- tier1-crates:begin -->\n| Crate | What |\n|---|---|\n| `a` | one |\n| `b` | two |\n<!-- tier1-crates:end -->\n";
        assert!(tier1_doc_errors(doc, &[("a", 1), ("b", 2)]).is_empty());
        let e = tier1_doc_errors(doc, &[("a", 1)]);
        assert!(e.len() == 1 && e[0].contains("names b"), "{e:?}");
        let e = tier1_doc_errors(doc, &[("a", 1), ("b", 2), ("c", 3)]);
        assert!(e.len() == 1 && e[0].contains("tier-1 crate c"), "{e:?}");
        assert_eq!(tier1_doc_errors("no list", &[]).len(), 1);
        let ours =
            std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/../SAFETY.md")).unwrap();
        assert_eq!(tier1_doc_errors(&ours, TIER1_BUDGETS), Vec::<String>::new());
    }
}

fn check_tier1() -> Result<(), String> {
    let mut errors = Vec::new();
    // SAFETY.md's list of tier-1 crates names exactly TIER1_BUDGETS' crates (the safety claim
    // matches the code)
    let doc = std::fs::read_to_string("SAFETY.md").map_err(|e| format!("SAFETY.md: {e}"))?;
    errors.extend(tier1_doc_errors(&doc, TIER1_BUDGETS));
    for &(c, budget) in TIER1_BUDGETS {
        let mut files = Vec::new();
        rust_files(
            &crate::util::crate_dir(std::path::Path::new("."), c).join("src"),
            &mut files,
        );
        files.sort();
        let mut blocks = 0;
        for f in files {
            let text = std::fs::read_to_string(&f).map_err(|e| format!("{}: {e}", f.display()))?;
            blocks += scan_file(&text).blocks;
            for l in undocumented(&text) {
                errors.push(format!(
                    "{}:{l}: unsafe without a SAFETY comment",
                    f.display()
                ));
            }
        }
        if blocks > budget {
            errors.push(format!(
                "{c}: {blocks} unsafe blocks, over its tier-1 budget of {budget} (xtask/src/unsafe_report.rs)"
            ));
        }
        println!("{c}: {blocks} unsafe blocks (budget {budget})");
    }
    for &(c, budget) in PENDING_BUDGETS {
        let mut files = Vec::new();
        rust_files(
            &crate::util::crate_dir(std::path::Path::new("."), c).join("src"),
            &mut files,
        );
        let mut blocks = 0;
        for f in files {
            let text = std::fs::read_to_string(&f).map_err(|e| format!("{}: {e}", f.display()))?;
            blocks += scan_file(&text).blocks;
        }
        if blocks > budget {
            errors.push(format!(
                "{c}: {blocks} unsafe blocks, over its budget of {budget}: new unsafe code goes into lean-obj behind a safe API (SAFETY.md; budgets in xtask/src/unsafe_report.rs only go down)"
            ));
        }
    }
    for c in FORBID {
        let roots = crate_roots(&crate::util::crate_dir(std::path::Path::new("."), c));
        if roots.is_empty() {
            errors.push(format!("crates/{c}: a tier-3 crate with no crate root"));
        }
        for root in roots {
            let text =
                std::fs::read_to_string(&root).map_err(|e| format!("{}: {e}", root.display()))?;
            if !text.lines().any(|l| l.trim() == "#![forbid(unsafe_code)]") {
                errors.push(format!(
                    "{}: a tier-3 crate must say #![forbid(unsafe_code)]",
                    root.display()
                ));
            }
        }
    }
    let mut dirs: Vec<String> = crate::util::read_crate_dirs(std::path::Path::new("."))
        .map_err(|e| format!("crates: {e}"))?
        .flatten()
        .filter(|e| e.path().join("Cargo.toml").exists())
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .collect();
    dirs.sort();
    let names: Vec<&str> = dirs.iter().map(|s| s.as_str()).collect();
    for (c, n) in unlisted(&names) {
        errors.push(if n == 0 {
            format!(
                "crates/{c}: on no list of xtask/src/unsafe_report.rs: a crate without unsafe code goes on FORBID with #![forbid(unsafe_code)] (spec 003 FR1)"
            )
        } else {
            format!("crates/{c}: on {n} lists of xtask/src/unsafe_report.rs (one only)")
        });
    }
    for c in GLUE {
        let mut files = Vec::new();
        rust_files(
            &crate::util::crate_dir(std::path::Path::new("."), c).join("src"),
            &mut files,
        );
        for f in files {
            let text = std::fs::read_to_string(&f).map_err(|e| format!("{}: {e}", f.display()))?;
            for (l, why) in glue_violations(&text) {
                errors.push(format!(
                    "{}:{l}: {why} (glue files hold lean-obj macro invocations only)",
                    f.display()
                ));
            }
        }
    }
    // spec 003 FR11: ported code catches Lean exceptions only through Lean's combinators.
    errors.extend(crate::catch_check::check(Path::new("."))?);
    if errors.is_empty() {
        println!("unsafe-report --check: OK");
        Ok(())
    } else {
        Err(errors.join("\n"))
    }
}

pub fn run(args: &[String]) -> Result<(), String> {
    if args.iter().any(|a| a == "--check") {
        return check_tier1();
    }
    let files_flag = args.iter().any(|a| a == "--files");
    let json = args.iter().any(|a| a == "--json");
    let named: Vec<&str> = args
        .iter()
        .filter(|a| !a.starts_with("--"))
        .map(|s| s.as_str())
        .collect();
    let crates: Vec<&str> = if named.is_empty() {
        PORTING_CRATES.to_vec()
    } else {
        named
    };
    let mut per: BTreeMap<String, BTreeMap<&'static str, Counts>> = BTreeMap::new();
    let mut per_file: Vec<(String, Counts)> = Vec::new();
    for c in &crates {
        let mut files = Vec::new();
        rust_files(
            &crate::util::crate_dir(std::path::Path::new("."), c).join("src"),
            &mut files,
        );
        files.sort();
        for f in files {
            let text = std::fs::read_to_string(&f).map_err(|e| format!("{}: {e}", f.display()))?;
            let counts = scan_file(&text);
            if counts.blocks + counts.unsafe_fns == 0 {
                continue;
            }
            per.entry(c.to_string())
                .or_default()
                .entry(part(&f))
                .or_default()
                .add(&counts);
            per_file.push((f.display().to_string(), counts));
        }
    }
    if json {
        let v: serde_json::Map<String, serde_json::Value> = per
            .iter()
            .map(|(c, parts)| {
                let ps: serde_json::Map<String, serde_json::Value> = parts
                    .iter()
                    .map(|(p, n)| {
                        (p.to_string(), serde_json::json!({"blocks": n.blocks, "unsafe_fns": n.unsafe_fns, "kinds": n.kinds}))
                    })
                    .collect();
                (c.clone(), serde_json::Value::Object(ps))
            })
            .collect();
        println!(
            "{}",
            serde_json::to_string_pretty(&v).map_err(|e| e.to_string())?
        );
        return Ok(());
    }
    let mut total = Counts::default();
    println!("| crate | part | unsafe blocks | unsafe fn | by kind (blocks) |");
    println!("|---|---|---|---|---|");
    for (c, parts) in &per {
        for (p, n) in parts {
            let mut kinds: Vec<(&String, &usize)> = n.kinds.iter().collect();
            kinds.sort_by(|a, b| b.1.cmp(a.1));
            let ks: Vec<String> = kinds.iter().map(|(k, v)| format!("{k} {v}")).collect();
            println!(
                "| {c} | {p} | {} | {} | {} |",
                n.blocks,
                n.unsafe_fns,
                ks.join(", ")
            );
            if *p == "ported" {
                total.add(n);
            }
        }
    }
    let mut kinds: Vec<(&String, &usize)> = total.kinds.iter().collect();
    kinds.sort_by(|a, b| b.1.cmp(a.1));
    let ks: Vec<String> = kinds.iter().map(|(k, v)| format!("{k} {v}")).collect();
    println!(
        "| all | ported | {} | {} | {} |",
        total.blocks,
        total.unsafe_fns,
        ks.join(", ")
    );
    if files_flag {
        per_file.sort_by(|a, b| b.1.blocks.cmp(&a.1.blocks));
        println!();
        for (f, n) in per_file {
            println!("{:5} {:4} {f}", n.blocks, n.unsafe_fns);
        }
    }
    Ok(())
}

/// The lines of a glue file that are not lean-obj macro invocations (or comments, attributes and
/// `pub mod` lines): (line, why).
fn glue_violations(text: &str) -> Vec<(usize, &'static str)> {
    let mut out = Vec::new();
    let mut depth = 0usize;
    for (i, line) in text.lines().enumerate() {
        let t = line.trim();
        let code = t.split("//").next().unwrap_or("").trim();
        if depth == 0 {
            let ok = code.is_empty()
                || code.starts_with("#![")
                || (code.starts_with("pub mod ") && code.ends_with(';'))
                || code.starts_with("lean_obj::import!")
                || code.starts_with("lean_obj::global!")
                || code.starts_with("lean_obj::export!")
                || code.starts_with("lean_obj::trampoline!");
            if !ok {
                out.push((i + 1, "not a macro invocation"));
            }
        } else if code
            .split(|c: char| !c.is_alphanumeric() && c != '_')
            .any(|w| w == "unsafe")
        {
            out.push((i + 1, "unsafe inside a glue file"));
        }
        for c in code.chars() {
            match c {
                '{' => depth += 1,
                '}' => depth = depth.saturating_sub(1),
                _ => {}
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::{crate_roots, glue_violations, unlisted};

    /// spec 003 FR1: every crate is on exactly one list, so a new crate cannot skip the forbid
    /// check.
    #[test]
    fn every_crate_is_on_one_list() {
        assert!(unlisted(&["lean-obj", "slean-lean", "lean-glue", "slean-olean-abi"]).is_empty());
        assert_eq!(unlisted(&["slean-new-crate"]), [("slean-new-crate", 0)]);
    }

    /// spec 003 FR1: a tier-3 crate's binaries are checked too, unless their `main.rs` is a module
    /// (`autobins = false`).
    #[test]
    fn crate_roots_include_binaries() {
        let dir = std::env::temp_dir().join(format!("unsafe-report-roots-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("src/bin")).unwrap();
        for f in [
            "src/lib.rs",
            "src/main.rs",
            "src/bin/tool.rs",
            "src/other.rs",
        ] {
            std::fs::write(dir.join(f), "").unwrap();
        }
        std::fs::write(
            dir.join("Cargo.toml"),
            "[package]\nname = \"x\"\n\n[[bin]]\nname = \"y\"\npath = \"src/other.rs\"\n",
        )
        .unwrap();
        let rel = |v: Vec<std::path::PathBuf>| {
            v.iter()
                .map(|p| p.strip_prefix(&dir).unwrap().to_string_lossy().into_owned())
                .collect::<Vec<_>>()
        };
        assert_eq!(
            rel(crate_roots(&dir)),
            [
                "src/lib.rs",
                "src/main.rs",
                "src/bin/tool.rs",
                "src/other.rs"
            ]
        );
        std::fs::write(
            dir.join("Cargo.toml"),
            "[package]\nname = \"x\"\nautobins = false\n",
        )
        .unwrap();
        assert_eq!(rel(crate_roots(&dir)), ["src/lib.rs"]);
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 003: glue files hold lean-obj macro invocations only.
    #[test]
    fn glue_files_hold_macro_invocations_only() {
        let ok = "// generated\n//! doc\n\nlean_obj::import! {\n    /// d\n    pub fn f(a: lean_obj::Obj) -> lean_obj::Obj = \"l_f\";\n}\n";
        assert!(glue_violations(ok).is_empty());
        let bad = "pub fn g() {}\nlean_obj::global! {\n    unsafe { x }\n}\n";
        assert_eq!(
            glue_violations(bad).iter().map(|v| v.0).collect::<Vec<_>>(),
            [1, 3]
        );
    }
}
