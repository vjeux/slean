//! `cargo xtask one-answer` (spec 006 FR18): each question has one answer, each algorithm one function, and each
//! library a reason.
//!
//! slean told in 13 ways whether a file was still the same, looked for a module in 5, and worked out a greatest
//! common divisor in 7. Each was written by somebody who didn't know of the others, and where two of them
//! differed a proof of `False` went through, or a build took a hundred times as long. So a push is refused where
//! it adds another one:
//!
//! 1. **What answers a question is read in one place.** A second answer needs what the first one goes by: a
//!    variable of the environment, a file's times, a call of the system. [`QUESTIONS`] names it for each question,
//!    and its owner's files alone may contain it. The other places there are today are in [`LIST`], with how many
//!    each file has. These numbers only fall ([`risen`]), and the list is empty in the end.
//! 2. **A new function isn't one that's there already** ([`again`]): it doesn't stand for a declaration of Lean's
//!    that another file's function stands for, and hasn't the name of one whose body says much the same. The same
//!    for a new type. It asks about what the pushed commits add. Where there have to be two, a line of a commit's
//!    message says so: `Two-Copies: <name>: <why, and which test holds them together>`.
//! 3. **A library that slean uses has a line in [`LIBRARIES`]:** what it decides for us, and what says that the
//!    answer is right.
//!
//! What Linux has and macOS or Windows hasn't (FR20) is one of the questions, by the conditions in the code
//! ([`crate::systems`]).
//!
//! It reads code: comments don't count, nor do tests, and a name is followed through `use`. What it can't find is
//! the same thing under another name and in other words; a reader has to.

use proc_macro2::{Delimiter, TokenStream, TokenTree};
use quote::ToTokens as _;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::Path;
use syn::spanned::Spanned as _;
use syn::visit::Visit;

pub const USAGE: &str =
    "  one-answer [--since COMMIT] [--lower] [--start QUESTION] [--start-branch]
      Refuses a second answer to a question, a second function for one algorithm and a library
      without a reason (spec 006 FR18): what a question's owner alone may contain is found
      elsewhere, more often than specs/006-project-rules/one-answer.tsv says, or less often; a
      library has no line in specs/006-project-rules/libraries.tsv. The question `systems` is what
      Linux has and macOS or Windows hasn't (FR20). --since asks also whether
      that list has grown since COMMIT, and whether the functions and types added after it are
      there already (every push does).
      --lower takes from the list what's gone. --start writes today's places of a question that
      has none in the list yet (`all`: into an empty list). --start-branch, once on the branch of
      another version of Lean: a list of its own, one-answer.<minor>.tsv, of what it has beyond
      that one, which stays main's there; --start after a merge puts a question into it that main
      has begun since.
";

/// The places that still answer a question beside its owner: `question`, file, how many.
const LIST: &str = "specs/006-project-rules/one-answer.tsv";

/// What the branch for another version of Lean has beyond [`LIST`], which is `main`'s there too and stays as it is: the
/// rules of its own version. `main` has no such file ([`one_list`]).
fn list_of_the_branch() -> String {
    let minor = slean_base::lean_release::MINOR;
    format!("specs/006-project-rules/one-answer.{minor}.tsv")
}

/// What each library decides: the library, its crates, its features, what it decides, what says that it's right.
const LIBRARIES: &str = "specs/006-project-rules/libraries.tsv";

/// How a line of a commit's message says that there have to be two.
const TWO: &str = "Two-Copies:";

/// What only a question's owner may contain.
enum Word {
    /// This path of the library's, or what lies in it, however it's imported.
    Path(&'static str),
    /// The library's trait of this path, given to a type: `impl Hasher for X`.
    Impl(&'static str),
    /// A method or a field of this name.
    Dot(&'static str),
    /// A method of this name, called with nothing: a field of it may be anything.
    Call(&'static str),
    /// A string that is this.
    Is(&'static str),
    /// A string that begins so.
    Starts(&'static str),
    /// A string that ends so.
    Ends(&'static str),
    /// This number, however it's written.
    Number(u128),
    /// This method, given a dot: `split('.')`.
    AtDot(&'static str),
    /// A string that is this, as a file's ending: `with_extension("x")`, `p.extension()… == "x"`, `ext: "x"`.
    Ending(&'static str),
    /// A number of Lean's that's read as a machine word, and is this where it doesn't fit one ([`instead`]): there, or by a
    /// function that does nothing else ([`Reader`]).
    Else(Instead),
}

/// What a number of Lean's that doesn't fit a machine word is taken for.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Instead {
    /// The largest word, or another end: `n.to_u64().unwrap_or(u64::MAX)`, `n.to_small().map_or(bytes.len(), f)`.
    Largest,
    /// 0: `n.to_u64().unwrap_or(0)`, `n.to_small().unwrap_or_default()`.
    Zero,
    /// Nothing, the process ends: `n.to_u64().expect("…")`.
    End,
}

struct Question {
    /// Its name in [`LIST`].
    name: &'static str,
    asks: &'static str,
    /// The files and directories that answer it. None yet: every place is in the list.
    owner: &'static [&'static str],
    words: &'static [Word],
}

/// The question whose places are the lines of `global-state.tsv` that say what a process has for all its runs ([`kept`]).
const KEPT: &str = "kept";

/// The question whose places are what isn't on Linux, macOS and Windows alike ([`crate::systems`], FR20).
const SYSTEMS: &str = "systems";

use Word::{AtDot, Call, Dot, Else, Ending, Ends, Impl, Is, Number, Path as In, Starts};

const QUESTIONS: &[Question] = &[
    Question {
        name: "systems",
        asks: "what does Linux have here that macOS or Windows hasn't?",
        owner: &["engines/slean-os"],
        words: &[],
    },
    Question {
        name: "same-file",
        asks: "is this still the same file?",
        // (slean-os makes the call by which Windows says it.)
        owner: &[
            "engines/slean-base/src/file.rs",
            "engines/slean-os/src/files.rs",
        ],
        words: &[
            Call("dev"),
            Call("ino"),
            Call("mtime"),
            Call("mtime_nsec"),
            Call("ctime"),
            Call("ctime_nsec"),
            Call("modified"),
            Call("created"),
            Call("creation_time"),
            Call("last_write_time"),
            Call("file_index"),
            Call("volume_serial_number"),
            Dot("st_ino"),
            Dot("st_mtime"),
            Dot("st_mtime_nsec"),
            Dot("st_ctime"),
            Dot("st_ctime_nsec"),
            Dot("nFileIndexHigh"),
            Dot("dwVolumeSerialNumber"),
            Dot("ChangeTime"),
        ],
    },
    Question {
        name: "toolchain",
        asks: "where is Lean's toolchain?",
        // The one value; the ports of Lean's and Lake's own functions, which answer as those do; and a client that
        // takes the variable from the server it starts.
        owner: &[
            "engines/slean-base/src/toolchain.rs",
            "ports/slean-lean/src/data/util/misc.rs",
            "ports/slean-lean/src/data/util/path.rs",
            "ports/slean-lean/src/server/server/watchdog.rs",
            "ports/slean-lake/src/config/env.rs",
            "ports/slean-lake/src/config/install_path.rs",
        ],
        words: &[
            In("slean_base::env::LEAN_SYSROOT"),
            Is("LEAN_SYSROOT"),
            Is("LAKE_OVERRIDE_LEAN"),
            Is("--print-prefix"),
        ],
    },
    Question {
        name: "package-files",
        asks: "where does a package keep what it builds?",
        owner: &["engines/slean-base/src/layout.rs"],
        words: &[Is(".lake"), Starts(".lake/"), Starts("/.lake/")],
    },
    Question {
        name: "module-files",
        asks: "which files does a module have?",
        owner: &["engines/slean-base/src/part.rs"],
        words: &[
            Ends(".olean"),
            Ends(".olean.server"),
            Ends(".olean.private"),
            Ends(".ilean"),
            Ends(".ir.sig"),
            Is(".ir"),
            Ends("}.ir"),
            Ends(".slean"),
            Is("olean.server"),
            Is("olean.private"),
            Is("ir.sig"),
            Ending("olean"),
            Ending("ilean"),
            Ending("ir"),
            Ending("slean"),
        ],
    },
    Question {
        name: "lake-record",
        asks: "what does Lake's record of a file say?",
        // The reader and writer of traces and hashes; the one that asks when a record was made; and the one that gives
        // Lean code the hash file that it asks for.
        owner: &[
            "ports/slean-lake/src/build/common.rs",
            "ports/slean-lake/src/build/trace.rs",
            "ports/slean-lean/src/env/native_slean.rs",
        ],
        words: &[
            In("slean_pack::lake_traces::get"),
            In("slean_pack::lake_traces::get_now"),
            In("slean_pack::lake_traces::trace_of"),
        ],
    },
    Question {
        name: "whole-file",
        asks: "is this file written whole?",
        owner: &[
            "engines/slean-base/src/replace.rs",
            "engines/slean-os/src/files.rs",
        ],
        words: &[In("std::fs::rename"), In("slean_os::files::rename")],
    },
    Question {
        name: "content-hash",
        asks: "what stands for this content?",
        owner: &["engines/slean-base/src/hash"],
        words: &[
            In("std::hash::DefaultHasher"),
            In("std::collections::hash_map::DefaultHasher"),
            In("blake3::hash"),
            Number(0xcbf2_9ce4_8422_2325),
            Number(0x100_0000_01b3),
        ],
    },
    Question {
        name: "table-hash",
        asks: "what does a table in memory go by?",
        owner: &["engines/slean-base/src/hash"],
        words: &[Impl("std::hash::Hasher")],
    },
    Question {
        name: "memory",
        asks: "how much memory is there?",
        owner: &["engines/slean-os", "engines/slean-base/src/mem.rs"],
        words: &[
            Starts("/proc/meminfo"),
            Starts("/proc/self/stat"),
            Starts("/proc/self/smaps"),
            Starts("/sys/fs/cgroup"),
            In("libc::sysinfo"),
            In("libc::host_statistics64"),
        ],
    },
    // What a build does at once, holds and keeps has one design (FR19), not a number here and a table there. (vjeux, Dec 27: "please stop adding these
    // hacks".) Until each of these has its owner, the list says where it's done today, and that only becomes less. What it can't count is a bare
    // number (there are over a thousand constants): whether one of them is a limit is the reader's to see.
    Question {
        name: "thread",
        asks: "who starts a thread?",
        // (the files that do it for all others are counted, too: what's new in them is new for all)
        owner: &[],
        words: &[
            In("std::thread::spawn"),
            In("std::thread::scope"),
            In("std::thread::Builder"),
            In("slean_base::thread::spawn"),
            In("slean_base::thread::scope"),
            In("slean_base::thread::Builder"),
            In("crate::thread::spawn"),
            In("crate::thread::scope"),
            In("crate::thread::Builder"),
            In("slean_base::sync::scope"),
            In("crate::sync::scope"),
            In("slean_rt_core::init::spawn"),
            In("slean_rt_core::init::spawn_for_a_task_of"),
            In("crate::init::spawn"),
            In("crate::init::spawn_for_a_task_of"),
            In("libc::pthread_create"),
        ],
    },
    Question {
        name: "process",
        asks: "who starts a process?",
        // (what the system has for it where this process's limit isn't the one that a program is to have: spec 031 FR149)
        owner: &["engines/slean-os/src/start.rs"],
        words: &[
            In("std::process::Command::new"),
            In("libc::fork"),
            In("libc::posix_spawn"),
            In("libc::execve"),
            In("libc::execvp"),
            In("libc::execvpe"),
            In("libc::clone"),
            In("nix::unistd::fork"),
            In("nix::unistd::execve"),
        ],
    },
    Question {
        name: "at-once",
        asks: "how much may be done or held at once?",
        owner: &[],
        words: &[
            In("std::thread::available_parallelism"),
            In("slean_base::mem::available"),
            In("slean_base::mem::total"),
            In("slean_base::mem::held"),
            In("slean_base::mem::held_by"),
            In("slean_base::mem::few_mappings_left"),
            In("slean_base::mem::most_mappings"),
            In("crate::mem::available"),
            In("crate::mem::total"),
            In("crate::mem::held"),
            In("crate::mem::held_by"),
            In("crate::mem::few_mappings_left"),
            In("crate::mem::most_mappings"),
            In("slean_base::concurrency::machine_processors"),
            In("slean_base::concurrency::processors"),
            In("slean_base::concurrency::budget"),
            In("slean_base::concurrency::set_budget"),
            In("slean_base::concurrency::keep_to"),
            In("slean_base::concurrency::idle"),
            In("crate::concurrency::machine_processors"),
            In("crate::concurrency::processors"),
            In("crate::concurrency::budget"),
            In("crate::concurrency::set_budget"),
            In("crate::concurrency::keep_to"),
            In("crate::concurrency::idle"),
            In("slean_base::concurrency::acquire_for_work"),
            In("slean_base::concurrency::acquire_worker"),
            In("slean_base::concurrency::share"),
            In("slean_base::concurrency::par_map_with_mem"),
            In("slean_base::concurrency::par_map_init_with_mem"),
            In("slean_base::concurrency::spread_with_mem"),
            In("slean_base::concurrency::par_for_with_mem"),
            In("slean_base::concurrency::spread_on"),
            In("crate::concurrency::acquire_for_work"),
            In("crate::concurrency::acquire_worker"),
            In("crate::concurrency::share"),
            In("crate::concurrency::par_map_with_mem"),
            In("crate::concurrency::par_map_init_with_mem"),
            In("crate::concurrency::spread_with_mem"),
            In("crate::concurrency::par_for_with_mem"),
            In("crate::concurrency::spread_on"),
            In("slean_os::memory"),
            In("slean_os::held"),
            In("slean_os::mappings"),
            In("slean_os::threads_and_most_mappings"),
            In("slean_os::processors_online"),
            In("libc::mallopt"),
            In("libc::malloc_trim"),
            In("libc::madvise"),
            In("libc::mremap"),
        ],
    },
    Question {
        name: "map",
        asks: "who maps a file or memory of its own, or opens a file that a build wrote?",
        owner: &[],
        words: &[
            In("memmap2"),
            In("libc::mmap"),
            In("libc::mmap64"),
            In("nix::sys::mman::mmap"),
            In("slean_olean::file::open"),
            In("slean_olean::file::read_whole_at"),
        ],
    },
    Question {
        name: "tuning",
        asks: "which number can be set from outside?",
        owner: &[],
        words: &[
            In("slean_base::tune"),
            In("slean_base::env::tune"),
            In("slean_base::env::tune_in"),
            In("crate::tune"),
            In("crate::env::tune"),
        ],
    },
    Question {
        name: "timed-wait",
        asks: "who waits for a time, and not to be told?",
        owner: &[],
        words: &[
            In("std::thread::sleep"),
            In("std::thread::park_timeout"),
            In("libc::nanosleep"),
            Dot("wait_timeout"),
            Dot("wait_timeout_while"),
            Dot("wait_timeout_ms"),
            Dot("recv_timeout"),
            Dot("recv_deadline"),
            In("std::thread::yield_now"),
            In("std::hint::spin_loop"),
            In("core::hint::spin_loop"),
            In("libc::poll"),
            In("libc::epoll_wait"),
            In("libc::sched_yield"),
        ],
    },
    // (its places are lines of another list, [`kept`])
    Question {
        name: "kept",
        asks: "what does a process keep for all its work?",
        owner: &[],
        words: &[],
    },
    Question {
        name: "stack",
        asks: "how much stack is left?",
        owner: &["engines/slean-os", "engines/slean-base/src/stack.rs"],
        words: &[
            In("libc::pthread_getattr_np"),
            In("libc::pthread_get_stackaddr_np"),
            In("libc::pthread_get_stacksize_np"),
        ],
    },
    Question {
        name: "process-end",
        asks: "how does the process end?",
        owner: &["engines/slean-rt-core/src/ending.rs"],
        words: &[
            In("std::process::exit"),
            In("libc::exit"),
            In("libc::_exit"),
        ],
    },
    Question {
        name: "environment",
        asks: "what does the environment say?",
        owner: &["engines/slean-base/src/env.rs", "engines/slean-os"],
        words: &[
            In("std::env::var"),
            In("std::env::var_os"),
            In("std::env::vars"),
            In("std::env::vars_os"),
            In("std::env::temp_dir"),
            In("libc::getenv"),
        ],
    },
    Question {
        name: "caches",
        asks: "what does slean keep for its user, and where?",
        owner: &["engines/slean-base/src/cache.rs"],
        words: &[
            In("slean_base::env::XDG_CACHE_HOME"),
            In("crate::env::XDG_CACHE_HOME"),
        ],
    },
    Question {
        name: "abort",
        asks: "how does a process end that can't go on?",
        // (Rust's own `abort` tells nobody on Windows: spec 044 FR40)
        owner: &["engines/slean-os/src/lib.rs"],
        words: &[In("std::process::abort")],
    },
    Question {
        name: "environment-change",
        asks: "who changes the environment?",
        owner: &["engines/slean-rt-core/src/uv/sys.rs"],
        words: &[
            In("std::env::set_var"),
            In("std::env::remove_var"),
            In("libc::setenv"),
            In("libc::unsetenv"),
            In("libc::putenv"),
        ],
    },
    Question {
        name: "system-error",
        asks: "what does the system say of this error?",
        owner: &[
            "engines/slean-base/src/os_error.rs",
            "engines/slean-rt-core/src/io.rs",
            "engines/slean-os/src/objects.rs",
        ],
        words: &[
            In("libc::strerror"),
            In("libc::strerror_r"),
            In("libc::dlerror"),
            In("dlerror"),
        ],
    },
    Question {
        name: "machine-code",
        asks: "where is this function's machine code?",
        owner: &["engines/slean-os/src/objects.rs"],
        words: &[
            In("libc::dlsym"),
            In("libc::dlopen"),
            In("dlsym"),
            In("dlopen"),
        ],
    },
    Question {
        name: "closed-term",
        asks: "is this constant a closed term of the compiler's?",
        // (the first has the names of all that the compiler makes, spec 015 FR92)
        owner: &[
            "engines/slean-base/src/compilers_names.rs",
            "ports/slean-lean/src/compiler",
        ],
        words: &[Starts("_closed")],
    },
    Question {
        name: "name-of-text",
        asks: "which name is this text?",
        owner: &["engines/slean-base/src/names.rs"],
        words: &[
            AtDot("split"),
            AtDot("rsplit"),
            AtDot("splitn"),
            AtDot("rsplitn"),
            AtDot("split_once"),
            AtDot("rsplit_once"),
            AtDot("join"),
        ],
    },
    Question {
        name: "name-in-cpp",
        asks: "what does Lean's C++ code print for this name?",
        owner: &["engines/slean-base/src/names.rs"],
        // (only there an empty part is seen where nothing else is quoted)
        words: &[Is("«»")],
    },
    Question {
        name: "symbol",
        asks: "which symbol does this name have in C?",
        owner: &["engines/slean-base/src/symbol.rs"],
        words: &[
            Is("_00"),
            Is("___boxed"),
            Ends("}___boxed"),
            Is("_00__boxed"),
            Is("lp_"),
            Starts("lp_{"),
            Starts("initialize_{"),
            Starts("runtime_initialize_{"),
            Starts("meta_initialize_{"),
            Ends("initialize_{}"),
        ],
    },
    Question {
        name: "json",
        asks: "what does this JSON say?",
        // (`serde_json` where slean alone reads what it writes, and in `leantar`, whose stock is Rust with it)
        owner: &[
            "engines/slean-base/src/json.rs",
            "engines/slean-driver/src/lake_worker.rs",
            "engines/slean-driver/src/check.rs",
            "engines/slean-install",
            "engines/slean-olean/src/leantar",
            "engines/slean-pack/src/cdn/mod.rs",
            "ports/slean-lake/src/build/lake_workers.rs",
        ],
        words: &[In("serde_json")],
    },
    Question {
        name: "numbers",
        asks: "what do these big numbers make?",
        owner: &[],
        words: &[In("num_bigint"), In("num_integer"), In("num_traits")],
    },
    Question {
        name: "utf16-column",
        asks: "which column is this for the editor?",
        owner: &["engines/slean-base/src/utf16.rs"],
        words: &[Dot("encode_utf16"), Dot("len_utf16")],
    },
    Question {
        name: "grind-goal",
        asks: "which terms does `grind`'s goal have, and what is known of them?",
        // The flat store. The fields of Lean's goal are made from it where Lean's code reads them.
        owner: &[
            "ports/slean-meta-arena/src/grind/egraph.rs",
            "ports/slean-lean/src/grind/egraph_store.rs",
            "ports/slean-lean/src/grind/goal_check.rs",
            "ports/slean-lean/src/grind/goal_fields.rs",
            "ports/slean-lean/src/grind/goal_types.rs",
        ],
        words: &[
            Dot("enode_map"),
            Dot("congr_table"),
            Dot("app_map"),
            Dot("indices_found"),
            Dot("pre_instances"),
        ],
    },
    Question {
        name: "find-module",
        asks: "where is this module?",
        owner: &["engines/slean-pack/src/held.rs"],
        // Which of its files is the module, and which packs a directory has.
        words: &[
            In("slean_pack::held::own_by"),
            In("slean_pack::held::packages"),
            In("slean_pack::index::Index::modules"),
        ],
    },
    Question {
        name: "open-pack",
        asks: "which pack is in this file?",
        owner: &["engines/slean-pack/src"],
        words: &[
            In("slean_pack::raw::Pack::of_bytes"),
            In("slean_pack::format::MAGIC"),
        ],
    },
    Question {
        name: "job",
        asks: "what is a file of one of Lake's jobs made of?",
        // The values that say it; what builds a file unless it's up to date, for them and for a lakefile's targets; and
        // the same for code that Lean's compiler specialized.
        owner: &[
            "ports/slean-lake/src/build/inputs.rs",
            "ports/slean-lake/src/build/common.rs",
            "ports/slean-lake/src/build/red_args.rs",
        ],
        words: &[
            In("crate::build::common::build_unless_in"),
            In("crate::build::common::build_file_prime_in"),
            In("crate::build::common::build_artifact_in"),
            In("crate::build::common::build_file_artifact_in"),
            In("crate::build::common::build_unless_up_to_date"),
            In("crate::build::common::build_unless_up_to_date_q"),
            In("crate::build::common::build_file_unless_up_to_date_prime"),
            In("crate::build::common::build_artifact_unless_up_to_date"),
        ],
    },
    Question {
        name: "option-default",
        asks: "what is an option worth where nothing sets it?",
        owner: &["ports/slean-lean/src/data/data/options.rs"],
        words: &[
            In("crate::data::data::options::get_bool_q"),
            In("slean_lean::data::data::options::get_bool_q"),
            In("crate::data::data::options::find_q"),
            In("slean_lean::data::data::options::find_q"),
        ],
    },
    Question {
        name: "c-function",
        asks: "what does this function of `lean.h` do?",
        // What it does to counts, whether machine code runs in its place, what is known of its result: each of the seven
        // tables there were named some of these.
        owner: &["engines/slean-ir/src/c_fn.rs"],
        words: &[
            Is("lean_nat_dec_eq"),
            Is("lean_nat_dec_lt"),
            Is("lean_int_dec_lt"),
            Is("lean_array_fget"),
            Is("lean_array_get_borrowed"),
            Is("lean_string_dec_eq"),
            Is("lean_byte_array_size"),
            Is("lean_uint8_"),
            Is("lean_uint8_add"),
            Is("lean_float_"),
            Is("lean_float_add"),
        ],
    },
    Question {
        name: "processor",
        asks: "which processor is this code for?",
        owner: &["engines/slean-ir/src/jit/mod.rs"],
        words: &[In("cranelift_native")],
    },
    Question {
        name: "kernel-words",
        asks: "what does Lean say of a declaration that its kernel refuses?",
        // `Kernel.Exception.toMessageData`. The kernel gives back what went wrong and words only what has no kind of its
        // own.
        owner: &["ports/slean-lean/src/data/vocab/message_format.rs"],
        words: &[
            Starts("(kernel) "),
            Starts("constant has already been declared"),
            Starts("declaration has free variables"),
            Starts("declaration has metavariables"),
            Starts("declaration type mismatch"),
            Starts("let-declaration type mismatch"),
            Starts("type of theorem '"),
        ],
    },
    Question {
        name: "recursion-depth",
        asks: "may Lean's code recurse once more?",
        // `withIncRecDepth`, whatever monad it is: who sets the depth. Twelve places did, four of them cut to 64 bits.
        // `CommandElabM` and the macros have contexts of their own.
        owner: &[
            "ports/slean-lean/src/core/rt/core_m.rs",
            "ports/slean-lean/src/elab/command.rs",
            "ports/slean-init/src/core_data/init/meta/defs.rs",
        ],
        words: &[Dot("with_curr_rec_depth")],
    },
    // spec 002 FR35. A number that's only compared with counts of what is in memory is a `Cut`, whose type can do nothing
    // else. Any other is taken whole, or has a branch of its own where it doesn't fit. In three questions, so that a place
    // can't go from one kind to another unseen.
    Question {
        name: "number-cut",
        asks: "which word stands for a number of Lean's that's past every count?",
        owner: &["engines/lean-obj/src/num.rs"],
        words: &[
            Else(Instead::Largest),
            Call("saturating_usize"),
            Call("saturating_u64"),
            Call("saturating_u32"),
        ],
    },
    Question {
        name: "number-zero",
        asks: "may a number of Lean's that's too large be 0?",
        owner: &["engines/lean-obj/src/num.rs"],
        words: &[Else(Instead::Zero)],
    },
    Question {
        name: "number-end",
        asks: "may the process end at a number of Lean's that's too large?",
        owner: &["engines/lean-obj/src/num.rs"],
        words: &[Else(Instead::End)],
    },
];

/// The reads of a number of Lean's that give a word if it fits one.
const READS: &[&str] = &[
    "to_u64", "to_u32", "to_usize", "to_i64", "to_small", "unbox",
];

/// What compares slean with stock Lean or measures it: a second way is its job.
const TOOLS: &[&str] = &["slean-oracle", "slean-test-env", "slean-fuzz"];

/// What runs while slean is built, in rustc or beside it, and not in slean.
const BUILD: &[&str] = &["lean-abi", "lean-obj-macros"];

/// Whether the check reads the file at `path`, from the repository's root: a crate's own code, but for what's
/// generated.
fn reads(path: &str) -> bool {
    let mut parts = path.split('/');
    let root = parts.next().unwrap_or("");
    let krate = parts.next().unwrap_or("");
    crate::util::CRATE_ROOTS.contains(&root)
        && path.ends_with(".rs")
        && !TOOLS.contains(&krate)
        && !BUILD.contains(&krate)
        && !parts.any(|p| {
            matches!(
                p,
                "tests"
                    | "benches"
                    | "examples"
                    | "gen"
                    | "gen_init"
                    | "gen_pp"
                    | "tests.rs"
                    | "build.rs"
                    | "build_support"
            )
        })
}

pub fn run(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let root = crate::util::repo_root();
    let (mut since, mut lower, mut start, mut branch) = (None, false, None, false);
    while let Some(a) = args.next() {
        match a.as_str() {
            "--since" => since = Some(args.next().ok_or("--since: a commit")?),
            "--lower" => lower = true,
            "--start" => start = Some(args.next().ok_or("--start: a question")?),
            "--start-branch" => branch = true,
            _ => return Err(format!("one-answer: unknown argument {a}\n{USAGE}")),
        }
    }
    let tree = Tree::read(&root)?;
    if branch {
        start_branch(&root, &tree)?;
    } else if lower || start.is_some() {
        write_list(&root, &tree, start.as_deref())?;
    }
    println!("one-answer: {}", check(&root, &tree, since.as_deref())?);
    Ok(())
}

/// What every push asks: the whole tree, and what its commits since `base` add.
pub fn pre_push(root: &Path, base: &str) -> Result<(), String> {
    check(root, &Tree::read(root)?, Some(base)).map(|_| ())
}

/// All of it, so that one run says all there is to do.
fn check(root: &Path, tree: &Tree, since: Option<&str>) -> Result<String, String> {
    let mut asked = vec![check_tree(root, tree)];
    if let Some(base) = since {
        let base = crate::release::git(root, &["merge-base", base, "HEAD"])?;
        asked.push(check_lists(root, base.trim()));
        asked.push(check_added(root, tree, base.trim()));
    }
    let wrong: Vec<&str> = asked
        .iter()
        .filter_map(|a| a.as_ref().err())
        .map(|e| e.as_str())
        .collect();
    match wrong.is_empty() {
        false => Err(wrong.join("\n")),
        true => Ok(asked.into_iter().flatten().collect::<Vec<_>>().join("; ")),
    }
}

/// The files that the check reads, with their text; and the list of the program's globals.
struct Tree(Vec<(String, String)>, String);

impl Tree {
    fn read(root: &Path) -> Result<Tree, String> {
        let mut paths = Vec::new();
        crate::util::walk_crates(root, &mut paths);
        let mut files = Vec::new();
        for p in paths {
            let rel = p.strip_prefix(root).unwrap_or(&p);
            let rel = rel.to_string_lossy().replace('\\', "/");
            if reads(&rel) {
                let text = std::fs::read_to_string(&p).map_err(|e| format!("{rel}: {e}"))?;
                files.push((rel, text));
            }
        }
        files.sort();
        let list = crate::global_state::GLOBALS_TSV;
        let globals = std::fs::read_to_string(root.join(list)).unwrap_or_default();
        Ok(Tree(files, globals))
    }

    /// What `f` makes of each file, in the files' order.
    fn map<T: Send>(&self, f: impl Fn(&str, &str) -> T + Sync) -> Vec<T> {
        use rayon::prelude::*;
        self.0.par_iter().map(|(p, t)| f(p, t)).collect()
    }
}

// ── 1. What answers a question is read in one place ──

/// A question's words that a file contains: the question, the line, and the word as it stands there.
type Found = (usize, usize, String);

type Listed = BTreeMap<(String, String), usize>;

/// What stays for as long as the process does, whichever run made it: the locks, cells and tables that `global-state.tsv` says are the process's own
/// (spec 044 FR13), each a line there or nothing passes. Caches, pools and queues are among them, and what isn't one is as few as it is.
fn kept(list: &str) -> Vec<(usize, String)> {
    let is_one = |l: &str| {
        let mut parts = l.split('\t').skip(2);
        let (name, kind, class) = (parts.next()?, parts.next()?, parts.next()?);
        let holds = ["lock", "once", "lazy", "static"].contains(&kind);
        (holds && class == "process" && !l.starts_with('#')).then(|| name.to_string())
    };
    let lines = list.lines().enumerate();
    lines
        .filter_map(|(i, l)| Some((i + 1, is_one(l)?)))
        .collect()
}

/// Every place of [`QUESTIONS`]' words outside their owners, by question and file.
fn places(tree: &Tree) -> BTreeMap<(usize, &str), Vec<Found>> {
    let mut out: BTreeMap<(usize, &str), Vec<Found>> = BTreeMap::new();
    if let Some(q) = QUESTIONS.iter().position(|q| q.name == KEPT) {
        let found: Vec<Found> = kept(&tree.1)
            .into_iter()
            .map(|(l, name)| (q, l, name))
            .collect();
        if !found.is_empty() {
            out.insert((q, crate::global_state::GLOBALS_TSV), found);
        }
    }
    let readers = readers(tree);
    let systems = QUESTIONS.iter().position(|q| q.name == SYSTEMS);
    let unlike = |text: &str| -> Vec<Found> {
        let found = systems.map(|q| (q, crate::systems::unlike(text)));
        let found = found
            .into_iter()
            .flat_map(|(q, of)| of.into_iter().map(move |f| (q, f)));
        found.map(|(q, (line, what))| (q, line, what)).collect()
    };
    let found = tree.map(|file, text| [words_in(file, text, &readers), unlike(text)].concat());
    for ((file, _), found) in tree.0.iter().zip(found) {
        for f in found {
            let owned = |o: &&str| file == *o || file.starts_with(&format!("{o}/"));
            if !QUESTIONS[f.0].owner.iter().any(owned) {
                out.entry((f.0, file.as_str())).or_default().push(f);
            }
        }
    }
    out
}

fn read_list(root: &Path, list: &str) -> Result<Listed, String> {
    let text = std::fs::read_to_string(root.join(list)).map_err(|e| format!("{list}: {e}"))?;
    let mut out = Listed::new();
    for (i, l) in text.lines().enumerate() {
        if l.is_empty() || l.starts_with('#') {
            continue;
        }
        let f: Vec<&str> = l.split('\t').collect();
        let [question, file, n] = f[..] else {
            return Err(format!("{list}:{}: a question, a file and a number", i + 1));
        };
        if !QUESTIONS.iter().any(|q| q.name == question) {
            return Err(format!("{list}:{}: no question {question}", i + 1));
        }
        let n = n.parse().ok().filter(|n| *n > 0);
        let n = n.ok_or_else(|| format!("{list}:{}: how many?", i + 1))?;
        out.insert((question.to_string(), file.to_string()), n);
    }
    Ok(out)
}

/// `main`'s list and the branch's own, if this is a branch that has one.
struct Lists {
    main: Listed,
    branch: Option<Listed>,
}

/// Whether this is `main`, by the head of [`LIST`], which says on every branch which version of Lean `main` is for.
fn on_main(root: &Path) -> Result<bool, String> {
    use slean_base::lean_release::{MAJOR, MINOR};
    let list = std::fs::read_to_string(root.join(LIST)).map_err(|e| format!("{LIST}: {e}"))?;
    let main = format!("for Lean {MAJOR}.{MINOR}:");
    let mut head = list.lines().take_while(|l| l.starts_with('#'));
    Ok(head.any(|l| l.contains(&main)))
}

/// That `main` has no `second` list, which would hide new places, and that a branch has one.
fn one_list(root: &Path, second: bool) -> Result<(), String> {
    match (on_main(root)?, second) {
        (true, true) => Err(format!(
            "{LIST} is the only list on main: a place that's new here asks the question's owner instead"
        )),
        (false, false) => Err(format!(
            "{LIST} is main's, for another version of Lean by its head: on main, say there that it's for {}, and on the \
             branch of another version start a list with --start-branch",
            slean_base::lean_release::VERSION
        )),
        _ => Ok(()),
    }
}

impl Lists {
    fn read(root: &Path) -> Result<Lists, String> {
        let own = list_of_the_branch();
        let second = root.join(&own).is_file();
        one_list(root, second)?;
        let branch = second.then(|| read_list(root, &own));
        Ok(Lists {
            main: read_list(root, LIST)?,
            branch: branch.transpose()?,
        })
    }

    /// What `main` has of the question `name` in `file`, and what the branch has beyond that.
    fn of(&self, name: &str, file: &str) -> (usize, usize) {
        let key = (name.to_string(), file.to_string());
        let of = |l: &Listed| l.get(&key).copied().unwrap_or(0);
        (of(&self.main), self.branch.as_ref().map_or(0, of))
    }
}

/// The branch's own list, with what each file has beyond `main`'s and, where the list is there already, no more than it
/// says.
fn write_branch(
    root: &Path,
    tree: &Tree,
    lists: &Lists,
    start: Option<&str>,
) -> Result<(), String> {
    let mut text = format!(
        "# spec 006 FR18: what this branch, for Lean {}, has beyond one-answer.tsv, which is main's: the rules of its own\n\
         # version. A number only falls: `cargo xtask one-answer --lower` takes out what is gone.\n",
        slean_base::lean_release::VERSION
    );
    for ((q, file), found) in places(tree) {
        let name = QUESTIONS[q].name;
        let (main, had) = lists.of(name, file);
        let beyond = found.len().saturating_sub(main);
        let n = match lists.branch {
            Some(_) if start != Some(name) => beyond.min(had),
            _ => beyond,
        };
        if n > 0 {
            text.push_str(&format!("{name}\t{file}\t{n}\n"));
        }
    }
    let own = list_of_the_branch();
    std::fs::write(root.join(&own), text).map_err(|e| format!("{own}: {e}"))
}

fn start_branch(root: &Path, tree: &Tree) -> Result<(), String> {
    one_list(root, true)?;
    let own = list_of_the_branch();
    if root.join(&own).is_file() {
        return Err(format!(
            "--start-branch: {own} is there, whose numbers only fall"
        ));
    }
    let main = read_list(root, LIST)?;
    write_branch(root, tree, &Lists { main, branch: None }, None)
}

/// The list with what's gone taken out, and today's places of the question `start`, which has none there.
fn write_list(root: &Path, tree: &Tree, start: Option<&str>) -> Result<(), String> {
    let lists = Lists::read(root)?;
    // (on a branch, a question that `main` has begun since: what's beyond `main`'s list there)
    let listed = lists.branch.as_ref().unwrap_or(&lists.main);
    if let Some(s) = start {
        if s != "all" && !QUESTIONS.iter().any(|q| q.name == s) {
            return Err(format!("--start: no question {s}"));
        }
        if listed.keys().any(|(q, _)| q == s || s == "all") {
            return Err(format!(
                "--start: {s} is in the list, whose numbers only fall"
            ));
        }
    }
    if lists.branch.is_some() {
        return write_branch(root, tree, &lists, start);
    }
    let old = std::fs::read_to_string(root.join(LIST)).map_err(|e| format!("{LIST}: {e}"))?;
    let mut text: String = old
        .lines()
        .take_while(|l| l.starts_with('#'))
        .map(|l| format!("{l}\n"))
        .collect();
    for ((q, file), found) in places(tree) {
        let name = QUESTIONS[q].name;
        let had = listed.get(&(name.to_string(), file.to_string())).copied();
        let had = had.or((start == Some(name) || start == Some("all")).then_some(found.len()));
        if let Some(n) = had {
            text.push_str(&format!("{name}\t{file}\t{}\n", n.min(found.len())));
        }
    }
    std::fs::write(root.join(LIST), text).map_err(|e| format!("{LIST}: {e}"))
}

/// This file, from the repository's root.
const THIS: &str = "xtask/src/one_answer.rs";

/// The words of the question `name` as this file, whose text is `source`, writes them.
fn words_of<'a>(source: &'a str, name: &str) -> Option<&'a str> {
    let question = source
        .split_once(&format!("        name: \"{name}\",\n"))?
        .1;
    let words = question.split_once("        words: ")?.1;
    Some(words.split_once("\n    },")?.0)
}

/// How many places a list has of each question.
fn sums(list: &str) -> HashMap<&str, usize> {
    let mut out: HashMap<&str, usize> = HashMap::new();
    for l in list.lines().filter(|l| !l.starts_with('#')) {
        if let [question, _, n] = l.split('\t').collect::<Vec<_>>()[..] {
            *out.entry(question).or_default() += n.parse::<usize>().unwrap_or(0);
        }
    }
    out
}

/// The questions of which the lists have more places than before: a sum over all files, since one may be split or get
/// another name. A question that wasn't there before, or went by other words, may have any. `before` and `now` are the
/// text of this file, and those of the lists.
fn risen(before: (&str, &[String]), now: (&str, &[String])) -> Vec<String> {
    let of = |lists: &[String], name: &str| -> usize {
        lists
            .iter()
            .filter_map(|l| sums(l).get(name).copied())
            .sum()
    };
    let mut out = Vec::new();
    for q in QUESTIONS {
        let (had, has) = (of(before.1, q.name), of(now.1, q.name));
        let same = words_of(before.0, q.name).is_some_and(|w| words_of(now.0, q.name) == Some(w));
        if same && has > had {
            out.push(format!(
                "  \"{}\" ({}): {has} places in the list, and there were {had}. The number only falls: a new place \
                 asks the owner instead",
                q.asks, q.name
            ));
        }
    }
    out
}

/// Who owns what the question `name` asks about, if it's one of those that the one design of threads, memory and built files answers (FR18, 4).
fn area(name: &str) -> Option<&'static str> {
    Some(match name {
        "thread" => "kernel-perf (work that's shared out) or runtime (Lean's tasks)",
        KEPT => {
            "whoever owns that area (perf-daemon: a build; olean/db: built files; runtime: tasks and memory)"
        }
        "timed-wait" => "runtime",
        "process" | "at-once" | "tuning" => "perf-daemon and runtime",
        "map" => "olean/db (files) or runtime (memory)",
        _ => return None,
    })
}

/// What the lists have more of than at `base`. (On the branch for another version its own list starts once, in the push
/// that brings the check.)
fn check_lists(root: &Path, base: &str) -> Result<String, String> {
    let there = |file: &str| crate::release::git(root, &["show", &format!("{base}:{file}")]).ok();
    let here = |file: &str| std::fs::read_to_string(root.join(file)).ok();
    let own = list_of_the_branch();
    let lists = |read: &dyn Fn(&str) -> Option<String>| -> Vec<String> {
        [LIST, &own].iter().filter_map(|l| read(l)).collect()
    };
    let (Some(before), Some(now)) = (there(THIS), here(THIS)) else {
        return Ok("the check is new".into());
    };
    if there(&own).is_none() && here(&own).is_some() {
        return Ok(format!("{own} is new"));
    }
    let risen = risen((&before, &lists(&there)), (&now, &lists(&here)));
    match risen.is_empty() {
        true => Ok("no list has grown".into()),
        false => Err(format!("one-answer (spec 006 FR18):\n{}", risen.join("\n"))),
    }
}

fn check_tree(root: &Path, tree: &Tree) -> Result<String, String> {
    let (mut errors, left, files) = check_places(root, tree)?;
    errors.extend(libraries(root)?);
    if !errors.is_empty() {
        return Err(format!(
            "one-answer (spec 006 FR18): a question that has an answer already is asked again:\n{}",
            errors.join("\n")
        ));
    }
    Ok(format!(
        "{} questions, {left} places left beside their owners in {files} files",
        QUESTIONS.len()
    ))
}

/// What the lists don't say of the places that the tree has, or say wrong; how many places there are, and in how many
/// files.
fn check_places(root: &Path, tree: &Tree) -> Result<(Vec<String>, usize, usize), String> {
    let lists = Lists::read(root)?;
    let places = places(tree);
    let mut errors = Vec::new();
    let (mut left, mut files) = (0, BTreeSet::new());
    for ((q, file), found) in &places {
        let question = &QUESTIONS[*q];
        let (main, branch) = lists.of(question.name, file);
        let had = main + branch;
        left += found.len();
        files.insert(*file);
        if found.len() > had {
            let owner = match (area(question.name), question.owner) {
                _ if question.name == SYSTEMS => {
                    "what a commit gives Linux it gives macOS and Windows as well, and neither of them a way around that does less or is slower. What only one \
                     system has goes into engines/slean-os, behind a function that all three have. No new place goes into the list; one that only moved here from \
                     another file takes its line with it (spec 006 FR20)"
                        .to_string()
                }
                (Some(who), _) => format!(
                    "one design decides this for all of slean, and no new place does, whatever its numbers. Ask {who}, who own it; what's \
                     planned is on the page `threads-memory-files`. Don't add it to the list (spec 006 FR18, FR19)"
                ),
                (None, []) => {
                    "it has no owner yet: make one, and let the others call it".to_string()
                }
                (None, o) => format!("{} answers it: ask there", o.join(", ")),
            };
            let lines: Vec<String> = found
                .iter()
                .map(|(_, line, word)| format!("    {file}:{line}: {word}"))
                .collect();
            errors.push(format!(
                "  \"{}\" ({}): {}. {had} in the list, {} here:\n{}",
                question.asks,
                question.name,
                owner,
                found.len(),
                lines.join("\n")
            ));
        }
    }
    // (on a branch, `main`'s list may say more than its files have: they follow another version)
    let own = list_of_the_branch();
    let (list, listed) = match &lists.branch {
        Some(branch) => (own.as_str(), branch),
        None => (LIST, &lists.main),
    };
    for (name, file) in listed.keys() {
        let q = QUESTIONS.iter().position(|q| q.name == name);
        let now = q.and_then(|q| places.get(&(q, file.as_str())));
        let now = now.map_or(0, Vec::len);
        let (main, branch) = lists.of(name, file);
        let had = main + branch;
        if now < had {
            errors.push(format!(
                "  {list}: {name} {file}: {had} by the list, and there are {now}: `cargo xtask one-answer --lower`"
            ));
        }
    }
    Ok((errors, left, files.len()))
}

/// A token of a file's code, with its line.
pub(crate) struct Tok {
    pub(crate) kind: Kind,
    line: usize,
}

#[derive(PartialEq)]
pub(crate) enum Kind {
    Name(String),
    Mark(char),
    Open(Delimiter),
    Close(Delimiter),
    /// A string's text, as it's written.
    Text(String),
    /// Another literal.
    Literal(String),
    /// What a `use` brings: a path, and its name here.
    Import(String, String),
}

/// The tokens of `code` in a row, but for documentation and what's only there for tests.
pub(crate) fn flat(code: TokenStream, out: &mut Vec<Tok>) {
    let all: Vec<TokenTree> = code.into_iter().collect();
    let mut i = 0;
    while i < all.len() {
        // an attribute
        if let (TokenTree::Punct(p), Some(TokenTree::Group(g))) = (&all[i], all.get(i + 1))
            && p.as_char() == '#'
            && g.delimiter() == Delimiter::Bracket
        {
            i += 2;
            if for_tests(g.stream()) {
                // the item it's on: to its body's end, or to its semicolon
                while i < all.len() {
                    let end = match &all[i] {
                        TokenTree::Group(g) => g.delimiter() == Delimiter::Brace,
                        TokenTree::Punct(p) => p.as_char() == ';',
                        _ => false,
                    };
                    i += 1;
                    if end {
                        break;
                    }
                }
            } else if !is_doc(g.stream()) {
                flat(g.stream(), out);
            }
            continue;
        }
        if let Some((tree, end)) = import(&all[i..]) {
            imports(&tree, "", out);
            i += end;
            continue;
        }
        let line = all[i].span().start().line;
        match &all[i] {
            TokenTree::Group(g) => {
                let kind = Kind::Open(g.delimiter());
                out.push(Tok { kind, line });
                flat(g.stream(), out);
                let kind = Kind::Close(g.delimiter());
                let line = g.span_close().start().line;
                out.push(Tok { kind, line });
            }
            TokenTree::Ident(n) => out.push(Tok {
                kind: Kind::Name(n.to_string()),
                line,
            }),
            TokenTree::Punct(p) => out.push(Tok {
                kind: Kind::Mark(p.as_char()),
                line,
            }),
            TokenTree::Literal(l) => {
                let s = l.to_string();
                let text = s.find('"').map(|a| &s[a + 1..]);
                let text = text.and_then(|t| Some(&t[..t.rfind('"')?]));
                let kind = match text {
                    Some(t) => Kind::Text(t.to_string()),
                    None => Kind::Literal(s),
                };
                out.push(Tok { kind, line });
            }
        }
        i += 1;
    }
}

/// The `use` that `code` begins with, and where it ends.
fn import(code: &[TokenTree]) -> Option<(syn::UseTree, usize)> {
    if !matches!(code.first(), Some(TokenTree::Ident(n)) if n == "use") {
        return None;
    }
    let end = code
        .iter()
        .position(|t| matches!(t, TokenTree::Punct(p) if p.as_char() == ';'))?;
    let item: syn::ItemUse = syn::parse2(code[..=end].iter().cloned().collect()).ok()?;
    Some((item.tree, end + 1))
}

/// What the tree of a `use` below `above` brings.
fn imports(tree: &syn::UseTree, above: &str, out: &mut Vec<Tok>) {
    let mut give = |path: &str, name: String| {
        let kind = Kind::Import(path.to_string(), name);
        let line = tree.span().start().line;
        out.push(Tok { kind, line });
    };
    let own = above.trim_end_matches("::");
    match tree {
        syn::UseTree::Path(p) => imports(&p.tree, &format!("{above}{}::", p.ident), out),
        syn::UseTree::Group(g) => g.items.iter().for_each(|t| imports(t, above, out)),
        syn::UseTree::Glob(_) => give(&format!("{above}*"), String::new()),
        syn::UseTree::Name(n) if n.ident == "self" => {
            give(own, own.rsplit("::").next().unwrap_or(own).to_string());
        }
        syn::UseTree::Name(n) => give(&format!("{above}{}", n.ident), n.ident.to_string()),
        syn::UseTree::Rename(r) if r.ident == "self" => give(own, r.rename.to_string()),
        syn::UseTree::Rename(r) => give(&format!("{above}{}", r.ident), r.rename.to_string()),
    }
}

fn is_doc(attribute: TokenStream) -> bool {
    matches!(attribute.into_iter().next(), Some(TokenTree::Ident(n)) if n == "doc")
}

/// Whether an attribute says that what it's on is only there for tests: `test`, `cfg(test)`, `cfg(all(test, …))`.
pub(crate) fn for_tests(attribute: TokenStream) -> bool {
    let mut toks = Vec::new();
    let plain: TokenStream = attribute.into_iter().collect();
    flat(plain, &mut toks);
    let has = |n: &str| toks.iter().any(|t| t.kind == Kind::Name(n.to_string()));
    let first = |n: &str| matches!(toks.first(), Some(t) if t.kind == Kind::Name(n.to_string()));
    (first("test") && toks.len() == 1)
        || (first("cfg") && has("test") && !has("not") && !has("any"))
}

/// Whether something called `name` is a file's ending, or has to do with one.
fn is_ending(name: &str) -> bool {
    name.contains("extension") || name.split('_').any(|w| w == "ext" || w == "exts")
}

/// The number that a literal says: `0x0000_0100_0000_01b3u64` is 1099511628211.
fn number(literal: &str) -> Option<u128> {
    let l = literal.replace('_', "").to_lowercase();
    let (radix, digits) = match l.get(..2) {
        Some("0x") => (16, &l[2..]),
        Some("0o") => (8, &l[2..]),
        Some("0b") => (2, &l[2..]),
        _ => (10, l.as_str()),
    };
    let end = digits.find(|c: char| !c.is_digit(radix));
    let (digits, kind) = digits.split_at(end.unwrap_or(digits.len()));
    let whole = kind.is_empty() || kind.starts_with(['u', 'i']);
    whole
        .then(|| u128::from_str_radix(digits, radix).ok())
        .flatten()
}

/// The words of [`QUESTIONS`] in the `text` of `file`.
fn words_in(file: &str, text: &str, readers: &[Reader]) -> Vec<Found> {
    let Ok(code) = text.parse::<TokenStream>() else {
        return Vec::new();
    };
    let mut toks = Vec::new();
    flat(code, &mut toks);
    // what each name here is short for: a `use` may stand below what uses it, and in another module of the file the name
    // may be another's, so all of them count
    let mut names: HashMap<&str, BTreeSet<&str>> = HashMap::new();
    // each place where a path stands, with all that it may be, and what's there: a trait that a type gets, a function that's
    // called, or neither
    let mut paths: Vec<(usize, Vec<String>, As)> = Vec::new();
    // the modules that are imported whole: any name may be one of theirs
    let mut whole: BTreeSet<&str> = BTreeSet::new();
    for t in &toks {
        if let Kind::Import(path, name) = &t.kind {
            match path.strip_suffix('*') {
                Some(module) => drop(whole.insert(module)),
                None => {
                    names.entry(name).or_default().insert(path);
                    paths.push((t.line, vec![path.clone()], As::Other));
                }
            }
        }
    }
    let mark = |i: usize, c: char| toks.get(i).is_some_and(|t| t.kind == Kind::Mark(c));
    let mut out = Vec::new();
    let mut hit = |line: usize, shown: &str, is: &dyn Fn(&Word) -> bool| {
        for (q, question) in QUESTIONS.iter().enumerate() {
            if question.words.iter().any(is) {
                out.push((q, line, shown.to_string()));
            }
        }
    };
    let mut i = 0;
    while i < toks.len() {
        let line = toks[i].line;
        match &toks[i].kind {
            Kind::Name(n) if i > 0 && mark(i - 1, '.') => {
                let kind = |j: usize| toks.get(j).map(|t| &t.kind);
                let open = kind(i + 1) == Some(&Kind::Open(Delimiter::Parenthesis));
                let called = open && matches!(kind(i + 2), Some(Kind::Close(_)));
                hit(line, &format!(".{n}"), &|w| match w {
                    Dot(d) => d == n,
                    Call(d) => d == n && called,
                    _ => false,
                });
                // (what's no number at all in Rust's types, `args[0].unbox().unwrap_or(0)`, is a truth value or one of an
                // enumeration's; a number has a type, and `.as_obj()` before this)
                let typed = i > 3 && toks[i - 4].kind == Kind::Name("as_obj".into());
                if called
                    && READS.contains(&n.as_str())
                    && let Some((e, by, _)) = instead(n, &toks[i + 3..])
                    && (n != "unbox" || typed || e == Instead::Largest)
                {
                    let shown = format!(".{n}() … .{by}");
                    hit(line, &shown, &|w| matches!(w, Else(w) if *w == e));
                }
                let dot = |k: &Kind| {
                    matches!(k, Kind::Text(t) if t == ".")
                        || matches!(k, Kind::Literal(l) if l == "'.'")
                };
                let given = (i + 1..toks.len())
                    .find(|j| dot(&toks[*j].kind) || matches!(toks[*j].kind, Kind::Close(_)));
                if open && given.is_some_and(|j| dot(&toks[j].kind)) {
                    hit(
                        line,
                        &format!(".{n}('.')"),
                        &|w| matches!(w, AtDot(d) if d == n),
                    );
                }
                i += 1;
            }
            Kind::Name(n) => {
                let begin = i;
                let below;
                (below, i) = path_below(&toks, i + 1);
                let may_be = match names.get(n.as_str()) {
                    Some(known) => known.iter().map(|k| format!("{k}{below}")).collect(),
                    None => {
                        let of = whole.iter().copied().chain([""]);
                        of.map(|m| format!("{m}{n}{below}")).collect()
                    }
                };
                let kind = |j: usize| toks.get(j).map(|t| &t.kind);
                let named = |j: usize, n: &str| matches!(kind(j), Some(Kind::Name(k)) if k == n);
                let is = if named(i, "for") {
                    As::Trait
                } else if !named(begin.wrapping_sub(1), "fn")
                    && (kind(i) == Some(&Kind::Open(Delimiter::Parenthesis))
                        || named(begin.wrapping_sub(2), "map")
                            && matches!(kind(i), Some(Kind::Close(_))))
                {
                    As::Function
                } else {
                    As::Other
                };
                paths.push((line, may_be, is));
            }
            Kind::Text(t) => {
                // (in the same statement, shortly after a name that speaks of a file's ending)
                let before = toks[..i].iter().rev().take(16);
                let ending = before
                    .take_while(|t| t.kind != Kind::Mark(';'))
                    .any(|t| matches!(&t.kind, Kind::Name(n) if is_ending(n)));
                // (the name of a declaration of Lean's that a function stands for)
                let exported = i > 1 && toks[i - 2].kind == Kind::Name("lean_export".into());
                hit(line, &format!("{t:?}"), &|w| match w {
                    Is(s) => t == s,
                    Ending(s) => t == s && ending,
                    Ends(_) if exported => false,
                    Starts(s) => t.starts_with(s),
                    Ends(s) => t.ends_with(s) && !t.contains(' '),
                    _ => false,
                });
                i += 1;
            }
            Kind::Literal(l) => {
                if let Some(value) = number(l) {
                    hit(line, l, &|w| matches!(w, Number(n) if *n == value));
                }
                i += 1;
            }
            _ => i += 1,
        }
    }
    for (line, mut may_be, there) in paths {
        if there == As::Function
            && let Some((r, path)) = reader(file, &may_be, readers)
        {
            hit(line, path, &|w| matches!(w, Else(w) if *w == r.instead));
        }
        for path in &mut may_be {
            if let Some(p) = path.strip_prefix("core::") {
                *path = format!("std::{p}");
            }
        }
        let is = |path: &String, w: &Word| {
            let below = |p: &str| path.strip_prefix(p).is_some_and(|r| r.starts_with("::"));
            matches!(w, In(p) if path == p || below(p))
                || there == As::Trait && matches!(w, Impl(p) if path == p)
        };
        // (shown as the first that a question goes by)
        let words = || QUESTIONS.iter().flat_map(|q| q.words);
        let shown = may_be.iter().find(|p| words().any(|w| is(p, w)));
        if let Some(shown) = shown {
            hit(line, shown, &|w| may_be.iter().any(|p| is(p, w)));
        }
    }
    out.sort();
    out
}

/// What stands in a path below the name before `i`, and where it ends: `::fs::rename`.
fn path_below(toks: &[Tok], mut i: usize) -> (String, usize) {
    let mark = |i: usize| toks.get(i).is_some_and(|t| t.kind == Kind::Mark(':'));
    let mut below = String::new();
    while mark(i) && mark(i + 1) {
        let Some(Kind::Name(n)) = toks.get(i + 2).map(|t| &t.kind) else {
            break;
        };
        below.push_str("::");
        below.push_str(n);
        i += 3;
    }
    (below, i)
}

/// What a path stands for.
#[derive(PartialEq)]
enum As {
    Trait,
    Function,
    Other,
}

/// The tokens in the parenthesis that `toks` begins with, and those behind it.
fn arguments(toks: &[Tok]) -> Option<(&[Tok], &[Tok])> {
    let mut depth = 0;
    let end = toks.iter().position(|t| {
        depth += match t.kind {
            Kind::Open(_) => 1,
            Kind::Close(_) => -1,
            _ => 0,
        };
        depth == 0
    })?;
    Some((toks.get(1..end)?, &toks[end + 1..]))
}

/// What a number that was `read` as a word is where it doesn't fit, by the calls in `toks` behind that; the call that says
/// so, and what comes behind it: `.and_then(|n| usize::try_from(n).ok()).unwrap_or(usize::MAX)`. `None` where a branch of
/// its own says it, or where it's no longer the number that has a default: `.and_then(|i| xs.get(i)).unwrap_or(&nil)`.
fn instead<'a>(read: &str, mut toks: &'a [Tok]) -> Option<(Instead, &'a str, &'a [Tok])> {
    loop {
        let [
            Tok {
                kind: Kind::Mark('.'),
                ..
            },
            Tok {
                kind: Kind::Name(call),
                ..
            },
            rest @ ..,
        ] = toks
        else {
            return None;
        };
        let (args, after) = arguments(rest)?;
        let names = |n: &str| {
            args.iter()
                .any(|t| matches!(&t.kind, Kind::Name(k) if k == n))
        };
        let calls = || {
            args.iter()
                .any(|t| t.kind == Kind::Open(Delimiter::Parenthesis))
        };
        let is = match call.as_str() {
            "unwrap_or_default" => Instead::Zero,
            // (an enumeration is a boxed scalar, too, and never anything else)
            "expect" | "unwrap" if read == "unbox" => return None,
            "expect" | "unwrap" => Instead::End,
            "unwrap_or" | "map_or" => match args {
                [
                    Tok {
                        kind: Kind::Literal(l),
                        ..
                    },
                    ..,
                ] if number(l) == Some(0) => Instead::Zero,
                _ => Instead::Largest,
            },
            // still the number, in another type or below a bound
            "and_then" if names("try_from") || names("try_into") => {
                toks = after;
                continue;
            }
            "map" if !calls() => {
                toks = after;
                continue;
            }
            "filter" => {
                toks = after;
                continue;
            }
            _ => return None,
        };
        return Some((is, call, after));
    }
}

/// A function that reads a number of Lean's as a word and does nothing else, so that every call of it is a place that does.
struct Reader {
    file: String,
    name: String,
    instead: Instead,
}

/// The functions of the tree that are [`Reader`]s, those that only call another one too.
fn readers(tree: &Tree) -> Vec<Reader> {
    let words = ["usize", "u64", "u32"];
    // (whether nothing comes behind it, or only `as usize`)
    let ends = |toks: &[Tok]| match toks {
        [] => true,
        [
            Tok {
                kind: Kind::Name(a),
                ..
            },
            Tok {
                kind: Kind::Name(word),
                ..
            },
        ] => a == "as" && words.contains(&word.as_str()),
        _ => false,
    };
    // of each function that takes one thing and gives a word: its file and name, and what it reads or which other one it is
    let all = tree.map(|file, text| {
        let mut toks = Vec::new();
        if words.iter().any(|w| text.contains(&format!("-> {w} {{")))
            && let Ok(code) = text.parse()
        {
            flat(code, &mut toks);
        }
        let mut out = Vec::new();
        for i in 0..toks.len() {
            let [
                Tok {
                    kind: Kind::Name(f),
                    ..
                },
                Tok {
                    kind: Kind::Name(name),
                    ..
                },
                rest @ ..,
            ] = &toks[i..]
            else {
                continue;
            };
            let Some((of, rest)) = arguments(rest).filter(|_| f == "fn") else {
                continue;
            };
            let [
                Tok {
                    kind: Kind::Mark('-'),
                    ..
                },
                Tok {
                    kind: Kind::Mark('>'),
                    ..
                },
                Tok {
                    kind: Kind::Name(word),
                    ..
                },
                rest @ ..,
            ] = rest
            else {
                continue;
            };
            let several = of.iter().rev().skip(1).any(|t| t.kind == Kind::Mark(','));
            let Some((body, _)) =
                arguments(rest).filter(|_| !several && words.contains(&word.as_str()))
            else {
                continue;
            };
            if body.iter().any(|t| t.kind == Kind::Mark(';')) {
                continue;
            }
            let read = body.iter().enumerate().find_map(|(j, t)| match &t.kind {
                Kind::Name(n) if READS.contains(&n.as_str()) => instead(n, body.get(j + 3..)?),
                _ => None,
            });
            let calls = match body.first().map(|t| &t.kind) {
                Some(Kind::Name(n)) => {
                    let (below, end) = path_below(body, 1);
                    let after = arguments(&body[end..]).filter(|(_, after)| ends(after));
                    after.map(|_| format!("{n}{below}"))
                }
                _ => None,
            };
            let read = read.filter(|(_, _, after)| ends(after)).map(|r| r.0);
            out.push((file.to_string(), name.clone(), read, calls));
        }
        out
    });
    let mut left: Vec<_> = all.into_iter().flatten().collect();
    let mut out: Vec<Reader> = Vec::new();
    loop {
        let before = out.len();
        left.retain(|(file, name, read, calls)| {
            let by = || reader(file, calls.as_slice(), &out).map(|(r, _)| r.instead);
            let Some(instead) = read.or_else(by) else {
                return true;
            };
            let (file, name) = (file.clone(), name.clone());
            out.push(Reader {
                file,
                name,
                instead,
            });
            false
        });
        if out.len() == before {
            return out;
        }
    }
}

/// The module that a file is, with its crate's name first: `ports/slean-lean/src/meta/arena.rs` is `slean_lean`, `meta`,
/// `arena`.
fn module(file: &str) -> Vec<String> {
    let file = file.trim_end_matches(".rs").replace("/src/", "/");
    let names = file
        .split('/')
        .skip(1)
        .filter(|n| !matches!(*n, "mod" | "lib" | "main"));
    names.map(|n| n.replace('-', "_")).collect()
}

/// The [`Reader`] that a path in `file` is which may be any of `paths`, and that path.
fn reader<'a, 'p>(
    file: &str,
    paths: &'p [String],
    readers: &'a [Reader],
) -> Option<(&'a Reader, &'p str)> {
    paths.iter().find_map(|path| {
        let mut parts = path.split("::").map(String::from).collect::<Vec<_>>();
        let name = parts.pop()?;
        let mut named = readers.iter().filter(|r| r.name == name).peekable();
        named.peek()?;
        let own = module(file);
        let below = |to: usize, parts: &[String]| [&own[..to.min(own.len())], parts].concat();
        let may_be = match parts.first().map(String::as_str) {
            Some("crate") => vec![below(1, &parts[1..])],
            // (from a module within the file, `super` is the file's own)
            Some("super") => {
                let up = parts.iter().take_while(|p| *p == "super").count();
                let to = |up: usize| below(own.len().saturating_sub(up), &parts[up.max(1)..]);
                vec![to(up), below(own.len() + 1 - up, &parts[up..])]
            }
            Some("self") => vec![below(own.len(), &parts[1..])],
            _ => vec![below(own.len(), &parts), parts],
        };
        // (it may stand in a module within its file)
        let is = |r: &&Reader| {
            let of = module(&r.file);
            may_be
                .iter()
                .any(|m| m.starts_with(&of) && m.len() <= of.len() + 1)
        };
        Some((named.find(is)?, path.as_str()))
    })
}

// ── 2. A new function isn't one that's there already ──

/// A function or a type of a file.
struct Thing {
    name: String,
    line: usize,
    lines: usize,
    is_type: bool,
    /// Whether a function stands by itself, and isn't a type's.
    free: bool,
    /// The declaration of Lean's that it says it is: what it exports, or the name that its documentation begins with.
    says: Vec<String>,
    /// The names in its body.
    words: BTreeSet<String>,
}

/// The lines from which on a function is one of its own, and not another's name.
const LONG: usize = 4;

/// Of a hundred words that two functions of one name have between them, how many are in both where they do the same.
const LIKE: usize = 30;

/// The same for two types of one name.
const LIKE_TYPES: usize = 50;

struct Things(Vec<Thing>);

impl Things {
    fn of(text: &str) -> Vec<Thing> {
        let mut out = Things(Vec::new());
        if let Ok(file) = syn::parse_file(text) {
            out.visit_file(&file);
        }
        out.0
    }

    fn add(
        &mut self,
        attrs: &[syn::Attribute],
        name: &syn::Ident,
        all: TokenStream,
        body: TokenStream,
    ) -> &mut Thing {
        let (from, to) = (name.span().start().line, end(all));
        let mut toks = Vec::new();
        flat(body, &mut toks);
        let words = toks.into_iter().filter_map(|t| match t.kind {
            Kind::Name(n) if n.len() > 2 && !COMMON.contains(&n.as_str()) => Some(n),
            _ => None,
        });
        self.0.push(Thing {
            name: name.to_string(),
            line: from,
            lines: to.saturating_sub(from) + 1,
            is_type: false,
            free: false,
            says: said(attrs),
            words: words.collect(),
        });
        self.0.last_mut().expect("just pushed")
    }
}

/// Names that say nothing about what a function does.
const COMMON: &[&str] = &[
    "let", "mut", "self", "Self", "Some", "None", "return", "match", "else", "for", "while",
    "loop", "true", "false", "clone", "into", "unwrap", "pub", "crate", "super", "move",
];

/// The line that `code` ends on.
fn end(code: TokenStream) -> usize {
    code.into_iter().last().map_or(0, |t| t.span().end().line)
}

/// The declarations of Lean's that a function's attributes and documentation say it is.
fn said(attrs: &[syn::Attribute]) -> Vec<String> {
    let mut exported = Vec::new();
    let mut doc = String::new();
    for a in attrs {
        match &a.meta {
            syn::Meta::List(l)
                if l.path
                    .segments
                    .last()
                    .is_some_and(|s| s.ident == "lean_export") =>
            {
                if let Some(TokenTree::Literal(l)) = l.tokens.clone().into_iter().next() {
                    exported.push(l.to_string().trim_matches('"').to_string());
                }
            }
            syn::Meta::NameValue(nv) if nv.path.is_ident("doc") => {
                if let syn::Expr::Lit(l) = &nv.value
                    && let syn::Lit::Str(s) = &l.lit
                {
                    doc.push_str(s.value().trim());
                    doc.push('\n');
                }
            }
            _ => {}
        }
    }
    if !exported.is_empty() {
        return exported;
    }
    // "`Nat.gcd a b`: …", and not "`Nat.gcd`'s loop"
    let first = doc.strip_prefix('`').and_then(|d| d.split_once('`'));
    let first = first.filter(|(_, rest)| !rest.starts_with(['\'', '-', '’']));
    let name = first.and_then(|(d, _)| d.split_whitespace().next());
    let name = name.map(|n| n.trim_matches([':', ';', ',', '(', ')']));
    name.filter(|n| n.contains('.') || n.len() >= 5)
        .map(str::to_string)
        .into_iter()
        .collect()
}

pub(crate) fn only_for_tests(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|a| for_tests(a.meta.to_token_stream()))
}

impl<'a> Visit<'a> for Things {
    fn visit_item_mod(&mut self, m: &'a syn::ItemMod) {
        if !only_for_tests(&m.attrs) {
            syn::visit::visit_item_mod(self, m);
        }
    }
    fn visit_item_fn(&mut self, f: &'a syn::ItemFn) {
        if !only_for_tests(&f.attrs) {
            let (all, body) = (f.to_token_stream(), f.block.to_token_stream());
            self.add(&f.attrs, &f.sig.ident, all, body).free = true;
            syn::visit::visit_item_fn(self, f);
        }
    }
    fn visit_impl_item_fn(&mut self, f: &'a syn::ImplItemFn) {
        if !only_for_tests(&f.attrs) {
            let (all, body) = (f.to_token_stream(), f.block.to_token_stream());
            self.add(&f.attrs, &f.sig.ident, all, body);
            syn::visit::visit_impl_item_fn(self, f);
        }
    }
    fn visit_trait_item_fn(&mut self, f: &'a syn::TraitItemFn) {
        // (one that each type writes for itself says nothing here)
        if let Some(body) = f.default.as_ref().filter(|_| !only_for_tests(&f.attrs)) {
            let (all, body) = (f.to_token_stream(), body.to_token_stream());
            self.add(&f.attrs, &f.sig.ident, all, body);
            syn::visit::visit_trait_item_fn(self, f);
        }
    }
    fn visit_item_struct(&mut self, s: &'a syn::ItemStruct) {
        if !only_for_tests(&s.attrs) {
            let (all, body) = (s.to_token_stream(), s.fields.to_token_stream());
            self.add(&s.attrs, &s.ident, all, body).is_type = true;
        }
    }
    fn visit_item_enum(&mut self, e: &'a syn::ItemEnum) {
        if !only_for_tests(&e.attrs) {
            let (all, body) = (e.to_token_stream(), e.variants.to_token_stream());
            self.add(&e.attrs, &e.ident, all, body).is_type = true;
        }
    }
}

/// How much two bodies say the same: of a hundred words in either, how many are in both.
fn like(a: &Thing, b: &Thing) -> usize {
    let both = a.words.intersection(&b.words).count();
    both * 100 / a.words.union(&b.words).count().max(1)
}

/// The things that `new` has and `old` hasn't, by file: one whose name is gone from another file has moved.
fn added<'a>(
    old: &[(String, Vec<Thing>)],
    new: &[&'a (String, Vec<Thing>)],
) -> Vec<(&'a str, &'a Thing)> {
    let mut had: HashMap<(&str, &str), usize> = HashMap::new();
    for (file, things) in old {
        for t in things {
            *had.entry((file, &t.name)).or_default() += 1;
        }
    }
    let one_less = |n: Option<&mut usize>| match n {
        Some(n) if *n > 0 => {
            *n -= 1;
            true
        }
        _ => false,
    };
    // Each file's own first, so that what's new is named, and not one of its name that another file has kept.
    let mut out: Vec<(&str, &Thing)> = Vec::new();
    for (file, things) in new {
        for t in things {
            if !one_less(had.get_mut(&(file.as_str(), t.name.as_str()))) {
                out.push((file, t));
            }
        }
    }
    let mut gone: HashMap<&str, usize> = HashMap::new();
    for ((_, name), n) in had {
        *gone.entry(name).or_default() += n;
    }
    out.retain(|(_, t)| !one_less(gone.get_mut(t.name.as_str())));
    out
}

/// Why each of the things `new`, of files of `all`, is there already. `lean` has the names that Lean's sources
/// declare, and `two` those that a commit's message gives a reason for.
fn again(
    new: &[(&str, &Thing)],
    all: &[(String, Vec<Thing>)],
    lean: &HashSet<String>,
    two: &HashSet<String>,
) -> Vec<String> {
    let mut by_name: HashMap<&str, Vec<(&str, &Thing)>> = HashMap::new();
    let mut by_said: HashMap<&str, Vec<(&str, &Thing)>> = HashMap::new();
    for (file, things) in all {
        for t in things.iter().filter(|t| t.is_type || t.lines >= LONG) {
            by_name.entry(&t.name).or_default().push((file, t));
            for s in t.says.iter().filter(|s| !t.is_type && lean.contains(*s)) {
                by_said.entry(s).or_default().push((file, t));
            }
        }
    }
    let mut out = Vec::new();
    for (file, t) in new {
        if two.contains(&t.name) || !(t.is_type || t.lines >= LONG) {
            continue;
        }
        let there = |others: Option<&Vec<(&str, &Thing)>>, same: &dyn Fn(&Thing) -> bool| {
            let others = others.into_iter().flatten();
            others
                .filter(|(f, o)| f != file && same(o))
                .map(|(f, o)| format!("{f}:{} `{}`", o.line, o.name))
                .next()
        };
        let said = t.says.iter().filter(|s| !t.is_type && lean.contains(*s));
        let said = said
            .into_iter()
            .find_map(|s| Some((s, there(by_said.get(s.as_str()), &|_| true)?)));
        let like_it = |o: &Thing| match (t.is_type, o.is_type) {
            (true, true) => t.words.len() > 1 && like(t, o) >= LIKE_TYPES,
            (false, false) => t.free && o.free && like(t, o) >= LIKE,
            _ => false,
        };
        let why = match (said, there(by_name.get(t.name.as_str()), &like_it)) {
            (Some((s, at)), _) => format!("is Lean's `{s}`, and so is {at}"),
            (None, Some(at)) => format!("says much the same as {at}"),
            _ => continue,
        };
        out.push(format!("  {file}:{}: `{}` {why}", t.line, t.name));
    }
    out
}

fn check_added(root: &Path, tree: &Tree, base: &str) -> Result<String, String> {
    let git = |args: &[&str]| crate::release::git(root, args);
    // `:<mode> <mode> <before> <after> <how>\t<file>`, the first of no object where the commits add the file
    let changed = git(&["diff", "--raw", "--no-renames", "--no-abbrev", base, "HEAD"])?;
    let changed = changed.lines().filter_map(|l| l.split_once('\t'));
    let changed: HashMap<&str, &str> = changed
        .filter(|(_, file)| reads(file))
        .map(|(how, file)| (file, how.split(' ').nth(2).unwrap_or("")))
        .collect();
    if changed.is_empty() {
        return Ok("no code added".into());
    }
    let before = changed
        .iter()
        .filter(|(_, id)| id.bytes().any(|b| b != b'0'));
    let (files, ids): (Vec<&str>, Vec<String>) = before.map(|(f, id)| (*f, id.to_string())).unzip();
    let before = crate::lean_src::objects(root, ids)?;
    let old: Vec<(String, Vec<Thing>)> = {
        use rayon::prelude::*;
        let things = |(file, text): (&&str, &Vec<u8>)| {
            (file.to_string(), Things::of(&String::from_utf8_lossy(text)))
        };
        files.par_iter().zip(&before).map(things).collect()
    };
    let all: Vec<(String, Vec<Thing>)> =
        tree.map(|file, text| (file.to_string(), Things::of(text)));
    let now: Vec<_> = all
        .iter()
        .filter(|(f, _)| changed.contains_key(f.as_str()))
        .collect();
    let new = added(&old, &now);
    let log = git(&["log", "--format=%B", &format!("{base}..HEAD")])?;
    let errors = again(&new, &all, &lean_s_names(root), &two_copies(&log)?);
    if errors.is_empty() {
        return Ok(format!(
            "{} functions and types added, none that was there already",
            new.len()
        ));
    }
    Err(format!(
        "one-answer (spec 006 FR18): these are there already:\n{}\nCall the one that is there, or make it do what \
         it lacks. Where there have to be two, a commit's message says so: `{TWO} <name>: <why, and which test \
         holds them together>`",
        errors.join("\n")
    ))
}

/// The names that Lean's sources declare.
fn lean_s_names(root: &Path) -> HashSet<String> {
    use rayon::prelude::*;
    let mut files = Vec::new();
    crate::util::walk(&root.join("stdlib/src"), &mut files);
    let names = files
        .par_iter()
        .filter(|f| f.extension().is_some_and(|e| e == "lean"));
    names
        .filter_map(|f| std::fs::read_to_string(f).ok())
        .flat_map_iter(|text| crate::lean_scan::declared(&text))
        .collect()
}

/// The names for which the commits' messages `log` say why there have to be two.
fn two_copies(log: &str) -> Result<HashSet<String>, String> {
    let mut out = HashSet::new();
    for l in log.lines().filter_map(|l| l.trim().strip_prefix(TWO)) {
        match l.split_once(':') {
            Some((name, why)) if !name.trim().is_empty() && why.trim().len() > 10 => {
                out.insert(name.trim().trim_matches('`').to_string());
            }
            _ => {
                return Err(format!(
                    "`{TWO}{l}`: a name, and why there have to be two of it"
                ));
            }
        }
    }
    Ok(out)
}

// ── 3. A library has a reason ──

/// A library that slean ships with: the crates that use it, and its features, which Cargo joins over all of them.
#[derive(Default, PartialEq)]
struct Library {
    crates: BTreeSet<String>,
    features: BTreeSet<String>,
}

impl Library {
    fn show(names: &BTreeSet<String>) -> String {
        match names.is_empty() {
            true => "-".into(),
            false => names.iter().cloned().collect::<Vec<_>>().join(" "),
        }
    }
}

/// What's wrong with the libraries that slean's crates use, against [`LIBRARIES`].
fn libraries(root: &Path) -> Result<Vec<String>, String> {
    let text = std::fs::read_to_string(root.join(LIBRARIES));
    let text = text.map_err(|e| format!("{LIBRARIES}: {e}"))?;
    let mut listed: BTreeMap<String, Library> = BTreeMap::new();
    for (i, l) in text.lines().enumerate() {
        if l.is_empty() || l.starts_with('#') {
            continue;
        }
        let f: Vec<&str> = l.split('\t').map(str::trim).collect();
        let [library, crates, features, decides, right] = f[..] else {
            return Err(format!(
                "{LIBRARIES}:{}: a library, its crates, its features, what it decides, what says it's right",
                i + 1
            ));
        };
        if decides.is_empty() || right.is_empty() {
            return Err(format!(
                "{LIBRARIES}:{}: what does {library} decide, and what says that it's right?",
                i + 1
            ));
        }
        let names = |s: &str| {
            s.split(' ')
                .filter(|n| *n != "-")
                .map(String::from)
                .collect()
        };
        let (crates, features) = (names(crates), names(features));
        listed.insert(library.into(), Library { crates, features });
    }
    let used = used(root)?;
    let mut errors = Vec::new();
    for (library, now) in &used {
        let (crates, features) = (Library::show(&now.crates), Library::show(&now.features));
        match listed.get(library) {
            None => errors.push(format!(
                "  {crates}: {library} ({features}). A library decides something for us: say in {LIBRARIES} \
                 what, and what says that it's right, or do without it"
            )),
            Some(had) if had != now => errors.push(format!(
                "  {LIBRARIES}: {library} is used by {crates} with {features}; the line says {} with {}",
                Library::show(&had.crates),
                Library::show(&had.features)
            )),
            _ => {}
        }
    }
    for library in listed.keys().filter(|l| !used.contains_key(*l)) {
        errors.push(format!(
            "  {LIBRARIES}: nothing uses {library} any more: take its line out"
        ));
    }
    Ok(errors)
}

/// The libraries of the crates that slean ships.
fn used(root: &Path) -> Result<BTreeMap<String, Library>, String> {
    let read = |p: &Path| -> Result<toml::Table, String> {
        let text = std::fs::read_to_string(p).map_err(|e| format!("{}: {e}", p.display()))?;
        text.parse().map_err(|e| format!("{}: {e}", p.display()))
    };
    let shared = read(&root.join("Cargo.toml"))?;
    let shared = shared.get("workspace").and_then(|w| w.get("dependencies"));
    let mut out: BTreeMap<String, Library> = BTreeMap::new();
    let dirs = crate::util::read_crate_dirs(root).map_err(|e| e.to_string())?;
    for dir in dirs.flatten() {
        let krate = dir.file_name().to_string_lossy().into_owned();
        let toml = dir.path().join("Cargo.toml");
        if TOOLS.contains(&krate.as_str()) || !toml.is_file() {
            continue;
        }
        let toml = read(&toml)?;
        let targets = toml.get("target").and_then(|t| t.as_table());
        let targets = targets.into_iter().flat_map(|t| t.values());
        let targets = targets.filter_map(|t| t.as_table());
        for table in std::iter::once(&toml).chain(targets) {
            for kind in ["dependencies", "build-dependencies"] {
                let deps = table.get(kind).and_then(|d| d.as_table());
                for (name, own) in deps.into_iter().flatten() {
                    let shared = shared.and_then(|s| s.get(name));
                    let shared = shared.filter(|_| own.get("workspace").is_some());
                    let all = [Some(own), shared].into_iter().flatten();
                    if all.clone().any(|d| d.get("path").is_some()) {
                        continue; // our own
                    }
                    let library = out.entry(name.clone()).or_default();
                    library.crates.insert(krate.clone());
                    for d in all {
                        let of = d.get("features").and_then(|f| f.as_array());
                        let of = of.into_iter().flatten().filter_map(|f| f.as_str());
                        library.features.extend(of.map(String::from));
                    }
                }
            }
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What `text` contains of the question `name`, as it stands there.
    fn asked(name: &str, text: &str) -> Vec<(usize, String)> {
        let found = words_in("", text, &[]).into_iter();
        found
            .filter(|(q, ..)| QUESTIONS[*q].name == name)
            .map(|(_, line, word)| (line, word))
            .collect()
    }

    fn lines(name: &str, text: &str) -> Vec<usize> {
        asked(name, text).into_iter().map(|(l, _)| l).collect()
    }

    /// spec 006 FR18, FR19: what a process keeps for all its runs is counted by the list of globals: each lock, cell or table of its own, and no other line.
    #[test]
    fn what_a_process_keeps_is_counted_by_its_list() {
        let list = "# crate\tpath\tname\tkind\tclass\treason\n\
                    slean-lake\tcdn\tFETCHED\tlock\tprocess\twhy\n\
                    slean-ir\ta\tR\tlock\tsession-scoped\twhy\n\
                    slean-ir\ta\tN\tatomic\tprocess\twhy\n\
                    slean-base\tb\tPROCESS\tonce\tprocess\twhy\n\
                    lean-obj\tc\tNAME\tstatic\timmutable\twhy\n";
        let kept = |list: &str| {
            super::kept(list)
                .into_iter()
                .map(|(l, n)| format!("{l} {n}"))
                .collect::<Vec<_>>()
        };
        assert_eq!(kept(list), ["2 FETCHED", "5 PROCESS"]);
        let tree = Tree(vec![], list.into());
        let places = super::places(&tree);
        let question = |q: usize| QUESTIONS[q].name;
        let found: Vec<(&str, usize)> = places
            .iter()
            .map(|((q, _), f)| (question(*q), f.len()))
            .collect();
        assert_eq!(found, [(super::KEPT, 2)]);
        // (the list there is has some, or this counts nothing)
        let own = include_str!("../../specs/044-session-isolated-refs/global-state.tsv");
        assert!(super::kept(own).len() > 100);
    }

    /// spec 006 FR18: a call that only a question's owner may make is found however it's imported: by its whole
    /// path, through its module, by its name, under another name, with all of its module, and in a macro.
    #[test]
    fn a_question_s_word_is_found_however_it_is_imported() {
        assert_eq!(
            lines("whole-file", "fn f() { std::fs::rename(a, b); }"),
            [1]
        );
        assert_eq!(
            lines("whole-file", "use std::fs;\nfn f() { fs::rename(a, b); }"),
            [2]
        );
        let by_name = "use std::{env, fs::{File, rename}};\nfn f() {\n rename(a, b);\n}";
        assert_eq!(lines("whole-file", by_name), [1, 3]);
        let other = "use std::fs as disk;\nuse std::fs::rename as put;\nfn f() { disk::rename(a, b); put(a, b) }";
        assert_eq!(lines("whole-file", other), [2, 3, 3]);
        let whole = "use std::fs::*;\nfn f() { copy(a, b);\nrename(a, b); }";
        assert_eq!(lines("whole-file", whole), [3]);
        assert_eq!(
            lines("whole-file", "fn f() { retry!(std::fs::rename(a, b)) }"),
            [1]
        );
        assert_eq!(
            lines(
                "environment",
                "use std::env::{self};\nfn f() { env::var(\"A\") }"
            ),
            [2]
        );
        assert_eq!(lines("json", "fn f(v: serde_json::Value) {}"), [1]);
        for ending in [
            "let own = file.with_extension(\"slean\");",
            "let is = p.extension().is_some_and(|x| x == \"olean\");",
            "match ext { \"ir\" => 1, _ => 2 };",
            "let own = format!(\"{stem}.olean\");",
            "for ext in [\"olean\", \"olean.server\"] {}",
        ] {
            assert!(
                !lines("module-files", &format!("fn f() {{ {ending} }}")).is_empty(),
                "{ending}"
            );
        }
        // a name that another module of the file has for something else
        let two = "use std::fs;\nfn f() { fs::rename(a, b) }\nmod x { use crate::fs; fn g() { fs::read(a) } }";
        assert_eq!(lines("whole-file", two), [2]);
        // a `use` below what uses it
        assert_eq!(
            lines("whole-file", "fn f() { fs::rename(a, b) }\nuse std::fs;"),
            [1]
        );
    }

    /// spec 006 FR18, spec 036 FR14: `main`'s list is the same on the branch for another version of Lean, which has one
    /// of its own beside it: what that version's rules have beyond `main`'s is written there once, and only falls. Where
    /// its files have less than `main`'s, nothing is to be done; on `main`, the list is lowered.
    #[test]
    fn a_version_s_branch_has_a_list_of_its_own() {
        let root = std::env::temp_dir().join(format!("one-answer-branch-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let at = root.join("specs/006-project-rules");
        std::fs::create_dir_all(&at).unwrap();
        let minor = slean_base::lean_release::MINOR;
        let main = |minor| {
            format!(
                "# main's, for Lean 4.{minor}: a branch has a second one\nwhole-file\ta.rs\t1\nwhole-file\tb.rs\t2\n"
            )
        };
        let list = |of: String| std::fs::write(at.join("one-answer.tsv"), of).unwrap();
        list(main(minor));
        let tree = |a: usize, b: usize| {
            let text = |n: usize| "fn f() { std::fs::rename(a, b) }\n".repeat(n);
            let files = vec![("a.rs".into(), text(a)), ("b.rs".into(), text(b))];
            Tree(files, String::new())
        };
        let wrong = |t: &Tree| {
            let said = check_places(&root, t).unwrap().0.join("\n");
            let of = |f: &str| {
                said.contains(&format!("whole-file {f}: "))
                    || said.contains(&format!("    {f}:1: "))
            };
            (of("a.rs"), of("b.rs"))
        };
        // `main` has one list, and says which version it's for
        assert_eq!(wrong(&tree(1, 2)), (false, false));
        assert_eq!(wrong(&tree(3, 1)), (true, true));
        assert!(start_branch(&root, &tree(3, 1)).is_err());
        list(main(minor + 1));
        assert!(check_places(&root, &tree(1, 2)).is_err());
        start_branch(&root, &tree(3, 1)).unwrap();
        assert_eq!(wrong(&tree(3, 1)), (false, false));
        assert_eq!(wrong(&tree(4, 3)), (true, true));
        assert_eq!(wrong(&tree(2, 2)), (true, false));
        write_list(&root, &tree(2, 2), None).unwrap();
        assert_eq!(wrong(&tree(2, 2)), (false, false));
        assert_eq!(wrong(&tree(3, 2)), (true, false));
        assert!(start_branch(&root, &tree(3, 2)).is_err());
        let kept = std::fs::read_to_string(at.join("one-answer.tsv")).unwrap();
        assert_eq!(kept, main(minor + 1));
        // a question that `main` began since: what's beyond its list, once
        let json = "fn f() { serde_json::from_str(a); serde_json::from_str(b); }\n";
        let mut more = tree(2, 2);
        more.0.push(("c.rs".into(), json.into()));
        assert!(!check_places(&root, &more).unwrap().0.is_empty());
        list(main(minor + 1) + "json\tc.rs\t1\n");
        write_list(&root, &more, None).unwrap();
        assert!(!check_places(&root, &more).unwrap().0.is_empty());
        write_list(&root, &more, Some("json")).unwrap();
        assert!(check_places(&root, &more).unwrap().0.is_empty());
        assert!(write_list(&root, &more, Some("json")).is_err());
        // a second list on `main` is no list
        list(main(minor));
        assert!(check_places(&root, &tree(1, 2)).is_err());
        let _ = std::fs::remove_dir_all(&root);
    }

    /// spec 006 FR18: the places in the lists only become fewer: a push that adds one and its line is refused, in
    /// whichever file or list, and one that splits a file isn't. A question that's new, or asks by other words, may have
    /// any.
    #[test]
    fn a_list_only_becomes_shorter() {
        let source = include_str!("one_answer.rs");
        let list =
            |lines: &[&str]| vec![format!("# head\n{}\n", lines.join("\n").replace(' ', "\t"))];
        let before = list(&["whole-file a.rs 2", "json b.rs 1"]);
        let of = |now: &[String]| -> Vec<String> { risen((source, &before), (source, now)) };
        assert!(of(&before).is_empty());
        assert!(of(&list(&["whole-file a.rs 1", "whole-file c.rs 1"])).is_empty());
        let more = of(&list(&[
            "whole-file a.rs 2",
            "whole-file c.rs 1",
            "json b.rs 1",
        ]));
        assert_eq!(more.len(), 1, "{more:?}");
        assert!(more[0].contains("(whole-file): 3 places in the list, and there were 2"));
        let second = [before.clone(), list(&["json d.rs 1"])].concat();
        assert_eq!(of(&second).len(), 1);
        assert_eq!(of(&list(&["numbers a.rs 1"])).len(), 1);
        // the question went by other words, or wasn't there
        let more = list(&["whole-file a.rs 3"]);
        let words = source.replacen("In(\"std::fs::rename\")", "In(\"std::fs::copy\")", 1);
        assert_ne!(words, source);
        assert!(risen((&words, &before), (source, &more)).is_empty());
        let none = source.replacen("name: \"whole-file\"", "name: \"file\"", 1);
        assert!(risen((&none, &before), (source, &more)).is_empty());
        for q in QUESTIONS {
            assert!(words_of(source, q.name).is_some(), "{}", q.name);
        }
    }

    /// spec 006 FR18: what only looks like it isn't: a comment, documentation, another function of the name, and
    /// code that's only there for tests.
    #[test]
    fn what_only_looks_like_a_question_s_word_is_left_alone() {
        let text = "//! std::fs::rename\n/// `LEAN_SYSROOT` says where.\nuse crate::fs;\n\
                    fn rename() { fs::rename(a, b); rename(); } // std::fs::rename(a, b)\n\
                    #[cfg(test)]\nmod tests {\n use std::fs;\n fn t() { fs::rename(a, b); }\n}\n\
                    #[cfg(all(test, unix))]\nfn t() { std::fs::rename(a, b) }\n";
        let found = words_in("", text, &[]);
        assert!(found.is_empty(), "{found:?}");
        // a word that's also a file's ending, where it isn't one
        let text = "#[lean_obj::lean_export(\"Lake.Module.olean\", boxed)] fn f() { let context = extend(\"slean\"); facet(&[\"module\", \"olean\"]); dir.join(\"ir\") }";
        assert_eq!(lines("module-files", text), [0usize; 0]);
        // and code that isn't there in tests is
        assert_eq!(
            lines(
                "process-end",
                "#[cfg(not(test))]\nfn f() { std::process::exit(1) }"
            ),
            [2]
        );
    }

    /// spec 002 FR35: a number of Lean's that's read as a word is found, by what it is where it doesn't fit one, also where the
    /// default stands behind a conversion, and at each call of a function that does nothing else. One that has a branch of its
    /// own there isn't.
    #[test]
    fn a_number_read_as_a_word_is_found_by_what_it_is_past_one() {
        let kinds = |text: &str| -> Vec<(&str, usize)> {
            let readers = readers(&Tree(
                vec![("a/src/b.rs".into(), text.into())],
                String::new(),
            ));
            let found = words_in("a/src/b.rs", text, &readers);
            let named = found.iter().map(|(q, line, _)| (QUESTIONS[*q].name, *line));
            named.filter(|(q, _)| q.starts_with("number-")).collect()
        };
        let one = |read: &str| {
            kinds(&format!(
                "fn f(n: &Nat, xs: &[u8], ys: &Obj) {{\n let i = {read}; }}"
            ))
        };
        for largest in [
            "n.to_u64().unwrap_or(u64::MAX)",
            "n.to_small().map_or(xs.len(), |n| n.min(xs.len()))",
            "n.to_u64().and_then(|n| usize::try_from(n).ok()).unwrap_or(usize::MAX)",
            "n.to_u64().map(|n| n as usize).unwrap_or(xs.len())",
            "n.to_small().filter(|n| *n < 9).unwrap_or(9)",
            "ys.as_obj().unbox().unwrap_or(usize::MAX)",
            "n.saturating_u32()",
        ] {
            assert_eq!(one(largest), [("number-cut", 2)], "{largest}");
        }
        for zero in [
            "n.to_u64().unwrap_or(0) as usize",
            "n.to_small().unwrap_or_default()",
            "ys.as_obj().unbox().unwrap_or(0)",
        ] {
            assert_eq!(one(zero), [("number-zero", 2)], "{zero}");
        }
        assert_eq!(
            one("n.to_u64().expect(\"a small one\")"),
            [("number-end", 2)]
        );
        for other in [
            "n.to_u64()",
            "n.to_small().is_some_and(|n| n < 7)",
            "n.to_u64().map(|n| g(n))",
            "n.to_small().and_then(|i| xs.get(i)).unwrap_or(&b)",
            "n.cut().min(xs.len())",
            // a truth value or an enumeration's
            "p.apply1(n).unbox().unwrap_or(0) != 0",
            "ys.unbox().expect(\"a Bool\")",
        ] {
            assert_eq!(one(other), [], "{other}");
        }
        // through a function of the file's own, one that calls it, and another module's
        let own = "fn small(n: &Nat) -> usize { n.to_small().unwrap_or(usize::MAX) }\n\
                   fn arity(i: &Info) -> usize {\n small(i.num()) }\n\
                   mod x { fn g(i: &Info) -> bool {\n arity(i) > super::small(i.b()) } }\n\
                   fn twice(n: &Nat) -> usize {\n small(n) * 2 }";
        assert_eq!(kinds(own), [1, 3, 5, 5, 7].map(|l| ("number-cut", l)));
        let tree = Tree(
            vec![
                (
                    "p/a-b/src/m/util.rs".into(),
                    "pub fn small(n: &Nat) -> usize { n.to_small().unwrap_or(0) }".into(),
                ),
                ("p/a-b/src/m/x.rs".into(), String::new()),
            ],
            String::new(),
        );
        let readers = readers(&tree);
        let in_x = |text: &str| words_in("p/a-b/src/m/x.rs", text, &readers).len();
        for call in [
            "crate::m::util::small(n)",
            "super::util::small(n)",
            "a_b::m::util::small(n)",
        ] {
            assert_eq!(in_x(&format!("fn f(n: &Nat) {{ {call}; }}")), 1, "{call}");
        }
        assert_eq!(
            in_x("use super::util::small;\nfn f(n: &Nat, m: &Nat) { small(n); small(m); }"),
            2
        );
        assert_eq!(
            in_x("use super::util::*;\nfn f(ns: &[Nat]) { ns.iter().map(small); }"),
            1
        );
        assert_eq!(
            in_x("fn small(n: u8) -> u8 { n }\nfn f() { crate::other::small(3); }"),
            0
        );
    }

    /// spec 006 FR18: a question's strings, numbers, methods and fields.
    #[test]
    fn strings_numbers_and_methods_are_found() {
        assert_eq!(
            lines(
                "toolchain",
                "fn f() { v(\"LEAN_SYSROOT\"); v(\"LEAN_SYSROOTS\") }"
            ),
            [1]
        );
        assert_eq!(
            lines(
                "memory",
                "fn f() { r(\"/proc/self/status\"); r(\"/proc/cpuinfo\") }"
            ),
            [1]
        );
        assert_eq!(
            lines(
                "module-files",
                "fn f() { p(\"x.olean\"); p(\"no .olean here.\") }"
            ),
            [1]
        );
        // a number is one however it's written: with zeros in front, in tens, with its type
        for fnv in [
            "0xcbf2_9ce4_8422_2325",
            "0xCBF29CE484222325u64",
            "0x0000_0100_0000_01b3",
            "1_099_511_628_211",
            "1099511628211u64",
            "14695981039346656037",
        ] {
            let text = format!("const A: u64 = {fnv};");
            assert_eq!(lines("content-hash", &text), [1], "{fnv}");
        }
        for other in ["0xcbf29ce48422232", "0x01b3", "1.5", "1e9", "0b11", "b'a'"] {
            let text = format!("const A: u64 = {other};");
            assert_eq!(lines("content-hash", &text), [0usize; 0], "{other}");
        }
        // a hasher of one's own, and not what only takes one
        let own = "use std::hash::{Hash, Hasher};\nimpl Hash for K { fn hash<H: Hasher>(&self, h: &mut H) {} }\n\
                   impl Hasher for Mine {}\nimpl std::hash::Hasher for Other {}\nimpl Mine { fn f(h: impl Hasher) {} }";
        assert_eq!(lines("table-hash", own), [3, 4]);
        let stat = asked("same-file", "fn f() { m.ino(); st.st_ino; ino() }");
        assert_eq!(stat, [(1, ".ino".to_string()), (1, ".st_ino".to_string())]);
        let windows = "fn f() { of.nFileIndexHigh; of.dwVolumeSerialNumber; of.ChangeTime }";
        assert_eq!(asked("same-file", windows).len(), 3);
        let stat = "fn f() { m.modified(); s.modified; s.modified = true; b.modified(true) }";
        let stat = asked("same-file", stat);
        assert_eq!(stat, [(1, ".modified".to_string())]);
        let dots =
            "fn f() { s.split('.'); s.split(',').next('.'); v.join(\".\"); s.split(\"..\") }";
        let dots = asked("name-of-text", dots);
        assert_eq!(
            dots,
            [
                (1, ".join('.')".to_string()),
                (1, ".split('.')".to_string())
            ]
        );
    }

    fn things(files: &[(&str, &str)]) -> Vec<(String, Vec<Thing>)> {
        let of = |(f, t): &(&str, &str)| (f.to_string(), Things::of(t));
        files.iter().map(of).collect()
    }

    /// Why what `new` has and `old` hasn't is there already, `old` and `new` being the files before and after.
    fn refused(old: &[(&str, &str)], new: &[(&str, &str)]) -> Vec<String> {
        let (before, after) = (things(old), things(new));
        let new: Vec<_> = after.iter().collect();
        let lean = ["Nat.gcd", "Lean.Expr.hasLooseBVar"]
            .map(String::from)
            .into();
        again(&added(&before, &new), &after, &lean, &HashSet::new())
    }

    const EUCLID: &str = "/// `Nat.gcd a b`.\nfn gcd(mut a: u128, mut b: u128) -> u128 {\n    while b != 0 {\n        \
                          (a, b) = (b, a % b);\n    }\n    a\n}\n";

    /// spec 006 FR18: what happened on Dec 18 and 19, 2026: the engine of `Meta` got a `Nat.gcd` of its own beside
    /// `omega`'s, in other words, and then another one.
    #[test]
    fn a_second_function_for_one_declaration_of_lean_s_is_refused() {
        let own = "/// `Nat.gcd` on big numbers.\npub(crate) fn common(a: &Big, b: &Big) -> Big {\n    let mut x = \
                   a.clone();\n    let mut y = b.clone();\n    while !y.is_zero() {\n        let r = &x % &y;\n        \
                   x = std::mem::replace(&mut y, r);\n    }\n    x\n}\n";
        let old = [("engines/omega.rs", EUCLID)];
        let new = [("engines/omega.rs", EUCLID), ("ports/offset.rs", own)];
        let why = refused(&old, &new);
        assert_eq!(
            why,
            [
                "  ports/offset.rs:2: `common` is Lean's `Nat.gcd`, and so is engines/omega.rs:2 `gcd`"
            ]
        );
        // a part of it isn't, nor one line that calls it
        let part = own.replace("`Nat.gcd` on", "`Nat.gcd`'s loop on");
        assert!(refused(&old, &[old[0], ("ports/offset.rs", &part)]).is_empty());
        let calls = "/// `Nat.gcd a b`.\nfn common(a: u64, b: u64) -> u128 { crate::gcd(a.into(), b.into()) }\n";
        assert!(refused(&old, &[old[0], ("ports/offset.rs", calls)]).is_empty());
        // and one that a trait gives to its types
        let given = format!("trait Form {{\n{EUCLID}}}\n");
        let why = refused(&[("a.rs", EUCLID)], &[("a.rs", EUCLID), ("b.rs", &given)]);
        assert_eq!(why.len(), 1, "{why:?}");
        let each = "trait Form {\n    /// `Nat.gcd a b`.\n    fn gcd(a: u128,\n        b: u128,\n    ) -> u128;\n}\n";
        assert!(refused(&[("a.rs", EUCLID)], &[("a.rs", EUCLID), ("b.rs", each)]).is_empty());
    }

    const PACKS: &str = "pub fn package_packs(dir: &Path) -> Vec<PathBuf> {\n    let mut out = Vec::new();\n    if \
                         let Ok(entries) = std::fs::read_dir(dir) {\n        for entry in entries.flatten() {\n            \
                         let path = entry.path();\n            if path.extension() == Some(\"slean\") {\n                \
                         out.push(path);\n            }\n        }\n    }\n    out.sort();\n    out\n}\n";

    /// spec 006 FR18: and on Dec 18: programs got a search for a package's packs of their own, with another order
    /// than the import's; `native_decide` proved `False` by it until Dec 21.
    #[test]
    fn a_function_with_an_old_one_s_name_and_words_is_refused() {
        let other = PACKS.replace(
            "out.sort();",
            "FOUND.with(|found| found.insert(dir, out.clone()));",
        );
        let old = [("ports/import.rs", PACKS)];
        let why = refused(&old, &[old[0], ("engines/program.rs", &other)]);
        assert_eq!(why.len(), 1, "{why:?}");
        assert!(why[0].starts_with(
            "  engines/program.rs:1: `package_packs` says much the same as ports/import.rs:1"
        ));
        // the same name for something else is another function
        let else_ = "fn package_packs(count: usize) -> usize {\n    let each = LIMIT / count.max(1);\n    \
                     each.min(64)\n}\nconst X: u8 = 0;\n";
        assert!(refused(&old, &[old[0], ("engines/program.rs", else_)]).is_empty());
        // and one that moved is none
        assert!(refused(&old, &[("ports/packs.rs", PACKS)]).is_empty());
        // two that were there before aren't asked about, whatever else gets their name
        let both = [("a.rs", PACKS), ("b.rs", PACKS)];
        assert!(refused(&both, &both).is_empty());
        assert!(refused(&both, &[("0.rs", else_), both[0], both[1]]).is_empty());
    }

    /// spec 006 FR18: a second type of one name with the same parts is refused.
    #[test]
    fn a_second_type_with_the_same_parts_is_refused() {
        let info = "pub enum BinderInfo {\n    Default,\n    Implicit,\n    StrictImplicit,\n    InstImplicit,\n}\n";
        let why = refused(&[("a.rs", info)], &[("a.rs", info), ("b.rs", info)]);
        assert_eq!(
            why,
            ["  b.rs:1: `BinderInfo` says much the same as a.rs:1 `BinderInfo`"]
        );
        let own = "struct BinderInfo {\n    name: Name,\n    depth: usize,\n}\n";
        assert!(refused(&[("a.rs", info)], &[("a.rs", info), ("b.rs", own)]).is_empty());
    }

    /// spec 006 FR18: a message says why there have to be two, in words.
    #[test]
    fn two_copies_need_a_reason() {
        let two =
            two_copies("x\n\nTwo-Copies: gcd: the header's is C; `ir-fuzz` runs both\n").unwrap();
        assert!(two.contains("gcd") && two.len() == 1);
        assert!(two_copies("Two-Copies: gcd").is_err());
        assert!(two_copies("Two-Copies: gcd: needed").is_err());
    }

    /// spec 006 FR18: the workspace passes the check: no place beside a question's owner that the list lacks, no
    /// line of it that is stale, and a reason for each library.
    #[test]
    fn the_workspace_answers_each_question_once() {
        let root = crate::util::repo_root();
        check_tree(&root, &Tree::read(&root).unwrap()).unwrap();
    }

    /// spec 004 FR85: tests, fuzzers and tools draw from slean-base's generator. What makes one in the four usual ways
    /// stands nowhere else, tests included, which the check leaves out.
    #[test]
    fn numbers_at_random_come_from_one_place() {
        let others = [
            ("engines/slean-base/src/random.rs", "the generator"),
            (
                "engines/slean-base/src/sort.rs",
                "which one of two isn't more than the other",
            ),
            (
                "engines/slean-kernel/src/nbe/value.rs",
                "a hash of two words",
            ),
            (
                "ports/slean-init/tests/core_data.rs",
                "Lean's own, in Lean's test beside it",
            ),
        ];
        let root = crate::util::repo_root();
        let mut paths = Vec::new();
        crate::util::walk_crates(&root, &mut paths);
        crate::util::walk(&root.join("xtask/src"), &mut paths);
        let mut found = BTreeSet::new();
        for p in paths
            .iter()
            .filter(|p| p.extension() == Some("rs".as_ref()))
        {
            let text = std::fs::read_to_string(p).unwrap();
            let is_step = |l: &str| {
                let l = l.replace('_', "").to_lowercase();
                let times = l.split("wrappingmul(").nth(1).unwrap_or_default();
                let by = [
                    "0x94d049bb133111eb",
                    "0x2545f4914f6cdd1d",
                    "6364136223846793005",
                ];
                by.iter().any(|n| times.starts_with(n))
                    || l.contains("^=") && (l.ends_with("<< 13;") || l.ends_with(">> 12;"))
            };
            if text.lines().any(is_step) {
                let rel = p.strip_prefix(&root).unwrap().to_string_lossy();
                found.insert(rel.replace('\\', "/"));
            }
        }
        let others = others.map(|(file, _why)| file.to_string());
        assert_eq!(found, BTreeSet::from(others));
    }
}
