//! spec 007 FR3–FR8: the environment variables slean reads, all of them listed here.
//!
//! A user sets one of [`USER_VARS`]: eight knobs, and four lists that hold everything else:
//!
//! - `SLEAN_LOG=<area>[=<file>][,…]` ([`log`]): diagnostics of an area ([`LOG_AREAS`]), on
//!   stderr or appended to a file; `all` is every area.
//! - `SLEAN_OFF=<feature>[,…]` ([`off`]): subsystems that are on by default, turned off
//!   ([`OFF_FEATURES`]).
//! - `SLEAN_TUNE=<key>=<value>[,…]` ([`tune`]): numbers (thresholds, sizes, thread counts,
//!   timeouts: [`TUNE_KEYS`]).
//! - `SLEAN_DEBUG=<flag>[,…]` ([`debug`]): developers' checks and traces ([`DEBUG_FLAGS`]).
//!
//! The lists are read at each call, as the variables they replace were (tests set them in their
//! own process); a caller on a hot path keeps the answer. What slean passes to its own processes is
//! named `SLEAN_INTERNAL_*` ([`INTERNAL_VARS`]).
//! `cargo xtask env-check` refuses a `SLEAN_*` name in the source that is none of these (and not
//! yet migrated: [`LEGACY_VARS`], which only shrinks), and an area, feature, key or flag that is
//! not listed.

use std::ffi::OsString;
use std::path::PathBuf;

/// A documented name: what it is called and what it does.
#[derive(Debug, Clone, Copy)]
pub struct Entry {
    pub name: &'static str,
    pub doc: &'static str,
}

const fn e(name: &'static str, doc: &'static str) -> Entry {
    Entry { name, doc }
}

/// spec 007 FR3: the variables a user may set, each documented.
pub const USER_VARS: &[Entry] = &[
    e(
        "SLEAN_KERNEL",
        "The kernel that checks declarations: `nbe` (the fast kernel, the default in batch elaboration) or `ref` (the reference port; the default in long-lived processes).",
    ),
    e(
        "SLEAN_PROOF_CACHE",
        "The proof-term cache of batch elaboration: `0` keeps none, a directory moves it.",
    ),
    e(
        "SLEAN_CDN",
        "Prebuilt dependencies from slean's CDN: a channel, or `0` for none.",
    ),
    e(
        "SLEAN_OLEAN",
        "`1`: read and write `.olean` files as Lean does, rather than slean's native stores.",
    ),
    e(
        "SLEAN_IMAGES",
        "Import images: `0` uses none, `load` reads them but writes none, `always` writes one on the first miss.",
    ),
    e(
        "SLEAN_JIT",
        "`0`: interpreted code is never compiled to native code just in time.",
    ),
    e(
        "SLEAN_DAEMON",
        "`1`: `lean` and `lake build` are served by a build daemon.",
    ),
    e(
        "SLEAN_REPL_SERVER",
        "A socket: `slean repl` sends its session to the shared REPL server there.",
    ),
    e(
        "SLEAN_LOG",
        "`<area>[=<file>][,…]`: an area's diagnostics on stderr, or appended to the file; `all` is every area.",
    ),
    e(
        "SLEAN_OFF",
        "`<feature>[,…]`: turns off subsystems that are on by default.",
    ),
    e(
        "SLEAN_TUNE",
        "`<key>=<value>[,…]`: tuning numbers (thresholds, sizes, thread counts, timeouts).",
    ),
    e(
        "SLEAN_DEBUG",
        "`<flag>[,…]`: developers' checks and traces.",
    ),
];

/// spec 007 FR7: what slean passes to its own processes and tests (not knobs).
pub const INTERNAL_VARS: &[Entry] = &[
    e(
        "SLEAN_INTERNAL_KEY_FILE",
        "The file of slean's secret (spec 007 FR2), for tests that keep their own.",
    ),
    e(
        "SLEAN_INTERNAL_PRINT_PREFIX_PROBE",
        "Set in the `lean --print-prefix` slean-ir runs to find the toolchain, which then runs none in turn.",
    ),
    e(
        "SLEAN_INTERNAL_IR_COMMIT",
        "slean-ir's source hash, which its build script gives the compiler (AOT libraries record it).",
    ),
    e(
        "SLEAN_INTERNAL_LLVM_NATIVES_CHILD",
        "Marks the child process of slean-compiler-ir's LLVM natives test.",
    ),
    e(
        "SLEAN_INTERNAL_IMAGE_DIR",
        "The directory of import images, for the oracle and tests (else the cache's `images`).",
    ),
    e(
        "SLEAN_INTERNAL_EPOCH_ROLE",
        "Marks the child processes of slean-image's build-epoch test.",
    ),
    e(
        "SLEAN_INTERNAL_MEMCHECK_CHILD",
        "Marks the child processes of slean-rt-core's memory-check tests.",
    ),
];

/// spec 007 FR4: the areas of `SLEAN_LOG`.
pub const LOG_AREAS: &[Entry] = &[
    e(
        "jit",
        "Each batch slean-ir compiles just in time: its name, time, size and functions, or why it failed.",
    ),
    e(
        "aot",
        "Each ahead-of-time library: loaded, or why not; `slean build --aot`'s decisions.",
    ),
    e(
        "probe",
        "The all-Rust binary's gaps: a native of Lean's own modules this process lacks (`native-miss`, once per symbol; spec 015 FR17).",
    ),
    e(
        "image",
        "Each import-image lookup and save: hit, miss, reject (with its reason), marker, save, save-failed.",
    ),
    e(
        "image-stats",
        "What each import image saved or loaded holds and costs (sizes and times).",
    ),
    e(
        "image-key",
        "Every part of each import key computed, to find what differs between two keys.",
    ),
    e(
        "slots",
        "Each generated import slot's outcome: the Rust entry, none, or a signature that differs.",
    ),
    e(
        "originals",
        "Each compiled original (`slean_lean_<symbol>`) looked up at run time (link-check --discover).",
    ),
    e(
        "nbe-stats",
        "The fast kernel's operation counts for the run (non-zero in `nbe-stats` feature builds).",
    ),
    e(
        "nbe-stats-decl",
        "The fast kernel's operation counts per declaration, and for the run.",
    ),
    e(
        "read-times",
        "The phases of reading an export (parse, build, index) and their times.",
    ),
    e(
        "leanchecker",
        "What leanchecker's fast path did: declarations accepted, modules read, or why it replayed.",
    ),
    e(
        "sat-inprocess",
        "In-process CaDiCaL's identity evidence: the binary run too, and whether its answers match (JSON lines).",
    ),
    e(
        "sat-bitblast",
        "The flat bitblaster against Std's compiled one, per tactic call (JSON lines).",
    ),
];

/// spec 007 FR5: the features of `SLEAN_OFF`.
pub const OFF_FEATURES: &[Entry] = &[
    e(
        "aot",
        "Ahead-of-time libraries: neither built by `slean build` nor loaded (spec 015 FR4).",
    ),
    e(
        "aot-charge",
        "Ahead-of-time code charging the heartbeats the interpreter would spend.",
    ),
    e(
        "sat-inprocess",
        "`External.satQuery` with CaDiCaL in process; the `cadical` binary runs instead (spec 028 FR5).",
    ),
    e(
        "sat-bitblast",
        "slean-sat's flat bitblaster; Std's compiled code runs instead (spec 028 FR9).",
    ),
];

/// spec 007 FR6: the keys of `SLEAN_TUNE`.
pub const TUNE_KEYS: &[Entry] = &[
    e(
        "jit-threshold",
        "Runs of an interpreted function before it is compiled just in time (default 1536).",
    ),
    e(
        "jit-tier2",
        "Further runs before a quickly compiled batch is compiled again thoroughly (default 16384; 0: one thorough tier).",
    ),
    e(
        "jit-rc-inline-max",
        "The largest JIT batch (IR instructions) that counts references inline rather than through helpers (default 64; 0: always helpers).",
    ),
    e(
        "image-max-bytes",
        "The size the import-image directory is kept under (default 20 GiB).",
    ),
    e(
        "image-threads",
        "The threads that authenticate and validate an import image (default: the cores, up to 8).",
    ),
    e(
        "memcheck-quarantine-mib",
        "The MiB of newer frees before a freed block leaves memcheck's quarantine (default 256).",
    ),
    e(
        "purge-delay-ms",
        "How long free memory stays unused before the allocator gives it back (default 5000).",
    ),
    e(
        "nbe-session-log2",
        "log2 of the values a fast-kernel session keeps before it is reset (default 18).",
    ),
    e(
        "check-order",
        "`file`: `slean check` checks declarations in file order rather than by dependencies.",
    ),
    e(
        "check-show",
        "The failures `slean check --olean` lists (default 50).",
    ),
    e(
        "sat-portfolio",
        "CaDiCaL instances raced per query, at most 64 (default 1: no portfolio; spec 028 FR6).",
    ),
    e(
        "sat-cache",
        "A directory: solver answers are kept there and reused (opt-in; spec 028 FR8).",
    ),
];

/// spec 007 FR6: the flags of `SLEAN_DEBUG`.
pub const DEBUG_FLAGS: &[Entry] = &[
    e(
        "cranelift-verify",
        "Runs Cranelift's IR verifier on every function compiled (always on in debug builds).",
    ),
    e(
        "image-sync",
        "Saves import images in the importing process rather than a forked child.",
    ),
    e(
        "memcheck-sites",
        "Memcheck also records where each block was allocated and freed.",
    ),
    e(
        "decl",
        "The fast kernel prints each declaration's type and value.",
    ),
    e(
        "unfold",
        "The fast kernel counts unfoldings and derived rules, and prints the values it brings to whnf.",
    ),
    e(
        "panic",
        "The fast kernel panics at its first failed definitional-equality check (a debug stop).",
    ),
    e("trace-delta", "The kernel traces each lazy delta step."),
    e(
        "trace-pp",
        "The fast kernel prints the terms of each lazy delta step it traces.",
    ),
];

/// spec 007 FR8: the variables read before the consolidation, not yet moved under the lists
/// above. `cargo xtask env-check` allows them, and only them; each migration removes some, and
/// none is ever added.
pub const LEGACY_VARS: &[&str] = &[
    "SLEAN_CDN_LOG",
    "SLEAN_COMPACT_DEBUG",
    "SLEAN_COVERAGE_DIR",
    "SLEAN_DAEMON_DIR",
    "SLEAN_DAEMON_ENV",
    "SLEAN_DAEMON_ENV_KEY",
    "SLEAN_DAEMON_FAST",
    "SLEAN_DAEMON_FAST_DEBUG",
    "SLEAN_DAEMON_FILES",
    "SLEAN_DAEMON_IDLE",
    "SLEAN_DAEMON_IMPORTS",
    "SLEAN_DAEMON_LOG",
    "SLEAN_DAEMON_MAX",
    "SLEAN_DAEMON_MAX_RSS",
    "SLEAN_DAEMON_START_TIMEOUT",
    "SLEAN_DB",
    "SLEAN_DB_BASE",
    "SLEAN_DB_CACHE",
    "SLEAN_DB_HYDRATE",
    "SLEAN_DB_PROOF_CACHE_MB",
    "SLEAN_DB_STATS",
    "SLEAN_DECODE_THREADS",
    "SLEAN_EXACT_INDEX",
    "SLEAN_EXACT_INDEX_LOG",
    "SLEAN_EXACT_INDEX_MAX_BYTES",
    "SLEAN_EXACT_INDEX_MIN_BUILD_MS",
    "SLEAN_FAST_KERNEL_CHECK",
    "SLEAN_FAST_KERNEL_LOG",
    "SLEAN_FAST_KERNEL_LOG_ALL",
    "SLEAN_FILL_THREADS",
    "SLEAN_HYDRATED_CACHE",
    "SLEAN_IMPORT_RESCAN_CHECK",
    "SLEAN_LAKE_NATIVE",
    "SLEAN_LAKE_NATIVE_LOG",
    "SLEAN_LAZY_IMPORT",
    "SLEAN_LINK_ARGS",
    "SLEAN_NATIVE_IMPORTS",
    "SLEAN_NATIVE_SLEAN",
    "SLEAN_OLEAN_VALIDATED",
    "SLEAN_PARALLEL_IMPORT",
    "SLEAN_PAR_KERNEL",
    "SLEAN_PAR_KERNEL_LOG",
    "SLEAN_PP_UNRESOLVE_CHECK",
    "SLEAN_PRECOMPILE_CLANG",
    "SLEAN_PROOF_CACHE_LOG",
    "SLEAN_PROOF_CACHE_MAX_GB",
    "SLEAN_PROOF_CACHE_MIN_MS",
    "SLEAN_PROOF_CACHE_PRECHECK",
    "SLEAN_RECORD_FRAMELESS_DEBUG",
    "SLEAN_RECORD_LOG",
    "SLEAN_RECORD_NAMES",
    "SLEAN_RECORD_REPORT_VERBOSE",
    "SLEAN_RECORD_TRACE_EXT",
    "SLEAN_REGION_ARCHIVES",
    "SLEAN_REGION_CACHE",
    "SLEAN_REGION_CACHE_DAYS",
    "SLEAN_REGION_CACHE_MAX_GB",
    "SLEAN_REGION_STATS",
    "SLEAN_REPL_HEADER_CACHE",
    "SLEAN_SERVER_FAST",
    "SLEAN_SERVER_FAST_LOG",
    "SLEAN_SNAPSHOT_CAPACITY",
    "SLEAN_SNAPSHOT_MAX_STUCK",
    "SLEAN_SPEC_FREEZE",
    "SLEAN_TRACE",
];

/// Whether `name` is a variable slean may read: a user's, an internal one, or not yet migrated.
pub fn is_known_var(name: &str) -> bool {
    USER_VARS
        .iter()
        .chain(INTERNAL_VARS)
        .any(|v| v.name == name)
        || LEGACY_VARS.contains(&name)
}

fn listed(list: &[Entry], name: &str) -> bool {
    list.iter().any(|x| x.name == name)
}

/// A comma-separated list variable, read now: its items, trimmed, empty ones left out.
fn items(var: &str) -> Vec<String> {
    parse_items(std::env::var_os(var))
}

fn parse_items(v: Option<OsString>) -> Vec<String> {
    v.map(|v| {
        v.to_string_lossy()
            .split(',')
            .map(|s| s.trim().to_string())
            .filter(|s| !s.is_empty())
            .collect()
    })
    .unwrap_or_default()
}

/// Where an area's diagnostics go ([`log`]).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LogTarget {
    Stderr,
    File(PathBuf),
}

impl LogTarget {
    /// Writes `text` (one or more whole lines) to stderr, or appends it to the file in one write
    /// (so that lines of processes logging to one file do not interleave); errors are dropped.
    pub fn write(&self, text: &str) {
        use std::io::Write;
        match self {
            LogTarget::Stderr => {
                let _ = std::io::stderr().write_all(text.as_bytes());
            }
            LogTarget::File(p) => {
                if let Ok(mut f) = std::fs::OpenOptions::new()
                    .create(true)
                    .append(true)
                    .open(p)
                {
                    let _ = f.write_all(text.as_bytes());
                }
            }
        }
    }
}

/// `SLEAN_LOG`'s target for `area` among `items`: `area` or `area=<file>`, else `all`.
fn log_target(items: &[String], area: &str) -> Option<LogTarget> {
    let mut all = None;
    for it in items {
        let (name, file) = match it.split_once('=') {
            Some((n, f)) => (n.trim(), Some(f.trim())),
            None => (it.as_str(), None),
        };
        let target = match file {
            Some(f) if !f.is_empty() => LogTarget::File(PathBuf::from(f)),
            _ => LogTarget::Stderr,
        };
        if name == area {
            return Some(target);
        }
        if name == "all" {
            all = Some(target);
        }
    }
    all
}

/// spec 007 FR4: where `SLEAN_LOG` sends the diagnostics of `area` (one of [`LOG_AREAS`]), if
/// anywhere.
pub fn log(area: &str) -> Option<LogTarget> {
    debug_assert!(
        listed(LOG_AREAS, area),
        "SLEAN_LOG area `{area}` is not listed"
    );
    log_target(&items("SLEAN_LOG"), area)
}

/// spec 007 FR4: writes one line to `$area`'s log ([`log`]) when it is on:
/// `slean_config::logln!("jit", "compiled {name}")`.
#[macro_export]
macro_rules! logln {
    ($area:expr, $($arg:tt)*) => {
        if let Some(t) = $crate::log($area) {
            t.write(&format!("{}\n", format_args!($($arg)*)));
        }
    };
}

/// spec 007 FR5: whether `SLEAN_OFF` turns `feature` (one of [`OFF_FEATURES`]) off.
pub fn off(feature: &str) -> bool {
    debug_assert!(
        listed(OFF_FEATURES, feature),
        "SLEAN_OFF feature `{feature}` is not listed"
    );
    items("SLEAN_OFF").iter().any(|f| f == feature)
}

/// Whether a value of `SLEAN_OFF` names `feature` ([`off`] on a given value, for tests).
pub fn off_in(value: Option<&std::ffi::OsStr>, feature: &str) -> bool {
    parse_items(value.map(OsString::from))
        .iter()
        .any(|f| f == feature)
}

/// `key`'s value among `SLEAN_TUNE`'s `items`, the last one given.
fn tune_value<'a>(items: &'a [String], key: &str) -> Option<&'a str> {
    items
        .iter()
        .rev()
        .filter_map(|it| it.split_once('='))
        .find(|(k, _)| k.trim() == key)
        .map(|(_, v)| v.trim())
}

/// spec 007 FR6: `SLEAN_TUNE`'s value of `key` (one of [`TUNE_KEYS`]), parsed; `None` when unset
/// or unparsable (the caller's default then applies).
pub fn tune<T: std::str::FromStr>(key: &str) -> Option<T> {
    debug_assert!(
        listed(TUNE_KEYS, key),
        "SLEAN_TUNE key `{key}` is not listed"
    );
    tune_value(&items("SLEAN_TUNE"), key)?.parse().ok()
}

/// spec 007 FR6: whether `SLEAN_DEBUG` sets `flag` (one of [`DEBUG_FLAGS`]).
pub fn debug(flag: &str) -> bool {
    debug_assert!(
        listed(DEBUG_FLAGS, flag),
        "SLEAN_DEBUG flag `{flag}` is not listed"
    );
    items("SLEAN_DEBUG").iter().any(|f| f == flag)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn list(s: &str) -> Vec<String> {
        parse_items(Some(OsString::from(s)))
    }

    /// spec 007 FR4: `SLEAN_LOG` names areas, each on stderr or into a file; `all` covers the
    /// areas not named; spaces and empty items are ignored.
    #[test]
    fn log_areas_go_to_stderr_or_their_file() {
        let l = list(" jit , image=/tmp/i.log,,probe=");
        assert_eq!(log_target(&l, "jit"), Some(LogTarget::Stderr));
        assert_eq!(
            log_target(&l, "image"),
            Some(LogTarget::File(PathBuf::from("/tmp/i.log")))
        );
        assert_eq!(log_target(&l, "probe"), Some(LogTarget::Stderr));
        assert_eq!(log_target(&l, "cdn"), None);
        let all = list("all=/tmp/a,jit");
        assert_eq!(
            log_target(&all, "cdn"),
            Some(LogTarget::File(PathBuf::from("/tmp/a")))
        );
        assert_eq!(log_target(&all, "jit"), Some(LogTarget::Stderr));
        assert!(parse_items(None).is_empty());
    }

    /// spec 007 FR6: `SLEAN_TUNE` gives `key=value` pairs, the last one of a key winning.
    #[test]
    fn tune_reads_the_last_value_of_a_key() {
        let l = list("jit-threshold=10, other=x,jit-threshold = 20");
        assert_eq!(tune_value(&l, "jit-threshold"), Some("20"));
        assert_eq!(tune_value(&l, "other"), Some("x"));
        assert_eq!(tune_value(&l, "missing"), None);
    }

    /// spec 007 FR3, FR7, FR8: every name is listed once, user variables and internal ones are
    /// documented, and none of them is also a legacy variable.
    #[test]
    fn the_registry_names_each_variable_once() {
        let mut names: Vec<&str> = USER_VARS
            .iter()
            .chain(INTERNAL_VARS)
            .map(|v| v.name)
            .chain(LEGACY_VARS.iter().copied())
            .collect();
        let n = names.len();
        names.sort();
        names.dedup();
        assert_eq!(names.len(), n, "a name is listed twice");
        for v in USER_VARS.iter().chain(INTERNAL_VARS) {
            assert!(v.name.starts_with("SLEAN_") && !v.doc.is_empty(), "{v:?}");
        }
        for v in INTERNAL_VARS {
            assert!(v.name.starts_with("SLEAN_INTERNAL_"), "{v:?}");
        }
        for list in [LOG_AREAS, OFF_FEATURES, TUNE_KEYS, DEBUG_FLAGS] {
            let mut ns: Vec<&str> = list.iter().map(|x| x.name).collect();
            let n = ns.len();
            ns.sort();
            ns.dedup();
            assert_eq!(ns.len(), n);
            for x in list {
                assert!(!x.doc.is_empty() && !x.name.contains([',', '=']), "{x:?}");
            }
        }
    }
}
