//! How the oracle runs slean.
//!
//! The oracle relies on these commands of the `slean` binary (each track implements its own):
//!
//! - `leanchecker --from-export <export.ndjson>` (the toolchain's, on slean-kernel): type checks
//!   every declaration of a lean4export file. Exit code 0 accepts, 1 rejects, 2 declines (the
//!   Lean Kernel Arena's protocol).
//! - `slean lean <lean arguments…>`: behaves like Lean v4.37.0's `lean` with the same
//!   arguments: the same messages on stdout and stderr, the same exit code, the same files
//!   written (`-o`, `-i`, `--c`, …).
//! - `leanexport <modules…> [-- <constants…>]`: like stock Lean's (the modules are found through
//!   `LEAN_PATH`), the lean4export NDJSON of those constants and their dependencies, read from the
//!   `.olean` files.
//!
//! Any command may decline an input it cannot handle yet: it prints a line
//! `slean: unsupported: <reason>` on stderr and exits with code 2. The oracle reports such
//! runs as declined, grouped by reason, instead of as failures. Today's `slean` declines
//! everything (it prints that it implements nothing and exits with code 2).

use crate::hash::{self, H, KeyBuilder};
use crate::toolchain::CRASHES;
use slean_base::toolchain::Toolchain;
use std::path::{Path, PathBuf};

#[derive(Clone, Debug)]
pub struct Slean {
    pub bin: PathBuf,
    /// Hash of its toolchain, every file, and of `env`: results cached for one toolchain and environment are reused only for
    /// them.
    pub id: H,
    /// Hash of its toolchain alone: what a toolchain directory with links to it depends on
    /// (one per toolchain, whatever the environment, so programs that key caches on their own path
    /// see the same binary in every pass).
    pub toolchain_id: H,
    /// Extra environment of every slean process (`--slean-env`, e.g. a mode switch).
    pub env: Vec<(String, String)>,
    /// Whether the binary is slean (it knows `--slean-version`) and so records its runs in
    /// `SLEAN_INTERNAL_TRACE`. Another binary under test (a patched Lean build) does not: its tests
    /// count as running it.
    pub traces: bool,
    /// Whether it's a build with AddressSanitizer (`xtask slean --asan`), which needs many times the release's time.
    pub sanitizer: bool,
}

/// Exit code of a declined run.
pub const DECLINED: i32 = 2;

/// The SLEAN_* variables of the oracle's own environment that configure slean: all of them
/// but the oracle's own (`SLEAN_ORACLE_DIR`, `SLEAN_CORPUS_DIR`), the one it sets per process (`SLEAN_INTERNAL_TRACE`) and [`CRASHES`].
pub fn inherited_slean_vars() -> Vec<(String, String)> {
    let mut v: Vec<(String, String)> = std::env::vars()
        .filter(|(k, _)| {
            let own = [
                "SLEAN_ORACLE_DIR",
                "SLEAN_CORPUS_DIR",
                "SLEAN_INTERNAL_TRACE",
                CRASHES,
            ];
            k.starts_with("SLEAN_") && !own.contains(&&**k)
        })
        .collect();
    v.sort();
    v
}

/// The toolchain that `bin` is in the `bin` of, if it's in one.
fn toolchain_of(bin: &Path) -> Option<Toolchain> {
    let at = Toolchain::at(bin.ancestors().nth(2)?);
    at.lib_dir().is_dir().then_some(at)
}

/// The directory of the toolchain of `bin`, a program that's compared with stock Lean's.
pub(crate) fn toolchain_root(bin: &Path) -> Result<PathBuf, String> {
    let toolchain = toolchain_of(bin).ok_or_else(|| format!("{}: in no toolchain", bin.display()));
    toolchain.map(|t| t.root().to_path_buf())
}

/// spec 040 FR117: the toolchain that slean's program `bin` is of, with everything in it that Lean's tests, Lake and a program that
/// they link go by; else an error that names what it lacks. Nobody puts stock Lean's in the place of a part that's missing: what's
/// compared then is stock Lean with itself.
pub fn whole_toolchain(bin: &Path) -> Result<Toolchain, String> {
    let toolchain = toolchain_of(bin).ok_or_else(|| {
        format!(
            "{}: a program of slean's in no toolchain (`cargo xtask slean` makes one)",
            bin.display()
        )
    })?;
    let lib = toolchain.lib_dir();
    // (Lean's core is one file, or in a toolchain that a release is made of a file for each module)
    let core = ["core.slean", "Init.slean"].map(|name| lib.join(name));
    let core = core.iter().find(|p| p.is_file()).unwrap_or(&core[0]);
    let tools = [
        "lean",
        "lake",
        "leanc",
        "leanchecker",
        "leanexport",
        "leanir",
        "leanmake",
        "repl",
    ];
    let libraries = ["leanshared", "Lake_shared"].map(|name| toolchain.library(name));
    let archives = ["libslean_rt_static.a", "libInit.a", "libStd.a"].map(|name| lib.join(name));
    let read =
        ["include/lean/lean.h", "share/lean/lean.mk"].map(|name| toolchain.root().join(name));
    let parts = tools.iter().map(|name| toolchain.program(name));
    let parts = parts
        .chain(libraries)
        .chain(archives)
        .chain(read)
        .chain([core.clone()]);
    let lacks: Vec<String> = parts
        .filter(|p| !p.is_file())
        .map(|p| {
            p.strip_prefix(toolchain.root())
                .unwrap_or(&p)
                .display()
                .to_string()
        })
        .collect();
    match lacks.is_empty() {
        true => Ok(toolchain),
        false => Err(format!(
            "slean's toolchain {} lacks {} (`cargo xtask slean` makes a whole one)",
            toolchain.root().display(),
            lacks.join(", ")
        )),
    }
}

/// The key of the toolchain that the program `bin` is of: of what's in every file of it that a run reads, wherever it lies. (Not its
/// sources, nor when it was built.) A program that's of none, as a test's, has its own.
///
/// Until Dec 24 2026 it went by `lean`, `lake` and Lean's core alone: with another `libleanshared.so`, runtime or `lean.h` a run
/// got the results of the one before.
fn toolchain_id(bin: &Path) -> Result<H, String> {
    let mut k = KeyBuilder::new("slean-toolchain");
    let Some(toolchain) = toolchain_of(bin) else {
        return Ok(k.str("lean").hash(hash::file(bin)?).finish());
    };
    for part in ["bin", "include", "lib", "share"] {
        if toolchain.root().join(part).is_dir() {
            hash_tree(&mut k, toolchain.root(), Path::new(part))?;
        }
    }
    Ok(k.finish())
}

/// Adds the files of the directory `dir` of `root` to the key `k`, by their names there and what's in them. A link to a program beside
/// it is that (most of slean's tools are links to one program); any other, as a toolchain has that was laid out by links, is what it leads
/// to: a directory's files, too.
fn hash_tree(k: &mut KeyBuilder, root: &Path, dir: &Path) -> Result<(), String> {
    let at = root.join(dir);
    let failed = |e: std::io::Error| format!("{}: {e}", at.display());
    let entries: Result<Vec<_>, _> = std::fs::read_dir(&at).map_err(failed)?.collect();
    let mut entries = entries.map_err(failed)?;
    entries.sort_by_key(|e| e.file_name());
    for e in entries {
        let (file, name) = (e.path(), dir.join(e.file_name()));
        let beside = |to: &PathBuf| to.components().count() == 1;
        if let Some(to) = std::fs::read_link(&file).ok().filter(beside) {
            k.str(&name.to_string_lossy())
                .str("link")
                .str(&to.to_string_lossy());
        } else if file.is_dir() {
            hash_tree(k, root, &name)?;
        } else {
            k.str(&name.to_string_lossy())
                .str("file")
                .hash(hash::file(&file)?);
        }
    }
    Ok(())
}

impl Slean {
    pub fn new(bin: &Path) -> Result<Slean, String> {
        Slean::with_env(bin, vec![])
    }

    pub fn with_env(bin: &Path, env: Vec<(String, String)>) -> Result<Slean, String> {
        let bin = bin
            .canonicalize()
            .map_err(|e| format!("{}: {e}", bin.display()))?;
        // Every SLEAN_* variable of the oracle's own environment goes to slean explicitly,
        // and so into the key of its results (`toolchain::clean_env` removes the inherited
        // ones): a switch set in the shell must never reuse results computed without it.
        let mut env = env;
        for (k, v) in inherited_slean_vars() {
            if !env.iter().any(|(e, _)| *e == k) {
                env.push((k, v));
            }
        }
        for (k, v) in PARITY_DEFAULTS {
            if !env.iter().any(|(e, _)| e == k) {
                env.push((k.to_string(), v.to_string()));
            }
        }
        env.sort();
        let toolchain_id = toolchain_id(&bin)?;
        // (`slean 1.12.0`, or `slean dev (<commit>)`; asked for help, AddressSanitizer names its flags first)
        let asked = std::process::Command::new(&bin)
            .arg("--slean-version")
            .env("ASAN_OPTIONS", "help=1")
            .output();
        let says = |starts: bool, o: &std::process::Output| starts && o.status.success();
        let traces = (asked.as_ref()).is_ok_and(|o| says(o.stdout.starts_with(b"slean "), o));
        let sanitizer = (asked.as_ref())
            .is_ok_and(|o| String::from_utf8_lossy(&o.stderr).contains("AddressSanitizer"));
        if traces {
            whole_toolchain(&bin)?;
        }
        if sanitizer {
            let (k, v) = ON_ITS_OWN_STACK;
            env.push((k.into(), v.into()));
        }
        let mut k = KeyBuilder::new("slean");
        k.hash(toolchain_id);
        for (key, v) in &env {
            k.str(key).str(v);
        }
        Ok(Slean {
            traces,
            sanitizer,
            bin,
            id: k.finish(),
            toolchain_id,
            env,
        })
    }

    /// What the results' cache key is made of, for reports.
    pub fn key_description(&self) -> String {
        let id = self.toolchain_id.hex();
        let mut s = format!("toolchain of {} ({})", self.bin.display(), &id[..12]);
        if self.env.is_empty() {
            s.push_str(", no extra environment");
        } else {
            let env: Vec<String> = self.env.iter().map(|(k, v)| format!("{k}={v}")).collect();
            s.push_str(&format!(", environment {}", env.join(" ")));
        }
        s
    }

    /// `spec` with slean's extra environment.
    pub fn apply(&self, spec: crate::process::Spec) -> crate::process::Spec {
        self.apply_with(spec, &[])
    }

    /// [`Slean::apply`] plus an item's own variables (`extra`), which take padding slots, so both
    /// sides still see `ENV_SLOTS` variables.
    pub fn apply_with(
        &self,
        mut spec: crate::process::Spec,
        extra: &[(&str, &str)],
    ) -> crate::process::Spec {
        // An item's variable replaces the run's, but its items join a list variable of spec 007's
        // (`SLEAN_TUNE=precompile=clang` with the run's `SLEAN_TUNE`, whose last value of a key
        // wins): one variable either way.
        let mut env = self.env.clone();
        for (k, v) in extra {
            match env.iter_mut().find(|(n, _)| n == k) {
                Some((_, old))
                    if matches!(*k, "SLEAN_TUNE" | "SLEAN_LOG" | "SLEAN_OFF" | "SLEAN_DEBUG") =>
                {
                    old.push(',');
                    old.push_str(v);
                }
                Some((_, old)) => *old = v.to_string(),
                None => env.push((k.to_string(), v.to_string())),
            }
        }
        for (k, v) in &env {
            spec = spec.env(k, v);
        }
        // Padding up to ENV_SLOTS variables, as the reference gets (`corpus::reference_padding`):
        // both sides see as many variables whatever slean's environment holds.
        let own = env.len();
        for i in own..own + padding_slots(own) {
            spec = spec.env(format!("SLEAN_PAD_{i}"), "0");
        }
        spec
    }
}

/// How many environment variables of their own both sides get: slean its `SLEAN_*` switches
/// plus padding, the reference padding only. Code that reads the whole environment charges
/// heartbeats per variable, so the counts must match; a fixed count also keeps the reference's
/// results (whose key includes it) valid across slean environments (variants, `--rust`).
pub const ENV_SLOTS: usize = 24;

/// spec 040 FR54: the variables every slean run of the oracle gets unless `--slean-env` (or the
/// shell) sets them: the CDN off (`SLEAN_CDN=0`; spec 006 FR9, spec 035 DEC-15 turn it on by
/// default), so that no run fetches objects over the network and every run builds what it checks
/// (the coordinator, Dec 13). Every other setting is a user's default: with the proof cache and Lake's
/// sharing off here while they were on for users, no comparison saw either give a stale result
/// (Dec 21).
pub const PARITY_DEFAULTS: &[(&str, &str)] = &[("SLEAN_CDN", "0")];

/// What a build with AddressSanitizer gets: its local variables lie on the thread's own stack. AddressSanitizer puts them elsewhere by itself,
/// on a stack of its own in the heap (`detect_stack_use_after_return`), and `slean_os::end_stack_below` goes by where one lies: on Dec 28 it gave back
/// everything between the two, other threads' memory among it, in the sanitizer's build alone. (Off again once that asks for the stack's place otherwise.)
pub const ON_ITS_OWN_STACK: (&str, &str) = ("ASAN_OPTIONS", "detect_stack_use_after_return=0");

/// The padding variables a side with `own` variables of its own gets (at least 0).
pub fn padding_slots(own: usize) -> usize {
    ENV_SLOTS.saturating_sub(own)
}

/// Whether a run declined, and why: exit code 2 and the text after `slean: unsupported:` on
/// the first line that has it. With `marker_required` (commands whose own exit code can be 2,
/// like `slean lean`), a run without that line did not decline; otherwise (`leanchecker
/// --from-export`, where 2 always means declined) the reason defaults to the first line of the output.
pub fn decline_reason(
    exit_code: Option<i32>,
    output: &str,
    marker_required: bool,
) -> Option<String> {
    if exit_code != Some(DECLINED) {
        return None;
    }
    for line in output.lines() {
        if let Some(r) = line.trim().strip_prefix("slean: unsupported:") {
            return Some(r.trim().to_string());
        }
    }
    if marker_required {
        return None;
    }
    let first = output.lines().next().unwrap_or("").trim();
    Some(if first.is_empty() {
        "exit code 2 without a reason".to_string()
    } else {
        format!("exit code 2: {}", truncate(first, 120))
    })
}

pub fn truncate(s: &str, n: usize) -> String {
    if s.len() <= n {
        return s.to_string();
    }
    // spec 040 FR44: a long log keeps its head and, longer, its tail, where a build's error is
    // (perf-jit, Dec 12: a failing Lake test's detail was cut to its first 1.5 KB of build output).
    let head_len = n / 3;
    let mut head = head_len;
    while !s.is_char_boundary(head) {
        head -= 1;
    }
    let mut tail = s.len() - (n - head_len);
    while !s.is_char_boundary(tail) {
        tail += 1;
    }
    format!(
        "{}… [{} bytes cut] …{}",
        &s[..head],
        tail - head,
        &s[tail..]
    )
}

#[cfg(test)]
mod truncate_tests {
    /// spec 040 FR44: a long log keeps its head and its tail (where a build's error is); a short
    /// one is kept whole (positive control).
    #[test]
    fn long_logs_keep_their_head_and_tail() {
        let log = format!(
            "build starts\n{}\nerror: the real failure",
            "x".repeat(5000)
        );
        let t = super::truncate(&log, 300);
        assert!(t.starts_with("build starts"), "{t}");
        assert!(t.ends_with("error: the real failure"), "{t}");
        assert!(t.contains("bytes cut"), "{t}");
        assert!(t.len() < 400, "{}", t.len());
        assert_eq!(super::truncate("short", 300), "short");
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 040 FR54: a slean run is offline unless asked otherwise, and has no other setting that a
    /// user does not (positive control: an explicit `--slean-env SLEAN_CDN=1` stays).
    #[test]
    fn a_parity_run_is_offline_and_otherwise_a_users() {
        let dir = std::env::temp_dir().join(format!("slean-oracle-pc-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let bin = dir.join("lean");
        std::fs::copy("/bin/true", &bin).unwrap();
        let settings = |asked: &[(&str, &str)]| {
            let own = |(k, v): &(&str, &str)| (k.to_string(), v.to_string());
            let sl = Slean::with_env(&bin, asked.iter().map(own).collect()).unwrap();
            let shell = |k: &str| std::env::var_os(k).is_some();
            let mut set = sl.env;
            set.retain(|(k, _)| k.starts_with("SLEAN_") && !shell(k));
            set
        };
        let of = |v: &str| vec![("SLEAN_CDN".to_string(), v.to_string())];
        assert_eq!(settings(&[]), of("0"));
        assert_eq!(settings(&[("SLEAN_CDN", "1")]), of("1"));
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 040 FR7: both sides see as many variables of their own (slean's switches plus
    /// padding, the reference padding only), so a slean variant never changes the reference's
    /// environment or its results' key.
    #[test]
    fn both_sides_see_the_same_number_of_variables() {
        assert_eq!(padding_slots(3), ENV_SLOTS - 3);
        assert_eq!(padding_slots(ENV_SLOTS + 5), 0);
        let dir = std::env::temp_dir().join(format!("slean-oracle-pad-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let bin = dir.join("lean");
        std::fs::copy("/bin/true", &bin).unwrap();
        for n in [0usize, 3] {
            let env = (0..n)
                .map(|i| (format!("SLEAN_X{i}"), "1".to_string()))
                .collect();
            let sl = Slean::with_env(&bin, env).unwrap();
            let spec = sl.apply(crate::process::Spec::new(&bin, &dir));
            let own = spec
                .env
                .iter()
                .filter(|(k, _)| k.to_string_lossy().starts_with("SLEAN_"))
                .count();
            assert_eq!(own, ENV_SLOTS.max(sl.env.len()), "{:?}", spec.env);
        }
        // spec 040 FR50: an item's own variables (SLEAN_TUNE=precompile=clang for the test that asserts shared
        // libraries) take padding slots, so the count stays the same; other items add none, Lake's too.
        let sl = Slean::with_env(&bin, vec![]).unwrap();
        let extra = crate::corpus::item_slean_env("tests/lake/tests/precompileLink");
        assert_eq!(extra, &[("SLEAN_TUNE", "precompile=clang")]);
        assert!(crate::corpus::item_slean_env("tests/elab/1234.lean").is_empty());
        assert!(crate::corpus::item_slean_env("tests/lake/tests/env").is_empty());
        // spec 023: simp's candidate rejection is on by default (v4.36).
        assert!(
            crate::corpus::item_slean_env("tests/lean/simp/simp_arena_rejects.lean").is_empty()
        );
        // spec 040 FR53: the items asserting `.olean` files also get SLEAN_PACK=0.
        assert_eq!(
            crate::corpus::item_slean_env("tests/lake/tests/copyDep"),
            &[("SLEAN_PACK", "0")]
        );
        assert_eq!(
            crate::corpus::item_slean_env("tests/pkg/rebuild"),
            &[("SLEAN_PACK", "0")]
        );
        let spec = sl.apply_with(crate::process::Spec::new(&bin, &dir), extra);
        let own: Vec<_> = spec
            .env
            .iter()
            .filter(|(k, _)| k.to_string_lossy().starts_with("SLEAN_"))
            .collect();
        assert_eq!(own.len(), ENV_SLOTS, "{:?}", spec.env);
        assert!(own.iter().any(|(k, v)| {
            k.to_string_lossy() == "SLEAN_TUNE"
                && v.as_ref()
                    .is_some_and(|v| v.to_string_lossy() == "precompile=clang")
        }));
        // spec 007: an item's SLEAN_TUNE joins the run's (one variable, still ENV_SLOTS of them).
        let tuned =
            Slean::with_env(&bin, vec![("SLEAN_TUNE".into(), "jit-threshold=1".into())]).unwrap();
        let spec = tuned.apply_with(crate::process::Spec::new(&bin, &dir), extra);
        let tunes: Vec<_> = spec
            .env
            .iter()
            .filter(|(k, _)| k.to_string_lossy() == "SLEAN_TUNE")
            .collect();
        assert_eq!(tunes.len(), 1, "{:?}", spec.env);
        assert_eq!(
            tunes[0].1.as_ref().map(|v| v.to_string_lossy().to_string()),
            Some("jit-threshold=1,precompile=clang".to_string())
        );
        let own = spec
            .env
            .iter()
            .filter(|(k, _)| k.to_string_lossy().starts_with("SLEAN_"))
            .count();
        assert_eq!(own, ENV_SLOTS, "{:?}", spec.env);
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 040 FR117: a toolchain of slean's that lacks a part is an error that names it: nobody puts stock Lean's there.
    /// spec 040 FR7: the results' key goes by every file of the toolchain, and by none beside it, nor where it lies.
    #[cfg(unix)]
    #[test]
    fn a_toolchain_that_lacks_a_part_is_refused_and_another_one_is_told() {
        let root = std::env::temp_dir().join(format!("slean-whole-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let one = root.join("one");
        let library = Toolchain::at(&one).library("leanshared");
        let library = library.strip_prefix(&one).unwrap().to_path_buf();
        let shared = Toolchain::at(&one).library("Lake_shared");
        let parts = [
            "lib/lean/core.slean",
            "lib/lean/libslean_rt_static.a",
            "lib/lean/libInit.a",
            "lib/lean/libStd.a",
            "include/lean/lean.h",
            "share/lean/lean.mk",
            "slean-build.json",
        ];
        let write = |at: PathBuf, text: &str| {
            std::fs::create_dir_all(at.parent().unwrap()).unwrap();
            std::fs::write(at, text).unwrap();
        };
        write(one.join("bin/lean"), "lean");
        for tool in [
            "lake",
            "leanc",
            "leanchecker",
            "leanexport",
            "leanir",
            "leanmake",
            "repl",
        ] {
            std::os::unix::fs::symlink("lean", one.join("bin").join(tool)).unwrap();
        }
        parts.iter().for_each(|p| write(one.join(p), p));
        write(one.join(&library), "library");
        std::os::unix::fs::symlink(library.file_name().unwrap(), &shared).unwrap();
        let lean = one.join("bin/lean");
        assert_eq!(whole_toolchain(&lean).unwrap(), Toolchain::at(&one));
        let id = |root: &Path| toolchain_id(&root.join("bin/lean")).unwrap();
        let was = id(&one);
        write(one.join("slean-build.json"), "another time");
        assert_eq!(id(&one), was);
        // the same one elsewhere
        crate::fetch::link_tree(&one, &root.join("two")).unwrap();
        assert_eq!(id(&root.join("two")), was);
        for part in [
            "include/lean/lean.h",
            "lib/lean/libslean_rt_static.a",
            library.to_str().unwrap(),
        ] {
            let text = std::fs::read_to_string(one.join(part)).unwrap();
            write(one.join(part), "another");
            assert_ne!(id(&one), was, "{part}");
            std::fs::remove_file(one.join(part)).unwrap();
            assert_ne!(id(&one), was, "{part}");
            let why = whole_toolchain(&lean).unwrap_err();
            assert!(why.contains(part), "{part}: {why}");
            write(one.join(part), &text);
            assert_eq!(id(&one), was, "{part}");
        }
        // one whose library is a link: what lies behind the link counts
        let three = root.join("three");
        crate::fetch::link_tree(&one.join("bin"), &three.join("bin")).unwrap();
        crate::fetch::link_tree(&one.join("include"), &three.join("include")).unwrap();
        crate::fetch::link_tree(&one.join("share"), &three.join("share")).unwrap();
        std::fs::create_dir_all(three.join("lib")).unwrap();
        std::os::unix::fs::symlink(one.join("lib/lean"), three.join("lib/lean")).unwrap();
        assert_eq!(id(&three), was);
        write(one.join("lib/lean/core.slean"), "another core");
        assert_ne!(id(&three), was);
        assert_eq!(id(&three), id(&one));
        std::fs::remove_file(one.join("bin/leanir")).unwrap();
        assert!(whole_toolchain(&lean).unwrap_err().contains("bin/leanir"));
        // a program that's in no toolchain
        write(root.join("alone/lean"), "lean");
        assert!(whole_toolchain(&root.join("alone/lean")).is_err());
        assert!(toolchain_id(&root.join("alone/lean")).is_ok());
        std::fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn reasons() {
        assert_eq!(
            decline_reason(Some(2), "x\nslean: unsupported: olean v2\n", true).as_deref(),
            Some("olean v2")
        );
        assert_eq!(
            decline_reason(Some(1), "slean: unsupported: x", false),
            None
        );
        assert!(
            decline_reason(Some(2), "", false)
                .unwrap()
                .contains("without a reason")
        );
        assert_eq!(decline_reason(Some(2), "error: x", true), None);
    }
}
