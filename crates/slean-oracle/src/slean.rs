//! How the oracle runs slean.
//!
//! The oracle relies on these commands of the `slean` binary (each track implements its own):
//!
//! - `slean check <export.ndjson>`: type checks every declaration of a lean4export file.
//!   Exit code 0 accepts, 1 rejects, 2 declines (the Lean Kernel Arena's protocol).
//! - `slean lean <lean arguments…>`: behaves like Lean v4.36.0's `lean` with the same
//!   arguments: the same messages on stdout and stderr, the same exit code, the same files
//!   written (`-o`, `-i`, `--c`, …).
//! - `slean export <modules…> [-- <constants…>]`: like the toolchain's `leanexport` (the
//!   modules are found through `LEAN_PATH`), the lean4export NDJSON of those constants and
//!   their dependencies, read from the `.olean` files.
//!
//! Any command may decline an input it cannot handle yet: it prints a line
//! `slean: unsupported: <reason>` on stderr and exits with code 2. The oracle reports such
//! runs as declined, grouped by reason, instead of as failures. Today's `slean` declines
//! everything (it prints that it implements nothing and exits with code 2).

use crate::hash::{self, H};
use std::path::{Path, PathBuf};

#[derive(Clone, Debug)]
pub struct Slean {
    pub bin: PathBuf,
    /// Hash of the binary, of its sibling `lake` if any, and of `env`: results cached for one
    /// binary and environment are reused only for them.
    pub id: H,
    /// Hash of the binary and its `lake` alone: what a toolchain directory holding them depends on
    /// (one per binary, whatever the environment, so programs that key caches on their own path,
    /// like import images, see the same binary in every pass).
    pub bin_id: H,
    /// Extra environment of every slean process (`--slean-env`, e.g. a mode switch).
    pub env: Vec<(String, String)>,
    /// slean's own `lake`, when the binary has one next to it (`cargo xtask slean` puts both
    /// in `target/slean-toolchain/bin`): tests that run Lake then run it instead of the
    /// reference's.
    pub lake: Option<PathBuf>,
    /// Whether the binary is slean (it knows `--slean-version`) and so records its runs in
    /// `SLEAN_INTERNAL_TRACE`. Another binary under test (a patched Lean build) does not: its tests
    /// count as running it.
    pub traces: bool,
}

/// Exit code of a declined run.
pub const DECLINED: i32 = 2;

/// The SLEAN_* variables of the oracle's own environment that configure slean: all of them
/// but the oracle's own (`SLEAN_ORACLE_DIR`) and the one it sets per process (`SLEAN_INTERNAL_TRACE`).
pub fn inherited_slean_vars() -> Vec<(String, String)> {
    let mut v: Vec<(String, String)> = std::env::vars()
        .filter(|(k, _)| {
            k.starts_with("SLEAN_") && k != "SLEAN_ORACLE_DIR" && k != "SLEAN_INTERNAL_TRACE"
        })
        .collect();
    v.sort();
    v
}

impl Slean {
    pub fn new(bin: &Path) -> Result<Slean, String> {
        Slean::with_env(bin, vec![])
    }

    pub fn with_env(bin: &Path, env: Vec<(String, String)>) -> Result<Slean, String> {
        let bin = bin
            .canonicalize()
            .map_err(|e| format!("{}: {e}", bin.display()))?;
        let lake = bin.parent().map(|d| d.join("lake")).filter(|p| p.is_file());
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
        let bin_hash = hash::file(&bin)?;
        let lake_hash = match &lake {
            Some(l) => Some(hash::file(l)?),
            None => None,
        };
        let mut b = hash::KeyBuilder::new("slean-binary");
        b.hash(bin_hash);
        if let Some(h) = lake_hash {
            b.str("lake").hash(h);
        }
        let bin_id = b.finish();
        let mut k = hash::KeyBuilder::new("slean");
        k.hash(bin_hash);
        if let Some(h) = lake_hash {
            k.str("lake").hash(h);
        }
        for (key, v) in &env {
            k.str(key).str(v);
        }
        Ok(Slean {
            traces: std::process::Command::new(&bin)
                .arg("--slean-version")
                .stdout(std::process::Stdio::null())
                .stderr(std::process::Stdio::null())
                .status()
                .is_ok_and(|s| s.success()),
            bin,
            id: k.finish(),
            bin_id,
            env,
            lake,
        })
    }

    /// What the results' cache key is made of, for reports.
    pub fn key_description(&self) -> String {
        let mut s = format!(
            "binary {} ({})",
            self.bin.display(),
            hash::file(&self.bin)
                .map(|h| h.hex()[..12].to_string())
                .unwrap_or_default()
        );
        if let Some(l) = &self.lake {
            s.push_str(&format!(
                ", lake {} ({})",
                l.display(),
                hash::file(l)
                    .map(|h| h.hex()[..12].to_string())
                    .unwrap_or_default()
            ));
        }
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
/// results (whose key includes it) valid across slean environments (variants, `--rust`, images).
pub const ENV_SLOTS: usize = 24;

/// spec 040 FR54: the variables every slean run of the oracle gets unless `--slean-env` (or the
/// shell) sets them: the proof-term cache off (`SLEAN_PROOF_CACHE=0`; spec 038 DEC-3 turns it on
/// by default in batch builds), so that every parity run elaborates from scratch and a cached
/// proof never stands in for one the run would build; and the CDN off (`SLEAN_CDN=0`; spec 006
/// FR9, spec 037 DEC-6 turn it on by default), so that no run fetches objects over the network
/// and every run builds what it checks (the coordinator, Dec 13).
pub const PARITY_DEFAULTS: &[(&str, &str)] = &[("SLEAN_CDN", "0"), ("SLEAN_PROOF_CACHE", "0")];

/// The padding variables a side with `own` variables of its own gets (at least 0).
pub fn padding_slots(own: usize) -> usize {
    ENV_SLOTS.saturating_sub(own)
}

/// Whether a run declined, and why: exit code 2 and the text after `slean: unsupported:` on
/// the first line that has it. With `marker_required` (commands whose own exit code can be 2,
/// like `slean lean`), a run without that line did not decline; otherwise (`slean check`,
/// where 2 always means declined) the reason defaults to the first line of the output.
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

    /// spec 040 FR54: every slean run keeps the proof-term cache and the CDN off unless asked
    /// otherwise (positive control: an explicit `--slean-env SLEAN_PROOF_CACHE=1` stays).
    #[test]
    fn parity_runs_keep_the_proof_cache_off() {
        let dir = std::env::temp_dir().join(format!("slean-oracle-pc-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let bin = dir.join("lean");
        std::fs::copy("/bin/true", &bin).unwrap();
        let sl = Slean::with_env(&bin, vec![]).unwrap();
        assert!(
            sl.env
                .contains(&("SLEAN_PROOF_CACHE".to_string(), "0".to_string()))
        );
        let on = vec![("SLEAN_PROOF_CACHE".to_string(), "1".to_string())];
        let sl = Slean::with_env(&bin, on).unwrap();
        let pc: Vec<_> = sl
            .env
            .iter()
            .filter(|(k, _)| k == "SLEAN_PROOF_CACHE")
            .collect();
        assert_eq!(pc, [&("SLEAN_PROOF_CACHE".to_string(), "1".to_string())]);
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
        // spec 015 FR21: an item's own variables (Lake's tests: SLEAN_TUNE=precompile=clang) take
        // padding slots, so the count stays the same; other items add none.
        let sl = Slean::with_env(&bin, vec![]).unwrap();
        let extra = crate::corpus::item_slean_env("tests/lake/tests/precompileLink");
        assert_eq!(extra, &[("SLEAN_TUNE", "precompile=clang")]);
        assert!(crate::corpus::item_slean_env("tests/elab/1234.lean").is_empty());
        // spec 013 FR4: slean's test pinning the reference kernel's heartbeats runs on it.
        assert_eq!(
            crate::corpus::item_slean_env("tests/lean/elab/kernel_speculation.lean"),
            &[("SLEAN_KERNEL", "ref")]
        );
        // spec 022 FR16: the tests of simp's candidate rejection run with it on.
        assert_eq!(
            crate::corpus::item_slean_env("tests/lean/simp/simp_arena_rejects.lean"),
            &[("SLEAN_TUNE", "simp-arena=on")]
        );
        // spec 040 FR53: the items asserting `.olean` files also get SLEAN_OLEAN=1.
        assert_eq!(
            crate::corpus::item_slean_env("tests/lake/tests/copyDep"),
            &[("SLEAN_TUNE", "precompile=clang"), ("SLEAN_OLEAN", "1")]
        );
        assert_eq!(
            crate::corpus::item_slean_env("tests/pkg/rebuild"),
            &[("SLEAN_OLEAN", "1")]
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

/// The import-image cache a slean environment uses, when images are on: its directory (the
/// `images` cache of the environment's `XDG_CACHE_HOME`), the images it holds (count and bytes)
/// and the import sets it has only marked as seen once (a second miss saves an image). `None`
/// when images are off or the environment sets no cache home of its own.
pub fn image_cache_state(env: &[(String, String)]) -> Option<(PathBuf, usize, u64, usize)> {
    if env.iter().any(|(k, v)| k == "SLEAN_IMAGES" && v == "0") {
        return None;
    }
    let home = PathBuf::from(&env.iter().find(|(k, _)| k == "XDG_CACHE_HOME")?.1);
    // slean-config's `cache_dir_in(home, "images")`.
    let dir = home.join("slean").join("images");
    let (mut images, mut bytes, mut seen) = (0, 0, 0);
    if let Ok(rd) = std::fs::read_dir(&dir) {
        for e in rd.flatten() {
            let name = e.file_name().to_string_lossy().to_string();
            if name.ends_with(".seen") {
                seen += 1;
            } else if let Ok(m) = e.metadata()
                && m.is_file()
            {
                images += 1;
                bytes += m.len();
            }
        }
    }
    Some((dir, images, bytes, seen))
}

/// One line describing an image cache's state.
pub fn image_cache_line(state: &(PathBuf, usize, u64, usize)) -> String {
    format!(
        "{} image(s), {:.1} GB, {} import set(s) seen once",
        state.1,
        state.2 as f64 / 1e9,
        state.3
    )
}

/// spec 040 FR17: the image log events that are hits: `hit`, and `fast-hit`, the mapped fast
/// path's (olean/db and runtime, Dec 15: the image check read a fast hit as a miss).
pub const HIT_EVENTS: &[&str] = &["hit", "fast-hit"];

/// What one item's image logs show across `--images`' saving and loading passes (spec 040
/// FR17): its saves, its hits, the misses on a key it saved (the image was evicted at the
/// cache's size cap before the loading pass), and a problem: a miss on a key the saving pass
/// didn't save (the key changed between identical runs) or a rejected image.
#[derive(Debug, Default, PartialEq)]
pub struct ImageOutcome {
    pub saved: usize,
    pub hits: usize,
    pub evicted: usize,
    pub problem: Option<String>,
}

/// Reads one item's image log (SLEAN_LOG=image) of the saving pass and of the loading pass (lines
/// `save|hit|miss|reject <key> …`).
pub fn image_outcome(save_log: &str, hit_log: &str) -> ImageOutcome {
    let key_of = |l: &str, ev: &str| -> Option<String> {
        let mut w = l.split(' ');
        (w.next() == Some(ev)).then(|| w.next().unwrap_or("").to_string())
    };
    let saved: Vec<String> = save_log.lines().filter_map(|l| key_of(l, "save")).collect();
    let mut o = ImageOutcome {
        saved: saved.len(),
        ..Default::default()
    };
    for l in hit_log.lines() {
        if HIT_EVENTS.iter().any(|ev| key_of(l, ev).is_some()) {
            o.hits += 1;
        } else if let Some(k) = key_of(l, "miss") {
            if saved.contains(&k) {
                o.evicted += 1;
            } else if !saved.is_empty() && o.problem.is_none() {
                o.problem = Some(format!(
                    "the loading pass missed key {k}, which the saving pass didn't save ({})",
                    saved.join(", ")
                ));
            }
        } else if key_of(l, "reject").is_some() && o.problem.is_none() {
            o.problem = Some(format!("rejected: {l}"));
        }
    }
    o
}

#[cfg(test)]
mod image_outcome_tests {
    use super::*;

    /// spec 040 FR17: a loading-pass miss on the key the saving pass saved is an eviction at the
    /// cache's size cap (Mathlib's 8,713 import sets don't fit 20 GiB), not a failure; a miss on
    /// another key (the key changed between identical runs) or a rejection is.
    #[test]
    fn image_misses_after_eviction_are_told_from_key_changes() {
        let save = "miss aaa 10\nsave aaa 10\n";
        assert_eq!(image_outcome(save, "hit aaa 11\n").hits, 1);
        assert_eq!(image_outcome(save, "fast-hit aaa 11\n").hits, 1);
        let evicted = image_outcome(save, "miss aaa 12\nsave aaa 12\n");
        assert_eq!(
            (evicted.hits, evicted.evicted, evicted.problem),
            (0, 1, None)
        );
        let changed = image_outcome(save, "miss bbb 12\nsave bbb 12\n");
        assert!(changed.problem.unwrap().contains("bbb"));
        let rejected = image_outcome(save, "reject aaa stale\n");
        assert!(rejected.problem.unwrap().contains("rejected"));
        assert_eq!(image_outcome("", "miss ccc 1\n").problem, None);
    }
}

/// Whether the toolchain of `bin` (`<toolchain>/bin/lean`) links all-Rust: its build stamp
/// (`slean-build.json`) says `"link": "all-rust"`; without the field it is the hybrid link.
pub fn all_rust_link(bin: &Path) -> bool {
    bin.parent()
        .and_then(|b| b.parent())
        .and_then(|tc| std::fs::read_to_string(tc.join("slean-build.json")).ok())
        .and_then(|t| serde_json::from_str::<serde_json::Value>(&t).ok())
        .is_some_and(|v| v["link"].as_str() == Some("all-rust"))
}

/// Whether a test's source sets `SLEAN_RUST` to anything but `all` (it runs children with some
/// ports switched off, whose other side is the compiled original). `SLEAN_RUST_CHECK` and the
/// like are other variables.
pub fn switches_ports_off(text: &str) -> bool {
    let mut rest = text;
    while let Some(i) = rest.find("SLEAN_RUST") {
        let after = &rest[i + "SLEAN_RUST".len()..];
        rest = after;
        if after.starts_with(|c: char| c == '_' || c.is_ascii_alphanumeric()) {
            continue;
        }
        let v = after.trim_start_matches(['"', ',', ' ', '=', ')']);
        let v = v.strip_prefix("some ").unwrap_or(v);
        let v = v.strip_prefix("s!").unwrap_or(v);
        let v = v.trim_start_matches('"');
        let value: String = v
            .chars()
            .take_while(|c| *c != '"' && *c != '`' && *c != ')' && !c.is_whitespace())
            .collect();
        if !value.is_empty() && value != "all" {
            return true;
        }
    }
    false
}

#[cfg(test)]
mod all_rust_tests {
    use super::*;

    /// spec 040 FR46: a test setting SLEAN_RUST to a list switching ports off needs the compiled
    /// originals; `all`, another variable and no setting don't (positive control); the link
    /// comes from the build stamp, a missing field meaning hybrid.
    #[test]
    fn tests_switching_ports_off_need_the_originals() {
        assert!(switches_ports_off(
            r#"env := #[("SLEAN_RUST", some s!"all,-{off}"), ("SLEAN_IMAGES", some "0")]"#
        ));
        assert!(switches_ports_off(
            "`SLEAN_RUST=all,-Lean.Meta.FunInfo` panicked"
        ));
        assert!(switches_ports_off(r#"("SLEAN_RUST", some "none")"#));
        assert!(!switches_ports_off(r#"("SLEAN_RUST", some "all")"#));
        assert!(!switches_ports_off("SLEAN_RUST_CHECK=Lean.Meta.Basic"));
        assert!(!switches_ports_off("def x := 1"));
        let d = std::env::temp_dir().join(format!("slean-oracle-stamp-{}", std::process::id()));
        std::fs::create_dir_all(d.join("bin")).unwrap();
        let bin = d.join("bin/lean");
        assert!(!all_rust_link(&bin));
        std::fs::write(d.join("slean-build.json"), r#"{"link":"all-rust"}"#).unwrap();
        assert!(all_rust_link(&bin));
        std::fs::write(d.join("slean-build.json"), r#"{"link":"hybrid"}"#).unwrap();
        assert!(!all_rust_link(&bin));
        let _ = std::fs::remove_dir_all(&d);
    }
}
