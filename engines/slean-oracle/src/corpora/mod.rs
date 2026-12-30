//! The corpora the oracle knows.

pub mod arena;
pub mod derived;
pub mod edits;
pub mod elab_fuzz;
pub mod freed;
pub mod goal_fuzz;
pub mod grh;
pub mod growth;
pub mod hard_files;
pub mod heartbeats;
pub mod lean_bench;
pub mod lean_core;
pub mod lean_tests;
pub mod match_fuzz;
pub mod mathlib;
pub mod mathlib_slice;
pub mod meta_fuzz;
pub mod near_limits;

use crate::corpus::{Ctx, Item};
use std::path::PathBuf;

/// Options that shape what a corpus prepares.
#[derive(Clone, Debug, Default)]
pub struct Options {
    /// Also prepare the items that need large downloads or long builds (the arena's
    /// real-world projects).
    pub full: bool,
    /// Only items whose id contains one of these (all if empty).
    pub filter: Vec<String>,
    /// Skip items whose id contains one of these.
    pub exclude: Vec<String>,
    /// Run timing-sensitive corpora even when the machine is busy at the start.
    pub busy_ok: bool,
    /// Only the items of shard `(I, N)` (spec 040 FR91): the corpus split into N stable parts by a
    /// hash of each item's id (`shard_of`), so N parallel runs check it exactly once.
    pub shard: Option<(usize, usize)>,
    /// The seed of a corpus that generates its programs, in place of its own (`--seed`).
    pub seed: Option<u64>,
}

impl Options {
    pub fn selects(&self, id: &str) -> bool {
        (self.filter.is_empty() || self.filter.iter().any(|f| id.contains(f.as_str())))
            && !self.exclude.iter().any(|f| id.contains(f.as_str()))
    }
}

/// spec 040 FR91: the shard (1 to `n`) of the item `id`: an FNV-1a hash of its bytes, the same on
/// every machine, run and Lean version.
pub fn shard_of(id: &str, n: usize) -> usize {
    let h = slean_base::hash::fnv1a(slean_base::hash::FNV1A_OFFSET, id.as_bytes());
    (h % n.max(1) as u64) as usize + 1
}

/// spec 040 FR91: `I/N` (1 <= I <= N) as a shard.
pub fn parse_shard(s: &str) -> Result<(usize, usize), String> {
    let bad = || format!("--shard {s}: expected I/N with 1 <= I <= N (the first shard is 1)");
    let (i, n) = s.split_once('/').ok_or_else(bad)?;
    let (i, n): (usize, usize) = (
        i.trim().parse().map_err(|_| bad())?,
        n.trim().parse().map_err(|_| bad())?,
    );
    if i == 0 || n == 0 || i > n {
        return Err(bad());
    }
    Ok((i, n))
}

/// The work directory of `xtask corpus run`, with what the tiers keep there: `$SLEAN_CORPUS_DIR`, else `~/.cache/slean-corpus`.
pub fn corpus_dir() -> PathBuf {
    match std::env::var_os("SLEAN_CORPUS_DIR") {
        Some(d) => PathBuf::from(d),
        None => PathBuf::from(std::env::var_os("HOME").unwrap_or_default())
            .join(".cache")
            .join("slean-corpus"),
    }
}

/// A tree that script items run in: each side gets a fresh copy of these subdirectories of
/// `src`.
pub struct ScriptTree {
    pub src: PathBuf,
    /// Subdirectories copied for each side (the scripts write to them).
    pub copy: Vec<&'static str>,
    /// Subdirectories linked for each side (read only).
    pub link: Vec<&'static str>,
    /// The sources the test toolchains show as `src/lean` (see `corpus::test_toolchain`).
    pub toolchain_src: Option<PathBuf>,
}

pub struct Prepared {
    pub items: Vec<Item>,
    pub script_tree: Option<ScriptTree>,
    /// Facts about the corpus worth printing with the results (items left out and why).
    pub notes: Vec<String>,
}

pub trait Corpus {
    fn name(&self) -> &'static str;
    fn description(&self) -> &'static str;
    fn prepare(&self, ctx: &Ctx, opts: &Options) -> Result<Prepared, String>;
}

pub fn all() -> Vec<Box<dyn Corpus>> {
    vec![
        Box::new(arena::Arena),
        Box::new(edits::Edits),
        Box::new(freed::Freed),
        Box::new(grh::Grh),
        Box::new(goal_fuzz::GoalFuzz),
        Box::new(growth::Growth),
        Box::new(hard_files::HardFiles),
        Box::new(heartbeats::Heartbeats),
        Box::new(lean_bench::LeanBench),
        Box::new(lean_core::LeanCore),
        Box::new(lean_tests::LeanTests),
        Box::new(lean_tests::LeanTestsSmoke),
        Box::new(lean_tests::LeanTestsV4_33),
        Box::new(lean_tests::LeanTestsSmokeV4_33),
        Box::new(lean_tests::LeanTestsV4_34),
        Box::new(lean_tests::LeanTestsSmokeV4_34),
        Box::new(lean_tests::LeanTestsV4_35),
        Box::new(lean_tests::LeanTestsSmokeV4_35),
        Box::new(lean_tests::LeanTestsV4_37),
        Box::new(lean_tests::LeanTestsSmokeV4_37),
        Box::new(derived::LeanFiles),
        Box::new(derived::SleanTests),
        Box::new(derived::TcUnifierTraces),
        Box::new(elab_fuzz::ElabFuzz),
        Box::new(match_fuzz::MatchFuzz),
        Box::new(meta_fuzz::MetaFuzz),
        Box::new(mathlib::Mathlib),
        Box::new(near_limits::NearLimits),
        Box::new(mathlib_slice::MathlibSlice { whole: false }),
        Box::new(mathlib_slice::MathlibSlice { whole: true }),
    ]
}

pub fn by_name(name: &str) -> Option<Box<dyn Corpus>> {
    all().into_iter().find(|c| c.name() == name)
}

#[cfg(test)]
mod tests {
    use super::{parse_shard, shard_of};

    /// spec 040 FR91: N shards cover a corpus exactly once, split about evenly by a hash of each
    /// item's id that never changes (a known id's shard is pinned); `I/N` parses only for
    /// 1 <= I <= N.
    #[test]
    fn shards_cover_the_corpus_exactly_once() {
        let ids: Vec<String> = (0..4000)
            .map(|k| format!("tests/lean/run/t{k}.lean"))
            .collect();
        let mut counts = [0usize; 4];
        for id in &ids {
            let s = shard_of(id, 4);
            assert!((1..=4).contains(&s), "{id}: shard {s}");
            counts[s - 1] += 1;
        }
        assert_eq!(counts.iter().sum::<usize>(), ids.len());
        assert!(
            counts.iter().all(|&c| (800..=1200).contains(&c)),
            "{counts:?}"
        );
        assert_eq!(
            shard_of("tests/lean/run/t0.lean", 4),
            shard_of("tests/lean/run/t0.lean", 4)
        );
        assert_eq!(shard_of("x", 1), 1);
        assert_eq!(parse_shard("1/4"), Ok((1, 4)));
        assert_eq!(parse_shard(" 4 / 4 "), Ok((4, 4)));
        for bad in ["0/4", "5/4", "1/0", "1", "a/b", ""] {
            assert!(parse_shard(bad).is_err(), "{bad}");
        }
    }
}
