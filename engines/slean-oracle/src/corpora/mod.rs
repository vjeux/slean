//! The corpora the oracle knows.

pub mod arena;
pub mod derived;
pub mod edits;
pub mod elab_fuzz;
pub mod grh;
pub mod heartbeats;
pub mod lean_bench;
pub mod lean_core;
pub mod lean_tests;
pub mod mathlib;
pub mod mathlib_slice;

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
    /// Only these items (the landing gate's fast tier: the tests its risk tier selects), with a
    /// description for the report.
    pub selection: Option<(std::collections::BTreeSet<String>, String)>,
}

impl Options {
    pub fn selects(&self, id: &str) -> bool {
        (self.filter.is_empty() || self.filter.iter().any(|f| id.contains(f.as_str())))
            && !self.exclude.iter().any(|f| id.contains(f.as_str()))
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
        Box::new(grh::Grh),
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
        Box::new(derived::SleanTests),
        Box::new(derived::TcUnifierTraces),
        Box::new(elab_fuzz::ElabFuzz),
        Box::new(mathlib::Mathlib),
        Box::new(mathlib_slice::MathlibSlice { whole: false }),
        Box::new(mathlib_slice::MathlibSlice { whole: true }),
    ]
}

pub fn by_name(name: &str) -> Option<Box<dyn Corpus>> {
    all().into_iter().find(|c| c.name() == name)
}
