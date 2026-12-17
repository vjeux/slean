//! `cargo xtask consolidate`: the one-pass spec and crate consolidation vjeux asked for on Dec 16
//! 2026, prepared as data (`xtask/src/consolidate/plans/`) and executed by these tools once the
//! generator (`lean-abi-gen`, `src/gen/`) and `lean-calls` are deleted. Each step prints what it
//! would do; `--apply` does it. (slean-lean's flatten onto upstream's `src/Lean/` is deferred until
//! after the multi-version branching: branch `wip/slean-lean-flatten`.)

pub mod crates;
pub mod crates_apply;
pub mod flatten;
pub mod flatten_apply;
pub mod hygiene;
pub mod specs;

use crate::util::{Args, repo_root};

pub const USAGE: &str =
    "  consolidate specs [--plan DIR] [--apply] [--include-pending] [--root DIR]
      The spec consolidation of xtask/src/consolidate/plans/specs/*.toml: the merged specs written
      (renumbered FRs, Verification rows, DECs and OQs), the merged and retired directories
      deleted, every `spec NNN FR<n>`/`DEC-<n>` citation and specs/NNN-slug path in the
      repository rewritten, xtask/src/consolidate/plans/spec-map.tsv written. Dry run by default.
  consolidate crates [--plan FILE] [--apply] [--root DIR]
      The crate collapse of xtask/src/consolidate/plans/crates.toml checked against the workspace:
      every crate covered once, the collapsed dependency graph acyclic, one class (engine,
      port, tool) per new crate, proc-macro crates only together, one build script, no
      crate-level attribute a module can't carry; then the moves and rewrites it implies.
  consolidate flatten [--plan FILE] [--apply] [--root DIR]
      slean-lean's src/ laid out as upstream's src/Lean/ (each file in its Lean source's
      directory, as its header names it; plans/flatten.toml places the rest): the table written
      to plans/flatten.tsv. Deferred until after the multi-version branching.
  consolidate dead-code-allows [--apply] [--root DIR]
      Every `#[allow(dead_code)]` (and `dead_code` in longer allow lists) deleted, so that
      `cargo xtask dead-code --crate C --fix` deletes what the blankets hid.
  consolidate deps [--apply] [--root DIR]
      Each crate's dependencies its sources never name deleted; versions declared outside
      [workspace.dependencies] moved there.
";

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut args: Vec<String> = args.collect();
    if args.is_empty() {
        return Err(format!("usage:\n{USAGE}"));
    }
    let step = args.remove(0);
    let a = Args::parse(args.into_iter(), &["plan", "root"])?;
    let root = a
        .value("root")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(repo_root);
    // Absolute, so that paths cargo metadata reports strip to repository paths.
    let root = root
        .canonicalize()
        .map_err(|e| format!("{}: {e}", root.display()))?;
    match step.as_str() {
        "specs" => {
            a.check(&["plan", "apply", "include-pending", "root"])?;
            let plan = a
                .value("plan")
                .map(std::path::PathBuf::from)
                .unwrap_or_else(|| root.join("xtask/src/consolidate/plans/specs"));
            specs::run(&root, &plan, a.has("apply"), a.has("include-pending"))
        }
        "crates" => {
            a.check(&["plan", "apply", "root"])?;
            let plan = a
                .value("plan")
                .map(std::path::PathBuf::from)
                .unwrap_or_else(|| root.join("xtask/src/consolidate/plans/crates.toml"));
            crates::run(&root, &plan, a.has("apply"))
        }
        "flatten" => {
            a.check(&["plan", "apply", "root"])?;
            let plan = a
                .value("plan")
                .map(std::path::PathBuf::from)
                .unwrap_or_else(|| root.join("xtask/src/consolidate/plans/flatten.toml"));
            flatten::run(&root, &plan, a.has("apply"))
        }
        "dead-code-allows" => {
            a.check(&["apply", "root"])?;
            hygiene::run_dead_code_allows(&root, a.has("apply"))
        }
        "deps" => {
            a.check(&["apply", "root"])?;
            hygiene::run_deps(&root, a.has("apply"))
        }
        other => Err(format!("unknown step `{other}`\n{USAGE}")),
    }
}
