//! Lists the constants a module declares, for `leanexport <modules> -- <constants>` (an export
//! of those constants and everything they depend on). Ported from lean-bench's exporter
//! (`runner/src/kernels.rs`, Apache-2.0, Copyright 2026 Christopher Chedeau).

use crate::corpus::Ctx;
use crate::process::{self, Exit};
use std::path::{Path, PathBuf};
use std::time::Duration;

/// A Lean program printing, for every constant of the modules named on its command line, `R
/// <name>` (a name leanexport accepts), `I <name>` (internal: reached through the others) or `U
/// <name>` (a name leanexport cannot parse).
pub const LISTER: &str = r#"import Lean
open Lean

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let mods := args.toArray.map fun m => (Syntax.decodeNameLit ("`" ++ m)).get!
  let env ← importModules (mods.map fun m => { module := m }) {} (loadExts := false)
  for m in mods do
    let some idx := env.getModuleIdx? m
      | throw (IO.userError s!"module {m} is not imported")
    for n in env.header.moduleData[idx.toNat]!.constNames do
      let s := n.toString (escape := true)
      if n.isInternal then
        IO.println s!"I {s}"
      else if Syntax.decodeNameLit ("`" ++ s) == some n then
        IO.println s!"R {s}"
      else
        IO.println s!"U {repr n}"
  return 0
"#;

/// The non-internal constants declared by `modules` (sorted), found through `lean_path` (and
/// the reference toolchain's own library). `dir` holds the lister program and its log.
pub fn list_constants(
    ctx: &Ctx,
    dir: &Path,
    modules: &[String],
    lean_path: &[PathBuf],
) -> Result<Vec<String>, String> {
    std::fs::create_dir_all(dir).map_err(|e| e.to_string())?;
    let lister = dir.join("lister.lean");
    std::fs::write(&lister, LISTER).map_err(|e| e.to_string())?;
    let log = dir.join("constants.log");
    let o = process::run(
        &ctx.reference
            .spec("lean", dir)
            .arg("--run")
            .arg(&lister)
            .args(modules)
            .env(
                "LEAN_PATH",
                std::env::join_paths(lean_path).map_err(|e| e.to_string())?,
            )
            .timeout(Duration::from_secs(3600)),
        &log,
    )?;
    let text = std::fs::read_to_string(&log).unwrap_or_default();
    if o.exit != Exit::Code(0) {
        return Err(format!(
            "listing the constants of {} failed ({}): {text}",
            modules.join(" "),
            o.exit
        ));
    }
    let (mut roots, mut bad) = (vec![], vec![]);
    for l in text.lines() {
        match l.split_once(' ') {
            Some(("R", n)) => roots.push(n.to_string()),
            Some(("I", _)) => {}
            Some(("U", n)) => bad.push(n.to_string()),
            _ => return Err(format!("unexpected line from the lister: {l}")),
        }
    }
    if !bad.is_empty() {
        return Err(format!(
            "constants with names leanexport cannot express: {}",
            bad.join(", ")
        ));
    }
    roots.sort();
    Ok(roots)
}
