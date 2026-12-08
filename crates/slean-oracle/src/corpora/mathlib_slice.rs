//! A slice of Mathlib compiled module by module (see `crate::modules`): the closure of
//! `Mathlib.Order.Basic` (368 build jobs; module-system files, realized constants, `says`),
//! built by the reference's Lake from a copy of Mathlib's sources, Mathlib's dependencies
//! coming built from its cache. Every Mathlib module of the closure is then compiled again by
//! the reference and by slean exactly as Lake compiled it.

use super::{Corpus, Options, Prepared};
use crate::corpus::Ctx;
use crate::fetch;
use crate::hash::KeyBuilder;
use crate::process;
use std::path::{Path, PathBuf};
use std::time::Duration;

pub struct MathlibSlice;

const TARGET: &str = "+Mathlib.Order.Basic";

/// Builds `target` of the Lake project `src` (sources copied into `<work>/<name>`, `.lake` and
/// `.git` left out; `packages` linked as its `.lake/packages`) with the reference's Lake, once
/// per key, and returns the project directory.
pub fn build_project(
    ctx: &Ctx,
    name: &str,
    src: &Path,
    packages: Option<&Path>,
    target: Option<&str>,
    env: &[(String, String)],
    version: &str,
) -> Result<PathBuf, String> {
    let dir = ctx.work.join(name);
    let mut k = KeyBuilder::new("lake-project");
    k.hash(ctx.reference_id)
        .str(&src.to_string_lossy())
        .str(version)
        .str(target.unwrap_or(""));
    for (key, v) in env {
        k.str(key).str(v);
    }
    let key = k.finish().hex();
    let marker = dir.join(".oracle-built");
    if std::fs::read_to_string(&marker).is_ok_and(|s| s.trim() == key) {
        return Ok(dir);
    }
    eprintln!("oracle: building {name} with the reference's Lake");
    fetch::remove_tree(&dir)?;
    fetch::copy_tree(src, &dir, &[".lake", ".git"])?;
    if let Some(p) = packages {
        std::fs::create_dir_all(dir.join(".lake")).map_err(|e| e.to_string())?;
        std::os::unix::fs::symlink(p, dir.join(".lake").join("packages"))
            .map_err(|e| e.to_string())?;
    }
    let mut spec = ctx
        .reference
        .spec("lake", &dir)
        .arg("build")
        .timeout(Duration::from_secs(8 * 3600));
    if let Some(t) = target {
        spec = spec.arg(t);
    }
    for (key, v) in env {
        spec = spec.env(key, v);
    }
    let logs = ctx.logs.join(name);
    std::fs::create_dir_all(&logs).map_err(|e| e.to_string())?;
    process::run_checked(
        &spec,
        &logs.join("build.log"),
        &format!("lake build of {name}"),
    )?;
    std::fs::write(&marker, &key).map_err(|e| e.to_string())?;
    Ok(dir)
}

impl Corpus for MathlibSlice {
    fn name(&self) -> &'static str {
        "mathlib-slice"
    }

    fn description(&self) -> &'static str {
        "the closure of Mathlib.Order.Basic compiled module by module: messages and every output"
    }

    fn prepare(&self, ctx: &Ctx, opts: &Options) -> Result<Prepared, String> {
        let (mathlib, _) = super::mathlib::prepare_mathlib(ctx)?;
        let env = vec![("CI".to_string(), "1".to_string())];
        let dir = build_project(
            ctx,
            "mathlib-slice",
            &mathlib,
            Some(&mathlib.join(".lake").join("packages")),
            Some(TARGET),
            &env,
            super::mathlib::REV,
        )?;
        let mut items = crate::modules::module_items(
            &dir.join(".lake").join("build"),
            &env,
            Duration::from_secs(1800),
        )?;
        items.retain(|i| opts.selects(&i.id));
        Ok(Prepared {
            items,
            script_tree: None,
            notes: vec![format!(
                "every module Lake compiled for {TARGET} (CI=1, as Mathlib's cache is built), compiled again on each side with Lake's own command line and setup file"
            )],
        })
    }
}
