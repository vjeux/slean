//! lsernau/grh-lean's grh-compact, ported to Lean and Mathlib v4.37.0 and to the module system
//! (`engines/slean-oracle/corpora/grh-compact`, see its README): 794 modules of real Mathlib-based
//! mathematics. Built by the reference's Lake (Mathlib from its cache), then:
//! - elab: every module compiled again on each side with Lake's own command line and setup file
//!   (messages and every output, see `crate::modules`);
//! - kernel: the export of the whole project (every module its build compiled), checked by
//!   `leanchecker --from-export`;
//! - decls: slean's `leanexport` of the same modules against the reference export.

use super::{Corpus, Options, Prepared};
use crate::corpus::{Ctx, DeclsTask, Item, KernelTask, Outcome, Task};
use crate::hash::KeyBuilder;
use crate::process;
use std::path::{Path, PathBuf};
use std::time::Duration;

pub struct Grh;

/// The ported project, in this repository.
fn source() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("corpora")
        .join("grh-compact")
}

impl Corpus for Grh {
    fn name(&self) -> &'static str {
        "grh"
    }

    fn description(&self) -> &'static str {
        "lsernau/grh-lean's grh-compact on Mathlib v4.37.0: modules, kernel and declarations"
    }

    fn prepare(&self, ctx: &Ctx, opts: &Options) -> Result<Prepared, String> {
        let src = source();
        if !src.join("lakefile.toml").is_file() {
            return Err(format!(
                "{} is missing: the grh-compact port has not landed yet",
                src.display()
            ));
        }
        // The project's own Mathlib (its manifest pins v4.37.0) comes from Mathlib's cache.
        let mut k = KeyBuilder::new("grh-sources");
        let mut files = vec![];
        crate::fetch::files_under(&src, Path::new(""), &[".lake"], &mut files)?;
        for f in &files {
            k.str(&f.to_string_lossy())
                .hash(ctx.file_hash(&src.join(f))?);
        }
        let version = k.finish().hex();
        // A staging copy holds the dependencies (Mathlib from its cache); the build copies the
        // sources from it and links its packages.
        let staging = ctx.work.join("grh-src");
        let marker = staging.join(".oracle-cache");
        if !std::fs::read_to_string(&marker).is_ok_and(|s| s.trim() == version) {
            crate::fetch::remove_tree(&staging)?;
            crate::fetch::copy_tree(&src, &staging, &[".lake"])?;
            let logs = ctx.logs.join("grh");
            std::fs::create_dir_all(&logs).map_err(|e| e.to_string())?;
            eprintln!("oracle: downloading the grh project's Mathlib (lake exe cache get)");
            process::run_checked(
                &ctx.reference
                    .spec("lake", &staging)
                    .args(["exe", "cache", "get"])
                    .timeout(Duration::from_secs(4 * 3600)),
                &logs.join("cache-get.log"),
                "lake exe cache get (grh)",
            )?;
            std::fs::write(&marker, &version).map_err(|e| e.to_string())?;
        }
        let dir = super::mathlib_slice::build_project(
            ctx,
            "grh",
            &staging,
            Some(&staging.join(".lake").join("packages")),
            None,
            &[],
            &version,
        )?;
        let mut items = crate::modules::module_items(
            &dir.join(".lake").join("build"),
            &[],
            Duration::from_secs(3600),
        )?;
        // The whole project (every module its Lake build compiled), exported once.
        let modules: Vec<String> = items.iter().map(|i| i.id.clone()).collect();
        let lean_path = project_lean_path(&dir)?;
        let export = dir.join(format!("grh-{}.ndjson", &version[..16]));
        if !export.is_file() {
            eprintln!("oracle: exporting grh with leanexport");
            let tmp = export.with_extension("tmp");
            let o = process::run_split(
                &ctx.reference
                    .spec("leanexport", &dir)
                    .args(&modules)
                    .env(
                        "LEAN_PATH",
                        std::env::join_paths(&lean_path).map_err(|e| e.to_string())?,
                    )
                    .timeout(Duration::from_secs(4 * 3600)),
                &tmp,
                &ctx.logs.join("grh").join("export.log"),
            )?;
            if o.exit != process::Exit::Code(0) {
                return Err(format!(
                    "leanexport of grh failed ({}): {}",
                    o.exit,
                    process::tail(&ctx.logs.join("grh").join("export.log"), 20)
                ));
            }
            std::fs::rename(&tmp, &export).map_err(|e| e.to_string())?;
        }
        items.push(Item {
            id: "grh".into(),
            task: Task::Kernel(KernelTask {
                export: export.clone(),
                expected: Outcome::Accept,
                timeout: Duration::from_secs(4 * 3600),
            }),
            cost: 1000.0,
            serial: false,
        });
        items.push(Item {
            id: "grh".into(),
            task: Task::Decls(DeclsTask {
                reference: export,
                modules,
                constants: vec![],
                lean_path,
                timeout: Duration::from_secs(4 * 3600),
            }),
            cost: 1000.0,
            serial: false,
        });
        items.retain(|i| opts.selects(&i.id));
        Ok(Prepared {
            items,
            script_tree: None,
            notes: vec![],
        })
    }
}

/// The project's `LEAN_PATH` (its own build, then its packages').
fn project_lean_path(dir: &Path) -> Result<Vec<PathBuf>, String> {
    let mut out = vec![dir.join(".lake").join("build").join("lib").join("lean")];
    let mut pkgs: Vec<PathBuf> = std::fs::read_dir(dir.join(".lake").join("packages"))
        .map_err(|e| e.to_string())?
        .flatten()
        .map(|e| {
            e.path()
                .join(".lake")
                .join("build")
                .join("lib")
                .join("lean")
        })
        .filter(|p| p.is_dir())
        .collect();
    pkgs.sort();
    out.extend(pkgs);
    Ok(out)
}
