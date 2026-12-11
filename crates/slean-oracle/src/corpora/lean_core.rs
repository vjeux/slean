//! The reference toolchain's own library (`lib/lean`: Init, Std, Lean, Lake and the
//! toolchain's tools), exported with its `leanexport`:
//! - kernel mode: `slean check` on that export, and both kernels on closures read from the
//!   toolchain's `.olean` files (`olean/…`);
//! - decls mode: `slean export` of the same modules from the same `.olean` files, compared
//!   declaration by declaration with the reference export.

use super::{Corpus, Options, Prepared};
use crate::corpus::{Ctx, DeclsTask, Item, KernelTask, OleanCheckTask, Outcome, Task};
use crate::hash::KeyBuilder;
use crate::process;
use std::path::{Path, PathBuf};
use std::time::Duration;

/// The top-level library modules of the toolchain's `lib/lean`, exported together.
pub const MODULES: &[&str] = &["Init", "Std", "Lean", "Lake", "LakeMain"];

/// The toolchain's other programs' root modules. Each defines `main`, as `LakeMain` does, so
/// no two can be imported together: each is exported on its own, restricted to the constants
/// it declares (and what they depend on).
pub const PROGRAMS: &[&str] = &["LeanChecker", "Leanc", "LeanExport", "LeanIR"];

pub struct LeanCore;

/// Exports `modules` (only `roots` and their dependencies, if given) with the reference's
/// `leanexport`, or reuses the export.
fn export(
    ctx: &Ctx,
    dir: &Path,
    modules: &[String],
    roots: Option<&[String]>,
) -> Result<PathBuf, String> {
    let mut k = KeyBuilder::new("lean-core-export");
    k.hash(ctx.reference_id);
    for m in modules {
        k.str(m);
    }
    for r in roots.unwrap_or_default() {
        k.str(r);
    }
    let key = k.finish().hex();
    let export = dir.join(format!("{}.ndjson", &key[..16]));
    if export.is_file() {
        return Ok(export);
    }
    eprintln!("oracle: exporting {} with leanexport", modules.join(" "));
    let tmp = export.with_extension("tmp");
    let log = ctx
        .logs
        .join(format!("lean-core-export-{}.log", &key[..16]));
    let mut spec = ctx
        .reference
        .spec("leanexport", dir)
        .args(modules)
        .timeout(Duration::from_secs(3600));
    if let Some(r) = roots {
        spec = spec.arg("--").args(r);
    }
    let o = process::run_split(&spec, &tmp, &log)?;
    if o.exit != process::Exit::Code(0) {
        return Err(format!(
            "leanexport {} failed ({}):\n{}",
            modules.join(" "),
            o.exit,
            process::tail(&log, 30)
        ));
    }
    std::fs::rename(&tmp, &export).map_err(|e| e.to_string())?;
    Ok(export)
}

impl Corpus for LeanCore {
    fn name(&self) -> &'static str {
        "lean-core"
    }

    fn description(&self) -> &'static str {
        "the reference toolchain's library (Init, Std, Lean, Lake, …): kernel and declarations"
    }

    fn prepare(&self, ctx: &Ctx, opts: &Options) -> Result<Prepared, String> {
        let dir = ctx.work.join("lean-core");
        std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
        let lib = ctx.reference.dir.join("lib").join("lean");
        // (id, modules, roots)
        let mut exports: Vec<(String, Vec<String>, Option<Vec<String>>)> = vec![(
            "lean-core".into(),
            MODULES.iter().map(|s| s.to_string()).collect(),
            None,
        )];
        for p in PROGRAMS {
            let modules = vec![p.to_string()];
            let roots =
                crate::lister::list_constants(ctx, &dir.join("lister").join(p), &modules, &[])?;
            exports.push((format!("lean-core/{p}"), modules, Some(roots)));
        }
        let mut items = vec![];
        for (id, modules, roots) in exports {
            let path = export(ctx, &dir, &modules, roots.as_deref())?;
            items.push(Item {
                id: id.clone(),
                task: Task::Kernel(KernelTask {
                    export: path.clone(),
                    expected: Outcome::Accept,
                    timeout: Duration::from_secs(3600),
                }),
                cost: 100.0,
                serial: false,
            });
            items.push(Item {
                id,
                task: Task::Decls(DeclsTask {
                    reference: path,
                    modules,
                    constants: roots.unwrap_or_default(),
                    lean_path: vec![lib.clone()],
                    timeout: Duration::from_secs(3600),
                }),
                cost: 100.0,
                serial: false,
            });
        }
        // Closures checked from the toolchain's own .olean files by both kernels: Init with one
        // slean thread (leanchecker is single-threaded), and Lean (which imports Init and Std)
        // with all of them.
        for (id, root, threads) in [
            ("olean/Init/j1", "Init", Some(1)),
            ("olean/Lean", "Lean", None),
        ] {
            items.push(Item {
                id: id.into(),
                task: Task::OleanCheck(OleanCheckTask {
                    root: root.into(),
                    search: vec![],
                    threads,
                    version: ctx.reference.githash.clone(),
                    timeout: Duration::from_secs(3600),
                }),
                cost: 1000.0,
                serial: false,
            });
        }
        items.retain(|i| opts.selects(&i.id));
        Ok(Prepared {
            items,
            script_tree: None,
            notes: vec![],
        })
    }
}
