<<<<<<< branch
//! Mathlib v4.37.0 (https://github.com/leanprover-community/mathlib4, tag `v4.37.0`, the branch's Lean
//! release), with the
//! oleans of Mathlib's cache (built by the reference toolchain):
||||||| base
//! Mathlib v4.36.0 (https://github.com/leanprover-community/mathlib4, tag `v4.36.0`), with the
//! oleans of Mathlib's cache (built by the reference toolchain):
=======
//! Mathlib at the branch's release (https://github.com/leanprover-community/mathlib4, tag
//! `slean_base::lean_release::TAG`), with the oleans of Mathlib's cache (built by the reference toolchain):
>>>>>>> main
//! - kernel mode: `lake env leanexport Mathlib`, every constant of Mathlib and its dependencies
//!   (the arena's `mathlib` test), for `leanchecker --from-export`;
//! - decls mode: slean's `leanexport Mathlib` from the same `.olean` files, compared declaration by
//!   declaration with that export.

use super::{Corpus, Options, Prepared};
use crate::corpus::{Ctx, DeclsTask, Item, KernelTask, OleanCheckTask, Outcome, Task};
use crate::fetch;
use crate::hash::KeyBuilder;
use crate::process::{self, Exit};
use std::path::{Path, PathBuf};
use std::time::Duration;

pub const URL: &str = "https://github.com/leanprover-community/mathlib4";
pub use slean_base::lean_release::MATHLIB as REV;
<<<<<<< branch
/// Tag `v4.37.0` (its `lean-toolchain`: `leanprover/lean4:v4.37.0`).
pub const REV: &str = "b19a33db3379b26e9dd8e640ee93c4f0548fca0a";
||||||| base
/// Tag `v4.36.0`.
pub const REV: &str = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842";
=======
>>>>>>> main

pub struct Mathlib;

<<<<<<< branch
/// Makes `<work>/src/mathlib4` a checkout of Mathlib v4.37.0 with every `.olean` from Mathlib's
||||||| base
/// Makes `<work>/src/mathlib4` a checkout of Mathlib v4.36.0 with every `.olean` from Mathlib's
=======
/// Makes `<work>/src/mathlib4` a checkout of Mathlib at [`REV`] with every `.olean` from Mathlib's
>>>>>>> main
/// cache, and returns its directory and `LEAN_PATH`.
pub fn prepare_mathlib(ctx: &Ctx) -> Result<(PathBuf, Vec<PathBuf>), String> {
    let dir = ctx.work.join("src").join("mathlib4");
    let logs = ctx.logs.join("mathlib");
    std::fs::create_dir_all(&logs).map_err(|e| e.to_string())?;
    fetch::git_checkout(URL, REV, &dir, &logs)?;
    ctx.reference.check_project(&dir)?;
    let key = KeyBuilder::new("mathlib-oleans")
        .str(REV)
        .hash(ctx.reference_id)
        .finish()
        .hex();
    let marker = dir.join(".oracle-oleans");
    if !std::fs::read_to_string(&marker).is_ok_and(|s| s.trim() == key) {
        eprintln!("oracle: downloading Mathlib's oleans (lake exe cache get)");
        let long = Duration::from_secs(4 * 3600);
        process::run_checked(
            &ctx.reference
                .spec("lake", &dir)
                .args(["exe", "cache", "get"])
                .timeout(long),
            &logs.join("cache-get.log"),
            "lake exe cache get",
        )?;
        // Every module must now be up to date: a build that compiles anything means the cache
        // did not match this toolchain.
        let log = logs.join("build.log");
        process::run_checked(
            &ctx.reference
                .spec("lake", &dir)
                .args(["build", "--no-build", "Mathlib"])
                .timeout(long),
            &log,
            "lake build --no-build Mathlib (are all of Mathlib's oleans in the cache?)",
        )?;
        std::fs::write(&marker, &key).map_err(|e| e.to_string())?;
    }
    let out = std::process::Command::new(ctx.reference.bin("lake"))
        .args(["env", "printenv", "LEAN_PATH"])
        .current_dir(&dir)
        .env("PATH", ctx.reference.path_var())
        .env_remove("LEAN_PATH")
        .output()
        .map_err(|e| format!("lake env: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "lake env printenv LEAN_PATH failed: {}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    let s = String::from_utf8_lossy(&out.stdout).trim().to_string();
    Ok((dir, s.split(':').map(PathBuf::from).collect()))
}

fn export_mathlib(ctx: &Ctx, dir: &Path, lean_path: &[PathBuf]) -> Result<PathBuf, String> {
    let key = KeyBuilder::new("mathlib-export")
        .str(REV)
        .hash(ctx.reference_id)
        .finish()
        .hex();
    let out_dir = ctx.work.join("mathlib");
    std::fs::create_dir_all(&out_dir).map_err(|e| e.to_string())?;
    let out = out_dir.join(format!("Mathlib-{}.ndjson", &key[..16]));
    if out.is_file() {
        return Ok(out);
    }
    eprintln!("oracle: exporting Mathlib with leanexport");
    let tmp = out.with_extension("tmp");
    let log = ctx.logs.join("mathlib").join("export.log");
    let lp = std::env::join_paths(lean_path).map_err(|e| e.to_string())?;
    let o = process::run_split(
        &ctx.reference
            .spec("leanexport", dir)
            .arg("Mathlib")
            .env("LEAN_PATH", lp)
            .timeout(Duration::from_secs(4 * 3600)),
        &tmp,
        &log,
    )?;
    if o.exit != Exit::Code(0) {
        return Err(format!(
            "leanexport Mathlib failed ({}): {}",
            o.exit,
            process::tail(&log, 20)
        ));
    }
    std::fs::rename(&tmp, &out).map_err(|e| e.to_string())?;
    Ok(out)
}

impl Corpus for Mathlib {
    fn name(&self) -> &'static str {
        "mathlib"
    }

    fn description(&self) -> &'static str {
        "Mathlib v4.37.0 from its cache: the whole export (kernel) and its declarations (decls)"
    }

    fn prepare(&self, ctx: &Ctx, opts: &Options) -> Result<Prepared, String> {
        let (dir, lean_path) = prepare_mathlib(ctx)?;
        let export = export_mathlib(ctx, &dir, &lean_path)?;
        let mut items = vec![
            Item {
                id: "Mathlib".into(),
                task: Task::Kernel(KernelTask {
                    export: export.clone(),
                    expected: Outcome::Accept,
                    // The arena's limit for this export (twice the official kernel's time).
                    timeout: Duration::from_secs(4120),
                }),
                cost: 10000.0,
                serial: false,
            },
            Item {
                id: "Mathlib".into(),
                task: Task::Decls(DeclsTask {
                    reference: export,
                    modules: vec!["Mathlib".into()],
                    constants: vec![],
                    lean_path: lean_path.clone(),
                    timeout: Duration::from_secs(4 * 3600),
                }),
                cost: 10000.0,
                serial: false,
            },
            // The whole closure checked from its .olean files by both kernels.
            Item {
                id: "olean/Mathlib".into(),
                task: Task::OleanCheck(OleanCheckTask {
                    root: "Mathlib".into(),
                    search: lean_path,
                    version: REV.into(),
                    timeout: Duration::from_secs(4 * 3600),
                }),
                cost: 10000.0,
                serial: false,
            },
        ];
        items.retain(|i| opts.selects(&i.id));
        Ok(Prepared {
            items,
            script_tree: None,
            notes: vec![],
        })
    }
}
