//! The reference toolchain's own library (`lib/lean`: Init, Std, Lean, Lake and the
//! toolchain's tools), exported with its `leanexport`:
//! - kernel mode: `slean check` on that export;
//! - decls mode: `slean export` of the same modules from the same `.olean` files, compared
//!   declaration by declaration with the reference export.

use super::{Corpus, Options, Prepared};
use crate::corpus::{Ctx, DeclsTask, Item, KernelTask, Outcome, Task};
use crate::hash::KeyBuilder;
use crate::process;
use std::path::PathBuf;
use std::time::Duration;

/// Every top-level module of the toolchain's `lib/lean`.
pub const MODULES: &[&str] = &[
    "Init",
    "Std",
    "Lean",
    "Lake",
    "LakeMain",
    "LeanChecker",
    "Leanc",
    "LeanExport",
    "LeanIR",
];

pub struct LeanCore;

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
        let mut k = KeyBuilder::new("lean-core-export");
        k.hash(ctx.reference_id);
        for m in MODULES {
            k.str(m);
        }
        let key = k.finish().hex();
        let export = dir.join(format!("{}.ndjson", &key[..16]));
        if !export.is_file() {
            eprintln!("oracle: exporting {} with leanexport", MODULES.join(" "));
            let tmp = export.with_extension("tmp");
            let log = ctx.logs.join("lean-core-export.log");
            let spec = ctx
                .reference
                .spec("leanexport", &dir)
                .args(MODULES)
                .timeout(Duration::from_secs(3600));
            let o = process::run_split(&spec, &tmp, &log)?;
            if o.exit != process::Exit::Code(0) {
                return Err(format!(
                    "leanexport failed ({}):\n{}",
                    o.exit,
                    process::tail(&log, 30)
                ));
            }
            std::fs::rename(&tmp, &export).map_err(|e| e.to_string())?;
        }
        let lib = ctx.reference.dir.join("lib").join("lean");
        let mut items = vec![
            Item {
                id: "lean-core".into(),
                task: Task::Kernel(KernelTask {
                    export: export.clone(),
                    expected: Outcome::Accept,
                    timeout: Duration::from_secs(3600),
                }),
                cost: 100.0,
                serial: false,
            },
            Item {
                id: "lean-core".into(),
                task: Task::Decls(DeclsTask {
                    reference: export,
                    modules: MODULES.iter().map(|s| s.to_string()).collect(),
                    constants: vec![],
                    lean_path: vec![PathBuf::from(lib)],
                    timeout: Duration::from_secs(3600),
                }),
                cost: 100.0,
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
