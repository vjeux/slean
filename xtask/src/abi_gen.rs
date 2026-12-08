//! `cargo xtask abi-gen`: generates lean-abi (PORT-DESIGN.md) with crates/lean-abi-gen.

use lean_abi_gen::types::TypeDb;
use slean_term::{ExprId, ExprView, Terms};
use std::path::PathBuf;

pub const USAGE: &str = "  abi-gen [--stats TYPE...]
      Generate crates/lean-abi from Lean v4.36.0's .olean files ($LEAN_SYSROOT); --stats prints
      the layout data read and the Rust type of each field of the named types.
";

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    let sysroot = PathBuf::from(
        std::env::var_os("LEAN_SYSROOT").ok_or("set LEAN_SYSROOT to Lean v4.36.0's toolchain")?,
    );
    let start = std::time::Instant::now();
    let tdb = TypeDb::load(&sysroot.join("lib").join("lean"))?;
    eprintln!(
        "abi-gen: {} modules, {} constructor layouts, {} IR types, {} trivial structures ({:.1} s)",
        tdb.modules.len(),
        tdb.layouts.len(),
        tdb.impure.len(),
        tdb.trivial.len(),
        start.elapsed().as_secs_f64()
    );
    if let Some(i) = args.iter().position(|a| a == "--grep") {
        grep_layouts(&tdb, &args[i + 1]);
    }
    if let Some(i) = args.iter().position(|a| a == "--stats") {
        for name in &args[i + 1..] {
            print_type(&tdb, name);
        }
    }
    Ok(())
}

fn print_type(tdb: &TypeDb, name: &str) {
    let Some(ind) = tdb.inductive(name) else {
        println!("{name}: not an inductive type");
        return;
    };
    println!(
        "{name} (module {}, {} params, {} indices, IR type {:?}, trivial {:?}) -> {}",
        ind.module,
        ind.num_params,
        ind.num_indices,
        tdb.impure.get(name),
        tdb.trivial.get(name),
        tdb.view_path(name).unwrap_or_default()
    );
    let t = tdb.db.terms();
    for c in &ind.ctors {
        let layout = tdb.layouts.get(c);
        println!(
            "  {c}: {}",
            layout.map_or("no layout".to_string(), |l| format!(
                "tag {}, {} objs, {} usize, {} scalar bytes",
                l.cidx, l.num_objs, l.num_usize, l.scalar_size
            ))
        );
        let Some(rec) = tdb.record(c) else { continue };
        let mut e = ExprId(tdb.db.consts()[rec as usize].ty);
        let mut k = 0u32;
        while let ExprView::Pi(b, dom, body, _) = t.expr_view(e) {
            if k >= ind.num_params {
                let fi = (k - ind.num_params) as usize;
                println!(
                    "    {} : {}   [{:?}]",
                    tdb.name(b),
                    tdb.rust_type(dom, k, ind.num_params).rust(),
                    layout.and_then(|l| l.fields.get(fi))
                );
            }
            k += 1;
            e = body;
        }
    }
}

/// Layout keys matching `pat` (debugging aid for `--grep`).
pub fn grep_layouts(tdb: &TypeDb, pat: &str) {
    let mut v: Vec<&String> = tdb.layouts.keys().filter(|k| k.contains(pat)).collect();
    v.sort();
    for k in v.iter().take(40) {
        let l = &tdb.layouts[*k];
        println!(
            "{k}: tag {}, {} objs, {} usize, {} scalar bytes, fields {:?}",
            l.cidx, l.num_objs, l.num_usize, l.scalar_size, l.fields
        );
    }
}
