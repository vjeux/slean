//! `cargo xtask pack-stats PACK` (spec 017 DEC-9): what a pack's rows are spent on, by what reaches
//! them: its constants first, then each environment extension's entries (by extension name), then
//! its IR parts' entries. A row is counted once, for the first of these that reaches it, with an
//! estimate of the bytes its object takes once built (what an import materializes): the size of
//! the hot and cold split of the extension entries.

use slean_pack::format::{NONE, Ref};
use slean_pack::raw::Pack;
use slean_pack::terms::TermTables;
use std::collections::HashMap;
use std::path::PathBuf;

pub const USAGE: &str = "  pack-stats PACK [--top N]
      spec 017 DEC-9: what PACK's rows are spent on (a compact pack through its raw copy): its
      constants, each environment extension's entries (by extension name) and its IR parts'
      entries, each row counted for the first of them that reaches it, with the bytes its object
      takes once built; the N largest extensions (default 40).
";

/// What the rows one owner reached first add up to.
#[derive(Clone, Copy, Debug, Default)]
struct Tally {
    values: u64,
    exprs: u64,
    strs: u64,
    names: u64,
    /// The bytes their objects take once built (an estimate: headers, fields, scalars, string
    /// bytes).
    bytes: u64,
}

/// Which rows of each table some owner reached already.
struct Seen {
    values: Vec<bool>,
    exprs: Vec<bool>,
    strs: Vec<bool>,
    names: Vec<bool>,
}

fn mark(v: &mut [bool], i: u32) -> bool {
    match v.get_mut(i as usize) {
        Some(b) if !*b => {
            *b = true;
            true
        }
        _ => false,
    }
}

/// Every row `start` reaches that no owner reached before, added to `t`.
fn walk(
    start: Ref,
    pack: &Pack,
    tt: &TermTables<'_>,
    seen: &mut Seen,
    t: &mut Tally,
) -> Result<(), String> {
    use slean_term::ExprView as V;
    let values = pack.values().map_err(|e| e.to_string())?;
    let mut stack = vec![start];
    while let Some(r) = stack.pop() {
        match r {
            Ref::Scalar(_) | Ref::Level(_) => {}
            Ref::Value(v) | Ref::Nat(v) => {
                if !mark(&mut seen.values, v) {
                    continue;
                }
                let row = values.get(v).map_err(|e| e.to_string())?;
                let mut n = 0u64;
                for f in row.fields() {
                    stack.push(f.map_err(|e| e.to_string())?);
                    n += 1;
                }
                t.values += 1;
                t.bytes += 8 + 8 * n + (row.scalars.len() as u64).div_ceil(8) * 8;
            }
            Ref::Str(s) => {
                if mark(&mut seen.strs, s) {
                    t.strs += 1;
                    t.bytes += 32 + tt.str(s).map_or(0, |x| x.len() as u64).div_ceil(8) * 8;
                }
            }
            Ref::Name(n) => {
                if !mark(&mut seen.names, n) {
                    continue;
                }
                t.names += 1;
                t.bytes += 32;
                if let Ok(node) = tt.name(n) {
                    match node.view() {
                        slean_term::NameView::Str(p, s) => {
                            stack.push(Ref::Name(p.0));
                            stack.push(Ref::Str(s.0));
                        }
                        slean_term::NameView::Num(p, _) => stack.push(Ref::Name(p.0)),
                        slean_term::NameView::Anonymous => {}
                    }
                }
            }
            Ref::Expr(e) => {
                if !mark(&mut seen.exprs, e) {
                    continue;
                }
                let v = tt.expr(e).map_err(|e| e.to_string())?;
                let mut kids = 0u64;
                match v {
                    V::App(f, a) => {
                        stack.push(Ref::Expr(f.0));
                        stack.push(Ref::Expr(a.0));
                        kids = 2;
                    }
                    V::Lam(n, ty, b, _) | V::Pi(n, ty, b, _) => {
                        stack.push(Ref::Name(n.0));
                        stack.push(Ref::Expr(ty.0));
                        stack.push(Ref::Expr(b.0));
                        kids = 3;
                    }
                    V::Let(n, ty, val, b, _) => {
                        stack.push(Ref::Name(n.0));
                        stack.push(Ref::Expr(ty.0));
                        stack.push(Ref::Expr(val.0));
                        stack.push(Ref::Expr(b.0));
                        kids = 4;
                    }
                    V::MData(_, x) | V::Proj(_, _, x) => {
                        stack.push(Ref::Expr(x.0));
                        kids = 2;
                    }
                    V::Const(n, _) => {
                        stack.push(Ref::Name(n.0));
                        kids = 2;
                    }
                    V::Str(s) => {
                        stack.push(Ref::Str(s.0));
                        kids = 1;
                    }
                    V::FVar(f) => {
                        stack.push(Ref::Name(f.0));
                        kids = 1;
                    }
                    V::MVar(n) => {
                        stack.push(Ref::Name(n.0));
                        kids = 1;
                    }
                    _ => {}
                }
                t.exprs += 1;
                t.bytes += 16 + 8 * kids;
            }
        }
    }
    Ok(())
}

pub fn run(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let (mut path, mut top) = (None, 40usize);
    while let Some(a) = args.next() {
        match a.as_str() {
            "--top" => top = args.next().and_then(|n| n.parse().ok()).ok_or("--top N")?,
            _ if path.is_none() => path = Some(PathBuf::from(a)),
            _ => return Err(format!("pack-stats: unknown argument {a}\n{USAGE}")),
        }
    }
    let path = path.ok_or_else(|| format!("pack-stats: PACK\n{USAGE}"))?;
    let at = |e: &dyn std::fmt::Display| format!("{}: {e}", path.display());
    let raw = slean_pack::install::raw_path(&path).map_err(|e| at(&e))?;
    let bytes = std::fs::read(&raw).map_err(|e| at(&e))?;
    let pack = Pack::open(std::sync::Arc::new(bytes)).map_err(|e| at(&e))?;
    let tt = TermTables::of(&pack).map_err(|e| at(&e))?;
    let values = pack.values().map_err(|e| at(&e))?;
    let consts = pack.consts().map_err(|e| at(&e))?;
    let [n_strs, _, _, _, _, _] = tt.side_counts();
    let mut seen = Seen {
        values: vec![false; values.len() as usize],
        exprs: vec![false; tt.n_exprs as usize],
        strs: vec![false; n_strs as usize],
        names: vec![false; tt.n_names as usize],
    };
    let parts = slean_pack::adapter::part_infos(&pack).map_err(|e| at(&e))?;
    // The constants first: what an extension's entries share with a declaration is the
    // declaration's.
    let mut constants = Tally::default();
    for id in 0..consts.len() {
        let row = consts.get(id).map_err(|e| at(&e))?;
        walk(Ref::Name(row.name), &pack, &tt, &mut seen, &mut constants)?;
        walk(Ref::Expr(row.ty), &pack, &tt, &mut seen, &mut constants)?;
        if row.value != NONE {
            walk(Ref::Expr(row.value), &pack, &tt, &mut seen, &mut constants)?;
        }
        if row.extra != NONE {
            walk(Ref::Value(row.extra), &pack, &tt, &mut seen, &mut constants)?;
        }
    }
    let mut by_ext: HashMap<String, (u64, Tally)> = HashMap::new();
    let mut ir = Tally::default();
    let mut other = Tally::default();
    // The data parts' entries by extension, then the IR parts'.
    for pass_ir in [false, true] {
        for p in parts.iter().filter(|p| (p.level >= 3) == pass_ir) {
            if p.entries == NONE {
                continue;
            }
            if pass_ir {
                walk(Ref::Value(p.entries), &pack, &tt, &mut seen, &mut ir)?;
                continue;
            }
            let arr = values.get(p.entries).map_err(|e| at(&e))?;
            for pair in arr.fields() {
                let Ref::Value(pv) = pair.map_err(|e| at(&e))? else {
                    continue;
                };
                let prow = values.get(pv).map_err(|e| at(&e))?;
                let mut f = prow.fields();
                let (Some(Ok(Ref::Name(n))), Some(Ok(es))) = (f.next(), f.next()) else {
                    walk(Ref::Value(pv), &pack, &tt, &mut seen, &mut other)?;
                    continue;
                };
                let name = slean_pack::adapter::name_string(&tt, n).unwrap_or_else(|_| "?".into());
                let count = match es {
                    Ref::Value(v) => values.get(v).map_or(0, |r| r.len() as u64),
                    _ => 0,
                };
                let slot = by_ext.entry(name).or_default();
                slot.0 += count;
                walk(es, &pack, &tt, &mut seen, &mut slot.1)?;
            }
        }
    }
    let mb = |b: u64| b as f64 / 1e6;
    let total_ext: u64 = by_ext.values().map(|(_, t)| t.bytes).sum();
    println!(
        "pack-stats: {} ({} parts, {} constants)",
        path.display(),
        parts.len(),
        consts.len()
    );
    println!(
        "  constants: {:.1} MB ({} values, {} exprs, {} strings, {} names)",
        mb(constants.bytes),
        constants.values,
        constants.exprs,
        constants.strs,
        constants.names
    );
    println!(
        "  extension entries: {:.1} MB over {} extensions",
        mb(total_ext),
        by_ext.len()
    );
    println!("  IR parts: {:.1} MB", mb(ir.bytes));
    if other.bytes > 0 {
        println!("  other entries: {:.1} MB", mb(other.bytes));
    }
    let mut rows: Vec<_> = by_ext.into_iter().collect();
    rows.sort_by(|a, b| b.1.1.bytes.cmp(&a.1.1.bytes));
    println!(
        "  {:>9} {:>10} {:>9} {:>9} {:>9}  extension",
        "MB", "entries", "values", "exprs", "strings"
    );
    for (name, (count, t)) in rows.iter().take(top) {
        println!(
            "  {:>9.1} {:>10} {:>9} {:>9} {:>9}  {name}",
            mb(t.bytes),
            count,
            t.values,
            t.exprs,
            t.strs
        );
    }
    Ok(())
}
