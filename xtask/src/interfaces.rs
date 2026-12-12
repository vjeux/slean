//! `cargo xtask interfaces`: how much of Lean's implementation is an interface, per planned
//! subsystem, for the porting plan. From the reference toolchain's .olean files (declaration types
//! and values, proofs included) and compiled IR (`declMapExt`), with `porting/downstream-api.json`
//! (the Mathlib-closure libraries' uses): per subsystem, the declarations used from outside it
//! within Lean's implementation (by compiled code, by values), how many downstream code uses too,
//! those only downstream code uses, the data types in those signatures (and which downstream code
//! takes apart by field or pattern), and the extension tables each subsystem defines. Writes
//! `porting/interfaces.md`.

use rustc_hash::{FxHashMap, FxHashSet};
use serde_json::Value;
use slean_db::Db;
use slean_db::format::{kind, vis};
use slean_olean::closure::{SearchPath, mod_name};
use slean_olean::decode::ConstantInfo;
use slean_term::{ExprId, ExprView, NameId, NameView, Terms, TermsMut};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

pub const USAGE: &str = "  interfaces [--out FILE] [--downstream FILE]
      Interface sizes per planned subsystem of Lean's implementation (uses from other
      subsystems by IR calls and by values, downstream uses, data types, extension tables),
      into porting/interfaces.md (needs $LEAN_SYSROOT = Lean v4.36.0's toolchain).
";

const SUBSYSTEMS: [&str; 14] = [
    "core", "meta", "simp", "tactics", "grind", "sym", "bvdecide", "elab", "parser", "pp",
    "compiler", "linter", "server", "lake",
];

/// The planned subsystem of a module of Lean's implementation (`None` for `Init`, `Std`, ...).
fn subsystem(m: &str) -> Option<usize> {
    let idx = |s: &str| SUBSYSTEMS.iter().position(|x| *x == s);
    if m == "Lake" || m.starts_with("Lake.") {
        return idx("lake");
    }
    if m == "Lean" {
        return idx("core");
    }
    let r = m.strip_prefix("Lean.")?;
    let under = |p: &str| r == p || r.starts_with(&format!("{p}."));
    let s = if under("Meta.Tactic.Grind") || under("Elab.Tactic.Grind") {
        "grind"
    } else if under("Meta.Sym") || under("Elab.Tactic.Sym") {
        "sym"
    } else if under("Meta.Tactic.BVDecide") || under("Elab.Tactic.BVDecide") || under("Cadical") {
        "bvdecide"
    } else if under("Meta.Tactic.Simp") {
        "simp"
    } else if under("Meta.Tactic") || under("Elab.Tactic") || under("LibrarySuggestions") {
        "tactics"
    } else if under("Meta") {
        "meta"
    } else if under("Elab") || under("DocString") {
        "elab"
    } else if under("Parser") || under("ParserCompiler") {
        "parser"
    } else if under("PrettyPrinter") {
        "pp"
    } else if under("Compiler") {
        "compiler"
    } else if under("Linter") {
        "linter"
    } else if under("Server") || under("Widget") || under("Language") {
        "server"
    } else {
        // `Lean.Data`, `Lean.Util`, the top-level files (`Lean.Expr`, `Lean.CoreM`,
        // `Lean.Environment`, `Lean.Message`, ...) and `Lean.PostprocessTraces`.
        "core"
    };
    idx(s)
}

fn opt(args: &[String], key: &str) -> Option<String> {
    args.iter()
        .position(|a| a == key)
        .and_then(|i| args.get(i + 1).cloned())
}

fn comps(t: &impl Terms, mut n: NameId) -> Vec<String> {
    let mut v = Vec::new();
    loop {
        match t.name_view(n) {
            NameView::Anonymous => break,
            NameView::Str(p, s) => {
                v.push(t.str(s).to_string());
                n = p;
            }
            NameView::Num(p, k) => {
                v.push(k.to_string());
                n = p;
            }
        }
    }
    v.reverse();
    v
}

/// The constants an expression mentions.
fn used_constants(t: &impl Terms, e: ExprId, out: &mut FxHashSet<NameId>) {
    let mut seen: FxHashSet<ExprId> = FxHashSet::default();
    let mut stack = vec![e];
    while let Some(e) = stack.pop() {
        if !seen.insert(e) {
            continue;
        }
        match t.expr_view(e) {
            ExprView::Const(c, _) => {
                out.insert(c);
            }
            ExprView::Proj(s, _, b) => {
                out.insert(s);
                stack.push(b);
            }
            ExprView::App(f, a) => {
                stack.push(f);
                stack.push(a);
            }
            ExprView::Lam(_, d, b, _) | ExprView::Pi(_, d, b, _) => {
                stack.push(d);
                stack.push(b);
            }
            ExprView::Let(_, ty, v, b, _) => {
                stack.push(ty);
                stack.push(v);
                stack.push(b);
            }
            ExprView::MData(_, b) => stack.push(b),
            _ => {}
        }
    }
}

/// The functions an IR body calls or partially applies.
fn ir_callees(b: &slean_ir::types::FnBody, out: &mut Vec<slean_ir::name::Name>) {
    use slean_ir::types::{Alt, Expr, Instr, Terminal};
    for i in &b.instrs {
        match i {
            Instr::Vdecl(_, _, Expr::Fap(f, _) | Expr::Pap(f, _)) => out.push(f.clone()),
            Instr::Jdecl(_, _, body) => ir_callees(body, out),
            _ => {}
        }
    }
    if let Terminal::Case { alts, .. } = &b.term {
        for a in alts {
            match a {
                Alt::Ctor(_, body) | Alt::Default(body) => ir_callees(body, out),
            }
        }
    }
}

/// Every module under `dir` (`.olean` files), as dotted names with prefix `root`.
fn modules_under(dir: &Path, prefix: &str, out: &mut Vec<String>) {
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    for e in rd.flatten() {
        let p = e.path();
        let name = e.file_name().to_string_lossy().into_owned();
        if p.is_dir() {
            modules_under(&p, &format!("{prefix}.{name}"), out);
        } else if let Some(stem) = name.strip_suffix(".olean") {
            out.push(format!("{prefix}.{stem}"));
        }
    }
}

#[derive(Default)]
struct Row {
    decls: usize,
    compiled: usize,
    used_ir: FxHashSet<NameId>,
    used_value: FxHashSet<NameId>,
    downstream: FxHashSet<NameId>,
    types: FxHashSet<NameId>,
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    let out = PathBuf::from(opt(&args, "--out").unwrap_or("porting/interfaces.md".into()));
    let downstream_file =
        PathBuf::from(opt(&args, "--downstream").unwrap_or("porting/downstream-api.json".into()));
    let sysroot = PathBuf::from(
        std::env::var_os("LEAN_SYSROOT").ok_or("set LEAN_SYSROOT to Lean v4.36.0's toolchain")?,
    );
    let lib = sysroot.join("lib").join("lean");

    // Every module of Lean's implementation, as roots of one database.
    let mut roots: Vec<String> = vec!["Lean".into(), "Lake".into()];
    modules_under(&lib.join("Lean"), "Lean", &mut roots);
    modules_under(&lib.join("Lake"), "Lake", &mut roots);
    roots.retain(|m| {
        let rel: PathBuf = m.split('.').collect();
        lib.join(rel).with_extension("olean").is_file()
    });
    eprintln!(
        "interfaces: {} modules of Lean's implementation",
        roots.len()
    );
    let search = SearchPath::new(vec![lib.clone()]);
    let root_names: Vec<_> = roots.iter().map(|m| mod_name(m)).collect();
    let (bytes, _) = slean_db::build(&search, &root_names).map_err(|e| e.to_string())?;
    let db = Db::from_vec(bytes).map_err(|e| e.to_string())?;
    let t = db.terms();
    let nmods = db.modules().len();
    let module_names: Vec<String> = (0..nmods as u32).map(|m| db.module_name(m)).collect();
    let sub_of_module: Vec<Option<usize>> = module_names.iter().map(|m| subsystem(m)).collect();

    // Defining module of each name (first copy), and the constant record.
    let consts = db.consts();
    let mut defining: FxHashMap<NameId, (u32, u32)> = FxHashMap::default();
    for (i, c) in consts.iter().enumerate() {
        defining
            .entry(NameId(c.name))
            .or_insert((c.module, i as u32));
    }
    let sub_of = |n: &NameId| {
        defining
            .get(n)
            .and_then(|&(m, _)| sub_of_module[m as usize])
    };
    let mut rows: Vec<Row> = (0..SUBSYSTEMS.len()).map(|_| Row::default()).collect();
    for (n, &(m, _)) in &defining {
        if let Some(s) = sub_of_module[m as usize] {
            let _ = n;
            rows[s].decls += 1;
        }
    }

    // Value references across subsystems: types, values and proofs.
    eprintln!("interfaces: declaration values");
    use rayon::prelude::*;
    let mine: Vec<(u32, usize)> = consts
        .iter()
        .enumerate()
        .filter(|(i, c)| {
            c.vis & vis::PRIVATE != 0
                && defining
                    .get(&NameId(c.name))
                    .is_some_and(|&(_, j)| j == *i as u32)
        })
        .filter_map(|(i, c)| sub_of_module[c.module as usize].map(|s| (i as u32, s)))
        .collect();
    let value_refs: Vec<(usize, Vec<NameId>)> = mine
        .par_iter()
        .map_init(
            || t.local(),
            |local, &(i, s)| {
                let c = &consts[i as usize];
                let mut used = FxHashSet::default();
                used_constants(t, ExprId(c.ty), &mut used);
                if c.kind == kind::THM {
                    if let Ok(p) = db.load_proof(i, local) {
                        used_constants(&*local, p, &mut used);
                    }
                    local.clear();
                } else if let Ok(ci) = db.constant(i)
                    && let Some(v) = ci.value()
                {
                    used_constants(t, *v, &mut used);
                }
                (
                    s,
                    used.into_iter()
                        .filter(|n| sub_of(n).is_some_and(|s2| s2 != s))
                        .collect(),
                )
            },
        )
        .collect();
    for (_, names) in &value_refs {
        for n in names {
            rows[sub_of(n).unwrap()].used_value.insert(*n);
        }
    }

    // IR references across subsystems.
    eprintln!("interfaces: compiled IR");
    let lookup = |n: &slean_ir::name::Name| -> Option<NameId> {
        // The longest prefix that is a constant (`f._boxed`, `f._lam_1`, ... count for `f`).
        let mut l = t.local();
        let mut ids = Vec::new();
        let mut cur = NameId::ANONYMOUS;
        for c in n.comps() {
            cur = match c {
                slean_ir::name::Comp::Str(s) => l.mk_name_str(cur, s),
                slean_ir::name::Comp::Num(k) => l.mk_name_num(cur, *k),
            };
            if cur.is_local() {
                break;
            }
            ids.push(cur);
        }
        ids.into_iter().rev().find(|n| defining.contains_key(n))
    };
    let per_module: Vec<(usize, usize, Vec<NameId>)> = (0..nmods)
        .into_par_iter()
        .filter_map(|m| {
            let s = sub_of_module[m]?;
            let rel: PathBuf = module_names[m].split('.').collect();
            let olean = lib.join(&rel).with_extension("olean");
            let ir_file = olean.with_extension("ir");
            let ir = if ir_file.is_file() {
                slean_ir::load::read_ir_file(&ir_file)
            } else {
                slean_ir::load::read_olean(&olean)
            }
            .ok()?;
            let mut names = FxHashSet::default();
            let mut compiled = FxHashSet::default();
            for d in &ir.decls {
                if let slean_ir::types::Decl::Fdecl { name, body, .. } = d {
                    if let Some(p) = lookup(name) {
                        compiled.insert(p);
                    }
                    let mut callees = Vec::new();
                    ir_callees(body, &mut callees);
                    names.extend(
                        callees
                            .iter()
                            .filter_map(lookup)
                            .filter(|n| sub_of(n).is_some_and(|s2| s2 != s)),
                    );
                }
            }
            Some((s, compiled.len(), names.into_iter().collect()))
        })
        .collect();
    for (s, compiled, names) in &per_module {
        rows[*s].compiled += compiled;
        for n in names {
            rows[sub_of(n).unwrap()].used_ir.insert(*n);
        }
    }

    // Downstream uses (Mathlib and the libraries it builds with).
    let doc: Value = serde_json::from_str(
        &std::fs::read_to_string(&downstream_file)
            .map_err(|e| format!("{}: {e}", downstream_file.display()))?,
    )
    .map_err(|e| e.to_string())?;
    let mut downstream: FxHashSet<NameId> = FxHashSet::default();
    let mut downstream_unknown = 0usize;
    for d in doc["declarations"].as_array().into_iter().flatten() {
        let name = d["name"].as_str().unwrap_or_default();
        match db.name_id(name) {
            Some(n) if sub_of(&n).is_some() => {
                downstream.insert(n);
                rows[sub_of(&n).unwrap()].downstream.insert(n);
            }
            _ => downstream_unknown += 1,
        }
    }

    // Data types in the signatures of the interface declarations, and how downstream code
    // takes them apart.
    let is_lean_type = |n: &NameId| {
        defining.get(n).is_some_and(|&(m, i)| {
            sub_of_module[m as usize].is_some() && consts[i as usize].kind == kind::INDUCT
        })
    };
    for row in rows.iter_mut() {
        let iface: FxHashSet<NameId> = row
            .used_ir
            .iter()
            .chain(&row.used_value)
            .chain(&row.downstream)
            .copied()
            .collect();
        for n in iface {
            let (_, i) = defining[&n];
            let mut used = FxHashSet::default();
            used_constants(t, ExprId(consts[i as usize].ty), &mut used);
            row.types
                .extend(used.into_iter().filter(|u| is_lean_type(u)));
        }
    }
    let mut local = t.local();
    let mut access: FxHashMap<NameId, (bool, bool)> = FxHashMap::default();
    let all_types: FxHashSet<NameId> = rows.iter().flat_map(|r| r.types.iter().copied()).collect();
    for ty in &all_types {
        let (_, i) = defining[ty];
        let Ok(ConstantInfo::Induct {
            ctors, num_params, ..
        }) = db.constant(i)
        else {
            continue;
        };
        let mut pattern = ["casesOn", "rec", "recOn", "brecOn"].iter().any(|s| {
            let n = local.mk_name_str(*ty, s);
            !n.is_local() && downstream.contains(&n)
        });
        pattern |= ctors.iter().any(|c| downstream.contains(c));
        // Fields: the binder names of the only constructor, after the parameters.
        let mut field = false;
        if ctors.len() == 1
            && let Some(&(_, ci)) = defining.get(&ctors[0])
        {
            let mut e = ExprId(consts[ci as usize].ty);
            let mut k = 0u64;
            while let ExprView::Pi(b, _, body, _) = t.expr_view(e) {
                if k >= num_params {
                    let f = local.mk_name_str(*ty, &comps(t, b).join("."));
                    if !f.is_local() && downstream.contains(&f) {
                        field = true;
                    }
                }
                k += 1;
                e = body;
            }
        }
        access.insert(*ty, (field, pattern));
    }

    // Extension tables: the environment extensions each subsystem's modules hold entries of.
    let mut ext_entries: FxHashMap<NameId, (usize, u64)> = FxHashMap::default();
    for m in 0..nmods as u32 {
        if sub_of_module[m as usize].is_none() {
            continue;
        }
        for a in db.ext_arrays(m) {
            let e = ext_entries.entry(db.ext_name(a.ext)).or_insert((0, 0));
            e.0 += 1;
            e.1 += u64::from(a.count);
        }
    }

    // Extension points: tables of registered Lean code. Builtin registrations are declarations
    // `f._regBuiltin.f_N` (declaration ranges and docstrings aside), grouped by the table their
    // value names (a `KeyedDeclsAttribute`) or else the registering function; tables are the
    // globals whose type is an extension or attribute type.
    let head = |e: ExprId| -> Option<NameId> {
        let mut e = e;
        loop {
            match t.expr_view(e) {
                ExprView::App(f, _) => e = f,
                ExprView::Const(c, _) => return Some(c),
                _ => return None,
            }
        }
    };
    let table_types: Vec<(NameId, &str)> = [
        "Lean.KeyedDeclsAttribute",
        "Lean.EnvExtension",
        "Lean.PersistentEnvExtension",
        "Lean.SimplePersistentEnvExtension",
        "Lean.ScopedEnvExtension",
        "Lean.MapDeclarationExtension",
        "Lean.TagDeclarationExtension",
        "Lean.ParametricAttribute",
        "Lean.EnumAttributes",
        "Lean.TagAttribute",
        "Lean.LabelExtension",
        "Lean.SimpleScopedEnvExtension",
        "Lean.Meta.SimpExtension",
        "Lean.Meta.SimprocExtension",
        "IO.Ref",
        "ST.Ref",
    ]
    .iter()
    .filter_map(|s| db.name_id(s).map(|n| (n, *s)))
    .collect();
    let kda = db.name_id("Lean.KeyedDeclsAttribute");
    let mut tables_per_sub: Vec<FxHashMap<&str, usize>> = (0..SUBSYSTEMS.len())
        .map(|_| FxHashMap::default())
        .collect();
    let mut builtin: FxHashMap<String, (Option<usize>, FxHashMap<usize, usize>)> =
        FxHashMap::default();
    for (n, &(m, i)) in &defining {
        let Some(s) = sub_of_module[m as usize] else {
            continue;
        };
        let c = &consts[i as usize];
        if let Some(h) = head(ExprId(c.ty))
            && let Some((_, label)) = table_types.iter().find(|(tn, _)| *tn == h)
            && c.kind == kind::OPAQUE
        {
            *tables_per_sub[s].entry(label).or_default() += 1;
        }
        let cs = comps(t, *n);
        if cs.iter().any(|x| x == "_regBuiltin")
            && !cs
                .last()
                .is_some_and(|l| l.contains("declRange") || l.contains("docString"))
            && let Ok(ci) = db.constant(i)
            && let Some(v) = ci.value()
        {
            let mut used = FxHashSet::default();
            used_constants(t, *v, &mut used);
            let table = used.iter().find(|u| {
                defining.get(u).is_some_and(|&(_, j)| {
                    head(ExprId(consts[j as usize].ty)) == kda && kda.is_some()
                })
            });
            let key = match table {
                Some(tb) => *tb,
                None => match used
                    .iter()
                    .filter(|u| {
                        comps(t, **u)
                            .last()
                            .is_some_and(|l| l.contains("Builtin") || l.contains("builtin"))
                    })
                    .min_by_key(|u| comps(t, **u).join("."))
                {
                    Some(r) => *r,
                    None => continue,
                },
            };
            let e = builtin
                .entry(comps(t, key).join("."))
                .or_insert((sub_of(&key), FxHashMap::default()));
            *e.1.entry(s).or_default() += 1;
        }
    }

    // The report.
    let total: usize = rows.iter().map(|r| r.decls).sum();
    let total_compiled: usize = rows.iter().map(|r| r.compiled).sum();
    let mut md = String::new();
    let _ = writeln!(
        md,
        "# Interfaces of Lean's implementation, per planned subsystem\n"
    );
    let _ = writeln!(
        md,
        "Generated by `cargo xtask interfaces` from Lean v4.36.0's .olean files (declaration types, values and proofs) and compiled IR, with `porting/downstream-api.json` (Mathlib and the libraries it builds with). Lean's implementation: {total} declarations in {} modules ({total_compiled} with compiled code). Downstream names not found here: {downstream_unknown}.\n",
        sub_of_module.iter().filter(|s| s.is_some()).count()
    );
    let _ = writeln!(
        md,
        "Columns: **decls** declared in the subsystem; **used inside** = used from other subsystems of Lean's implementation (**ir** called by their compiled code, **val** mentioned in their declaration types, values or proofs, **any** either); **∩ down** = of those, also used downstream; **down only** = used downstream but by no other subsystem; **types** = Lean data types in the signatures of the used-inside and down-only declarations, **field** / **pattern** = of those, how many downstream code reads by projection or takes apart by constructor/`casesOn`/recursor.\n"
    );
    let _ = writeln!(
        md,
        "| subsystem | decls | compiled | used inside: ir | val | any | ∩ down | down only | types | field | pattern |"
    );
    let _ = writeln!(
        md,
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|"
    );
    let mut sums = [0usize; 10];
    for (s, r) in rows.iter().enumerate() {
        let any: FxHashSet<NameId> = r.used_ir.union(&r.used_value).copied().collect();
        let both = any.intersection(&r.downstream).count();
        let down_only = r.downstream.difference(&any).count();
        let field = r
            .types
            .iter()
            .filter(|t| access.get(t).is_some_and(|a| a.0))
            .count();
        let pattern = r
            .types
            .iter()
            .filter(|t| access.get(t).is_some_and(|a| a.1))
            .count();
        let vals = [
            r.decls,
            r.compiled,
            r.used_ir.len(),
            r.used_value.len(),
            any.len(),
            both,
            down_only,
            r.types.len(),
            field,
            pattern,
        ];
        for (k, v) in vals.iter().enumerate() {
            sums[k] += v;
        }
        let _ = writeln!(
            md,
            "| {} | {} |",
            SUBSYSTEMS[s],
            vals.iter()
                .map(|v| v.to_string())
                .collect::<Vec<_>>()
                .join(" | ")
        );
    }
    let _ = writeln!(
        md,
        "| **total** | {} |\n",
        sums.iter()
            .map(|v| v.to_string())
            .collect::<Vec<_>>()
            .join(" | ")
    );
    let _ = writeln!(
        md,
        "(Types are counted per subsystem whose interface mentions them, so the total column double-counts shared types such as `Expr`.)\n"
    );

    // Most-used interface types.
    let mut type_users: Vec<(usize, String, bool, bool)> = all_types
        .iter()
        .map(|ty| {
            let n = rows.iter().filter(|r| r.types.contains(ty)).count();
            let a = access.get(ty).copied().unwrap_or((false, false));
            (n, comps(t, *ty).join("."), a.0, a.1)
        })
        .collect();
    type_users.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
    let distinct_field = type_users.iter().filter(|x| x.2).count();
    let distinct_pattern = type_users.iter().filter(|x| x.3).count();
    let _ = writeln!(
        md,
        "Distinct interface data types: {} ({} read by field downstream, {} taken apart by pattern downstream). The 40 shared by the most subsystems:\n",
        type_users.len(),
        distinct_field,
        distinct_pattern
    );
    let _ = writeln!(
        md,
        "| type | subsystems | downstream field | downstream pattern |"
    );
    let _ = writeln!(md, "|---|---:|---|---|");
    for (n, name, f, p) in type_users.iter().take(40) {
        let _ = writeln!(
            md,
            "| `{name}` | {n} | {} | {} |",
            if *f { "yes" } else { "" },
            if *p { "yes" } else { "" }
        );
    }

    // Extension tables.
    let mut exts: Vec<(String, usize, u64)> = ext_entries
        .iter()
        .map(|(n, &(mods, count))| (comps(t, *n).join("."), mods, count))
        .collect();
    exts.sort_by(|a, b| b.2.cmp(&a.2).then_with(|| a.0.cmp(&b.0)));
    let _ = writeln!(
        md,
        "\n## Environment extensions with entries in Lean's own modules\n\n{} extensions hold entries in Lean's modules. Builtin registrations (`builtin_*` attributes, `builtin_initialize`) live in IO refs, not in these entries; see the extension-point table in the summary.\n",
        exts.len()
    );
    let _ = writeln!(md, "| extension | modules | entries |");
    let _ = writeln!(md, "|---|---:|---:|");
    for (name, mods, count) in &exts {
        let _ = writeln!(md, "| `{name}` | {mods} | {count} |");
    }

    let mut bl: Vec<(String, Option<usize>, usize, String)> = builtin
        .iter()
        .map(|(name, (def, by))| {
            let total: usize = by.values().sum();
            let mut v: Vec<(usize, usize)> = by.iter().map(|(s, c)| (*s, *c)).collect();
            v.sort_by(|a, b| b.1.cmp(&a.1));
            let by = v
                .iter()
                .map(|(s, c)| format!("{} {c}", SUBSYSTEMS[*s]))
                .collect::<Vec<_>>()
                .join(", ");
            (name.clone(), *def, total, by)
        })
        .collect();
    bl.sort_by(|a, b| b.2.cmp(&a.2).then_with(|| a.0.cmp(&b.0)));
    let builtin_total: usize = bl.iter().map(|x| x.2).sum();
    let _ = writeln!(
        md,
        "\n## Extension points: builtin registrations\n\n{builtin_total} builtin registrations (`_regBuiltin` declarations: builtin elaborators, macros, tactics, delaborators, parsers, simprocs, attributes, ...) into {} tables or registering functions. User (non-builtin) registrations are extension entries of downstream modules (counted by `downstream-api` on a Mathlib build, not here).\n",
        bl.len()
    );
    let _ = writeln!(
        md,
        "| table or registrar | defined in | builtin registrations | registered by |"
    );
    let _ = writeln!(md, "|---|---|---:|---|");
    for (name, def, total, by) in &bl {
        let _ = writeln!(
            md,
            "| `{name}` | {} | {total} | {by} |",
            def.map_or("Init/Std", |s| SUBSYSTEMS[s])
        );
    }
    let _ = writeln!(
        md,
        "\n## Tables (extension and attribute globals) defined per subsystem\n"
    );
    let _ = writeln!(md, "| subsystem | tables |");
    let _ = writeln!(md, "|---|---|");
    for (s, m) in tables_per_sub.iter().enumerate() {
        let mut v: Vec<(&&str, &usize)> = m.iter().collect();
        v.sort_by(|a, b| b.1.cmp(a.1));
        let total: usize = m.values().sum();
        let _ = writeln!(
            md,
            "| {} | {total}: {} |",
            SUBSYSTEMS[s],
            v.iter()
                .map(|(k, c)| format!("{} {c}", k.trim_start_matches("Lean.")))
                .collect::<Vec<_>>()
                .join(", ")
        );
    }

    if let Some(parent) = out.parent() {
        std::fs::create_dir_all(parent).map_err(|e| e.to_string())?;
    }
    std::fs::write(&out, &md).map_err(|e| format!("{}: {e}", out.display()))?;
    print!("{md}");
    Ok(())
}
