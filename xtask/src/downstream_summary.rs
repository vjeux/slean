//! `cargo xtask downstream-summary`: porting/downstream-api.json (the Lean and Lake declarations
//! downstream libraries use) counted by area, data vs function, and how they are referenced
//! (only in values vs from compiled code), plus the most referenced declarations.

use crate::util;
use serde_json::Value;
use slean_olean::closure::SearchPath;
use slean_olean::decode::ConstantInfo;
use slean_term::{ExprId, ExprView, Frozen, Terms};
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

pub const USAGE: &str = "  downstream-summary
      porting/downstream-api.json's declarations by area, data (types, constructors, recursors,
      projections) vs functions, and value-only vs compiled references; the 30 most referenced.
      Kinds come from Lean v4.36.0's .olean files ($LEAN_SYSROOT, else elan's toolchain).
      `cargo xtask porting` puts both tables in PORTING.md's downstream section.
";

fn area(m: &str) -> &'static str {
    let p = |s: &str| m == s || m.starts_with(&format!("{s}."));
    let any = |ss: &[&str]| ss.iter().any(|s| p(s));
    if p("Lake") {
        "Lake"
    } else if any(&["Lean.Server", "Lean.Widget"]) {
        "Server/Widget"
    } else if p("Lean.PrettyPrinter") {
        "PrettyPrinter/delab"
    } else if any(&[
        "Lean.Parser",
        "Lean.Elab.Quotation",
        "Lean.Syntax",
        "Init.Meta",
        "Lean.Elab.Syntax",
        "Lean.Elab.Notation",
        "Lean.Elab.Macro",
        "Lean.Elab.MacroArgUtil",
        "Lean.Elab.AuxDef",
    ]) {
        "Parser/syntax/quotation"
    } else if any(&[
        "Lean.Meta.Tactic.Simp",
        "Lean.Elab.Tactic.Simp",
        "Lean.Elab.Tactic.Simproc",
    ]) {
        "Simp (incl. simprocs)"
    } else if p("Lean.Elab.Tactic") {
        "Elab.Tactic"
    } else if any(&[
        "Lean.Elab.Command",
        "Lean.Elab.Declaration",
        "Lean.Elab.DeclModifiers",
        "Lean.Elab.DeclUtil",
        "Lean.Elab.MutualDef",
        "Lean.Elab.Inductive",
        "Lean.Elab.Structure",
        "Lean.Elab.Frontend",
        "Lean.Elab.Import",
        "Lean.Elab.InfoTree",
    ]) {
        "Elab.Command"
    } else if p("Lean.Elab") {
        "Elab.Term"
    } else if any(&[
        "Lean.Meta.ExprDefEq",
        "Lean.Meta.WHNF",
        "Lean.Meta.InferType",
        "Lean.Meta.LevelDefEq",
        "Lean.Meta.Check",
        "Lean.Meta.GetUnfoldableConst",
    ]) {
        "Meta: unifier/whnf/inferType"
    } else if any(&[
        "Lean.Meta.Basic",
        "Lean.MetavarContext",
        "Lean.Meta.Closure",
        "Lean.Meta.AppBuilder",
        "Lean.LocalContext",
    ]) {
        "Meta: mvars/telescopes/MetaM"
    } else if any(&["Lean.Meta.SynthInstance", "Lean.Meta.Instances"]) {
        "Meta: type classes"
    } else if p("Lean.Meta.DiscrTree") {
        "Meta: DiscrTree"
    } else if any(&["Lean.Meta.Match", "Lean.Meta.CasesOn"]) {
        "Meta: Match"
    } else if p("Lean.Meta.Tactic") {
        "Meta: tactic API"
    } else if p("Lean.Meta") {
        "Meta: other"
    } else if any(&[
        "Lean.Environment",
        "Lean.Declaration",
        "Lean.EnvExtension",
        "Lean.ScopedEnvExtension",
        "Lean.Attributes",
        "Lean.ReducibilityAttrs",
        "Lean.Structure",
        "Lean.ProjFns",
        "Lean.Class",
        "Lean.AuxRecursor",
        "Lean.Modifiers",
        "Lean.Compiler",
        "Lean.ResolveName",
        "Lean.Namespace",
        "Lean.AddDecl",
    ]) {
        "Environment/ConstantInfo/extensions/attributes"
    } else if any(&[
        "Lean.CoreM",
        "Lean.Data.Options",
        "Lean.Log",
        "Lean.Message",
        "Lean.Exception",
        "Lean.Util.Trace",
        "Init.Data.Format",
        "Lean.Data.Format",
        "Lean.MonadEnv",
        "Lean.InternalExceptionId",
    ]) {
        "CoreM/options/logging/MessageData/Format"
    } else if any(&[
        "Lean.Expr",
        "Lean.Level",
        "Init.Prelude",
        "Lean.Data.Name",
        "Lean.Util",
        "Lean.Data",
    ]) {
        "core data (Expr/Name/Level/Syntax/...)"
    } else {
        "other"
    }
}

/// A definition whose body under its binders is a structure projection.
fn is_projection(t: &Frozen, mut e: ExprId) -> bool {
    while let ExprView::Lam(_, _, body, _) = t.expr_view(e) {
        e = body;
    }
    matches!(t.expr_view(e), ExprView::Proj(..))
}

fn sum(v: &Value) -> u64 {
    v.as_object()
        .map_or(0, |o| o.values().filter_map(Value::as_u64).sum())
}

/// Lean v4.36.0's toolchain, whose .olean files give the declarations' kinds: `$LEAN_SYSROOT`, else
/// elan's copy.
pub fn reference_sysroot() -> Result<PathBuf, String> {
    if let Some(p) = std::env::var_os("LEAN_SYSROOT") {
        return Ok(PathBuf::from(p));
    }
    let home = std::env::var_os("HOME").ok_or("set LEAN_SYSROOT")?;
    let p = PathBuf::from(home).join(".elan/toolchains/leanprover--lean4---v4.36.0");
    if p.join("lib").join("lean").is_dir() {
        Ok(p)
    } else {
        Err(format!(
            "Lean v4.36.0 not found at {} (set LEAN_SYSROOT)",
            p.display()
        ))
    }
}

pub fn run(_args: impl Iterator<Item = String>) -> Result<(), String> {
    let (areas, top) = tables(&reference_sysroot()?)?;
    print!("{areas}\n{top}");
    Ok(())
}

/// The two tables, as markdown: porting/downstream-api.json's declarations by area, and the 30
/// most referenced (PORTING.md's downstream section includes both).
pub fn tables(sysroot: &Path) -> Result<(String, String), String> {
    let path = util::repo_root().join("porting/downstream-api.json");
    let text = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let json: Value = serde_json::from_str(&text).map_err(|e| e.to_string())?;
    let decls = json["declarations"].as_array().ok_or("no declarations")?;
    let search = SearchPath::new(vec![sysroot.join("lib").join("lean")]);
    let mods = [vec!["Lean".to_string()], vec!["Lake".to_string()]];
    let env = slean_olean::export::load(&search, &mods).map_err(|e| e.to_string())?;
    let t = &env.store;
    let mut kind: rustc_hash::FxHashMap<String, &'static str> = Default::default();
    for (n, ci) in &env.constants {
        let k = match ci {
            ConstantInfo::Induct { .. } | ConstantInfo::Ctor { .. } | ConstantInfo::Rec { .. } => {
                "data"
            }
            ConstantInfo::Defn { value, .. } if is_projection(t, *value) => "data",
            ConstantInfo::Thm { .. } => "theorem",
            _ => "function",
        };
        kind.insert(t.name_to_string(*n), k);
    }
    // area -> [data, function, theorem, unknown, value-only, compiled]
    let mut rows: BTreeMap<&str, [u64; 6]> = BTreeMap::new();
    let mut top: Vec<(u64, u64, u64, String)> = Vec::new();
    for d in decls {
        let name = d["name"].as_str().unwrap_or("");
        let module = d["module"].as_str().unwrap_or("");
        let r = rows.entry(area(module)).or_default();
        match kind.get(name).copied() {
            Some("data") => r[0] += 1,
            Some("function") => r[1] += 1,
            Some("theorem") => r[2] += 1,
            _ => r[3] += 1,
        }
        let (ir, val) = (sum(&d["ir_refs"]), sum(&d["value_refs"]));
        if ir == 0 {
            r[4] += 1
        } else {
            r[5] += 1
        }
        // Downstream declarations referencing it: per library the larger of its value and IR counts
        // (a lower bound of their union), summed over the libraries.
        let libs: std::collections::BTreeSet<&String> = d["ir_refs"]
            .as_object()
            .into_iter()
            .chain(d["value_refs"].as_object())
            .flat_map(|o| o.keys())
            .collect();
        let modules: u64 = libs
            .iter()
            .map(|l| {
                d["ir_refs"][l.as_str()]
                    .as_u64()
                    .unwrap_or(0)
                    .max(d["value_refs"][l.as_str()].as_u64().unwrap_or(0))
            })
            .sum();
        top.push((modules, ir, val, name.to_string()));
    }
    let mut areas = String::new();
    let _ = writeln!(
        areas,
        "| area | decls | data | functions | theorems | not found | value refs only | IR refs |"
    );
    let _ = writeln!(areas, "|---|--:|--:|--:|--:|--:|--:|--:|");
    let mut tot = [0u64; 6];
    for (a, r) in &rows {
        let n = r[0] + r[1] + r[2] + r[3];
        let _ = writeln!(
            areas,
            "| {a} | {n} | {} | {} | {} | {} | {} | {} |",
            r[0], r[1], r[2], r[3], r[4], r[5]
        );
        for i in 0..6 {
            tot[i] += r[i];
        }
    }
    let n = tot[0] + tot[1] + tot[2] + tot[3];
    let _ = writeln!(
        areas,
        "| total | {n} | {} | {} | {} | {} | {} | {} |",
        tot[0], tot[1], tot[2], tot[3], tot[4], tot[5]
    );
    top.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.3.cmp(&b.3)));
    let mut most = String::new();
    let _ = writeln!(
        most,
        "| # | declaration | downstream declarations | IR refs | value refs |"
    );
    let _ = writeln!(most, "|--:|---|--:|--:|--:|");
    for (i, (m, ir, val, name)) in top.iter().take(30).enumerate() {
        let _ = writeln!(most, "| {} | `{name}` | {m} | {ir} | {val} |", i + 1);
    }
    Ok((areas, most))
}
