//! The registration attributes of spec 002 FR19 for the generated constants: a declaration's
//! keyed attribute, parser, doc string and declaration ranges, read from its `_regBuiltin` init
//! entries' IR in the original (`fr19_module`) and written as the attribute block the constant's
//! function carries (`fr19_attribute`), for `grammar-gen`.

use slean_ir::name::{Comp, Name};
use slean_ir::types::{Arg, Decl, Expr, FnBody, Instr, LitVal, Nat, Terminal};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::PathBuf;

/// A value of a closed term, as far as keys need.
#[derive(Clone, Debug, PartialEq)]
enum V {
    Nat(u64),
    Str(String),
    Name(Vec<Comp>),
    Ctor(String, Vec<V>),
    Array(Vec<V>),
    Erased,
}

/// Evaluates the IR's closed terms (parameterless declarations) of one module.
struct Eval<'a> {
    decls: &'a HashMap<Name, &'a Decl>,
    memo: HashMap<Name, Result<V, String>>,
}

impl<'a> Eval<'a> {
    fn closed(&mut self, n: &Name) -> Result<V, String> {
        if let Some(v) = self.memo.get(n) {
            return v.clone();
        }
        let r = match self.decls.get(n) {
            Some(Decl::Fdecl { params, body, .. }) if params.is_empty() => self.body(body, &[]),
            Some(_) => Err(format!("{n} is not a closed term")),
            None => Err(format!("{n} is not in the module's IR")),
        };
        self.memo.insert(n.clone(), r.clone());
        r
    }

    /// Runs a straight-line body; `stop_at` names callees whose call ends the run (`Err` carries
    /// nothing then: the caller reads the call's arguments instead).
    fn body(&mut self, b: &FnBody, _stop_at: &[&str]) -> Result<V, String> {
        let mut env: HashMap<u32, V> = HashMap::new();
        for i in &b.instrs {
            match i {
                Instr::Vdecl(x, _, e) => {
                    let v = self.expr(e, &env)?;
                    env.insert(*x, v);
                }
                Instr::Inc { .. } | Instr::Dec { .. } => {}
                other => return Err(format!("unsupported instruction {other:?}")),
            }
        }
        match &b.term {
            Terminal::Ret(Arg::Var(x)) => env.get(x).cloned().ok_or("unbound result".into()),
            other => Err(format!("unsupported terminal {other:?}")),
        }
    }

    fn arg(&self, a: &Arg, env: &HashMap<u32, V>) -> Result<V, String> {
        match a {
            Arg::Var(x) => env.get(x).cloned().ok_or_else(|| format!("unbound x_{x}")),
            Arg::Erased => Ok(V::Erased),
        }
    }

    fn expr(&mut self, e: &Expr, env: &HashMap<u32, V>) -> Result<V, String> {
        let args = |s: &mut Self, xs: &[Arg]| -> Result<Vec<V>, String> {
            xs.iter().map(|a| s.arg(a, env)).collect()
        };
        Ok(match e {
            Expr::Lit(LitVal::Num(Nat::Small(n)), _) => V::Nat(*n),
            Expr::Lit(LitVal::Str(s), _) => V::Str(s.clone()),
            Expr::Lit(other, _) => return Err(format!("unsupported literal {other:?}")),
            Expr::Box(_, x) | Expr::Unbox(x) => env
                .get(x)
                .cloned()
                .ok_or_else(|| format!("unbound x_{x}"))?,
            Expr::Ctor(info, xs) => {
                let c = info.name.to_string();
                if c == "Lean.Name.anonymous._impl" || c == "Lean.Name.anonymous" {
                    V::Name(Vec::new())
                } else {
                    V::Ctor(c, args(self, xs)?)
                }
            }
            Expr::Fap(f, xs) => {
                let vs = args(self, xs)?;
                let f = f.to_string();
                if let Some(k) = f.strip_prefix("Lean.Name.mkStr")
                    && k.parse::<u32>().is_ok()
                {
                    let mut comps = Vec::new();
                    for v in vs {
                        match v {
                            V::Str(s) => comps.push(Comp::Str(s.into())),
                            other => return Err(format!("{f}: a component {other:?}")),
                        }
                    }
                    return Ok(V::Name(comps));
                }
                match (f.as_str(), vs.as_slice()) {
                    ("Lean.Name.str._override" | "Lean.Name.mkStr", [V::Name(p), V::Str(s)]) => {
                        let mut p = p.clone();
                        p.push(Comp::Str(s.as_str().into()));
                        V::Name(p)
                    }
                    ("Lean.Name.num._override" | "Lean.Name.mkNum", [V::Name(p), V::Nat(n)]) => {
                        let mut p = p.clone();
                        p.push(Comp::Num(*n));
                        V::Name(p)
                    }
                    ("Array.mkEmpty" | "Array.emptyWithCapacity", _) => V::Array(Vec::new()),
                    ("Array.push", [_, V::Array(a), v]) => {
                        let mut a = a.clone();
                        a.push(v.clone());
                        V::Array(a)
                    }
                    (_, []) => self.closed(&Name::printed(&f))?,
                    _ => return Err(format!("unsupported call {f}")),
                }
            }
            other => return Err(format!("unsupported expression {other:?}")),
        })
    }
}

/// A name as the registry's attributes write it: components joined by `.` (spec 002 FR19's
/// runtime parser reads a numeric component as `Name.num`).
fn dotted(comps: &[Comp]) -> Result<String, String> {
    let mut parts = Vec::new();
    for c in comps {
        match c {
            Comp::Str(s) => {
                if s.contains('.') || s.contains(' ') || (!s.is_empty() && s.parse::<u64>().is_ok())
                {
                    return Err(format!("name component `{s}` has no dotted form"));
                }
                parts.push(s.to_string());
            }
            Comp::Num(n) => parts.push(n.to_string()),
            Comp::Long(n) => parts.push(n.to_string()),
        }
    }
    Ok(parts.join("."))
}

// ----- spec 002 FR19: keyed attributes, doc strings and declaration ranges -----

/// A position of a declaration range as the attributes write it: line, column, UTF-16 column.
type Pos = (u64, u64, u64);

/// A declaration's registrations (spec 002 FR19), read from its `_regBuiltin` entries' IR.
#[derive(Default, Debug)]
pub(crate) struct Fr19 {
    decl: String,
    /// `KeyedDeclsAttribute.addBuiltin attr key decl v`: the attribute and the key.
    keyed: Option<Result<(&'static str, String, Option<String>), String>>,
    /// `addBuiltinParser cat decl leading p prio`: the category, whether leading, the priority.
    pub(crate) parser: Option<Result<(String, bool, u64), String>>,
    /// `addBuiltinDocString decl doc`.
    pub(crate) doc: Option<Result<String, String>>,
    /// `addBuiltinDeclarationRanges decl ranges`: the range and the selection range.
    range: Option<Result<((Pos, Pos), (Pos, Pos)), String>>,
}

/// The keyed attributes' tables (lean-obj's `BuiltinTable`) and the attributes adding to them.
const KEYED: &[(&str, &str)] = &[
    ("Lean.Elab.Term.termElabAttribute", "builtin_term_elab"),
    ("Lean.Elab.Tactic.tacticElabAttribute", "builtin_tactic"),
    (
        "Lean.Elab.Command.commandElabAttribute",
        "builtin_command_elab",
    ),
    ("Lean.Elab.macroAttribute", "builtin_macro"),
    (
        "Lean.Elab.Tactic.Grind.grindTacElabAttribute",
        "builtin_grind_tactic",
    ),
    (
        "Lean.Elab.Tactic.Grind.symSimprocElabAttribute",
        "builtin_sym_simproc",
    ),
    (
        "Lean.Elab.Tactic.Grind.symDSimprocElabAttribute",
        "builtin_sym_dsimproc",
    ),
    (
        "Lean.Elab.Tactic.Grind.symDischargerElabAttribute",
        "builtin_sym_discharger",
    ),
    ("Lean.PrettyPrinter.formatterAttribute", "builtin_formatter"),
    (
        "Lean.PrettyPrinter.parenthesizerAttribute",
        "builtin_parenthesizer",
    ),
    (
        "Lean.PrettyPrinter.categoryParenthesizerAttribute",
        "builtin_category_parenthesizer",
    ),
    (
        "Lean.PrettyPrinter.Delaborator.delabAttribute",
        "builtin_delab",
    ),
    (
        "Lean.Elab.Term.Quotation.precheckAttribute",
        "builtin_quot_precheck",
    ),
    ("Lean.Elab.Do.doElemElabAttribute", "builtin_do_elem_elab"),
    (
        "Lean.Elab.Do.controlInfoElemAttribute",
        "builtin_do_elem_control_info",
    ),
    (
        "Lean.Elab.Command.inductiveElabAttr",
        "builtin_inductive_elab",
    ),
    (
        "Lean.Elab.Tactic.Try.tryTacticElabAttribute",
        "builtin_try_tactic",
    ),
];

/// An argument of a registration call: the global it reads (an attribute, a parser) when it reads
/// one, and its value.
type CallArg = (Option<String>, Result<V, String>);

/// The registration call an entry's body returns: its callee and its arguments.
fn fr19_call(ev: &mut Eval<'_>, body: &FnBody) -> Option<(String, Vec<CallArg>)> {
    let mut defs: HashMap<u32, &Expr> = HashMap::new();
    let mut env: HashMap<u32, V> = HashMap::new();
    for i in &body.instrs {
        if let Instr::Vdecl(x, _, e) = i {
            defs.insert(*x, e);
            if let Ok(v) = ev.expr(e, &env) {
                env.insert(*x, v);
            }
        }
    }
    let Terminal::Ret(Arg::Var(r)) = &body.term else {
        return None;
    };
    let Some(Expr::Fap(f, xs)) = defs.get(r) else {
        return None;
    };
    let args = xs
        .iter()
        .map(|a| match a {
            Arg::Var(x) => {
                let global = match defs.get(x) {
                    Some(Expr::Fap(g, ys)) if ys.is_empty() => Some(g.to_string()),
                    // A closure built in the body itself, with no fixed arguments.
                    Some(Expr::Pap(f, ys)) if ys.is_empty() => Some(format!("pap {f}")),
                    _ => None,
                };
                let v = env
                    .get(x)
                    .cloned()
                    .ok_or_else(|| format!("x_{x} has no closed value"));
                (global, v)
            }
            Arg::Erased => (None, Ok(V::Erased)),
        })
        .collect();
    Some((f.to_string(), args))
}

fn fr19_pos(v: &V) -> Result<(u64, u64), String> {
    match v {
        V::Ctor(c, f) if c == "Lean.Position.mk" => match f.as_slice() {
            [V::Nat(l), V::Nat(c)] => Ok((*l, *c)),
            _ => Err(format!("a position {f:?}")),
        },
        _ => Err(format!("a position {v:?}")),
    }
}

fn fr19_range(v: &V) -> Result<(Pos, Pos), String> {
    match v {
        V::Ctor(c, f) if c == "Lean.DeclarationRange.mk" => match f.as_slice() {
            [p, V::Nat(u0), e, V::Nat(u1)] => {
                let (l0, c0) = fr19_pos(p)?;
                let (l1, c1) = fr19_pos(e)?;
                Ok(((l0, c0, *u0), (l1, c1, *u1)))
            }
            _ => Err(format!("a range {f:?}")),
        },
        _ => Err(format!("a range {v:?}")),
    }
}

/// `DeclarationRanges.mk range selectionRange`.
fn fr19_ranges(v: &V) -> Result<((Pos, Pos), (Pos, Pos)), String> {
    match v {
        V::Ctor(c, f) if c == "Lean.DeclarationRanges.mk" => match f.as_slice() {
            [r, s] => Ok((fr19_range(r)?, fr19_range(s)?)),
            _ => Err(format!("ranges {f:?}")),
        },
        _ => Err(format!("ranges {v:?}")),
    }
}

/// A position as the attributes write it: `line:col`, or `line:col:utf16col` when they differ.
fn fr19_pos_text(p: &Pos) -> String {
    if p.1 == p.2 {
        format!("{}:{}", p.0, p.1)
    } else {
        format!("{}:{}:{}", p.0, p.1, p.2)
    }
}

fn fr19_range_text(r: &(Pos, Pos)) -> String {
    format!("{}-{}", fr19_pos_text(&r.0), fr19_pos_text(&r.1))
}

/// A doc string as the macros read it (each `///` line without its first space, joined by
/// newlines): a line ending in whitespace as `#[doc = "…"]`, which formatting keeps byte for byte.
fn fr19_doc_lines(doc: &str, indent: &str) -> String {
    let mut s = String::new();
    for l in doc.split('\n') {
        if l.is_empty() {
            s.push_str(&format!("{indent}///\n"));
        } else if l.ends_with(char::is_whitespace) || l.contains('\r') {
            s.push_str(&format!("{indent}#[doc = {:?}]\n", format!(" {l}")));
        } else {
            s.push_str(&format!("{indent}/// {l}\n"));
        }
    }
    s
}

/// The doc lines and attribute for `d`: the keyed attribute with its key, or `builtin_doc` for a
/// declaration whose only registrations are its doc string and ranges; `lean_src`'s line is the
/// range's first, else `fallback_line`.
pub(crate) fn fr19_attribute(
    d: &Fr19,
    src_rel: &str,
    fallback_line: usize,
    indent: &str,
) -> Result<String, String> {
    let range = match &d.range {
        Some(Ok(r)) => Some(r),
        Some(Err(e)) => return Err(format!("ranges: {e}")),
        None => None,
    };
    let doc = match &d.doc {
        Some(Ok(s)) => Some(s),
        Some(Err(e)) => return Err(format!("doc string: {e}")),
        None => None,
    };
    // One attribute per Declare step (its macro, leading fields and ordinal), in ordinal order:
    // the first keyed or parser registration is ordinal 0, the others carry theirs.
    let mut heads: Vec<(&str, Vec<String>, u32)> = Vec::new();
    match (&d.keyed, &d.parser) {
        (Some(_), Some(_)) => return Err("a keyed and a parser registration".into()),
        (Some(Err(e)), _) => return Err(format!("keyed registration: {e}")),
        (_, Some(Err(e))) => return Err(format!("parser registration: {e}")),
        (Some(Ok((a, k, of))), None) => {
            let mut f = vec![format!("{k:?}")];
            if let Some(v) = of {
                f.push(format!("value = {v:?}"));
            }
            heads.push((a, f, 0))
        }
        (None, Some(Ok((cat, leading, prio)))) => {
            let mut f = vec![format!("{cat:?}")];
            if !leading {
                f.push("trailing".into());
            }
            if *prio != 1000 {
                f.push(format!("prio = \"{prio}\""));
            }
            heads.push(("builtin_parser", f, 0));
        }
        (None, None) => {}
    }
    heads.sort_by_key(|h| h.2);
    if heads.is_empty() {
        if doc.is_none() {
            return Err("neither a registration nor a doc string".into());
        }
        heads.push(("builtin_doc", Vec::new(), 0));
    }
    let line = range.map_or(fallback_line as u64, |r| (r.0).0.0);
    let mut s = String::new();
    if let Some(doc) = doc {
        s.push_str(&fr19_doc_lines(doc, indent));
    }
    for (i, (attr, leading, ord)) in heads.iter().enumerate() {
        let mut fields = leading.clone();
        fields.push(format!("decl = {:?}", d.decl));
        fields.push(format!("lean_src = \"{src_rel}:{line}\""));
        if *ord > 0 {
            fields.push(format!("ordinal = \"{ord}\""));
        }
        // The doc string and ranges are the declaration's, registered once (by the first).
        if i == 0 {
            if doc.is_some() {
                fields.push("doc".into());
            }
            if let Some(r) = range {
                fields.push(format!("range = \"{}\"", fr19_range_text(&r.0)));
                fields.push(format!("selection = \"{}\"", fr19_range_text(&r.1)));
            }
        }
        s.push_str(&format!("{indent}#[lean_obj::{attr}(\n"));
        for (j, f) in fields.iter().enumerate() {
            let comma = if j + 1 < fields.len() { "," } else { "" };
            s.push_str(&format!("{indent}    {f}{comma}\n"));
        }
        s.push_str(&format!("{indent})]\n"));
    }
    Ok(s)
}

/// What each declaration of `module` registers (spec 002 FR19's keyed attributes, parsers, doc
/// strings and declaration ranges), from all its `_regBuiltin` entries' IR, keyed by the
/// declaration each entry names (printed with Lean's escaping), and the module's source path
/// relative to Lean's `src` (`lake/…` for Lake's).
pub(crate) fn fr19_module(
    search: &[PathBuf],
    module: &str,
) -> Result<(BTreeMap<String, Fr19>, String), String> {
    let ir = crate::abi::calls::module_ir(search, module)?;
    let decls: HashMap<Name, &Decl> = ir.decls.iter().map(|d| (d.name().clone(), d)).collect();
    let mut ev = Eval {
        decls: &decls,
        memo: HashMap::new(),
    };
    let mut out: BTreeMap<String, Fr19> = BTreeMap::new();
    for d in &ir.decls {
        let Decl::Fdecl { name, body, .. } = d else {
            continue;
        };
        if !name.to_string().contains("._regBuiltin.") {
            continue;
        }
        let Some((callee, args)) = fr19_call(&mut ev, body) else {
            continue;
        };
        let val = |i: usize| -> Result<V, String> {
            match args.get(i) {
                Some((_, v)) => v.clone(),
                None => Err(format!("no argument {i}")),
            }
        };
        let decl_of = |i: usize| match val(i) {
            Ok(V::Name(c)) => Some(Name::from_comps(c)),
            _ => None,
        };
        let (decl_arg, kind) = match callee.as_str() {
            "Lean.addBuiltinDocString" => (decl_of(0), 1),
            "Lean.addBuiltinDeclarationRanges" => (decl_of(0), 2),
            "Lean.Parser.addBuiltinLeadingParser" | "Lean.Parser.addBuiltinTrailingParser" => {
                (decl_of(1), 3)
            }
            "Lean.KeyedDeclsAttribute.addBuiltin"
            | "Lean.KeyedDeclsAttribute.addBuiltin._redArg" => {
                let i = args.iter().position(|(g, _)| {
                    g.as_deref()
                        .is_some_and(|g| KEYED.iter().any(|(t, _)| *t == g))
                });
                (i.and_then(|i| decl_of(i + 2)), 4)
            }
            _ => continue,
        };
        let Some(decl) = decl_arg else { continue };
        let decl = decl.to_string();
        let r = out.entry(decl.clone()).or_insert_with(|| Fr19 {
            decl,
            ..Fr19::default()
        });
        match kind {
            1 => {
                r.doc = Some(match val(1) {
                    Ok(V::Str(s)) => Ok(s),
                    Ok(o) => Err(format!("{o:?}")),
                    Err(e) => Err(e),
                })
            }
            2 => r.range = Some(val(1).and_then(|v| fr19_ranges(&v))),
            3 => {
                let leading = callee.ends_with("LeadingParser");
                r.parser = Some(match (val(0), val(3)) {
                    (Ok(V::Name(c)), Ok(V::Nat(p))) => dotted(&c).map(|cat| (cat, leading, p)),
                    other => Err(format!("{other:?}")),
                });
            }
            _ => {
                let i = args
                    .iter()
                    .position(|(g, _)| {
                        g.as_deref()
                            .is_some_and(|g| KEYED.iter().any(|(t, _)| *t == g))
                    })
                    .unwrap_or(0);
                let table = args[i].0.as_deref().unwrap_or("");
                let attr = KEYED.iter().find(|(t, _)| *t == table).map(|(_, a)| *a);
                r.keyed = Some(match (attr, val(i + 1)) {
                    (Some(a), Ok(V::Name(c))) => dotted(&c).map(|k| (a, k, None)),
                    (_, Ok(o)) => Err(format!("a key {o:?}")),
                    (_, Err(e)) => Err(e),
                });
            }
        }
    }
    let src_rel = if module.starts_with("Lake.") || module == "Lake" {
        format!("lake/{}.lean", module.replace('.', "/"))
    } else {
        format!("{}.lean", module.replace('.', "/"))
    };
    Ok((out, src_rel))
}

/// Parses a `D-<version>.tsv` dump (`<decl>\t"<escaped>"`) from `RangeDump.lean`.
fn parse_builtin_doc_tsv(text: &str) -> Result<BTreeMap<String, String>, String> {
    let mut map = BTreeMap::new();
    for (idx, line) in text.lines().enumerate() {
        if line.is_empty() {
            continue;
        }
        let (decl, quoted) = line
            .split_once('\t')
            .ok_or_else(|| format!("line {}: expected <decl><TAB>\"<doc>\"", idx + 1))?;
        let val: String = serde_json::from_str(quoted)
            .map_err(|e| format!("line {} ({decl}): bad JSON string: {e}", idx + 1))?;
        map.insert(decl.to_string(), val);
    }
    Ok(map)
}

/// Mirrors `engines/lean-obj-macros/src/builtin.rs::doc_string`.
fn fn_doc_string(f: &syn::ItemFn) -> Option<String> {
    let lines: Vec<String> = f
        .attrs
        .iter()
        .filter(|a| a.path().is_ident("doc"))
        .filter_map(|a| match &a.meta {
            syn::Meta::NameValue(nv) => match &nv.value {
                syn::Expr::Lit(syn::ExprLit {
                    lit: syn::Lit::Str(s),
                    ..
                }) => {
                    let v = s.value();
                    Some(v.strip_prefix(' ').map(str::to_string).unwrap_or(v))
                }
                _ => None,
            },
            _ => None,
        })
        .collect();
    (!lines.is_empty()).then(|| lines.join("\n"))
}

/// Converts a 1-based line + 0-based UTF-8 char column (`proc_macro2::LineColumn`) to a byte offset.
fn lc_to_byte(src: &str, lc: proc_macro2::LineColumn) -> Option<usize> {
    let mut off = 0usize;
    for (i, line) in src.split_inclusive('\n').enumerate() {
        if i + 1 == lc.line {
            let col_bytes = line
                .char_indices()
                .nth(lc.column)
                .map(|(b, _)| b)
                .unwrap_or(line.len());
            return Some(off + col_bytes);
        }
        off += line.len();
    }
    None
}

struct BuiltinDocSite {
    decl: String,
    doc: String,
    has_doc_end: bool,
    doc_end_byte: usize,
    line: usize,
}

fn collect_builtin_doc_sites(items: &[syn::Item], src: &str, out: &mut Vec<BuiltinDocSite>) {
    for item in items {
        match item {
            syn::Item::Mod(m) => {
                if let Some((_, inner)) = &m.content {
                    collect_builtin_doc_sites(inner, src, out);
                }
            }
            syn::Item::Macro(m) => {
                if let Ok(inner) = syn::parse2::<syn::File>(m.mac.tokens.clone()) {
                    collect_builtin_doc_sites(&inner.items, src, out);
                }
            }
            syn::Item::Fn(f) => {
                let Some(doc) = fn_doc_string(f) else {
                    continue;
                };
                for attr in &f.attrs {
                    let Some(ident) = attr.path().segments.last().map(|s| s.ident.to_string())
                    else {
                        continue;
                    };
                    if !ident.starts_with("builtin_") {
                        continue;
                    }
                    let syn::Meta::List(list) = &attr.meta else {
                        continue;
                    };
                    let tokens: Vec<proc_macro2::TokenTree> =
                        list.tokens.clone().into_iter().collect();
                    let mut decl = None;
                    let mut doc_span = None;
                    let mut has_doc_end = false;
                    let mut i = 0;
                    while i < tokens.len() {
                        if let proc_macro2::TokenTree::Ident(id) = &tokens[i] {
                            let s = id.to_string();
                            if s == "doc"
                                && !matches!(
                                    tokens.get(i + 1),
                                    Some(proc_macro2::TokenTree::Punct(p)) if p.as_char() == '='
                                )
                            {
                                doc_span = Some(id.span());
                            } else if s == "doc_end" {
                                has_doc_end = true;
                            } else if s == "decl"
                                && matches!(
                                    tokens.get(i + 1),
                                    Some(proc_macro2::TokenTree::Punct(p)) if p.as_char() == '='
                                )
                                && let Some(proc_macro2::TokenTree::Literal(lit)) =
                                    tokens.get(i + 2)
                                && let Ok(lit_str) = syn::parse2::<syn::LitStr>(
                                    proc_macro2::TokenTree::Literal(lit.clone()).into(),
                                )
                            {
                                decl = Some(lit_str.value());
                                i += 2;
                            }
                        }
                        i += 1;
                    }
                    if let (Some(decl), Some(sp)) = (decl, doc_span)
                        && let Some(end_byte) = lc_to_byte(src, sp.end())
                    {
                        out.push(BuiltinDocSite {
                            decl,
                            doc: doc.clone(),
                            has_doc_end,
                            doc_end_byte: end_byte,
                            line: sp.start().line,
                        });
                    }
                }
            }
            _ => {}
        }
    }
}

/// Stamps `doc_end = "\n"` or `doc_end = " "` onto `#[lean_obj::builtin_*(..., doc)]` attributes
/// whose doc string in `expected` matches `current + "\n"` or `current + " "` (spec 002 FR19,
/// spec 036 FR5). Returns `(updated_source, stamped, exact, content_diffs, matched_decls)`.
fn stamp_file_builtin_docs(
    src: &str,
    expected: &BTreeMap<String, String>,
) -> Result<(String, usize, usize, Vec<(String, usize)>, BTreeSet<String>), String> {
    let parsed = syn::parse_file(src).map_err(|e| e.to_string())?;
    let mut sites = Vec::new();
    collect_builtin_doc_sites(&parsed.items, src, &mut sites);
    let mut edits: Vec<(usize, &'static str)> = Vec::new();
    let mut exact = 0usize;
    let mut diffs = Vec::new();
    let mut matched = BTreeSet::new();
    for s in sites {
        let Some(exp) = expected.get(&s.decl) else {
            continue;
        };
        matched.insert(s.decl.clone());
        if s.has_doc_end {
            exact += 1;
            continue;
        }
        if *exp == s.doc {
            exact += 1;
        } else if exp.strip_suffix('\n') == Some(s.doc.as_str()) {
            edits.push((s.doc_end_byte, ", doc_end = \"\\n\""));
        } else if exp.strip_suffix(' ') == Some(s.doc.as_str()) {
            edits.push((s.doc_end_byte, ", doc_end = \" \""));
        } else {
            diffs.push((s.decl, s.line));
        }
    }
    let stamped = edits.len();
    if edits.is_empty() {
        return Ok((src.to_string(), 0, exact, diffs, matched));
    }
    edits.sort_by(|a, b| b.0.cmp(&a.0));
    let mut out = src.to_string();
    for (pos, ins) in edits {
        out.insert_str(pos, ins);
    }
    Ok((out, stamped, exact, diffs, matched))
}

/// `cargo xtask sync-builtin-docs --tsv <D-VERSION.tsv> [--exclude <prefix>]... [--dry-run]`:
/// stamps `doc_end = "\n"` / `doc_end = " "` on `#[lean_obj::builtin_*(..., doc)]` attributes in
/// `ports/slean-lean/src` to match a stock release's `builtinDocStrings` dump (spec 036 FR5).
pub fn sync_builtin_docs(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut tsv = None;
    let mut excludes: Vec<String> = Vec::new();
    let mut dry_run = false;
    while let Some(a) = args.next() {
        match a.as_str() {
            "--tsv" => tsv = Some(PathBuf::from(args.next().ok_or("--tsv needs a path")?)),
            "--exclude" => excludes.push(args.next().ok_or("--exclude needs a prefix")?),
            "--dry-run" => dry_run = true,
            other => return Err(format!("sync-builtin-docs: unknown arg `{other}`")),
        }
    }
    let tsv = tsv.ok_or("usage: cargo xtask sync-builtin-docs --tsv <D-VERSION.tsv> [--exclude <prefix>] [--dry-run]")?;
    let expected = parse_builtin_doc_tsv(
        &std::fs::read_to_string(&tsv).map_err(|e| format!("{}: {e}", tsv.display()))?,
    )?;
    let root = crate::util::repo_root();
    let mut files = Vec::new();
    crate::util::walk(&root.join("ports/slean-lean/src"), &mut files);
    files.sort();
    let (mut total_stamped, mut total_exact, mut files_touched) = (0, 0, 0);
    let mut all_diffs: Vec<(String, String, usize)> = Vec::new();
    let mut all_matched: BTreeSet<String> = BTreeSet::new();
    for f in files {
        if f.extension().and_then(|e| e.to_str()) != Some("rs") {
            continue;
        }
        let rel = f
            .strip_prefix(&root)
            .unwrap_or(&f)
            .to_string_lossy()
            .replace('\\', "/");
        if excludes.iter().any(|ex| rel.starts_with(ex.as_str())) {
            continue;
        }
        let src = std::fs::read_to_string(&f).map_err(|e| format!("{rel}: {e}"))?;
        if !src.contains("builtin_") {
            continue;
        }
        let (updated, stamped, exact, diffs, matched) =
            stamp_file_builtin_docs(&src, &expected).map_err(|e| format!("{rel}: {e}"))?;
        total_stamped += stamped;
        total_exact += exact;
        for (d, line) in diffs {
            all_diffs.push((d, rel.clone(), line));
        }
        all_matched.extend(matched);
        if stamped > 0 {
            files_touched += 1;
            if !dry_run {
                std::fs::write(&f, updated).map_err(|e| format!("{rel}: {e}"))?;
            }
        }
    }
    println!(
        "sync-builtin-docs: {total_stamped} stamped across {files_touched} file(s), {total_exact} already exact, {} content diff(s), {} / {} TSV decls matched",
        all_diffs.len(),
        all_matched.len(),
        expected.len()
    );
    for (d, rel, line) in &all_diffs {
        println!("  CONTENT-DIFF {d}  ({rel}:{line})");
    }
    let unmatched: Vec<&String> = expected
        .keys()
        .filter(|k| !all_matched.contains(*k))
        .collect();
    println!("  UNMATCHED TSV decls ({}):", unmatched.len());
    for u in unmatched {
        println!("    {u}");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 002 FR19: a declaration's doc string, ranges and keyed registration read from its
    /// `_regBuiltin` entries' IR values print as the attribute and `///` lines the macros read.
    #[test]
    fn fr19_attributes_print_what_the_entries_register() {
        let pos = |l, c| V::Ctor("Lean.Position.mk".into(), vec![V::Nat(l), V::Nat(c)]);
        let range = |a: V, u0, b: V, u1| {
            V::Ctor(
                "Lean.DeclarationRange.mk".into(),
                vec![a, V::Nat(u0), b, V::Nat(u1)],
            )
        };
        let ranges = V::Ctor(
            "Lean.DeclarationRanges.mk".into(),
            vec![
                range(pos(682, 26), 26, pos(684, 43), 43),
                range(pos(682, 51), 49, pos(682, 70), 68),
            ],
        );
        let r = fr19_ranges(&ranges).unwrap();
        assert_eq!(fr19_range_text(&r.0), "682:26-684:43");
        assert_eq!(fr19_range_text(&r.1), "682:51:49-682:70:68");
        let d = Fr19 {
            decl: "Lean.Elab.Term.elabFoo".into(),
            keyed: Some(Ok((
                "builtin_term_elab",
                "Lean.Parser.Term.foo".into(),
                None,
            ))),
            doc: Some(Ok("First line.\n\n  indented `x`  \nlast".into())),
            range: Some(Ok(r)),
            ..Fr19::default()
        };
        let text = fr19_attribute(&d, "Lean/Elab/Foo.lean", 1, "").unwrap();
        assert_eq!(
            text,
            "/// First line.\n///\n#[doc = \"   indented `x`  \"]\n/// last\n#[lean_obj::builtin_term_elab(\n    \"Lean.Parser.Term.foo\",\n    decl = \"Lean.Elab.Term.elabFoo\",\n    lean_src = \"Lean/Elab/Foo.lean:682\",\n    doc,\n    range = \"682:26-684:43\",\n    selection = \"682:51:49-682:70:68\"\n)]\n"
        );
        // Without a keyed registration: `builtin_doc`, no key.
        let d = Fr19 {
            decl: "Lean.Parser.withCache".into(),
            doc: Some(Ok("Run `p`.".into())),
            ..Fr19::default()
        };
        assert_eq!(
            fr19_attribute(&d, "Lean/Parser/Types.lean", 572, "    ").unwrap(),
            "    /// Run `p`.\n    #[lean_obj::builtin_doc(\n        decl = \"Lean.Parser.withCache\",\n        lean_src = \"Lean/Parser/Types.lean:572\",\n        doc\n    )]\n"
        );
    }

    /// spec 002 FR19, spec 036 FR5: `stamp_file_builtin_docs` appends `doc_end = "\n"` or
    /// `doc_end = " "` right after `doc` when the stock dump matches `doc + suffix`, and reports
    /// body diffs without modifying them.
    #[test]
    fn sync_builtin_docs_stamps_trailing_suffix_and_reports_body_diffs() {
        let src = r#"/// Line one.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.a",
    decl = "Lean.Elab.Tactic.a",
    lean_src = "Lean/Elab/Tactic/Basic.lean:1",
    doc,
    range = "1:0-2:1",
    selection = "1:0-1:5"
)]
pub fn a() {}

/// Inline doc.
#[lean_obj::builtin_doc(decl = "Lean.b", lean_src = "Lean/B.lean:1", doc)]
pub fn b() {}

/// Different text.
#[lean_obj::builtin_doc(decl = "Lean.c", lean_src = "Lean/C.lean:1", doc)]
pub fn c() {}
"#;
        let expected = parse_builtin_doc_tsv(
            "Lean.Elab.Tactic.a\t\"Line one.\\n\"\nLean.b\t\"Inline doc. \"\nLean.c\t\"Other.\\n\"\n",
        )
        .unwrap();
        let (out, stamped, exact, diffs, matched) =
            stamp_file_builtin_docs(src, &expected).unwrap();
        assert_eq!(stamped, 2);
        assert_eq!(exact, 0);
        assert_eq!(diffs.len(), 1);
        assert_eq!(diffs[0].0, "Lean.c");
        assert_eq!(matched.len(), 3);
        assert!(out.contains("doc, doc_end = \"\\n\","), "{out}");
        assert!(out.contains("doc, doc_end = \" \")]"), "{out}");
    }
}
