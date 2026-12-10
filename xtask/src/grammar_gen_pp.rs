//! `cargo xtask grammar-gen --emit-pp <module> --out <file.rs> [--ports <rust::module>]`
//! (spec 024 FR4): a module's formatters and parenthesizers, read from its .olean like its parsers
//! (`grammar_gen.rs`), written as safe Rust. A definition's value applies combinators to literals
//! and to other formatters; the Rust function runs it in the monad: the head combinator is called
//! through lean-calls (or the module's own generated function) with the handle, and a formatter
//! argument becomes a closure over its own generated code (`fclo`/`pclo`). Definitions whose
//! callees don't all resolve, or whose values are code (lambdas, `do` blocks), stay compiled.

use crate::grammar_gen::{
    Callee, GrammarKind, Index, Term, emit, lean_calls_paths, read_module, rust_fn_name, translate,
};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

/// The type of a definition's parameter.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum PType {
    /// A formatter or parenthesizer: a closure.
    Pp,
    Nat,
    Bool,
    Str,
    Name,
}

fn ptype(lean: &str) -> Option<PType> {
    Some(match lean {
        "Lean.PrettyPrinter.Formatter" | "Lean.PrettyPrinter.Parenthesizer" => PType::Pp,
        "Nat" => PType::Nat,
        "Bool" => PType::Bool,
        "String" => PType::Str,
        "Lean.Name" => PType::Name,
        _ => return None,
    })
}

fn rust_type(p: PType) -> &'static str {
    match p {
        PType::Pp => "Obj",
        PType::Nat => "Nat",
        PType::Bool => "bool",
        PType::Str => "LString",
        PType::Name => "Name",
    }
}

/// The handle type, closure and run helpers of a kind.
fn kind_names(k: GrammarKind) -> (&'static str, &'static str, &'static str) {
    match k {
        GrammarKind::Formatter => ("FormatterM", "fclo", "frun"),
        _ => ("ParenthesizerM", "pclo", "prun"),
    }
}

/// A generated definition: its Rust function, parameters (with their types) and arity.
#[derive(Clone)]
struct Local {
    rust: String,
    arity: usize,
}

struct Ctx<'a> {
    kind: GrammarKind,
    params: &'a [String],
    ptypes: &'a [PType],
    calls: &'a BTreeMap<String, Callee>,
    local: &'a BTreeMap<String, Local>,
    missing: &'a mut BTreeSet<String>,
}

impl Ctx<'_> {
    fn monad(&self) -> &'static str {
        kind_names(self.kind).0
    }

    /// Whether `t` is a formatter (parenthesizer) of this kind: run in the monad.
    fn is_pp(&self, t: &Term) -> bool {
        match t {
            Term::Call(f, _) | Term::Ref(f) => {
                self.local.contains_key(f)
                    || self
                        .calls
                        .get(f)
                        .is_some_and(|c| c.monad.as_deref() == Some(self.monad()))
                    || f.ends_with(".formatter") && self.kind == GrammarKind::Formatter
                    || f.ends_with(".parenthesizer") && self.kind == GrammarKind::Parenthesizer
            }
            Term::Param(i) => self.ptypes[*i] == PType::Pp,
            _ => false,
        }
    }

    /// `t` run in the monad `m`: a `Result<(), Exception>` expression.
    fn run(&mut self, t: &Term) -> String {
        match t {
            Term::Call(f, args) => self.call(f, args),
            Term::Ref(f) => self.call(f, &[]),
            Term::Param(i) => format!("{}(m, &{})", kind_names(self.kind).2, self.params[*i]),
            Term::If(c, a, b) => {
                let c = self.value(c, false, None);
                format!("if {c} {{ {} }} else {{ {} }}", self.run(a), self.run(b))
            }
            other => {
                self.missing
                    .insert(format!("<run of {}>", other_shape(other)));
                "unreachable!()".into()
            }
        }
    }

    fn call(&mut self, f: &str, args: &[Term]) -> String {
        if let Some(l) = self.local.get(f).cloned() {
            if l.arity != args.len() {
                self.missing
                    .insert(format!("{f} (applied to {} of {})", args.len(), l.arity));
            }
            let mut xs = vec!["m".to_string()];
            for a in args {
                xs.push(self.value(a, false, None));
            }
            return format!("{}({})", l.rust, xs.join(", "));
        }
        match self.calls.get(f).cloned() {
            Some(c) if c.monad.as_deref() == Some(self.monad()) => {
                // `borrowed[0]` is the handle.
                if c.borrowed.len() != args.len() + 1 {
                    self.missing.insert(format!(
                        "{f} (applied to {} of {})",
                        args.len(),
                        c.borrowed.len() - 1
                    ));
                }
                let mut xs = vec!["m".to_string()];
                for (i, a) in args.iter().enumerate() {
                    let ty = c.types.get(i + 1).cloned();
                    xs.push(self.value(a, c.borrowed.get(i + 1).copied().unwrap_or(false), ty));
                }
                format!("{}({}).map(drop)", c.path, xs.join(", "))
            }
            _ => {
                self.missing.insert(f.to_string());
                format!("missing_{}(m)", f.replace('.', "_"))
            }
        }
    }

    /// `t` as an argument value: a formatter becomes a closure over its code; the others are
    /// written as the parser generator writes them.
    fn value(&mut self, t: &Term, borrowed: bool, ty: Option<String>) -> String {
        let e = if self.is_pp(t) {
            match t {
                Term::Param(i) => format!("{}.clone()", self.params[*i]),
                _ => {
                    let body = self.run(t);
                    let clones: String = self
                        .params
                        .iter()
                        .map(|p| format!("let {p} = {p}.clone(); "))
                        .collect();
                    let (m, clo, _) = kind_names(self.kind);
                    if clones.is_empty() {
                        format!("{clo}(move |m: &mut {m}<'_>| {body})")
                    } else {
                        format!("{clo}({{ {clones}move |m: &mut {m}<'_>| {body} }})")
                    }
                }
            }
        } else {
            self.check_value(t, ty.as_deref());
            let none = BTreeMap::new();
            emit(t, self.params, self.calls, &none, self.missing)
        };
        if borrowed { format!("&{e}") } else { e }
    }
}

impl Ctx<'_> {
    /// Flags what the parser generator's `emit` would write wrong: a function applied to fewer
    /// arguments than it takes (a closure, which needs a partial application), and a number
    /// literal where the callee takes something else (an `Int`).
    fn check_value(&mut self, t: &Term, ty: Option<&str>) {
        match t {
            Term::Call(f, args) => {
                if let Some(c) = self.calls.get(f).cloned() {
                    if c.monad.is_none() && !c.is_static {
                        if c.borrowed.len() != args.len() {
                            self.missing.insert(format!(
                                "{f} (applied to {} of {})",
                                args.len(),
                                c.borrowed.len()
                            ));
                        }
                        for (i, a) in args.iter().enumerate() {
                            self.check_value(a, c.types.get(i).map(String::as_str));
                        }
                    }
                }
            }
            Term::Nat(_) => {
                if let Some(ty) = ty.filter(|ty| !ty.contains("Nat")) {
                    self.missing.insert(format!("a number literal at {ty}"));
                }
            }
            _ => {}
        }
    }
}

fn other_shape(t: &Term) -> String {
    match t {
        Term::Unsupported(why) => why.clone(),
        Term::Name(_) => "a name".into(),
        Term::Nat(_) => "a number".into(),
        Term::Str(_) => "a string".into(),
        Term::Bool(_) => "a Bool".into(),
        Term::List(_) | Term::Array(_) => "a list".into(),
        Term::Not(_) => "a negation".into(),
        _ => "a term".into(),
    }
}

/// The generated file, the definitions left out with why, and the generated ones with their
/// port entries.
pub fn emit_pp_module(lib: &Path, module: &str) -> Result<crate::grammar_gen::Emitted, String> {
    let md = read_module(lib, module)?;
    let borrowed: BTreeMap<String, Vec<bool>> =
        match lean_abi_gen::calls::module_ir(&[lib.to_path_buf()], module) {
            Ok(ir) => ir
                .decls
                .iter()
                .filter_map(|d| match d {
                    slean_ir::types::Decl::Fdecl { name, params, .. } => {
                        Some((name.to_string(), params.iter().map(|p| p.borrow).collect()))
                    }
                    _ => None,
                })
                .collect(),
            Err(_) => BTreeMap::new(),
        };
    let index = Index::load(lib, module)?;
    let calls = lean_calls_paths(&crate::util::repo_root().join("crates/lean-calls/src"))?;
    struct Def<'a> {
        g: &'a crate::grammar_gen::Grammar,
        params: Vec<String>,
        ptypes: Option<Vec<PType>>,
        term: Term,
    }
    let defs: Vec<Def> = md
        .grammars
        .iter()
        .filter(|g| g.kind != GrammarKind::Parser)
        .map(|g| {
            let (params, term) = translate(&md.arena, &index, g.ty, g.value);
            let ptypes: Option<Vec<PType>> = params.iter().map(|(_, ty)| ptype(ty)).collect();
            let names = params
                .iter()
                .enumerate()
                .map(|(i, (n, _))| {
                    if n.contains('@') || n.contains("_hyg") || n == "_" {
                        format!("p{i}")
                    } else {
                        let s = lean_abi_gen::types::snake(n);
                        if s == "m" { "m_".to_string() } else { s }
                    }
                })
                .collect();
            Def {
                g,
                params: names,
                ptypes,
                term,
            }
        })
        .collect();
    let mut local: BTreeMap<String, Local> = defs
        .iter()
        .filter(|d| d.ptypes.is_some() && d.term.is_supported())
        .map(|d| {
            (
                d.g.name.clone(),
                Local {
                    rust: rust_fn_name(&d.g.name, "Lean.Parser"),
                    arity: d.params.len(),
                },
            )
        })
        .collect();
    loop {
        let before = local.len();
        for d in &defs {
            if !local.contains_key(&d.g.name) {
                continue;
            }
            let mut missing = BTreeSet::new();
            let ptypes = d.ptypes.clone().unwrap_or_default();
            let snapshot = local.clone();
            let mut c = Ctx {
                kind: d.g.kind,
                params: &d.params,
                ptypes: &ptypes,
                calls: &calls,
                local: &snapshot,
                missing: &mut missing,
            };
            c.run(&d.term);
            if !missing.is_empty() {
                local.remove(&d.g.name);
            }
        }
        if local.len() == before {
            break;
        }
    }
    let file = module.replace('.', "/");
    let mut out = format!(
        "//! Port of Lean v4.36.0's `src/{file}.lean` (Copyright Microsoft Corporation, Apache\n//! 2.0): its formatters and parenthesizers, generated by `cargo xtask grammar-gen --emit-pp\n//! {module}` from their definitions in {file}.olean (spec 024 FR4): each runs its combinators\n//! through lean-calls, a formatter argument a closure over its own code. Generated; do not edit.\n\n#![forbid(unsafe_code)]\n#![allow(unused_imports, dead_code, non_snake_case, clippy::redundant_closure)]\n\nuse lean_obj::closure::Closure;\nuse lean_obj::{{LString, Nat, Obj, Value}};\nuse lean_types::init::prelude::Name;\nuse lean_types::lean::exception::Exception;\nuse lean_types::monad::{{FormatterFamily, FormatterM, ParenthesizerFamily, ParenthesizerM}};\nuse lean_types::prelude::*;\n\n/// A `Name` literal.\nfn name(parts: &[&str]) -> Name {{\n    parts\n        .iter()\n        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))\n}}\n\n/// A formatter: a closure running `f`.\nfn fclo(f: impl Fn(&mut FormatterM<'_>) -> Result<(), Exception> + 'static) -> Obj {{\n    Closure::from_monadic_fn::<FormatterFamily>(0, move |m, _| {{\n        f(m).map(|()| Obj::boxed(0)).map_err(Value::into_obj)\n    }})\n    .into_obj()\n}}\n\n/// Runs the formatter `p`.\nfn frun(m: &mut FormatterM<'_>, p: &Obj) -> Result<(), Exception> {{\n    Closure::from_obj(p.clone())\n        .call(m, Vec::new())\n        .map(drop)\n        .map_err(Exception::from_obj)\n}}\n\n/// A parenthesizer: a closure running `f`.\nfn pclo(f: impl Fn(&mut ParenthesizerM<'_>) -> Result<(), Exception> + 'static) -> Obj {{\n    Closure::from_monadic_fn::<ParenthesizerFamily>(0, move |m, _| {{\n        f(m).map(|()| Obj::boxed(0)).map_err(Value::into_obj)\n    }})\n    .into_obj()\n}}\n\n/// Runs the parenthesizer `p`.\nfn prun(m: &mut ParenthesizerM<'_>, p: &Obj) -> Result<(), Exception> {{\n    Closure::from_obj(p.clone())\n        .call(m, Vec::new())\n        .map(drop)\n        .map_err(Exception::from_obj)\n}}\n"
    );
    let mut left_out = Vec::new();
    let mut emitted = Vec::new();
    for d in &defs {
        let Some(l) = local.get(&d.g.name).cloned() else {
            let mut missing = BTreeSet::new();
            if let Some(ptypes) = d.ptypes.clone() {
                let mut c = Ctx {
                    kind: d.g.kind,
                    params: &d.params,
                    ptypes: &ptypes,
                    calls: &calls,
                    local: &local,
                    missing: &mut missing,
                };
                c.run(&d.term);
            } else {
                missing.insert("a parameter type".into());
            }
            left_out.push(format!("{}: {missing:?}", d.g.name));
            continue;
        };
        let ptypes = d.ptypes.clone().unwrap_or_default();
        let mut missing = BTreeSet::new();
        let mut c = Ctx {
            kind: d.g.kind,
            params: &d.params,
            ptypes: &ptypes,
            calls: &calls,
            local: &local,
            missing: &mut missing,
        };
        let body = c.run(&d.term);
        let (m, _, _) = kind_names(d.g.kind);
        let ps: Vec<String> = d
            .params
            .iter()
            .zip(&ptypes)
            .map(|(n, t)| format!("{n}: {}", rust_type(*t)))
            .collect();
        let mut sig = vec![format!("m: &mut {m}<'_>")];
        sig.extend(ps);
        out.push_str(&format!(
            "\n/// `{}`\npub fn {}({}) -> Result<(), Exception> {{\n    {body}\n}}\n",
            d.g.name,
            l.rust,
            sig.join(", ")
        ));
        // The port entry: compiled Lean's borrowed parameters by reference.
        match borrowed
            .get(&d.g.name)
            .filter(|b| b.iter().take(d.params.len()).any(|&b| b))
        {
            Some(b) => {
                let mut sig = vec![format!("m: &mut {m}<'_>")];
                let mut args = vec!["m".to_string()];
                for ((n, t), &br) in d.params.iter().zip(&ptypes).zip(b.iter()) {
                    if br {
                        sig.push(format!("{n}: &{}", rust_type(*t)));
                        args.push(format!("{n}.clone()"));
                    } else {
                        sig.push(format!("{n}: {}", rust_type(*t)));
                        args.push(n.clone());
                    }
                }
                out.push_str(&format!(
                    "\n/// `{}` with compiled Lean's borrowed parameters (its port entry).\npub fn {}_entry({}) -> Result<(), Exception> {{\n    {}({})\n}}\n",
                    d.g.name,
                    l.rust,
                    sig.join(", "),
                    l.rust,
                    args.join(", ")
                ));
                emitted.push((d.g.name.clone(), format!("{}_entry", l.rust)));
            }
            None => emitted.push((d.g.name.clone(), l.rust.clone())),
        }
    }
    Ok((out, left_out, emitted))
}
