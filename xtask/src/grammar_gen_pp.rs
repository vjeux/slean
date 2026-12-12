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
    /// A function: passed on as an object (a closure).
    Opaque,
    /// A `List String`.
    StrList,
}

fn ptype(lean: &str) -> Option<PType> {
    Some(match lean {
        "Lean.PrettyPrinter.Formatter" | "Lean.PrettyPrinter.Parenthesizer" => PType::Pp,
        "Nat" => PType::Nat,
        "Bool" => PType::Bool,
        "String" | "Lean.Parser.Token" => PType::Str,
        "Lean.Name" | "Lean.SyntaxNodeKind" => PType::Name,
        "→" => PType::Opaque,
        "List String" => PType::StrList,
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
        PType::Opaque => "Obj",
        PType::StrList => "lean_types::List<LString>",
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
    /// Which parameters are opaque objects (`List String`, a function): an argument there is
    /// passed as an object.
    opaque: Vec<bool>,
    /// Which parameters are `List String`s.
    str_list: Vec<bool>,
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
            Term::If(_, a, b) => self.is_pp(a) && self.is_pp(b),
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
            for (i, a) in args.iter().enumerate() {
                xs.push(if ignores_fn_arg(f, i, a) {
                    "Obj::boxed(0)".to_string()
                } else if l.opaque.get(i).copied().unwrap_or(false) {
                    format!("Value::into_obj({})", self.value(a, false, None))
                } else if l.str_list.get(i).copied().unwrap_or(false) {
                    let v = self.value(a, false, None);
                    format!("{{ let v: lean_types::List<LString> = {v}; v }}")
                } else {
                    self.value(a, false, None)
                });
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
                    if ignores_fn_arg(f, i, a) {
                        let br = c.borrowed.get(i + 1).copied().unwrap_or(false);
                        xs.push(
                            if br {
                                "&Obj::boxed(0)"
                            } else {
                                "Obj::boxed(0)"
                            }
                            .to_string(),
                        );
                        continue;
                    }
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
                        format!("{clo}(Box::new(move |m: &mut {m}<'_>| {body}))")
                    } else {
                        format!("{clo}({{ {clones}Box::new(move |m: &mut {m}<'_>| {body}) }})")
                    }
                }
            }
        } else if let Some(e) = self.special_value(t, ty.as_deref()) {
            e
        } else if let (Term::Param(i), Some(ty)) = (t, ty.as_deref()) {
            // an object parameter where the callee takes its typed view
            let base = ty.trim_start_matches('&');
            if self.ptypes[*i] == PType::Opaque && base != "lean_obj::Obj" {
                format!("<{base} as Value>::from_obj({}.clone())", self.params[*i])
            } else {
                format!("{}.clone()", self.params[*i])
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
    /// A value the parser generator's `emit` does not write: a constructor of `Format` or
    /// `Option`, and a pure function applied to fewer arguments than it takes (a closure over the
    /// arguments given, through `Closure::from_fn`; its parameters must be objects).
    /// Whether `t` is a `Name` (for `++`).
    fn is_name_term(&self, t: &Term) -> bool {
        match t {
            Term::Name(_) => true,
            Term::Param(i) => self.ptypes[*i] == PType::Name,
            Term::If(_, a, b) => self.is_name_term(a) && self.is_name_term(b),
            Term::Call(f, args) if f == "HAppend.hAppend" && args.len() == 2 => {
                self.is_name_term(&args[0]) || self.is_name_term(&args[1])
            }
            _ => false,
        }
    }

    /// Whether `t` is a `String` (for `++`).
    fn is_str_term(&self, t: &Term) -> bool {
        match t {
            Term::Str(_) => true,
            Term::Param(i) => self.ptypes[*i] == PType::Str,
            Term::Call(f, args) if f == "HAppend.hAppend" && args.len() == 2 => {
                self.is_str_term(&args[0]) || self.is_str_term(&args[1])
            }
            _ => false,
        }
    }

    fn special_value(&mut self, t: &Term, ty: Option<&str>) -> Option<String> {
        let wants_obj = ty.is_some_and(|ty| ty.trim_start_matches('&') == "lean_obj::Obj");
        let obj = |e: String| {
            if wants_obj {
                format!("{e}.into_obj()")
            } else {
                e
            }
        };
        let (f, args): (&str, &[Term]) = match t {
            Term::Call(f, args) => (f, args),
            Term::Ref(f) => (f, &[]),
            _ => return None,
        };
        match (f, args.len()) {
            ("Std.Format.text", 1) => {
                let s = self.value(&args[0], false, None);
                return Some(obj(format!(
                    "lean_types::init::data::format::basic::Format::text({s})"
                )));
            }
            ("HAppend.hAppend", 2)
                if self.is_name_term(&args[0]) || self.is_name_term(&args[1]) =>
            {
                let x = self.value(&args[0], false, None);
                let y = self.value(&args[1], false, None);
                return Some(obj(format!(
                    "lean_calls::init::prelude::name_append({x}, {y})"
                )));
            }
            ("HAppend.hAppend", 2) if self.is_str_term(&args[0]) || self.is_str_term(&args[1]) => {
                let x = self.value(&args[0], false, None);
                let y = self.value(&args[1], false, None);
                return Some(obj(format!(
                    "LString::new(&format!(\"{{}}{{}}\", ({x}).as_str(), ({y}).as_str()))"
                )));
            }
            ("Option.none", 0) => {
                return Some(if wants_obj {
                    "lean_types::Option::<Obj>::none().into_obj()".into()
                } else {
                    "lean_types::Option::none()".into()
                });
            }
            _ => {}
        }
        let c = self.calls.get(f).cloned()?;
        if c.monad.is_some() || c.is_static || c.borrowed.len() <= args.len() {
            return None;
        }
        let scalar = |ty: &str| {
            let ty = ty.trim_start_matches('&');
            matches!(
                ty,
                "bool" | "u8" | "u16" | "u32" | "u64" | "usize" | "f64" | "f32"
            )
        };
        if c.types.iter().any(|ty| scalar(ty)) {
            self.missing
                .insert(format!("{f} (a closure over scalar parameters)"));
            return None;
        }
        let given: Vec<String> = args
            .iter()
            .enumerate()
            .map(|(i, a)| {
                let v = self.value(a, false, c.types.get(i).cloned());
                format!("let a{i} = {v};")
            })
            .collect();
        // The given arguments (objects: scalar parameters are left out above) are the closure's
        // captures, its own fixed arguments (spec 003 FR13), read back by type.
        let caps: Vec<String> = (0..args.len())
            .map(|i| format!("Value::into_obj(a{i})"))
            .collect();
        let rest = c.borrowed.len() - args.len();
        let call_args: Vec<String> = (0..c.borrowed.len())
            .map(|i| {
                let ty = c.types.get(i).cloned().unwrap_or_default();
                let base = ty.trim_start_matches('&').to_string();
                let v = if i < args.len() {
                    format!("<{base} as Value>::from_obj(caps[{i}].clone())")
                } else {
                    format!(
                        "<{base} as Value>::from_obj(xs[{}].clone())",
                        i - args.len()
                    )
                };
                if c.borrowed.get(i).copied().unwrap_or(false) {
                    format!("&{v}")
                } else {
                    v
                }
            })
            .collect();
        Some(format!(
            "{{ {} Closure::from_fn_with(vec![{}], {rest}, |caps: &[Obj], xs: Vec<Obj>| {}({}).into_obj()).into_obj() }}",
            given.join(" "),
            caps.join(", "),
            c.path,
            call_args.join(", ")
        ))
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

/// `Term::is_supported`, but a lambda passed where the formatter never runs it is fine.
fn pp_supported(t: &Term) -> bool {
    match t {
        Term::Unsupported(_) => false,
        Term::Call(f, args) => args
            .iter()
            .enumerate()
            .all(|(i, a)| ignores_fn_arg(f, i, a) || pp_supported(a)),
        Term::List(args) | Term::Array(args) => args.iter().all(pp_supported),
        Term::If(c, t, e) => pp_supported(c) && pp_supported(t) && pp_supported(e),
        Term::Not(c) => pp_supported(c),
        _ => true,
    }
}

/// Whether argument `i` of `f` is a function the formatter never runs, so that a lambda there
/// (which the generator does not translate) can be any object: `withFn.formatter (_ : ParserFn →
/// ParserFn) p := p`, and `adaptCacheableContext.formatter f p`, which passes `f` only to
/// `withFn.formatter` (through `adaptCacheableContextFn f`).
fn ignores_fn_arg(f: &str, i: usize, a: &Term) -> bool {
    i == 0
        && matches!(a, Term::Unsupported(_))
        && matches!(
            f,
            "Lean.PrettyPrinter.Formatter.withFn.formatter"
                | "Lean.PrettyPrinter.Parenthesizer.withFn.parenthesizer"
                | "Lean.Parser.adaptCacheableContext.formatter"
                | "Lean.Parser.adaptCacheableContext.parenthesizer"
        )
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
    // spec 002 FR19: a formatter or parenthesizer Lean registers as builtin (its `_regBuiltin`
    // init entry) carries its registry attribute, keyed by its parser's full name.
    let unquote = |s: &str| s.replace(['«', '»'], "");
    let search = [lib.to_path_buf()];
    let registered: BTreeSet<String> = lean_abi_gen::calls::init_order(&search, module)
        .map(|es| {
            es.iter()
                .filter_map(|e| {
                    let s = unquote(&e.decl.to_string());
                    let (_, rest) = s.split_once("._regBuiltin.")?;
                    let (base, n) = rest.rsplit_once('_')?;
                    n.parse::<u32>().ok()?;
                    (base.ends_with(".formatter") || base.ends_with(".parenthesizer"))
                        .then(|| base.to_string())
                })
                .collect()
        })
        .unwrap_or_default();
    let lines: BTreeMap<String, usize> = lean_abi_gen::calls::decl_lines(&search, module)
        .unwrap_or_default()
        .into_iter()
        .map(|(n, l)| (unquote(&n), l))
        .collect();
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
                        // a parameter must not shadow the handle or the file's helpers
                        if matches!(s.as_str(), "m" | "name" | "fclo" | "frun" | "pclo" | "prun") {
                            format!("{s}_")
                        } else {
                            s
                        }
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
        .filter(|d| d.ptypes.is_some() && pp_supported(&d.term))
        .map(|d| {
            (
                d.g.name.clone(),
                Local {
                    // `byTactic'` and `terminationBy?` end in `_`: keep the name snake case
                    rust: rust_fn_name(&d.g.name, "Lean.Parser").replace("__", "_x_"),
                    arity: d.params.len(),
                    opaque: d
                        .ptypes
                        .as_ref()
                        .map(|p| p.iter().map(|t| *t == PType::Opaque).collect())
                        .unwrap_or_default(),
                    str_list: d
                        .ptypes
                        .as_ref()
                        .map(|p| p.iter().map(|t| *t == PType::StrList).collect())
                        .unwrap_or_default(),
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
        "//! Port of Lean v4.36.0's `src/{file}.lean` (Copyright Microsoft Corporation, Apache\n//! 2.0): its formatters and parenthesizers, generated by `cargo xtask grammar-gen --emit-pp\n//! {module}` from their definitions in {file}.olean (spec 024 FR4): each runs its combinators\n//! through lean-calls, a formatter argument a closure over its own code. Generated; do not edit.\n\n#![forbid(unsafe_code)]\n#![allow(unused_imports, unused_variables, dead_code, non_snake_case, clippy::redundant_closure)]\n\nuse lean_obj::closure::Closure;\nuse lean_obj::{{LString, Nat, Obj, Value}};\nuse lean_types::init::prelude::Name;\nuse lean_types::lean::exception::Exception;\nuse lean_types::monad::{{FormatterFamily, FormatterM, ParenthesizerFamily, ParenthesizerM}};\nuse lean_types::prelude::*;\n\n/// A `Name` literal.\nfn name(parts: &[&str]) -> Name {{\n    parts\n        .iter()\n        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))\n}}\n\n/// A formatter: a closure running `f` (boxed: one instantiation of the closure machinery),\n/// thread-local: built and run within one formatting call, never shared across threads.\nfn fclo(f: Box<dyn Fn(&mut FormatterM<'_>) -> Result<(), Exception>>) -> Obj {{\n    Closure::from_monadic_fn_local::<FormatterFamily>(0, move |m, _| {{\n        f(m).map(|()| Obj::boxed(0)).map_err(Value::into_obj)\n    }})\n    .into_obj()\n}}\n\n/// Runs the formatter `p`.\nfn frun(m: &mut FormatterM<'_>, p: &Obj) -> Result<(), Exception> {{\n    Closure::from_obj(p.clone())\n        .call(m, Vec::new())\n        .map(drop)\n        .map_err(Exception::from_obj)\n}}\n\n/// A parenthesizer: a closure running `f` (boxed), thread-local as a formatter.\nfn pclo(f: Box<dyn Fn(&mut ParenthesizerM<'_>) -> Result<(), Exception>>) -> Obj {{\n    Closure::from_monadic_fn_local::<ParenthesizerFamily>(0, move |m, _| {{\n        f(m).map(|()| Obj::boxed(0)).map_err(Value::into_obj)\n    }})\n    .into_obj()\n}}\n\n/// Runs the parenthesizer `p`.\nfn prun(m: &mut ParenthesizerM<'_>, p: &Obj) -> Result<(), Exception> {{\n    Closure::from_obj(p.clone())\n        .call(m, Vec::new())\n        .map(drop)\n        .map_err(Exception::from_obj)\n}}\n"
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
        let attr = match (
            d.g.name.strip_suffix(".formatter"),
            d.g.name.strip_suffix(".parenthesizer"),
        ) {
            _ if !registered.contains(&unquote(&d.g.name)) => String::new(),
            // A hand-written formatter (its own declaration range) may be registered under another
            // key (`@[builtin_formatter ident] def ident.formatter`): its registration stays the
            // original's; a generated one is keyed by its parser's name.
            _ if lines.contains_key(&unquote(&d.g.name)) => String::new(),
            (Some(parser), _) | (_, Some(parser)) => {
                let kind = if d.g.name.ends_with(".formatter") {
                    "builtin_formatter"
                } else {
                    "builtin_parenthesizer"
                };
                let line = lines
                    .get(&unquote(parser))
                    .or_else(|| lines.get(&unquote(&d.g.name)))
                    .copied()
                    .unwrap_or(1);
                format!(
                    "#[lean_obj::{kind}({parser:?}, decl = {:?}, lean_src = \"{file}.lean:{line}\")]\n",
                    d.g.name
                )
            }
            _ => String::new(),
        };
        out.push_str(&format!(
            "\n/// `{}`\n{attr}pub fn {}({}) -> Result<(), Exception> {{\n    {body}\n}}\n",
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

#[cfg(test)]
mod tests {
    use super::*;

    fn monadic(path: &str, monad: &str, borrowed: &[bool]) -> Callee {
        Callee {
            path: path.into(),
            is_static: false,
            monad: Some(monad.into()),
            types: Vec::new(),
            borrowed: borrowed.to_vec(),
        }
    }

    /// spec 024 FR4: a formatter definition becomes a call of its head combinator with the
    /// monad handle, a formatter argument a boxed closure over its own code, a definition of the
    /// module a direct call; a lambda passed to `withFn.formatter` (never run) is any object.
    #[test]
    fn formatters_become_handle_calls_and_closures() {
        let mut calls = BTreeMap::new();
        calls.insert(
            "Lean.PrettyPrinter.Formatter.andthen.formatter".to_string(),
            monadic(
                "lean_calls::lean::pretty_printer::formatter::andthen_formatter",
                "FormatterM",
                &[true, false, false],
            ),
        );
        calls.insert(
            "Lean.PrettyPrinter.Formatter.withFn.formatter".to_string(),
            monadic(
                "lean_calls::lean::pretty_printer::formatter::with_fn_formatter",
                "FormatterM",
                &[true, false, false],
            ),
        );
        let mut local = BTreeMap::new();
        local.insert(
            "Lean.Parser.Term.argument.formatter".to_string(),
            Local {
                rust: "term_argument_formatter".into(),
                arity: 0,
                opaque: Vec::new(),
                str_list: Vec::new(),
            },
        );
        let t = Term::Call(
            "Lean.PrettyPrinter.Formatter.andthen.formatter".into(),
            vec![
                Term::Ref("Lean.Parser.Term.argument.formatter".into()),
                Term::Call(
                    "Lean.PrettyPrinter.Formatter.withFn.formatter".into(),
                    vec![
                        Term::Unsupported("a lambda".into()),
                        Term::Ref("Lean.Parser.Term.argument.formatter".into()),
                    ],
                ),
            ],
        );
        assert!(pp_supported(&t));
        let mut missing = BTreeSet::new();
        let mut c = Ctx {
            kind: GrammarKind::Formatter,
            params: &[],
            ptypes: &[],
            calls: &calls,
            local: &local,
            missing: &mut missing,
        };
        let out = c.run(&t);
        assert!(missing.is_empty(), "{missing:?}");
        assert_eq!(
            out,
            "lean_calls::lean::pretty_printer::formatter::andthen_formatter(m, \
             fclo(Box::new(move |m: &mut FormatterM<'_>| term_argument_formatter(m))), \
             fclo(Box::new(move |m: &mut FormatterM<'_>| \
             lean_calls::lean::pretty_printer::formatter::with_fn_formatter(m, Obj::boxed(0), \
             fclo(Box::new(move |m: &mut FormatterM<'_>| term_argument_formatter(m)))).map(drop)))).map(drop)"
        );
        // a lambda anywhere else leaves the definition compiled
        let bad = Term::Call(
            "Lean.PrettyPrinter.Formatter.andthen.formatter".into(),
            vec![Term::Unsupported("a lambda".into()), Term::Ref("x".into())],
        );
        assert!(!pp_supported(&bad));
    }
}
