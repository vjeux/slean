//! `cargo xtask grammar-gen --emit-pp <module> --out <file.rs> [--ports <rust::module>]`
//! (spec 023 FR62): a module's formatters and parenthesizers, read from its .olean like its parsers
//! (`grammar_gen.rs`), written as safe Rust. A definition's value applies combinators to literals
//! and to other formatters; the Rust function runs it in the monad: the head combinator is called
//! through its port (or the module's own generated function) with the handle, and a formatter
//! argument becomes a closure over its own generated code (`fclo`/`pclo`). Definitions whose
//! callees don't all resolve, or whose values are code (lambdas, `do` blocks), are left out.

use crate::grammar_gen::{
    Callee, GrammarKind, Index, Term, callees, emit, read_module, rust_fn_name, translate,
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
    /// The module's hoisted closures (the emission pass only): a formatter argument that captures
    /// no parameter is a constant, built once into a persistent static as compiled Lean hoists it
    /// into a closed term, instead of a new closure per run of its parent.
    statics: Option<&'a std::cell::RefCell<PpStatics>>,
}

/// Closures hoisted out of a module's formatters (see `Ctx::statics`): each distinct
/// `(constructor, monad, body)`, numbered in order of first use.
#[derive(Default)]
struct PpStatics {
    closures: Vec<(String, String, String)>,
    index: BTreeMap<(String, String, String), usize>,
}

impl PpStatics {
    /// The static holding the closure `clo` (`fclo_static`/`pclo_static`) over `body` in monad
    /// `m`.
    fn closure(&mut self, clo: &str, m: &str, body: String) -> String {
        let key = (clo.to_string(), m.to_string(), body);
        let n = match self.index.get(&key) {
            Some(&n) => n,
            None => {
                let n = self.closures.len();
                self.closures.push(key.clone());
                self.index.insert(key, n);
                n
            }
        };
        format!("PP_C{n}.get().clone()")
    }
}
/// Whether a callee's parameter type `ty` is the untyped object (`Obj`, `&lean_obj::Obj`).
fn is_obj(ty: &str) -> bool {
    ty.trim_start_matches('&').rsplit("::").next() == Some("Obj")
}

/// The kind of the root node a printer's parser builds, read off the printer's own definition: what
/// Lean registers it under (`parserNodeKind?`: Lean v4.36.0's `src/Lean/ParserCompiler.lean`).
fn node_kind(t: &Term) -> Option<String> {
    let Term::Call(f, args) = t else {
        return None;
    };
    match (f.rsplit('.').nth(1)?, args.as_slice()) {
        ("leadingNode" | "trailingNode" | "node", [Term::Name(k), ..]) => Some(k.join(".")),
        ("withCache" | "withAntiquot", [_, p]) => node_kind(p),
        _ => None,
    }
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
        // `andthen p₁ p₂` runs `p₂`, then `p₁` (formatters and parenthesizers go right to left, as
        // slean-pp's `andthen_formatter` does): inline, without a closure for either side.
        if args.len() == 2
            && matches!(
                f,
                "Lean.PrettyPrinter.Formatter.andthen.formatter"
                    | "Lean.PrettyPrinter.Parenthesizer.andthen.parenthesizer"
            )
            && self.is_pp(&args[0])
            && self.is_pp(&args[1])
        {
            let r2 = self.run(&args[1]);
            let r1 = self.run(&args[0]);
            return format!("{{ {r2}?; {r1} }}");
        }
        // `orelse p₁ p₂` (the choice-node case and the backtracking included) through slean-pp's
        // `orelse_*_with`, its two sides inline Rust closures rather than closure objects.
        if args.len() == 2
            && self.is_pp(&args[0])
            && self.is_pp(&args[1])
            && let Some(with) = match f {
                "Lean.PrettyPrinter.Formatter.orelse.formatter" => {
                    Some("slean_lean::pp::formatter::orelse_formatter_with")
                }
                "Lean.PrettyPrinter.Parenthesizer.orelse.parenthesizer" => {
                    Some("slean_lean::pp::parenthesizer::orelse_parenthesizer_with")
                }
                _ => None,
            }
        {
            let m = self.monad();
            let r1 = self.run(&args[0]);
            let r2 = self.run(&args[1]);
            return format!(
                "{with}(m, &|m: &mut {m}<'_>| -> Result<(), Exception> {{ {r1} }}, &|m: &mut {m}<'_>| -> Result<(), Exception> {{ {r2} }})"
            );
        }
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
                    let (m, clo, _) = kind_names(self.kind);
                    // The parameters that the body uses are what the closure is over, a `Bool` in Lean's box.
                    let used = |p: &str| {
                        let word = |c: char| c.is_alphanumeric() || c == '_';
                        body.split(|c| !word(c)).any(|w| w == p)
                    };
                    let held: Vec<(&String, PType)> = self
                        .params
                        .iter()
                        .zip(self.ptypes.iter().copied())
                        .filter(|(p, _)| used(p))
                        .collect();
                    let tuple = |of: &dyn Fn(&(&String, PType)) -> String| match &held[..] {
                        [one] => of(one),
                        all => format!("({})", all.iter().map(of).collect::<Vec<_>>().join(", ")),
                    };
                    let given = tuple(&|(p, ty)| match ty {
                        PType::Bool => format!("lean_types::Boxed::new({p})"),
                        _ => format!("{p}.clone()"),
                    });
                    let names = tuple(&|(p, _)| p.to_string());
                    let bools: String = held
                        .iter()
                        .filter(|(_, ty)| *ty == PType::Bool)
                        .map(|(p, _)| format!("let {p} = {p}.get(); "))
                        .collect();
                    let body = if bools.is_empty() {
                        body
                    } else {
                        format!("{{ {bools}{body} }}")
                    };
                    match self.statics {
                        Some(s) if held.is_empty() => s.borrow_mut().closure(clo, m, body),
                        _ => format!("{clo}({given}, |m, {names}| {body})"),
                    }
                }
            }
        } else if let Some(e) = self.special_value(t, ty.as_deref()) {
            e
        } else if let (Term::Param(i), Some(ty)) = (t, ty.as_deref()) {
            // an object parameter where the callee takes its typed view (the parameter's type)
            if self.ptypes[*i] == PType::Opaque && !is_obj(ty) {
                format!("::lean_obj::retype({}.clone())", self.params[*i])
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
        let wants_obj = ty.is_some_and(is_obj);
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
                // `Name.append`: slean-init's port, called directly (spec 016).
                return Some(obj(format!(
                    "slean_init::core_data::init::prelude::name_append({x}, {y})"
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
                // (an object parameter goes in as the object that it is)
                let object = matches!(a, Term::Param(p) if self.ptypes[*p] == PType::Opaque);
                let ty = c.types.get(i).cloned().filter(|_| !object);
                let v = self.value(a, false, ty);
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
                // each read back as the callee's parameter type
                let v = if i < args.len() {
                    format!("::lean_obj::retype(caps[{i}].clone())")
                } else {
                    format!("::lean_obj::retype(xs[{}].clone())", i - args.len())
                };
                if c.borrowed.get(i).copied().unwrap_or(false) {
                    format!("&{v}")
                } else {
                    v
                }
            })
            .collect();
        Some(format!(
            "{{ {} Closure::from_fn_with(vec![{}], {rest}, |caps: &mut [Obj], xs: Vec<Obj>| {}({}).into_obj()).into_obj() }}",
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
pub fn emit_pp_module(
    lib: &Path,
    module: &str,
    out_crate: &str,
    here: &str,
) -> Result<crate::grammar_gen::Emitted, String> {
    let md = read_module(lib, module)?;
    let borrowed: BTreeMap<String, Vec<bool>> =
        match crate::abi::calls::module_ir(&[lib.to_path_buf()], module) {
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
    let calls = callees(&crate::util::repo_root(), out_crate)?;
    // spec 002 FR19: a formatter or parenthesizer Lean registers as builtin (its `_regBuiltin`
    // init entry) carries its registry attribute, keyed by its parser's full name.
    let unquote = |s: &str| s.replace(['«', '»'], "");
    let search = [lib.to_path_buf()];
    let registered: BTreeSet<String> = crate::abi::calls::init_order(&search, module)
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
    let lines: BTreeMap<String, usize> = crate::abi::calls::decl_lines(&search, module)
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
                        let s = crate::abi::types::snake(n);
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
        .filter(|d| !crate::grammar_gen::by_hand(&calls, &d.g.name, here))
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
                statics: None,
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
    use slean_base::lean_release::ANSWERS_AS;
    let file = module.replace('.', "/");
    let mut out = format!(
        "//! Port of Lean v{ANSWERS_AS}'s `src/{file}.lean` (Copyright Microsoft Corporation, Apache\n//! 2.0): its formatters and parenthesizers, generated by `cargo xtask grammar-gen --emit-pp\n//! {module}` from their definitions in {file}.olean (spec 023 FR62): each calls its combinators'\n//! ports, a formatter argument a closure over its own code. Never changed by hand: `cargo xtask\n//! grammar-gen --check` makes it again and compares.\n\n#![forbid(unsafe_code)]\n#![allow(unused_imports, unused_variables, dead_code, non_snake_case, clippy::redundant_closure)]\n\nuse lean_obj::closure::{{Closure, Held}};\nuse lean_obj::{{LString, Nat, Obj, Value}};\nuse lean_types::init::prelude::Name;\nuse lean_types::lean::exception::Exception;\nuse lean_types::monad::{{FormatterFamily, FormatterM, ParenthesizerFamily, ParenthesizerM}};\nuse lean_types::prelude::*;\n\nuse slean_lean::core::rt::names::name;\n\n/// A formatter over the Lean values `held`.\nfn fclo<H: Held>(held: H, f: fn(&mut FormatterM<'_>, H) -> Result<(), Exception>) -> Obj {{\n    Closure::monadic_over::<FormatterFamily, _>(held, 0, move |m, held, _| {{\n        f(m, held).map(|()| Obj::boxed(0)).map_err(Value::into_obj)\n    }})\n    .into_obj()\n}}\n\n/// Runs the formatter `p`.\nfn frun(m: &mut FormatterM<'_>, p: &Obj) -> Result<(), Exception> {{\n    if let Some(d) = slean_lean::pp::direct::formatter(p) {{\n        return d(m);\n    }}\n    Closure::from_obj(p.clone())\n        .into_call(m, Vec::new())\n        .map(drop)\n        .map_err(Exception::from_obj)\n}}\n\n/// A parenthesizer over the Lean values `held`.\nfn pclo<H: Held>(held: H, f: fn(&mut ParenthesizerM<'_>, H) -> Result<(), Exception>) -> Obj {{\n    Closure::monadic_over::<ParenthesizerFamily, _>(held, 0, move |m, held, _| {{\n        f(m, held).map(|()| Obj::boxed(0)).map_err(Value::into_obj)\n    }})\n    .into_obj()\n}}\n\n/// Runs the parenthesizer `p`.\nfn prun(m: &mut ParenthesizerM<'_>, p: &Obj) -> Result<(), Exception> {{\n    if let Some(d) = slean_lean::pp::direct::parenthesizer(p) {{\n        return d(m);\n    }}\n    Closure::from_obj(p.clone())\n        .into_call(m, Vec::new())\n        .map(drop)\n        .map_err(Exception::from_obj)\n}}\n"
    );
    let mut left_out = Vec::new();
    let prelude_len = {
        out.push_str(STATIC_CLOSURES);
        out.len()
    };
    let statics = std::cell::RefCell::new(PpStatics::default());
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
                    statics: None,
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
            statics: Some(&statics),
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
                // The key is the kind of the node the parser builds: its own name, but for
                // `tacticSeqIndentGt`, a `tacticSeq`, and `antiquotNestedExpr`.
                let key = node_kind(&d.term)
                    .filter(|k| *k != unquote(parser))
                    .unwrap_or_else(|| parser.to_string());
                format!(
                    "#[lean_obj::{kind}({key:?}, decl = {:?}, lean_src = \"{file}.lean:{line}\")]\n",
                    d.g.name
                )
            }
            _ => String::new(),
        };
        out.push_str(&format!(
            "\n/// `{}`\n{attr}pub fn {}({}) -> Result<(), Exception> {{ {body} }}\n",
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
                    "\n/// `{}` with compiled Lean's borrowed parameters (its port entry).\npub fn {}_entry({}) -> Result<(), Exception> {{ {}({}) }}\n",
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
    // The hoisted closures, then every name and string literal of the functions and closures as
    // a persistent static of its own. spec 023 FR68: each kind written as one invocation of the
    // module's own declarative macros (`PP_*_MACRO`), one line an item.
    let fns = out.split_off(prelude_len);
    let mut closures = String::new();
    for (n, (clo, _m, body)) in statics.into_inner().closures.iter().enumerate() {
        // A static formatter (parenthesizer) is the shared builder applied to the node's own
        // function: one `LeanLazyWith`, no closure (a function) per static.
        let k = if clo == "fclo" { "F" } else { "P" };
        closures.push_str(&format!("    {k} PP_C{n} pp_c{n} |m| {{ {body} }};\n"));
    }
    let mut lits = Literals::default();
    let fns = lits.hoist(&fns);
    let closures = lits.hoist(&closures);
    // Only the macros the module invokes (an unused one is a warning).
    out.push_str(PP_FNS_MACRO);
    if !closures.is_empty() {
        out.push_str(PP_CLOSURES_MACRO);
    }
    if !lits.names.is_empty() {
        out.push_str(PP_NAMES_MACRO);
    }
    if !lits.strs.is_empty() {
        out.push_str(PP_STRS_MACRO);
    }
    out.push_str(&format!("\npp_fns! {{{}}}\n", wrap_long_lines(&fns, 120)));
    if !closures.is_empty() {
        out.push_str(&format!(
            "\npp_closures! {{\n{}}}\n",
            wrap_long_lines(&closures, 120)
        ));
    }
    out.push_str(&lits.statics());
    Ok((with_direct_module(out, out_crate), left_out, emitted))
}

/// spec 023 FR68: the declarative macros a generated module's items are written with, one line
/// an item: `pp_fns!` takes the functions as they are.
const PP_FNS_MACRO: &str = "
/// The module's functions, laid out one line each by the generator.
macro_rules! pp_fns {
    ($($i:item)*) => {
        $($i)*
    };
}
";

/// spec 023 FR68: `pp_closures!` makes each hoisted closure's function and persistent static.
const PP_CLOSURES_MACRO: &str = "
/// The hoisted closures: `F`ormatters and `P`arenthesizers, each a function of the handle and the
/// persistent static `PP_C*` built from it (`fclo_static`/`pclo_static`).
macro_rules! pp_closures {
    ($($k:ident $s:ident $f:ident |$m:ident| $body:block;)*) => {
        $(pp_closures!(@one $k $s $f $m $body);)*
    };
    (@one F $s:ident $f:ident $m:ident $body:block) => {
        fn $f($m: &mut FormatterM<'_>) -> Result<(), Exception> $body
        static $s: lean_obj::LeanLazyWith<slean_lean::pp::direct::DirectFormatter, Obj> =
            lean_obj::LeanLazyWith::new(fclo_static, $f);
    };
    (@one P $s:ident $f:ident $m:ident $body:block) => {
        fn $f($m: &mut ParenthesizerM<'_>) -> Result<(), Exception> $body
        static $s: lean_obj::LeanLazyWith<slean_lean::pp::direct::DirectParenthesizer, Obj> =
            lean_obj::LeanLazyWith::new(pclo_static, $f);
    };
}
";

/// spec 023 FR68: `pp_names!` makes each name literal's persistent static.
const PP_NAMES_MACRO: &str = "
/// The name literals, each a persistent static `PP_N*` built once by `name`.
macro_rules! pp_names {
    ($($s:ident = $v:expr;)*) => {
        $(static $s: lean_obj::LeanLazyWith<&'static [&'static str], Name> =
            lean_obj::LeanLazyWith::new(name, $v);)*
    };
}
";

/// spec 023 FR68: `pp_strs!` makes each string literal's persistent static.
const PP_STRS_MACRO: &str = "
/// The string literals, each a persistent static `PP_S*` built once.
macro_rules! pp_strs {
    ($($s:ident = $v:expr;)*) => {
        $(static $s: lean_obj::LeanLazyWith<&'static str, LString> =
            lean_obj::LeanLazyWith::new(LString::new, $v);)*
    };
}
";

/// `text` with slean-pp's direct formatters (`slean_lean::pp::direct`) as `out_crate` reaches them:
/// `crate::direct` in slean-pp, `slean_lean::pp::direct` in a crate depending on it, else a local
/// `direct` module registering nothing (slean-pp depends on that crate: its formatters and
/// parenthesizers run as their closures).
pub fn with_direct_module(text: String, out_crate: &str) -> String {
    let deps = std::fs::read_to_string(
        crate::util::crate_dir(&crate::util::repo_root(), out_crate).join("Cargo.toml"),
    )
    .map(|t| crate::util::workspace_deps(&t))
    .unwrap_or_default();
    direct_module_in(text, out_crate, deps.contains_key("slean-lean"))
}

/// [`with_direct_module`] given whether `out_crate` depends on slean-pp.
pub fn direct_module_in(text: String, out_crate: &str, depends_on_pp: bool) -> String {
    if out_crate == "slean-lean" {
        text.replace("slean_lean::pp::direct::", "crate::pp::direct::")
    } else if depends_on_pp {
        text
    } else {
        text.replace("slean_lean::pp::direct::", "direct::") + DIRECT_SHIM
    }
}

/// The local stand-in for slean-pp's `direct` module (see [`with_direct_module`]).
const DIRECT_SHIM: &str = "
/// slean-pp's direct formatters, out of this crate's reach (slean-pp depends on it): every
/// formatter and parenthesizer runs as its closure.
mod direct {
    use super::*;

    pub type DirectFormatter = fn(&mut FormatterM<'_>) -> Result<(), Exception>;
    pub type DirectParenthesizer = fn(&mut ParenthesizerM<'_>) -> Result<(), Exception>;

    pub fn register_formatter(_: &Obj, _: DirectFormatter) {}

    pub fn register_parenthesizer(_: &Obj, _: DirectParenthesizer) {}

    pub fn formatter(_: &Obj) -> Option<DirectFormatter> {
        None
    }

    pub fn parenthesizer(_: &Obj) -> Option<DirectParenthesizer> {
        None
    }
}
";

/// The helpers of the hoisted closures (`PP_C*`), after the module's prelude.
const STATIC_CLOSURES: &str = "
/// A formatter that captures nothing, as the persistent static `PP_C*` holds it: built once and
/// shared by every thread, like the closed term compiled Lean makes of it; registered with
/// slean-pp's direct formatters, so that running it calls `f` without a closure application.
fn fclo_static(f: slean_lean::pp::direct::DirectFormatter) -> Obj {
    let c = Closure::from_monadic_fn::<FormatterFamily>(0, move |m, _| {
        f(m).map(|()| Obj::boxed(0)).map_err(Value::into_obj)
    })
    .into_obj();
    slean_lean::pp::direct::register_formatter(&c, f);
    c
}

/// A parenthesizer that captures nothing, as `fclo_static`.
fn pclo_static(f: slean_lean::pp::direct::DirectParenthesizer) -> Obj {
    let c = Closure::from_monadic_fn::<ParenthesizerFamily>(0, move |m, _| {
        f(m).map(|()| Obj::boxed(0)).map_err(Value::into_obj)
    })
    .into_obj();
    slean_lean::pp::direct::register_parenthesizer(&c, f);
    c
}
";

/// A module's name and string literals (`name(&[\"a\", \"b\"])`, `LString::new(\"x\")`), each
/// hoisted into a persistent static (`PP_N*`, `PP_S*`) that is built once: a formatter otherwise
/// allocates (and hashes) its literals on every run, where compiled Lean's are closed terms.
#[derive(Default)]
struct Literals {
    names: Vec<String>,
    strs: Vec<String>,
    index: BTreeMap<String, String>,
}

impl Literals {
    /// The static for the literal expression `lit` (its whole source text).
    fn get(&mut self, lit: &str, is_name: bool) -> String {
        if let Some(s) = self.index.get(lit) {
            return s.clone();
        }
        let s = if is_name {
            self.names.push(lit.to_string());
            format!("PP_N{}", self.names.len() - 1)
        } else {
            self.strs.push(lit.to_string());
            format!("PP_S{}", self.strs.len() - 1)
        };
        self.index.insert(lit.to_string(), s.clone());
        s
    }

    /// `text` with each name and string literal replaced by its static's value.
    fn hoist(&mut self, text: &str) -> String {
        let mut out = String::with_capacity(text.len());
        let mut rest = text;
        loop {
            let n = find_call(rest, "name(&[");
            let s = find_call(rest, "LString::new(\"");
            let (at, is_name) = match (n, s) {
                (Some(a), Some(b)) if a <= b => (a, true),
                (Some(a), None) => (a, true),
                (_, Some(b)) => (b, false),
                (None, None) => break,
            };
            let lit_len = if is_name {
                name_literal_len(&rest[at..])
            } else {
                str_literal_len(&rest[at..])
            };
            match lit_len {
                Some(len) => {
                    out.push_str(&rest[..at]);
                    let st = self.get(&rest[at..at + len], is_name);
                    out.push_str(&format!("{st}.get().clone()"));
                    rest = &rest[at + len..];
                }
                None => {
                    // not a literal (a computed name or string): leave it
                    out.push_str(&rest[..at + 1]);
                    rest = &rest[at + 1..];
                }
            }
        }
        out.push_str(rest);
        out
    }

    /// The statics' definitions: each the shared builder (`name`, `LString::new`) applied to its
    /// literal's data through `LeanLazyWith`, not a closure (a function) per static; one
    /// `pp_names!`/`pp_strs!` line each (spec 023 FR68).
    fn statics(&self) -> String {
        let mut out = String::new();
        if !self.names.is_empty() {
            out.push_str("\npp_names! {\n");
            for (i, lit) in self.names.iter().enumerate() {
                let parts = lit
                    .strip_prefix("name(")
                    .and_then(|r| r.strip_suffix(')'))
                    .unwrap_or(lit);
                out.push_str(&format!("    PP_N{i} = {parts};\n"));
            }
            out.push_str("}\n");
        }
        if !self.strs.is_empty() {
            out.push_str("\npp_strs! {\n");
            for (i, lit) in self.strs.iter().enumerate() {
                let s = lit
                    .strip_prefix("LString::new(")
                    .and_then(|r| r.strip_suffix(')'))
                    .unwrap_or(lit);
                out.push_str(&format!("    PP_S{i} = {s};\n"));
            }
            out.push_str("}\n");
        }
        out
    }
}

/// spec 023 FR68: `text` with every line longer than `width` broken after a `; ` or `, ` outside
/// string and character literals, its continuation lines indented by eight spaces (the macro
/// invocations' items: whitespace between tokens is free, and rustfmt leaves them as written).
pub(crate) fn wrap_long_lines(text: &str, width: usize) -> String {
    wrap_long_lines_with(text, width, false)
}

/// [`wrap_long_lines`], breaking after an opening `(` too when `parens` (spec 016: a
/// derived file's long qualified paths reach their first `,` late).
pub(crate) fn wrap_long_lines_with(text: &str, width: usize, parens: bool) -> String {
    let mut out = String::with_capacity(text.len() + text.len() / 16);
    for line in text.lines() {
        // a comment (`/// doc`) stays whole: its continuation would be code
        if line.len() <= width || line.trim_start().starts_with("//") {
            out.push_str(line);
            out.push('\n');
            continue;
        }
        let indent = "        ";
        let mut start = 0;
        let mut last_break = None;
        let (mut in_str, mut escaped) = (false, false);
        let bytes = line.as_bytes();
        let mut i = 0;
        while i < bytes.len() {
            let c = bytes[i];
            if in_str {
                match c {
                    _ if escaped => escaped = false,
                    b'\\' => escaped = true,
                    b'"' => in_str = false,
                    _ => {}
                }
            } else if c == b'"' {
                in_str = true;
            } else if c == b'\'' && i + 2 < bytes.len() && bytes[i + 2] == b'\'' {
                // a character literal (`'x'`): skip it
                i += 2;
            } else if (c == b';' || c == b',') && bytes.get(i + 1) == Some(&b' ') {
                // the separator ends the line; its space goes
                last_break = Some((i + 1, i + 2));
            } else if parens && c == b'(' && !matches!(bytes.get(i + 1), Some(b')') | None) {
                last_break = Some((i + 1, i + 1));
            }
            let taken = if start == 0 { 0 } else { indent.len() };
            // A break taken at a separator moves `start` past its space, so `i` may be `start - 1`.
            if i + taken > start + width
                && let Some((b, next)) = last_break.take()
                && b > start
            {
                if start > 0 {
                    out.push_str(indent);
                }
                out.push_str(line[start..b].trim_end());
                out.push('\n');
                start = next;
            }
            i += 1;
        }
        if start > 0 {
            out.push_str(indent);
        }
        out.push_str(&line[start..]);
        out.push('\n');
    }
    out
}

/// The first `pat` in `text` that starts a call (not the tail of a longer identifier).
fn find_call(text: &str, pat: &str) -> Option<usize> {
    let mut from = 0;
    while let Some(i) = text[from..].find(pat) {
        let at = from + i;
        let prev = text[..at].chars().next_back();
        if !prev.is_some_and(|c| c.is_alphanumeric() || c == '_' || c == ':') || pat.contains("::")
        {
            return Some(at);
        }
        from = at + pat.len();
    }
    None
}

/// The length of a Rust string literal at the start of `s` (`"…"`, with escapes).
fn quoted_len(s: &str) -> Option<usize> {
    let mut chars = s.char_indices();
    if chars.next()?.1 != '"' {
        return None;
    }
    let mut escaped = false;
    for (i, c) in chars {
        match c {
            _ if escaped => escaped = false,
            '\\' => escaped = true,
            '"' => return Some(i + 1),
            _ => {}
        }
    }
    None
}

/// The length of `name(&["a", "b"])` at the start of `s`: string literals only.
fn name_literal_len(s: &str) -> Option<usize> {
    let mut i = "name(&[".len();
    loop {
        let rest = &s[i..];
        let skip = rest.len() - rest.trim_start_matches([' ', ',']).len();
        i += skip;
        let rest = &s[i..];
        if let Some(r) = rest.strip_prefix("])") {
            let _ = r;
            return Some(i + 2);
        }
        i += quoted_len(rest)?;
    }
}

/// The length of `LString::new("…")` at the start of `s`.
fn str_literal_len(s: &str) -> Option<usize> {
    let i = "LString::new(".len();
    let q = quoted_len(&s[i..])?;
    s[i + q..].starts_with(')').then_some(i + q + 1)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR1: a pretty-printer module reaches slean-lean's direct formatters as its crate can:
    /// `crate::pp::direct` in slean-lean, `slean_lean::pp::direct` in a crate depending on it, else a local
    /// module registering nothing.
    #[test]
    fn direct_formatters_follow_the_output_crate() {
        let text = "fn f(x: slean_lean::pp::direct::DirectFormatter) {}\n".to_string();
        assert_eq!(
            direct_module_in(text.clone(), "slean-lean", false),
            "fn f(x: crate::pp::direct::DirectFormatter) {}\n"
        );
        assert_eq!(direct_module_in(text.clone(), "slean-lake", true), text);
        let shimmed = direct_module_in(text, "slean-init", false);
        assert!(
            shimmed.starts_with("fn f(x: direct::DirectFormatter) {}\n"),
            "{shimmed}"
        );
        assert!(shimmed.contains("mod direct {"), "{shimmed}");
    }

    fn monadic(path: &str, monad: &str, borrowed: &[bool]) -> Callee {
        Callee {
            path: path.into(),
            is_static: false,
            monad: Some(monad.into()),
            types: Vec::new(),
            borrowed: borrowed.to_vec(),
        }
    }

    /// spec 023 FR94: a printer is registered under the kind of the node its parser builds:
    /// `tacticSeqIndentGt`'s builds a `tacticSeq` (`node`, under `withAntiquot`).
    #[test]
    fn a_printer_is_keyed_by_the_node_its_parser_builds() {
        let call = |f: &str, args| Term::Call(format!("Lean.PrettyPrinter.Formatter.{f}"), args);
        let name = |s: &str| Term::Name(s.split('.').map(String::from).collect());
        let body = || Term::Ref("Lean.Parser.Tactic.tacticSeqBracketed.formatter".into());
        let t = call(
            "withAntiquot.formatter",
            vec![
                call("mkAntiquot.formatter", vec![]),
                call(
                    "node.formatter",
                    vec![name("Lean.Parser.Tactic.tacticSeq"), body()],
                ),
            ],
        );
        assert_eq!(
            node_kind(&t).as_deref(),
            Some("Lean.Parser.Tactic.tacticSeq")
        );
        assert_eq!(node_kind(&body()), None);
    }

    /// spec 023 FR62: a formatter definition becomes a call of its head combinator with the
    /// monad handle, a formatter argument a boxed closure over its own code, a definition of the
    /// module a direct call; a lambda passed to `withFn.formatter` (never run) is any object;
    /// `andthen p₁ p₂` runs `p₂`, then `p₁`, inline.
    #[test]
    fn formatters_become_handle_calls_and_closures() {
        let mut calls = BTreeMap::new();
        calls.insert(
            "Lean.PrettyPrinter.Formatter.andthen.formatter".to_string(),
            monadic(
                "crate::pp::formatter::andthen_formatter",
                "FormatterM",
                &[true, false, false],
            ),
        );
        calls.insert(
            "Lean.PrettyPrinter.Formatter.withFn.formatter".to_string(),
            monadic(
                "crate::pp::formatter::with_fn_formatter",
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
            statics: None,
        };
        let out = c.run(&t);
        assert!(missing.is_empty(), "{missing:?}");
        assert_eq!(
            out,
            "{ crate::pp::formatter::with_fn_formatter(m, Obj::boxed(0), \
             fclo((), |m, ()| term_argument_formatter(m))).map(drop)?; \
             term_argument_formatter(m) }"
        );
        // a lambda anywhere else leaves the definition out
        let bad = Term::Call(
            "Lean.PrettyPrinter.Formatter.andthen.formatter".into(),
            vec![Term::Unsupported("a lambda".into()), Term::Ref("x".into())],
        );
        assert!(!pp_supported(&bad));
    }
}

#[cfg(test)]
mod wrap_tests {
    use super::wrap_long_lines;

    /// spec 023 FR68: a long item line breaks after `; ` or `, ` outside literals; comments and
    /// short lines stay whole.
    #[test]
    fn long_lines_break_outside_literals() {
        let long = format!(
            "    F PP_C0 pp_c0 |m| {{ a(m, \"x; y, z\")?; {}b(m) }};",
            "c(m, 1)?; ".repeat(20)
        );
        let doc = format!("/// {}", "w, ".repeat(60));
        let text = format!("{long}\n{doc}\nshort;\n");
        let out = wrap_long_lines(&text, 60);
        assert!(
            out.lines().all(|l| l.len() <= 70 || l.starts_with("///")),
            "{out}"
        );
        assert!(out.contains("\"x; y, z\""), "a literal stays whole: {out}");
        assert!(out.contains(&doc), "a comment stays whole");
        assert!(out.ends_with("short;\n"));
        let joined: String = out.split_whitespace().collect();
        let orig: String = text.split_whitespace().collect();
        assert_eq!(joined, orig, "only whitespace changes");
        // spec 016: after an opening parenthesis too, when asked.
        let call = format!("    {}f(a, b);", "x".repeat(70));
        let out = super::wrap_long_lines_with(&call, 60, true);
        assert!(
            out.starts_with(&format!("    {}f(\n", "x".repeat(70))),
            "{out}"
        );
        let joined: String = out.split_whitespace().collect();
        assert_eq!(joined, call.split_whitespace().collect::<String>());
    }
}
