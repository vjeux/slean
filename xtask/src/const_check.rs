//! `cargo xtask const-check [--crate C] [--filter TEXT] [--strict] [--quiet]` (spec 036 FR5): every
//! `lean_const!` of `ports/` that stands for a Lean constant, compared with that constant's closed
//! term in this branch's Lean IR (`$LEAN_SYSROOT`'s `.ir` files).
//!
//! A closed constant is transcribed from the IR of the release it was generated for. When a later
//! release changes the layout of a structure it builds (a field added or removed, a constructor
//! renumbered), the transcription still compiles and builds the old shape, and the first read of
//! the object panics or misreads: 4.36's `instInhabitedMetavarContext` had a twelfth field v4.37's
//! `MetavarContext` does not, and every elaboration crashed. abi-verify checks signatures and
//! port-drift Lean sources; neither sees a constant whose own source did not change.
//!
//! Both sides become a canonical term: constructors (tag, object fields, the scalar bytes they
//! set), numbers, strings, names (`Name.mkStr…`/`mkNum` chains, `printed_name`), calls and partial
//! applications by C symbol (an `@[extern]` function by its C name, without its erased
//! arguments; an `@[export]`ed one by its export name), and references to other constants by C symbol. `_closed_N` terms are inlined on
//! both sides (releases number them differently), and a reference on one side is resolved to the
//! constant's value when the other side has the value. A Rust body the reader cannot read is
//! listed apart, as is a constant the IR does not have.

use proc_macro2::{TokenStream, TokenTree};
use rayon::prelude::*;
use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};
use syn::parse::{Parse, ParseStream};

pub const USAGE: &str = "  const-check [--crate C] [--filter TEXT] [--strict] [--quiet]
      Compare every lean_const! of ports/ that names a Lean constant with that constant's closed
      term in this branch's IR ($LEAN_SYSROOT, else elan's toolchain): constructor tags, object
      fields and scalar bytes, numbers, strings, names, called functions and their arguments
      (`_closed_N` terms inlined on both sides). Lists the mismatches by module, the Rust bodies
      it cannot read, and the constants the IR does not have. --crate keeps one crate, --filter
      the constants whose Lean name contains TEXT, --strict fails on any mismatch or missing
      constant, --quiet leaves out the bodies not read (pre-push runs --strict --quiet).
  const-check --emit <Module> <decl>... [--into FILE]
      Print the `lean_consts` module of the named constants of <Module> (Lean names or C symbols)
      and every closed term of the module they reach, transcribed from the IR as `lean_const!`
      items (the constants a compiled program reads that no Rust computes yet). --into adds to
      FILE's `lean_consts` module the items, imports and globals it lacks.
";

/// A canonical closed term.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Term {
    /// A number: a `Nat` literal, a boxed scalar, or a constructor without fields (its tag).
    Num(String),
    Str(String),
    Name(Vec<NameComp>),
    Ctor {
        tag: u32,
        fields: Vec<Term>,
        /// Bytes of scalars (`usize` fields included).
        scalar_size: u32,
        /// The scalars set, by byte offset in the scalar area.
        scalars: BTreeMap<u32, String>,
    },
    /// A call of a function by C symbol.
    Call(String, Vec<Term>),
    /// A partial application by C symbol.
    Pap(String, Vec<Term>),
    /// Another constant, by C symbol.
    Ref(String),
    /// A field of a value the reader does not build (`.field(i)`, `proj[i]`).
    Proj(u32, Box<Term>),
    /// An array literal (`#[a, b]`: pushes onto an empty array, `mkArray n v`, `from_vec`).
    Array(Vec<Term>),
    /// What the reader could not read.
    Opaque(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum NameComp {
    Str(String),
    Num(u64),
}

impl Term {
    /// The anonymous name is `box(0)`.
    fn normalize(self) -> Term {
        match self {
            Term::Name(c) if c.is_empty() => Term::Num("0".into()),
            Term::Ctor {
                tag,
                fields,
                scalar_size,
                scalars,
            } => Term::Ctor {
                tag,
                fields: fields.into_iter().map(Term::normalize).collect(),
                scalar_size,
                scalars,
            },
            // An empty array (its capacity is only a size hint), pushes onto an array literal, and
            // `mkArray n v` are array literals.
            Term::Call(f, _) if f == "lean_mk_empty_array_with_capacity" => Term::Array(Vec::new()),
            Term::Call(f, a) if f == "lean_array_push" && a.len() == 2 => {
                let mut a: Vec<Term> = a.into_iter().map(Term::normalize).collect();
                let v = a.pop().expect("two arguments");
                match a.pop().expect("two arguments") {
                    Term::Array(mut xs) => {
                        xs.push(v);
                        Term::Array(xs)
                    }
                    arr => Term::Call(f, vec![arr, v]),
                }
            }
            Term::Call(f, a) if f == "lean_mk_array" && a.len() == 2 => {
                let a: Vec<Term> = a.into_iter().map(Term::normalize).collect();
                match &a[0] {
                    Term::Num(n) if n.parse::<usize>().is_ok_and(|n| n <= 4096) => {
                        Term::Array(vec![a[1].clone(); n.parse().expect("a number")])
                    }
                    _ => Term::Call(f, a),
                }
            }
            Term::Call(f, a) => Term::Call(f, a.into_iter().map(Term::normalize).collect()),
            Term::Array(xs) => Term::Array(xs.into_iter().map(Term::normalize).collect()),
            Term::Proj(i, t) => Term::Proj(i, Box::new(t.normalize())),
            Term::Pap(f, a) => Term::Pap(f, a.into_iter().map(Term::normalize).collect()),
            t => t,
        }
    }

    fn is_opaque(&self) -> bool {
        match self {
            Term::Opaque(_) => true,
            Term::Ctor { fields, .. } => fields.iter().any(Term::is_opaque),
            Term::Call(_, a) | Term::Pap(_, a) | Term::Array(a) => a.iter().any(Term::is_opaque),
            Term::Proj(_, t) => t.is_opaque(),
            _ => false,
        }
    }

    fn short(&self) -> String {
        match self {
            Term::Num(n) => n.clone(),
            Term::Str(s) => format!("{s:?}"),
            Term::Name(c) => format!(
                "`{}",
                c.iter()
                    .map(|c| match c {
                        NameComp::Str(s) => s.clone(),
                        NameComp::Num(n) => n.to_string(),
                    })
                    .collect::<Vec<_>>()
                    .join(".")
            ),
            Term::Ctor {
                tag,
                fields,
                scalar_size,
                ..
            } => format!(
                "ctor {tag} ({} fields, {scalar_size} scalar bytes)",
                fields.len()
            ),
            Term::Call(f, a) => format!("{f}({} args)", a.len()),
            Term::Pap(f, a) => format!("pap {f}({} args)", a.len()),
            Term::Ref(s) => format!("&{s}"),
            Term::Proj(i, t) => format!("{}.{i}", t.short()),
            Term::Array(xs) => format!("#[{} elements]", xs.len()),
            Term::Opaque(s) => format!("<{s}>"),
        }
    }
}

/// Compares a Rust term with an IR term, resolving a reference on one side to the referenced
/// constant's value when the other side has a value.
struct Compare<'a> {
    rust_resolve: &'a mut dyn FnMut(&str) -> Option<Term>,
    ir_resolve: &'a mut dyn FnMut(&str) -> Option<Term>,
    depth: usize,
}

impl Compare<'_> {
    fn unit_args(a: &[Term]) -> bool {
        a.iter().all(|t| *t == Term::Num("0".into()))
    }

    /// The first difference between the Rust term `r` and the IR term `i`, with its path.
    fn diff(&mut self, r: &Term, i: &Term, path: &str) -> Option<String> {
        let mismatch = || {
            Some(format!(
                "{path}: Rust has {}, the IR {}",
                r.short(),
                i.short()
            ))
        };
        match (r, i) {
            _ if r == i => None,
            // A constant read by a call with only erased or unit arguments.
            (Term::Ref(a), Term::Call(b, args)) | (Term::Call(a, args), Term::Ref(b))
                if a == b && Self::unit_args(args) =>
            {
                None
            }
            (Term::Ref(a), _) if self.depth < 16 => {
                let a = a.clone();
                match (self.rust_resolve)(&a) {
                    Some(t) => {
                        self.depth += 1;
                        let d = self.diff(&t, i, path);
                        self.depth -= 1;
                        d
                    }
                    None => match i {
                        Term::Ref(b) => {
                            let b = b.clone();
                            match (self.ir_resolve)(&b) {
                                Some(t) => {
                                    self.depth += 1;
                                    let d = self.diff(r, &t, path);
                                    self.depth -= 1;
                                    d
                                }
                                None => mismatch(),
                            }
                        }
                        _ => mismatch(),
                    },
                }
            }
            (_, Term::Ref(b)) if self.depth < 16 => {
                let b = b.clone();
                match (self.ir_resolve)(&b) {
                    Some(t) => {
                        self.depth += 1;
                        let d = self.diff(r, &t, path);
                        self.depth -= 1;
                        d
                    }
                    None => mismatch(),
                }
            }
            (
                Term::Ctor {
                    tag: t1,
                    fields: f1,
                    scalar_size: s1,
                    scalars: c1,
                },
                Term::Ctor {
                    tag: t2,
                    fields: f2,
                    scalar_size: s2,
                    scalars: c2,
                },
            ) => {
                if t1 != t2 || f1.len() != f2.len() || s1 != s2 {
                    return Some(format!(
                        "{path}: Rust builds {}, the IR {}",
                        r.short(),
                        i.short()
                    ));
                }
                if c1 != c2 {
                    return Some(format!(
                        "{path}: Rust sets the scalars {c1:?}, the IR {c2:?}"
                    ));
                }
                f1.iter()
                    .zip(f2)
                    .enumerate()
                    .find_map(|(k, (a, b))| self.diff(a, b, &format!("{path}.{k}")))
            }
            (Term::Array(a1), Term::Array(a2)) if a1.len() == a2.len() => a1
                .iter()
                .zip(a2)
                .enumerate()
                .find_map(|(k, (a, b))| self.diff(a, b, &format!("{path}[{k}]"))),
            (Term::Proj(i1, t1), Term::Proj(i2, t2)) if i1 == i2 => {
                self.diff(t1, t2, &format!("{path}.proj{i1}"))
            }
            (Term::Call(g1, a1), Term::Call(g2, a2)) | (Term::Pap(g1, a1), Term::Pap(g2, a2))
                if g1 == g2 && a1.len() == a2.len() =>
            {
                a1.iter()
                    .zip(a2)
                    .enumerate()
                    .find_map(|(k, (a, b))| self.diff(a, b, &format!("{path}.arg{k}")))
            }
            _ => mismatch(),
        }
    }
}

// ---- The Rust side -------------------------------------------------------------------------

/// A `lean_const! { #[…] vis ident "Lean.Name" = body }`.
struct ConstDef {
    attrs: Vec<syn::Attribute>,
    ident: syn::Ident,
    lean: Option<String>,
    body: syn::Expr,
}

impl Parse for ConstDef {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let attrs = input.call(syn::Attribute::parse_outer)?;
        let _vis: syn::Visibility = input.parse()?;
        let ident: syn::Ident = input.parse()?;
        let lean = if input.peek(syn::LitStr) {
            Some(input.parse::<syn::LitStr>()?.value())
        } else {
            None
        };
        input.parse::<syn::Token![=]>()?;
        let body: syn::Expr = input.parse()?;
        Ok(ConstDef {
            attrs,
            ident,
            lean,
            body,
        })
    }
}

/// A `lean_const!` of a crate.
struct RustConst {
    file: PathBuf,
    line: usize,
    lean: String,
    module: Option<String>,
    body: syn::Expr,
}

/// A file's `import!`ed functions (C symbol, and whether a `pap fn`) and `global!` statics (C
/// symbol), by Rust name.
#[derive(Default)]
struct FileScope {
    imports: HashMap<String, (String, bool)>,
    globals: HashMap<String, String>,
    /// `const NAME: T = <expr>;` items.
    consts: HashMap<String, syn::Expr>,
    /// Functions without parameters, whose body a constant may call.
    helpers: HashMap<String, syn::Block>,
}

/// The `lean_const!`s of the crates of `ports/`, and each file's scope.
#[derive(Default)]
struct RustSide {
    /// By function name (several crates may reuse a name; the first is kept).
    consts: HashMap<String, RustConst>,
    scopes: HashMap<PathBuf, FileScope>,
    /// The constants by C symbol (`l_` symbols).
    by_symbol: HashMap<String, String>,
}

fn rust_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    for e in rd.flatten() {
        let p = e.path();
        if p.is_dir() {
            rust_files(&p, out);
        } else if p.extension().is_some_and(|x| x == "rs") {
            out.push(p);
        }
    }
}

/// `#[lean_export("<decl>", module = "<M>", …)]`'s module.
fn export_module(attrs: &[syn::Attribute]) -> Option<String> {
    for a in attrs {
        if a.path()
            .segments
            .last()
            .is_none_or(|s| s.ident != "lean_export")
        {
            continue;
        }
        let args = a
            .parse_args_with(
                syn::punctuated::Punctuated::<syn::Expr, syn::Token![,]>::parse_terminated,
            )
            .ok()?;
        for e in args {
            if let syn::Expr::Assign(asg) = e
                && let syn::Expr::Path(p) = &*asg.left
                && p.path.is_ident("module")
                && let syn::Expr::Lit(syn::ExprLit {
                    lit: syn::Lit::Str(s),
                    ..
                }) = &*asg.right
            {
                return Some(s.value());
            }
        }
    }
    None
}

/// `import! { fn f(…) -> T = "sym"; pap fn p(…) -> T = "sym" / N; … }` and `global! { pub static
/// G: T = "sym"; … }` into `scope`.
fn parse_scope_macro(ts: TokenStream, scope: &mut FileScope) {
    let toks: Vec<TokenTree> = ts.into_iter().collect();
    let (mut name, mut pap, mut is_static) = (None::<String>, false, false);
    for (k, t) in toks.iter().enumerate() {
        match t {
            TokenTree::Ident(i) if i == "pap" => pap = true,
            TokenTree::Ident(i) if i == "fn" || i == "static" => {
                is_static = i == "static";
                if let Some(TokenTree::Ident(n)) = toks.get(k + 1) {
                    name = Some(n.to_string());
                }
            }
            TokenTree::Punct(p) if p.as_char() == '=' => {
                if let (Some(n), Some(TokenTree::Literal(l))) = (&name, toks.get(k + 1)) {
                    let s = l.to_string();
                    if let Some(sym) = s.strip_prefix('"').and_then(|s| s.strip_suffix('"')) {
                        if is_static {
                            scope.globals.insert(n.clone(), sym.to_string());
                        } else {
                            scope.imports.insert(n.clone(), (sym.to_string(), pap));
                        }
                    }
                }
            }
            TokenTree::Punct(p) if p.as_char() == ';' => {
                name = None;
                pap = false;
                is_static = false;
            }
            _ => {}
        }
    }
}

fn collect_items(items: &[syn::Item], file: &Path, side: &mut RustSide) {
    for it in items {
        match it {
            syn::Item::Mod(m) => {
                if let Some((_, items)) = &m.content {
                    collect_items(items, file, side);
                }
            }
            syn::Item::Const(c) => {
                let scope = side.scopes.entry(file.to_path_buf()).or_default();
                scope.consts.insert(c.ident.to_string(), (*c.expr).clone());
            }
            syn::Item::Fn(f) if f.sig.inputs.is_empty() => {
                let scope = side.scopes.entry(file.to_path_buf()).or_default();
                scope
                    .helpers
                    .insert(f.sig.ident.to_string(), (*f.block).clone());
            }
            syn::Item::Macro(m) => {
                let Some(last) = m.mac.path.segments.last() else {
                    continue;
                };
                if last.ident == "import" || last.ident == "global" {
                    let scope = side.scopes.entry(file.to_path_buf()).or_default();
                    parse_scope_macro(m.mac.tokens.clone(), scope);
                } else if last.ident == "lean_const"
                    && let Ok(c) = syn::parse2::<ConstDef>(m.mac.tokens.clone())
                    && let Some(lean) = c.lean
                {
                    let line = m.mac.path.segments[0].ident.span().start().line;
                    side.scopes.entry(file.to_path_buf()).or_default();
                    side.consts.entry(c.ident.to_string()).or_insert(RustConst {
                        file: file.to_path_buf(),
                        line,
                        module: export_module(&c.attrs),
                        lean,
                        body: c.body,
                    });
                }
            }
            _ => {}
        }
    }
}

/// The C symbol of a Lean constant `lean` of a module whose symbols take `prefix`.
fn symbol(lean: &str, prefix: &str) -> String {
    slean_ir::name::Name::parse_escaped(lean).mangle(prefix)
}

/// Whether the C symbol is a Lean function that builds a name: `Some(true)` for the `mkStrN`
/// family (one string component per argument), `Some(false)` for `mkStr p s`/`mkNum p n`.
fn name_builder(sym: &str) -> Option<bool> {
    match sym {
        "l_Lean_Name_mkStr"
        | "l_Lean_Name_str___override"
        | "l_Lean_Name_mkNum"
        | "l_Lean_Name_num___override"
        | "lean_name_mk_string"
        | "lean_name_mk_numeral" => Some(false),
        "l_Lean_Name_mkSimple" => Some(true),
        _ => sym
            .strip_prefix("l_Lean_Name_mkStr")
            .and_then(|n| n.parse::<usize>().ok())
            .map(|_| true),
    }
}

/// The name a builder makes from its arguments.
fn build_name(sym: &str, args: Vec<Term>) -> Term {
    let comp = |t: &Term| match t {
        Term::Str(s) => Some(NameComp::Str(s.clone())),
        Term::Num(n) => n.parse().ok().map(NameComp::Num),
        _ => None,
    };
    match name_builder(sym) {
        Some(true) => {
            let comps: Option<Vec<NameComp>> = args.iter().map(comp).collect();
            comps.map_or_else(|| Term::Call(sym.to_string(), args), Term::Name)
        }
        Some(false) if args.len() == 2 => {
            let mut prefix = match &args[0] {
                Term::Name(c) => c.clone(),
                Term::Num(n) if n == "0" => Vec::new(),
                _ => return Term::Call(sym.to_string(), args),
            };
            match comp(&args[1]) {
                Some(c) => {
                    prefix.push(c);
                    Term::Name(prefix)
                }
                None => Term::Call(sym.to_string(), args),
            }
        }
        _ => Term::Call(sym.to_string(), args),
    }
}

struct RustEval<'a> {
    side: &'a RustSide,
    scope: &'a FileScope,
    prefix: &'a str,
    depth: usize,
    /// `let f = c_constant;` bindings, called later as `f()`.
    aliases: HashMap<String, String>,
}

impl<'a> RustEval<'a> {
    /// Every file with a constant has a scope (`collect_items`).
    fn for_const(side: &'a RustSide, k: &RustConst, prefix: &'a str, depth: usize) -> Self {
        RustEval {
            side,
            scope: &side.scopes[&k.file],
            prefix,
            depth,
            aliases: HashMap::new(),
        }
    }

    fn lit_u64(e: &syn::Expr) -> Option<u64> {
        match e {
            syn::Expr::Lit(syn::ExprLit {
                lit: syn::Lit::Int(i),
                ..
            }) => i.base10_parse().ok(),
            syn::Expr::Cast(c) => Self::lit_u64(&c.expr),
            syn::Expr::Paren(p) => Self::lit_u64(&p.expr),
            _ => None,
        }
    }

    fn block(&mut self, b: &syn::Block, env: &mut HashMap<String, Term>) -> Term {
        let mut last = Term::Opaque("empty block".into());
        for s in &b.stmts {
            match s {
                syn::Stmt::Local(l) => {
                    let syn::Pat::Ident(p) = &l.pat else {
                        return Term::Opaque("let pattern".into());
                    };
                    if let Some(i) = &l.init
                        && let syn::Expr::Path(fp) = &*i.expr
                        && let Some(seg) = fp.path.segments.last()
                        && (self.side.consts.contains_key(&seg.ident.to_string())
                            || self.scope.imports.contains_key(&seg.ident.to_string()))
                    {
                        self.aliases
                            .insert(p.ident.to_string(), seg.ident.to_string());
                        continue;
                    }
                    let v = match &l.init {
                        Some(i) => self.expr(&i.expr, env),
                        None => Term::Opaque("let without value".into()),
                    };
                    env.insert(p.ident.to_string(), v);
                }
                syn::Stmt::Expr(e, None) => last = self.expr(e, env),
                syn::Stmt::Expr(e, Some(_)) => {
                    let _ = self.expr(e, env);
                }
                syn::Stmt::Item(_) => {}
                syn::Stmt::Macro(_) => return Term::Opaque("macro statement".into()),
            }
        }
        last
    }

    fn expr(&mut self, e: &syn::Expr, env: &mut HashMap<String, Term>) -> Term {
        match e {
            syn::Expr::Block(b) => {
                let mut inner = env.clone();
                self.block(&b.block, &mut inner)
            }
            syn::Expr::Paren(p) => self.expr(&p.expr, env),
            syn::Expr::Reference(r) => self.expr(&r.expr, env),
            syn::Expr::Group(g) => self.expr(&g.expr, env),
            syn::Expr::Cast(c) => self.expr(&c.expr, env),
            syn::Expr::Lit(l) => match &l.lit {
                syn::Lit::Str(s) => Term::Str(s.value()),
                syn::Lit::Int(i) => Term::Num(i.base10_digits().to_string()),
                syn::Lit::Bool(b) => Term::Num((b.value as u8).to_string()),
                _ => Term::Opaque("literal".into()),
            },
            syn::Expr::Path(p) => {
                let n = p
                    .path
                    .segments
                    .last()
                    .map(|s| s.ident.to_string())
                    .unwrap_or_default();
                if let Some(t) = env.get(&n) {
                    return t.clone();
                }
                match self.scope.consts.get(&n) {
                    Some(e) if self.depth < 64 => {
                        self.depth += 1;
                        let t = self.expr(&e.clone(), &mut HashMap::new());
                        self.depth -= 1;
                        t
                    }
                    _ => Term::Opaque(format!("variable {n}")),
                }
            }
            syn::Expr::Macro(m) if m.mac.path.is_ident("vec") => {
                // `vec![a, b]` and `vec![x; n]`.
                let toks = &m.mac.tokens;
                if let Ok(arr) = syn::parse2::<syn::ExprArray>(quote::quote!([#toks])) {
                    return Term::Array(arr.elems.iter().map(|e| self.expr(e, env)).collect());
                }
                if let Ok(rep) = syn::parse2::<syn::ExprRepeat>(quote::quote!([#toks]))
                    && let Term::Num(n) = self.expr(&rep.len, env)
                    && let Ok(n) = n.parse::<usize>()
                    && n <= 4096
                {
                    let v = self.expr(&rep.expr, env);
                    return Term::Array(vec![v; n]);
                }
                Term::Opaque("vec!".into())
            }
            syn::Expr::Binary(b) => {
                let (l, r) = (self.expr(&b.left, env), self.expr(&b.right, env));
                let (Term::Num(l), Term::Num(r)) = (&l, &r) else {
                    return Term::Opaque("binary operation".into());
                };
                let (Ok(l), Ok(r)) = (l.parse::<u128>(), r.parse::<u128>()) else {
                    return Term::Opaque("binary operands".into());
                };
                let v = match b.op {
                    syn::BinOp::Shl(_) if r < 128 => l.checked_shl(r as u32),
                    syn::BinOp::Mul(_) => l.checked_mul(r),
                    syn::BinOp::Add(_) => l.checked_add(r),
                    syn::BinOp::Sub(_) => l.checked_sub(r),
                    _ => None,
                };
                v.map_or_else(
                    || Term::Opaque("binary operation".into()),
                    |v| Term::Num(v.to_string()),
                )
            }
            syn::Expr::Array(arr) => {
                Term::Array(arr.elems.iter().map(|e| self.expr(e, env)).collect())
            }
            syn::Expr::MethodCall(m) => {
                let method = m.method.to_string();
                match method.as_str() {
                    "finish" | "clone" | "into_obj" | "into" | "to_owned" | "ctor" | "expect"
                    | "unwrap" | "to_u64" => self.expr(&m.receiver, env),
                    "field" if m.args.len() == 1 => {
                        let recv = self.expr(&m.receiver, env);
                        match (Self::lit_u64(&m.args[0]), recv) {
                            (Some(i), Term::Ctor { fields, .. }) => fields
                                .get(i as usize)
                                .cloned()
                                .unwrap_or_else(|| Term::Opaque("field".into())),
                            (Some(i), t) => Term::Proj(i as u32, Box::new(t)),
                            _ => Term::Opaque(".field() index".into()),
                        }
                    }
                    // A `global!` static: the constant it holds.
                    "get" if m.args.is_empty() => match &*m.receiver {
                        syn::Expr::Path(p) => {
                            let n = p
                                .path
                                .segments
                                .last()
                                .map(|s| s.ident.to_string())
                                .unwrap_or_default();
                            match self.scope.globals.get(&n) {
                                Some(sym) => Term::Ref(sym.clone()),
                                None => Term::Opaque(format!("{n}.get()")),
                            }
                        }
                        _ => Term::Opaque(".get()".into()),
                    },
                    // `Array.push` (`lean_array_push`).
                    "push" if m.args.len() == 1 => {
                        let recv = self.expr(&m.receiver, env);
                        let v = self.expr(&m.args[0], env);
                        Term::Call("lean_array_push".into(), vec![recv, v])
                    }
                    // `.usize(i, v)` sets the `i`th `usize` field, the first words of the scalars.
                    "u8" | "u16" | "u32" | "u64" | "f64" | "f32" | "usize" => {
                        let recv = self.expr(&m.receiver, env);
                        let (Some(off), Some(v)) = (
                            m.args
                                .first()
                                .and_then(Self::lit_u64)
                                .map(|o| if method == "usize" { 8 * o } else { o }),
                            m.args.get(1).map(|a| self.expr(a, env)),
                        ) else {
                            return Term::Opaque(format!(".{method} arguments"));
                        };
                        match recv {
                            Term::Ctor {
                                tag,
                                fields,
                                scalar_size,
                                mut scalars,
                            } => {
                                let v = match v {
                                    Term::Num(n) => n,
                                    t => t.short(),
                                };
                                scalars.insert(off as u32, v);
                                Term::Ctor {
                                    tag,
                                    fields,
                                    scalar_size,
                                    scalars,
                                }
                            }
                            t => Term::Opaque(format!(".{method} on {}", t.short())),
                        }
                    }
                    _ => Term::Opaque(format!(".{method}()")),
                }
            }
            syn::Expr::Call(c) => self.call(c, env),
            _ => Term::Opaque("expression".into()),
        }
    }

    fn call(&mut self, c: &syn::ExprCall, env: &mut HashMap<String, Term>) -> Term {
        let syn::Expr::Path(p) = &*c.func else {
            return Term::Opaque("call of an expression".into());
        };
        let segs: Vec<String> = p
            .path
            .segments
            .iter()
            .map(|s| s.ident.to_string())
            .collect();
        let name = segs.last().cloned().unwrap_or_default();
        let name = self.aliases.get(&name).cloned().unwrap_or(name);
        let parent = segs.len().checked_sub(2).map(|i| segs[i].as_str());
        let args: Vec<&syn::Expr> = c.args.iter().collect();
        match (parent, name.as_str()) {
            (_, "ctor") | (Some("Obj"), "new_ctor") if args.len() == 3 => {
                let (Some(tag), syn::Expr::Array(arr), Some(ss)) =
                    (Self::lit_u64(args[0]), args[1], Self::lit_u64(args[2]))
                else {
                    return Term::Opaque("ctor arguments".into());
                };
                let fields: Vec<Term> = arr.elems.iter().map(|f| self.expr(f, env)).collect();
                if fields.is_empty() && ss == 0 {
                    return Term::Num(tag.to_string());
                }
                Term::Ctor {
                    tag: tag as u32,
                    fields,
                    scalar_size: ss as u32,
                    scalars: BTreeMap::new(),
                }
            }
            (_, "nat" | "boxed") if args.len() == 1 => match Self::lit_u64(args[0]) {
                Some(n) => Term::Num(n.to_string()),
                None => self.expr(args[0], env),
            },
            (Some("Nat"), "from_u64" | "small") if args.len() == 1 => Self::lit_u64(args[0])
                .map_or_else(
                    || Term::Opaque("Nat argument".into()),
                    |n| Term::Num(n.to_string()),
                ),
            (_, "s") | (Some("LString"), "new") if args.len() == 1 => self.expr(args[0], env),
            (_, "obj" | "into_obj" | "from_obj" | "cast" | "cast_ref" | "into_boxed")
                if args.len() == 1 =>
            {
                self.expr(args[0], env)
            }
            // lean-types' `Option.some`, and `Expr.const` (its cached-data override).
            (_, "some") if args.len() == 1 => Term::Ctor {
                tag: 1,
                fields: vec![self.expr(args[0], env)],
                scalar_size: 0,
                scalars: BTreeMap::new(),
            },
            (Some("ExprApi" | "Expr"), "r#const") if args.len() == 2 => Term::Call(
                "l_Lean_Expr_const___override".into(),
                args.iter().map(|a| self.expr(a, env)).collect(),
            ),
            (Some("Name"), "anonymous") => Term::Name(Vec::new()),
            // `Nat::from_limbs(&[l₀, l₁])`: `l₀ + 2⁶⁴ l₁`.
            (Some("Nat"), "from_limbs") if args.len() == 1 => {
                let syn::Expr::Array(arr) = (match args[0] {
                    syn::Expr::Reference(r) => &*r.expr,
                    e => e,
                }) else {
                    return Term::Opaque("from_limbs argument".into());
                };
                let limbs: Option<Vec<u64>> = arr.elems.iter().map(Self::lit_u64).collect();
                match limbs.as_deref() {
                    Some([l0]) => Term::Num(l0.to_string()),
                    Some([l0, l1]) => Term::Num(((*l1 as u128) << 64 | *l0 as u128).to_string()),
                    _ => Term::Opaque("from_limbs".into()),
                }
            }
            (Some("LArray"), "from_vec") if args.len() == 1 => self.expr(args[0], env),
            // `#[]`: `Array.mkEmpty`/`emptyWithCapacity 0` (`lean_mk_empty_array_with_capacity`).
            (Some("LArray"), "new") if args.is_empty() => Term::Call(
                "lean_mk_empty_array_with_capacity".into(),
                vec![Term::Num("0".into())],
            ),
            (_, "printed_name") if args.len() == 1 => match self.expr(args[0], env) {
                Term::Str(s) => Term::Name(
                    s.split('.')
                        .map(|c| match c.parse::<u64>() {
                            Ok(k) => NameComp::Num(k),
                            Err(_) => NameComp::Str(c.to_string()),
                        })
                        .collect(),
                ),
                t => Term::Opaque(format!("printed_name of {}", t.short())),
            },
            _ => {
                let argv: Vec<Term> = args.iter().map(|a| self.expr(a, env)).collect();
                if let Some((sym, pap)) = self.scope.imports.get(&name) {
                    if *pap {
                        return Term::Pap(sym.clone(), argv);
                    }
                    if name_builder(sym).is_some() {
                        return build_name(sym, argv);
                    }
                    if argv.is_empty() {
                        return Term::Ref(sym.clone());
                    }
                    return Term::Call(sym.clone(), argv);
                }
                if argv.is_empty()
                    && let Some(b) = self.scope.helpers.get(&name)
                    && self.depth < 64
                {
                    self.depth += 1;
                    let t = self.block(&b.clone(), &mut HashMap::new());
                    self.depth -= 1;
                    return t;
                }
                if let Some(k) = self.side.consts.get(&name) {
                    if k.lean.contains("._closed_") && self.depth < 64 {
                        let mut inner =
                            RustEval::for_const(self.side, k, self.prefix, self.depth + 1);
                        return inner.expr(&k.body, &mut HashMap::new());
                    }
                    return Term::Ref(symbol(&k.lean, self.prefix));
                }
                Term::Opaque(format!("call {name}"))
            }
        }
    }
}

// ---- The IR side ---------------------------------------------------------------------------

/// The `@[extern]` functions of every module, by Lean name: their C symbols.
/// Every module's `@[extern]` functions by Lean name (their C symbols), and its constants (the
/// declarations without parameters) by C symbol: the module's `.ir` file and the Lean name.
#[allow(clippy::type_complexity)]
pub(crate) fn ir_index(
    lib: &Path,
) -> (HashMap<String, String>, HashMap<String, (PathBuf, String)>) {
    fn ir_files(dir: &Path, out: &mut Vec<PathBuf>) {
        let Ok(rd) = std::fs::read_dir(dir) else {
            return;
        };
        for e in rd.flatten() {
            let p = e.path();
            if p.is_dir() {
                ir_files(&p, out);
            } else if p.extension().is_some_and(|x| x == "ir") {
                out.push(p);
            }
        }
    }
    enum Entry {
        Extern(String, String),
        Constant(String, PathBuf, String),
    }
    let mut files = Vec::new();
    ir_files(lib, &mut files);
    let entries: Vec<Entry> = files
        .par_iter()
        .flat_map_iter(|f| {
            let mut out = Vec::new();
            if let Ok(ir) = slean_ir::load::read_ir_file(f) {
                let prefix = slean_ir::name::package_symbol_prefix(ir.package.as_deref());
                for d in ir.decls {
                    match d {
                        slean_ir::types::Decl::Extern { name, ext, .. } => {
                            let sym = ext.iter().find_map(|e| match e {
                                slean_ir::types::ExternEntry::Standard(_, s) => Some(s.clone()),
                                _ => None,
                            });
                            if let Some(sym) = sym {
                                out.push(Entry::Extern(name.to_string(), sym));
                            }
                        }
                        slean_ir::types::Decl::Fdecl { name, params, .. } if params.is_empty() => {
                            out.push(Entry::Constant(
                                name.mangle(&prefix),
                                f.clone(),
                                name.display_cpp(),
                            ));
                        }
                        _ => {}
                    }
                }
            }
            out
        })
        .collect();
    let (mut externs, mut constants) = (HashMap::new(), HashMap::new());
    for e in entries {
        match e {
            Entry::Extern(n, s) => {
                externs.insert(n, s);
            }
            Entry::Constant(s, f, n) => {
                constants.insert(s, (f, n));
            }
        }
    }
    (externs, constants)
}

struct IrEval<'a> {
    decls: HashMap<String, &'a slean_ir::types::Decl>,
    /// `@[export]` names (an exported function's C symbol).
    fenv: &'a slean_ir::fileenv::FileEnv,
    /// The module's constants by C symbol.
    by_symbol: HashMap<String, String>,
    externs: &'a HashMap<String, String>,
    prefix: String,
    depth: usize,
}

impl IrEval<'_> {
    fn constant(&mut self, name: &str) -> Option<Term> {
        use slean_ir::types::Decl;
        match self.decls.get(name)? {
            Decl::Fdecl { params, body, .. } if params.is_empty() => {
                if self.depth > 64 {
                    return Some(Term::Opaque("closed terms too deep".into()));
                }
                self.depth += 1;
                let t = self.body(body);
                self.depth -= 1;
                Some(t)
            }
            _ => None,
        }
    }

    fn body(&mut self, b: &slean_ir::types::FnBody) -> Term {
        self.run(
            b,
            &mut HashMap::new(),
            &mut HashMap::new(),
            &mut HashMap::new(),
            0,
        )
    }

    /// Runs a closed term's body: straight-line code, and the branches its values decide (a
    /// closed term is persistent, so `isShared` holds and `reset` gives nothing to reuse).
    fn run(
        &mut self,
        b: &slean_ir::types::FnBody,
        env: &mut HashMap<u32, Term>,
        sizes: &mut HashMap<u32, u32>,
        jps: &mut HashMap<u32, (Vec<slean_ir::types::Param>, slean_ir::types::FnBody)>,
        steps: usize,
    ) -> Term {
        use slean_ir::types::{Alt, Arg, Instr, Terminal};
        if steps > 64 {
            return Term::Opaque("IR control flow too deep".into());
        }
        let scalar = |env: &HashMap<u32, Term>, y: &u32| match env.get(y) {
            Some(Term::Num(n)) => n.clone(),
            Some(t) => t.short(),
            None => "?".into(),
        };
        for i in &b.instrs {
            match i {
                Instr::Vdecl(x, _, e) => {
                    match e {
                        slean_ir::types::Expr::Ctor(info, _)
                        | slean_ir::types::Expr::Reuse(_, info, _, _) => {
                            sizes.insert(*x, info.size);
                        }
                        _ => {}
                    }
                    let t = self.expr(e, env);
                    env.insert(*x, t);
                }
                // `sset x[n, off]` writes at `8 * n + off` from the object fields; the Rust
                // `.u8(off)` from the scalar area, after the object fields.
                Instr::SSet(x, n, off, y, _) => {
                    let base = 8 * n.saturating_sub(sizes.get(x).copied().unwrap_or(0));
                    let v = scalar(env, y);
                    if let Some(Term::Ctor { scalars, .. }) = env.get_mut(x) {
                        scalars.insert(base + off, v);
                    }
                }
                Instr::USet(x, n, y) => {
                    let base = 8 * n.saturating_sub(sizes.get(x).copied().unwrap_or(0));
                    let v = scalar(env, y);
                    if let Some(Term::Ctor { scalars, .. }) = env.get_mut(x) {
                        scalars.insert(base, v);
                    }
                }
                Instr::Set(x, i, a) => {
                    let v = Self::arg(env, a);
                    match env.get_mut(x) {
                        Some(Term::Ctor { fields, .. }) if (*i as usize) < fields.len() => {
                            fields[*i as usize] = v;
                        }
                        _ => return Term::Opaque("IR set".into()),
                    }
                }
                Instr::SetTag(x, t) => match env.get_mut(x) {
                    Some(Term::Ctor { tag, .. }) => *tag = *t,
                    _ => return Term::Opaque("IR setTag".into()),
                },
                Instr::Jdecl(j, params, body) => {
                    jps.insert(*j, (params.clone(), body.clone()));
                }
                Instr::Inc { .. } | Instr::Dec { .. } | Instr::Del(_) => {}
            }
        }
        match &b.term {
            Terminal::Ret(Arg::Var(x)) => env
                .get(x)
                .cloned()
                .unwrap_or_else(|| Term::Opaque("IR variable".into())),
            Terminal::Ret(Arg::Erased) => Term::Num("0".into()),
            Terminal::Case { x, alts, .. } => {
                let tag = match env.get(x) {
                    Some(Term::Num(n)) => n.parse::<u32>().ok(),
                    Some(Term::Ctor { tag, .. }) => Some(*tag),
                    _ => None,
                };
                let Some(tag) = tag else {
                    return Term::Opaque("IR case on an unknown value".into());
                };
                let alt = alts
                    .iter()
                    .find(|a| matches!(a, Alt::Ctor(info, _) if info.cidx == tag))
                    .or_else(|| alts.iter().find(|a| matches!(a, Alt::Default(_))));
                match alt {
                    Some(a) => self.run(a.body(), env, sizes, jps, steps + 1),
                    None => Term::Opaque("IR case without a matching alternative".into()),
                }
            }
            Terminal::Jmp(j, args) => {
                let Some((params, body)) = jps.get(j).cloned() else {
                    return Term::Opaque("IR jump".into());
                };
                for (p, a) in params.iter().zip(args) {
                    let v = Self::arg(env, a);
                    env.insert(p.x, v);
                }
                self.run(&body, env, sizes, jps, steps + 1)
            }
            Terminal::Unreachable => Term::Opaque("IR unreachable".into()),
        }
    }

    fn arg(env: &HashMap<u32, Term>, a: &slean_ir::types::Arg) -> Term {
        match a {
            slean_ir::types::Arg::Var(x) => env
                .get(x)
                .cloned()
                .unwrap_or_else(|| Term::Opaque("IR variable".into())),
            slean_ir::types::Arg::Erased => Term::Num("0".into()),
        }
    }

    /// A call's symbol and arguments: an `@[extern]` function's C name, without the erased
    /// arguments its C function does not take.
    fn callee(
        &self,
        f: &slean_ir::name::Name,
        args: &[slean_ir::types::Arg],
        env: &HashMap<u32, Term>,
    ) -> (String, Vec<Term>) {
        use slean_ir::interp::Env as _;
        if let Some(sym) = self.fenv.export_name(f) {
            return (sym, args.iter().map(|a| Self::arg(env, a)).collect());
        }
        match self.externs.get(&f.to_string()) {
            Some(sym) => (
                sym.clone(),
                args.iter()
                    .filter(|a| !matches!(a, slean_ir::types::Arg::Erased))
                    .map(|a| Self::arg(env, a))
                    .collect(),
            ),
            None => (
                f.mangle(&self.prefix),
                args.iter().map(|a| Self::arg(env, a)).collect(),
            ),
        }
    }

    fn expr(&mut self, e: &slean_ir::types::Expr, env: &HashMap<u32, Term>) -> Term {
        use slean_ir::types::{Expr, LitVal};
        let var = |x: &u32| {
            env.get(x)
                .cloned()
                .unwrap_or_else(|| Term::Opaque("IR variable".into()))
        };
        match e {
            Expr::Ctor(info, args) => {
                let scalar_size = 8 * info.usize + info.ssize;
                if args.is_empty() && scalar_size == 0 {
                    return Term::Num(info.cidx.to_string());
                }
                Term::Ctor {
                    tag: info.cidx,
                    fields: args.iter().map(|a| Self::arg(env, a)).collect(),
                    scalar_size,
                    scalars: BTreeMap::new(),
                }
            }
            Expr::Lit(LitVal::Num(n), _) => Term::Num(n.to_decimal()),
            Expr::Lit(LitVal::Str(s), _) => Term::Str(s.clone()),
            Expr::Lit(LitVal::ByteArray(b), _) => {
                Term::Opaque(format!("ByteArray({} bytes)", b.len()))
            }
            Expr::Box(_, x) | Expr::Unbox(x) => var(x),
            Expr::Proj(i, x) => match var(x) {
                Term::Ctor { fields, .. } => fields
                    .get(*i as usize)
                    .cloned()
                    .unwrap_or_else(|| Term::Opaque("projection".into())),
                t => Term::Proj(*i, Box::new(t)),
            },
            Expr::Fap(f, args) => {
                let (sym, argv) = self.callee(f, args, env);
                if name_builder(&sym).is_some() {
                    return build_name(&sym, argv);
                }
                if args.is_empty() {
                    let n = f.display_cpp();
                    if n.contains("._closed_")
                        && let Some(t) = self.constant(&n)
                    {
                        return t;
                    }
                    return Term::Ref(sym);
                }
                Term::Call(sym, argv)
            }
            Expr::Pap(f, args) => {
                let (sym, argv) = self.callee(f, args, env);
                Term::Pap(sym, argv)
            }
            // A closed term is persistent: shared, and `reset` gives nothing to reuse.
            Expr::IsShared(_) => Term::Num("1".into()),
            Expr::Reset(_, _) => Term::Num("0".into()),
            Expr::Reuse(_, info, _, args) => {
                let scalar_size = 8 * info.usize + info.ssize;
                if args.is_empty() && scalar_size == 0 {
                    return Term::Num(info.cidx.to_string());
                }
                Term::Ctor {
                    tag: info.cidx,
                    fields: args.iter().map(|a| Self::arg(env, a)).collect(),
                    scalar_size,
                    scalars: BTreeMap::new(),
                }
            }
            Expr::Ap(f, args) => Term::Call(
                format!("ap {}", var(f).short()),
                args.iter().map(|a| Self::arg(env, a)).collect(),
            ),
            e => Term::Opaque(format!("IR expression {e:?}").chars().take(60).collect()),
        }
    }
}

// ---- The report ----------------------------------------------------------------------------

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    let flag = |f: &str| -> Option<String> {
        args.iter()
            .position(|a| a == f)
            .and_then(|i| args.get(i + 1).cloned())
    };
    if let Some(i) = args.iter().position(|a| a == "--emit") {
        let module = args.get(i + 1).ok_or("--emit needs a module")?;
        let decls: Vec<String> = args[i + 2..]
            .iter()
            .take_while(|a| !a.starts_with("--"))
            .cloned()
            .collect();
        let sysroot = crate::abi_gen::resolve_sysroot()?;
        let lib = sysroot.join("lib").join("lean");
        let into = flag("--into");
        let text = into
            .as_ref()
            .and_then(|f| std::fs::read_to_string(f).ok())
            .unwrap_or_default();
        let emitted = crate::const_emit::emit(&lib, module, &decls, &text)?;
        match into {
            // Into a port's file: its `lean_consts` module gets what it lacks.
            Some(file) => std::fs::write(&file, emitted.merge_into(&text)?)
                .map_err(|e| format!("{file}: {e}"))?,
            None => print!("{}", emitted.module()),
        }
        return Ok(());
    }
    let only = flag("--crate");
    let filter = flag("--filter");
    let strict = args.iter().any(|a| a == "--strict");
    let quiet = args.iter().any(|a| a == "--quiet");
    let root = crate::util::repo_root();
    let sysroot = crate::abi_gen::resolve_sysroot()?;
    let lib = sysroot.join("lib").join("lean");

    // The Rust side, over every crate (constants refer to other crates' constants).
    let mut side = RustSide::default();
    let mut files = Vec::new();
    let Ok(dirs) = std::fs::read_dir(root.join("ports")) else {
        return Err("no ports/".into());
    };
    for d in dirs.flatten() {
        rust_files(&d.path().join("src"), &mut files);
    }
    files.sort();
    for f in &files {
        let Ok(text) = std::fs::read_to_string(f) else {
            continue;
        };
        if !text.contains("lean_const!") && !text.contains("import!") && !text.contains("global!") {
            continue;
        }
        if let Ok(parsed) = syn::parse_file(&text) {
            collect_items(&parsed.items, f, &mut side);
        }
    }
    side.by_symbol = side
        .consts
        .iter()
        .map(|(ident, k)| (symbol(&k.lean, "l_"), ident.clone()))
        .collect();
    let (externs, ir_constants) = ir_index(&lib);

    // The root constants (not `_closed_N`), by module.
    let mut by_module: BTreeMap<String, Vec<&str>> = BTreeMap::new();
    let mut no_module = Vec::new();
    for (ident, k) in &side.consts {
        if k.lean.contains("._closed_") {
            continue;
        }
        let krate = k
            .file
            .strip_prefix(root.join("ports"))
            .ok()
            .and_then(|p| p.components().next())
            .map(|c| c.as_os_str().to_string_lossy().into_owned())
            .unwrap_or_default();
        if only.as_ref().is_some_and(|c| *c != krate) {
            continue;
        }
        if filter
            .as_ref()
            .is_some_and(|f| !k.lean.contains(f.as_str()))
        {
            continue;
        }
        match &k.module {
            Some(m) => by_module.entry(m.clone()).or_default().push(ident),
            None => no_module.push(ident.as_str()),
        }
    }

    let roots: Vec<slean_ir::name::Name> = by_module
        .keys()
        .map(|m| slean_ir::name::Name::from_dotted(m))
        .collect();
    let fenv = slean_ir::fileenv::FileEnv::open_modules(&roots, std::slice::from_ref(&lib))?;
    let rel = |p: &Path| p.strip_prefix(&root).unwrap_or(p).display().to_string();
    let (mut compared, mut mismatches, mut opaque, mut missing) = (0usize, vec![], vec![], vec![]);
    for (module, idents) in &by_module {
        let path: PathBuf = module.split('.').collect();
        let ir = match slean_ir::load::read_ir_file(&lib.join(path).with_extension("ir")) {
            Ok(ir) => ir,
            Err(e) => {
                for ident in idents {
                    let k = &side.consts[*ident];
                    missing.push(format!(
                        "- {module}: `{}` ({}:{}): no IR for the module ({e})",
                        k.lean,
                        rel(&k.file),
                        k.line
                    ));
                }
                continue;
            }
        };
        let prefix = slean_ir::name::package_symbol_prefix(ir.package.as_deref());
        let mut ir_eval = IrEval {
            decls: ir
                .decls
                .iter()
                .map(|d| (d.name().display_cpp(), d))
                .collect(),
            fenv: &fenv,
            by_symbol: ir
                .decls
                .iter()
                .map(|d| (d.name().mangle(&prefix), d.name().display_cpp()))
                .collect(),
            externs: &externs,
            prefix: prefix.clone(),
            depth: 0,
        };
        let mut idents = idents.clone();
        idents.sort_by_key(|i| side.consts[*i].lean.clone());
        for ident in idents {
            let k = &side.consts[ident];
            let at = format!("{}:{}", rel(&k.file), k.line);
            // The IR's declarations go by their unescaped names, as the ports write them.
            let lean = slean_ir::name::Name::parse_escaped(&k.lean).display_cpp();
            let Some(ir_term) = ir_eval.constant(&lean) else {
                missing.push(format!(
                    "- {module}: `{}` ({at}): not a closed term of the IR",
                    k.lean
                ));
                continue;
            };
            let rust_term = RustEval::for_const(&side, k, &prefix, 0)
                .expr(&k.body, &mut HashMap::new())
                .normalize();
            let ir_term = ir_term.normalize();
            let side_ref = &side;
            let prefix_ref = prefix.as_str();
            let mut rust_resolve = |sym: &str| -> Option<Term> {
                let k = side_ref.consts.get(side_ref.by_symbol.get(sym)?)?;
                Some(
                    RustEval::for_const(side_ref, k, prefix_ref, 1)
                        .expr(&k.body, &mut HashMap::new())
                        .normalize(),
                )
            };
            let mut ir_resolve = |sym: &str| -> Option<Term> {
                if let Some(n) = ir_eval.by_symbol.get(sym).cloned() {
                    return ir_eval.constant(&n).map(Term::normalize);
                }
                // A constant of another module.
                let (file, n) = ir_constants.get(sym)?;
                let other = slean_ir::load::read_ir_file(file).ok()?;
                let mut other_eval = IrEval {
                    decls: other
                        .decls
                        .iter()
                        .map(|d| (d.name().display_cpp(), d))
                        .collect(),
                    fenv: &fenv,
                    by_symbol: HashMap::new(),
                    externs: &externs,
                    prefix: slean_ir::name::package_symbol_prefix(other.package.as_deref()),
                    depth: 0,
                };
                other_eval.constant(n).map(Term::normalize)
            };
            let d = Compare {
                rust_resolve: &mut rust_resolve,
                ir_resolve: &mut ir_resolve,
                depth: 0,
            }
            .diff(&rust_term, &ir_term, "value");
            // A side the reader cannot read (a hand-written Rust body, an IR closed term with
            // control flow) is listed apart, not as a mismatch.
            if rust_term.is_opaque() || ir_term.is_opaque() {
                if let Some(d) = d {
                    opaque.push(format!("- {module}: `{}` ({at}): {d}", k.lean));
                }
                continue;
            }
            compared += 1;
            if let Some(d) = d {
                mismatches.push(format!("- {module}: `{}` ({at}): {d}", k.lean));
            }
        }
    }
    println!(
        "const-check: {compared} constants compared with the IR of {} ({} modules): {} mismatches, {} not read, {} not in the IR, {} without a module",
        sysroot.display(),
        by_module.len(),
        mismatches.len(),
        opaque.len(),
        missing.len(),
        no_module.len()
    );
    for (title, rows) in [
        ("Mismatches", &mismatches),
        ("Not in the IR", &missing),
        ("Rust bodies not read", &opaque),
    ] {
        if !rows.is_empty() && !(quiet && title == "Rust bodies not read") {
            println!("\n## {title}\n");
            for r in rows.iter() {
                println!("{r}");
            }
        }
    }
    if strict && (!mismatches.is_empty() || !missing.is_empty()) {
        return Err(format!(
            "const-check: {} mismatch(es), {} constant(s) not in the IR",
            mismatches.len(),
            missing.len()
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rust_term(body: &str) -> Term {
        let side = RustSide::default();
        let scope = FileScope::default();
        let e: syn::Expr = syn::parse_str(body).expect("a Rust expression");
        RustEval {
            side: &side,
            scope: &scope,
            prefix: "l_",
            depth: 0,
            aliases: HashMap::new(),
        }
        .expr(&e, &mut HashMap::new())
        .normalize()
    }

    fn compare(r: &Term, i: &Term) -> Option<String> {
        Compare {
            rust_resolve: &mut |_| None,
            ir_resolve: &mut |_| None,
            depth: 0,
        }
        .diff(r, i, "value")
    }

    /// spec 036 FR5: a transcription with an older release's layout (4.36's twelve-field
    /// `MetavarContext`, v4.37's eleven) is a mismatch; the same shape with the same scalars is not.
    #[test]
    fn a_layout_change_is_a_mismatch() {
        let ir = Term::Ctor {
            tag: 0,
            fields: vec![Term::Num("0".into()); 11],
            scalar_size: 1,
            scalars: BTreeMap::from([(0, "1".into())]),
        };
        let same = rust_term(
            "{ let x = nat(0); ctor(0, [x.clone(), x.clone(), x.clone(), x.clone(), x.clone(), x.clone(), x.clone(), x.clone(), x.clone(), x.clone(), x.clone()], 1).u8(0, 1u8).finish() }",
        );
        assert_eq!(compare(&same, &ir), None);
        let old = rust_term(
            "{ let x = nat(0); ctor(0, [x.clone(), x.clone(), x.clone(), x.clone(), x.clone(), x.clone(), x.clone(), x.clone(), x.clone(), x.clone(), x.clone(), boxed(0)], 1).u8(0, 1u8).finish() }",
        );
        assert!(compare(&old, &ir).is_some_and(|d| d.contains("12 fields")));
        let scalar = rust_term(
            "{ let x = nat(0); ctor(0, [x.clone(), x.clone(), x.clone(), x.clone(), x.clone(), x.clone(), x.clone(), x.clone(), x.clone(), x.clone(), x.clone()], 1).u8(0, 0u8).finish() }",
        );
        assert!(compare(&scalar, &ir).is_some_and(|d| d.contains("scalars")));
    }

    /// spec 036 FR5: names compare as names, whether built by `Name.mkStrN` (the IR) or printed
    /// (`printed_name`, the Rust side); a constant read with only erased arguments is the same
    /// constant.
    #[test]
    fn names_and_unit_calls_compare_by_value() {
        let r = rust_term("printed_name(\"Lean.Meta.Foo\")");
        let i = build_name(
            "l_Lean_Name_mkStr3",
            vec![
                Term::Str("Lean".into()),
                Term::Str("Meta".into()),
                Term::Str("Foo".into()),
            ],
        );
        assert_eq!(compare(&r, &i), None);
        let r = Term::Ref("l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg".into());
        let i = Term::Call(
            "l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg".into(),
            vec![Term::Num("0".into())],
        );
        assert_eq!(compare(&r, &i), None);
    }
}
