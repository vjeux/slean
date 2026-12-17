//! `cargo xtask grammar-gen --emit-init <module> --out <file.rs> [--ports <path>]`: a grammar
//! module's `builtin_initialize` blocks, its `initFn`s (parser attributes, node kinds and parser
//! aliases), generated from their definitions in the module's .olean as Rust calls through
//! lean-calls (spec 024 FR4), the way `--emit` and `--emit-pp` generate its parsers and printers.
//!
//! An `initFn`'s value is a `do` block (`Bind.bind` in `IO`) of calls to the registration
//! functions; their arguments are literals (names, `Bool`s, numbers, enumerators, `Option`s, the
//! constructors of `AliasValue` and `ParserAliasInfo`), the module's parsers (their globals) and
//! functions as values (a parser combinator, a formatter, a parenthesizer: a closure, an
//! `import!` partial application of the function's C symbol). Anything else is reported and the
//! `initFn` left out.

use crate::grammar_gen::{
    Arena, Callee, Index, Node, lean_calls_paths, read_init_fns, with_direct_calls,
};
use slean_olean::decode::BinderInfo;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

/// The registration functions an `initFn` calls, as statements.
const STATEMENTS: &[&str] = &[
    "Lean.Parser.registerBuiltinParserAttribute",
    "Lean.Parser.registerBuiltinDynamicParserAttribute",
    "Lean.Parser.registerBuiltinNodeKind",
    "Lean.Parser.registerAlias",
    "Lean.PrettyPrinter.Formatter.registerAlias",
    "Lean.PrettyPrinter.Parenthesizer.registerAlias",
    "Lean.Doc.DeferredCheck.addBuiltinHandler",
];

/// A component of a `Name` literal.
#[derive(Clone, Debug, PartialEq)]
enum Part {
    Str(String),
    Num(u64),
}

/// An argument of a registration call.
#[derive(Clone, Debug)]
enum Value {
    Name(Vec<Part>),
    Bool(bool),
    Nat(u64),
    Str(String),
    /// An enumerator (a nullary constructor of a Rust enum), as its Rust path.
    Enum(&'static str),
    /// A constructor (of a structure or an inductive with fields), as its Rust function, applied.
    Ctor(&'static str, Vec<Value>),
    Some(Box<Value>),
    None,
    /// A constant read from its global (a parser of a module).
    Global(String),
    /// A function used as a value: a closure.
    Fun(String),
    /// A function applied to its explicit arguments (a parser with a default argument filled in:
    /// `bracketedBinder (requireType := false)`).
    Call(String, Vec<Value>),
    /// A monadic function (a formatter, a parenthesizer) partially applied to its explicit
    /// arguments: a closure over them.
    Pap(String, Vec<Value>),
    /// `fun x => f x a₂ … aₙ`, a function with its arguments after the first filled in
    /// (`(notFollowedBy · "element")`): the `initFn`'s compiled lambda for it, ported here (a
    /// partial application of its symbol, which a startup image can hold, unlike a native
    /// closure).
    Lam(String, Vec<Value>),
}

/// A natural number literal (`Node::Nat`'s `Small(n)`, or `OfNat.ofNat _ n _` of one).
fn nat_lit(a: &Arena, e: u32) -> Option<u64> {
    match &a.exprs[e as usize] {
        Node::Nat(n) => n
            .strip_prefix("Small(")
            .and_then(|s| s.strip_suffix(')'))
            .and_then(|s| s.parse().ok()),
        Node::App(..) => {
            let (h, args) = a.spine(e);
            match a.exprs[h as usize] {
                Node::Const(c) if a.name(c) == "OfNat.ofNat" && args.len() == 3 => {
                    nat_lit(a, args[1])
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// The components of a `Name` literal (`Name.anonymous`, `Name.mkStr`, `Name.mkNum`,
/// `Name.mkStr1`…`mkStr8`, `Name.mkSimple`).
fn name_lit(a: &Arena, e: u32) -> Option<Vec<Part>> {
    let (h, args) = a.spine(e);
    let Node::Const(c) = a.exprs[h as usize] else {
        return None;
    };
    let str_lit = |x: u32| match &a.exprs[x as usize] {
        Node::Str(s) => Some(s.clone()),
        _ => None,
    };
    match a.name(c).as_str() {
        "Lean.Name.anonymous" if args.is_empty() => Some(Vec::new()),
        "Lean.Name.mkStr" if args.len() == 2 => {
            let mut p = name_lit(a, args[0])?;
            p.push(Part::Str(str_lit(args[1])?));
            Some(p)
        }
        "Lean.Name.mkNum" if args.len() == 2 => {
            let mut p = name_lit(a, args[0])?;
            p.push(Part::Num(nat_lit(a, args[1])?));
            Some(p)
        }
        "Lean.Name.mkSimple" if args.len() == 1 => Some(vec![Part::Str(str_lit(args[0])?)]),
        n if n.starts_with("Lean.Name.mkStr") => {
            args.iter().map(|&x| str_lit(x).map(Part::Str)).collect()
        }
        _ => None,
    }
}

/// The explicit arguments of an application of `f`.
fn explicit(index: &Index, f: &str, args: &[u32]) -> Result<Vec<u32>, String> {
    let bis = index.binder_infos(f)?;
    Ok(args
        .iter()
        .enumerate()
        .filter(|(i, _)| bis.get(*i).is_none_or(|b| *b == BinderInfo::Default))
        .map(|(_, x)| *x)
        .collect())
}

/// `e` as an argument.
fn value(
    a: &Arena,
    index: &Index,
    calls: &BTreeMap<String, Callee>,
    e: u32,
) -> Result<Value, String> {
    if let Some(parts) = name_lit(a, e) {
        return Ok(Value::Name(parts));
    }
    if let Some(n) = nat_lit(a, e) {
        return Ok(Value::Nat(n));
    }
    if let Node::Lam(_, _, body) = a.exprs[e as usize] {
        return lam_value(a, index, calls, body);
    }
    let (h, args) = a.spine(e);
    match &a.exprs[h as usize] {
        Node::Str(s) if args.is_empty() => return Ok(Value::Str(s.clone())),
        Node::Const(_) => {}
        _ => return Err("an argument that is not a constant's application".into()),
    }
    let Node::Const(c) = a.exprs[h as usize] else {
        unreachable!()
    };
    let c = a.name(c);
    let arg = |i: usize| value(a, index, calls, args[i]);
    Ok(match (c.as_str(), args.len()) {
        ("Bool.true", 0) => Value::Bool(true),
        ("Bool.false", 0) => Value::Bool(false),
        ("OfNat.ofNat", 3) => arg(1)?,
        ("Option.some", 2) => Value::Some(Box::new(arg(1)?)),
        ("Option.none", 1) => Value::None,
        // a structure field's default computed from another (`autoGroupArgs := stackSz?.isSome`)
        ("Option.isSome", 2) => match arg(1)? {
            Value::Some(_) => Value::Bool(true),
            Value::None => Value::Bool(false),
            _ => return Err("Option.isSome of a non-literal".into()),
        },
        ("Lean.Parser.LeadingIdentBehavior.default", 0) => {
            Value::Enum("lean_types::lean::parser::basic::LeadingIdentBehavior::Default")
        }
        ("Lean.Parser.LeadingIdentBehavior.symbol", 0) => {
            Value::Enum("lean_types::lean::parser::basic::LeadingIdentBehavior::Symbol")
        }
        ("Lean.Parser.LeadingIdentBehavior.both", 0) => {
            Value::Enum("lean_types::lean::parser::basic::LeadingIdentBehavior::Both")
        }
        ("Lean.Parser.AliasValue.const", 2) => Value::Ctor("AliasValue::r#const", vec![arg(1)?]),
        ("Lean.Parser.AliasValue.unary", 2) => Value::Ctor("AliasValue::unary", vec![arg(1)?]),
        ("Lean.Parser.AliasValue.binary", 2) => Value::Ctor("AliasValue::binary", vec![arg(1)?]),
        ("Lean.Parser.ParserAliasInfo.mk", 3) => {
            Value::Ctor("ParserAliasInfo::mk", vec![arg(0)?, arg(1)?, arg(2)?])
        }
        (c, 0) => match calls.get(c) {
            Some(g) if g.is_static => Value::Global(c.to_string()),
            Some(_) => Value::Fun(c.to_string()),
            // Not in lean-calls (nothing calls it through lean-calls, so its item was dropped): a
            // function as a value, whose symbol and arity its module's IR gives (`closure_of`, which
            // leaves the initFn out if the IR has no such function).
            None => Value::Fun(c.to_string()),
        },
        (c, n) => match calls.get(c) {
            Some(g) if !g.is_static => {
                let xs = explicit(index, c, &args)?
                    .into_iter()
                    .map(|x| value(a, index, calls, x))
                    .collect::<Result<_, _>>()?;
                if g.monad.is_some() {
                    Value::Pap(c.to_string(), xs)
                } else {
                    Value::Call(c.to_string(), xs)
                }
            }
            _ => return Err(format!("{c} applied to {n} arguments")),
        },
    })
}

/// A lambda's body `f x a₂ … aₙ` (`x` the bound variable, the other arguments closed): `f` a
/// function of lean-calls, neither a constant nor monadic.
fn lam_value(
    a: &Arena,
    index: &Index,
    calls: &BTreeMap<String, Callee>,
    body: u32,
) -> Result<Value, String> {
    const UNSUPPORTED: &str = "a lambda that is not `fun x => f x …`";
    let (h, args) = a.spine(body);
    let Node::Const(c) = a.exprs[h as usize] else {
        return Err(UNSUPPORTED.into());
    };
    let c = a.name(c);
    match calls.get(&c) {
        Some(g) if !g.is_static && g.monad.is_none() => {}
        _ => return Err(format!("{c}: not a pure function of lean-calls")),
    }
    let xs = explicit(index, &c, &args)?;
    let Some((first, rest)) = xs.split_first() else {
        return Err(UNSUPPORTED.into());
    };
    if !matches!(a.exprs[*first as usize], Node::BVar(0)) {
        return Err(UNSUPPORTED.into());
    }
    let rest = rest
        .iter()
        .map(|x| value(a, index, calls, *x))
        .collect::<Result<_, _>>()?;
    Ok(Value::Lam(c, rest))
}

/// The statements of an `initFn`'s `do` block.
fn statements(
    a: &Arena,
    index: &Index,
    calls: &BTreeMap<String, Callee>,
    e: u32,
    out: &mut Vec<(String, Vec<Value>)>,
) -> Result<(), String> {
    let (h, args) = a.spine(e);
    let Node::Const(c) = a.exprs[h as usize] else {
        return Err("a statement that is not a constant's application".into());
    };
    let c = a.name(c);
    match c.as_str() {
        // `x; y`: `bind x (fun _ => y)`; `y` never uses the bound `Unit`
        "Bind.bind" if args.len() == 6 => {
            statements(a, index, calls, args[4], out)?;
            match a.exprs[args[5] as usize] {
                Node::Lam(_, _, body) if !uses_bvar(a, body, 0) => {
                    statements(a, index, calls, body, out)
                }
                _ => Err("a bind whose continuation uses its value".into()),
            }
        }
        f if STATEMENTS.contains(&f) => {
            // The statement's function is called through its lean-calls item (or the record's port).
            if !calls.contains_key(f) {
                return Err(format!("{f}: not in lean-calls"));
            }
            let vals = explicit(index, f, &args)?
                .into_iter()
                .map(|x| value(a, index, calls, x))
                .collect::<Result<_, _>>()?;
            out.push((f.to_string(), vals));
            Ok(())
        }
        f => Err(format!("a statement calling {f}")),
    }
}

/// Whether `e` mentions the bound variable `i`.
fn uses_bvar(a: &Arena, e: u32, i: u32) -> bool {
    match &a.exprs[e as usize] {
        Node::BVar(j) => *j == i,
        Node::App(f, x) => uses_bvar(a, *f, i) || uses_bvar(a, *x, i),
        Node::Lam(_, t, b) => uses_bvar(a, *t, i) || uses_bvar(a, *b, i + 1),
        Node::Pi(_, _, t, b) => uses_bvar(a, *t, i) || uses_bvar(a, *b, i + 1),
        Node::Let(v, b) => uses_bvar(a, *v, i) || uses_bvar(a, *b, i + 1),
        Node::Proj(x) => uses_bvar(a, *x, i),
        _ => false,
    }
}

/// A function's closure: its C symbol (the boxed one when Lean's compiler makes one,
/// `ExplicitBoxing.requiresBoxedVersion`) and arity, from its module's IR.
fn closure_of(
    lib: &Path,
    index: &Index,
    irs: &mut BTreeMap<String, slean_ir::load::ModuleIr>,
    f: &str,
) -> Result<(String, usize), String> {
    let module = index
        .module_of(f)
        .ok_or_else(|| format!("{f}: no module"))?
        .to_string();
    closure_in(lib, irs, &module, &slean_ir::name::Name::from_dotted(f))
}

/// `closure_of` for a declaration of `module` (an auxiliary one the index does not know: a
/// lambda).
fn closure_in(
    lib: &Path,
    irs: &mut BTreeMap<String, slean_ir::load::ModuleIr>,
    module: &str,
    name: &slean_ir::name::Name,
) -> Result<(String, usize), String> {
    use slean_ir::types::{Decl, IrType};
    let module = module.to_string();
    let f = name.to_string();
    if !irs.contains_key(&module) {
        let ir = lean_abi_gen::calls::module_ir(&[lib.to_path_buf()], &module)?;
        irs.insert(module.clone(), ir);
    }
    let decl = irs[&module]
        .decls
        .iter()
        .find(|d| d.name() == name)
        .ok_or_else(|| format!("{f}: no IR declaration in {module}"))?;
    let (params, ty, is_extern) = match decl {
        Decl::Fdecl { params, ty, .. } => (params, ty, false),
        Decl::Extern { params, ty, .. } => (params, ty, true),
    };
    let void = |t: &IrType| matches!(t, IrType::Void | IrType::Erased);
    let boxed = (!params.is_empty()
        && (ty.is_scalar()
            || params
                .iter()
                .any(|p| p.ty.is_scalar() || p.borrow || void(&p.ty))
            || is_extern))
        || params.len() > 16;
    let sym = name.mangle("l_");
    let sym = if boxed {
        slean_ir::name::mangled_boxed_name(&sym)
    } else {
        sym
    };
    Ok((sym, params.len()))
}

/// The Rust expression of an argument.
fn emit_value(
    v: &Value,
    calls: &BTreeMap<String, Callee>,
    paps: &BTreeMap<String, String>,
) -> String {
    match v {
        Value::Name(parts) => format!(
            "name(&[{}])",
            parts
                .iter()
                .map(|p| match p {
                    Part::Str(s) => format!("P::S({s:?})"),
                    Part::Num(n) => format!("P::N({n})"),
                })
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Value::Bool(b) => b.to_string(),
        Value::Nat(n) => format!("lean_obj::Nat::small({n})"),
        Value::Str(s) => format!("LString::new({s:?})"),
        Value::Enum(p) => p.to_string(),
        Value::Ctor(f, args) => format!(
            "{f}({})",
            args.iter()
                .map(|x| emit_value(x, calls, paps))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Value::Some(x) => format!("lean_types::Option::some({})", emit_value(x, calls, paps)),
        Value::None => "lean_types::Option::none()".into(),
        Value::Global(c) => format!("{}.get().clone()", calls[c].path),
        Value::Fun(c) => format!("{}().into_obj()", paps[c]),
        Value::Pap(c, args) => format!(
            "{}({}).into_obj()",
            paps[c],
            args.iter()
                .map(|x| match x {
                    Value::Bool(b) => format!("lean_obj::Obj::boxed({})", *b as usize),
                    x => format!("{}.into_obj()", emit_value(x, calls, paps)),
                })
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Value::Call(c, args) => format!(
            "{}({})",
            calls[c].path,
            args.iter()
                .map(|x| emit_value(x, calls, paps))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Value::Lam(c, _) => format!("{}().into_obj()", paps[&format!("λ{c}")]),
    }
}

/// The compiled lambda of `initFn` `n` that is `fun x => c x …`: the `<initFn>._lam_<k>` of one
/// parameter whose IR calls `c` (exactly one), as its name and `k`.
fn compiled_lambda(
    lib: &Path,
    index: &Index,
    irs: &mut BTreeMap<String, slean_ir::load::ModuleIr>,
    n: &str,
    c: &str,
) -> Result<(String, usize), String> {
    let module = index
        .module_of(n)
        .ok_or_else(|| format!("{n}: no module"))?
        .to_string();
    if !irs.contains_key(&module) {
        let ir = lean_abi_gen::calls::module_ir(&[lib.to_path_buf()], &module)?;
        irs.insert(module.clone(), ir);
    }
    let (head, tail) = n
        .split_once("._@.")
        .ok_or_else(|| format!("{n}: not a hygienic initFn name"))?;
    let callee = format!("{:?}", slean_ir::name::Name::from_dotted(c));
    let mut found = Vec::new();
    for k in 0..256 {
        let lam = format!("{head}._lam_{k}._@.{tail}");
        let name = slean_ir::name::Name::parse_escaped(&lam);
        if let Some(d) = irs[&module].decls.iter().find(|d| d.name() == &name)
            && d.params().len() == 1
            && format!("{d:?}").contains(&callee)
        {
            found.push((lam, k));
        }
    }
    match found.as_slice() {
        [(lam, k)] => Ok((lam.clone(), *k)),
        _ => Err(format!(
            "{n}: {} compiled lambdas calling {c} (one expected)",
            found.len()
        )),
    }
}

/// The `fun x => c x …` arguments of a value, in order.
fn lams(v: &Value, out: &mut Vec<(String, Vec<Value>)>) {
    match v {
        Value::Lam(c, args) => out.push((c.clone(), args.clone())),
        Value::Ctor(_, args) | Value::Call(_, args) | Value::Pap(_, args) => {
            args.iter().for_each(|x| lams(x, out))
        }
        Value::Some(x) => lams(x, out),
        _ => {}
    }
}

/// The functions an argument uses as values.
fn funs(v: &Value, out: &mut BTreeSet<String>) {
    match v {
        Value::Fun(c) => {
            out.insert(c.clone());
        }
        Value::Ctor(_, args) => args.iter().for_each(|x| funs(x, out)),
        Value::Some(x) => funs(x, out),
        Value::Call(_, args) | Value::Lam(_, args) => args.iter().for_each(|x| funs(x, out)),
        Value::Pap(c, args) => {
            out.insert(c.clone());
            args.iter().for_each(|x| funs(x, out));
        }
        _ => {}
    }
}

/// The module's `initFn`s as Rust, with the ports.txt lines (`initFn` = Rust function) and the
/// `initFn`s left out (with why).
pub fn emit_init_module(
    lib: &Path,
    module: &str,
    out_crate: &str,
) -> Result<(String, Vec<String>, Vec<(String, String)>), String> {
    let (a, init_fns) = read_init_fns(lib, module)?;
    let index = Index::load(lib, module)?;
    let calls = with_direct_calls(
        lean_calls_paths(&crate::util::repo_root().join("crates/lean-calls/src"))?,
        &crate::util::repo_root(),
        out_crate,
    );
    let mut left_out = Vec::new();
    let mut fns: Vec<(String, String, Vec<(String, Vec<Value>)>)> = Vec::new();
    for (n, v) in &init_fns {
        let mut stmts = Vec::new();
        match statements(&a, &index, &calls, *v, &mut stmts) {
            Ok(()) => {
                // `…initFn._@.<module>.<hash>._hygCtx._hyg.<n>`: named by its hash and number
                let parts: Vec<&str> = n.split('.').collect();
                let k = parts.len();
                let rust = format!("init_fn_{}_{}", parts[k - 4], parts[k - 1]);
                fns.push((n.clone(), rust, stmts));
            }
            Err(e) => left_out.push(format!("{n}: {e}")),
        }
    }
    let mut used = BTreeSet::new();
    // the fixed arguments of each partial application (none for a function used as a value)
    let mut fixed: BTreeMap<String, usize> = BTreeMap::new();
    fn fixed_of(v: &Value, out: &mut BTreeMap<String, usize>) {
        match v {
            Value::Pap(c, args) => {
                out.insert(c.clone(), args.len());
                args.iter().for_each(|x| fixed_of(x, out));
            }
            Value::Ctor(_, args) | Value::Call(_, args) | Value::Lam(_, args) => {
                args.iter().for_each(|x| fixed_of(x, out))
            }
            Value::Some(x) => fixed_of(x, out),
            _ => {}
        }
    }
    for (_, _, stmts) in &fns {
        for (_, vals) in stmts {
            vals.iter().for_each(|x| funs(x, &mut used));
            vals.iter().for_each(|x| fixed_of(x, &mut fixed));
        }
    }
    let mut irs = BTreeMap::new();
    let mut paps = BTreeMap::new();
    let mut imports = String::new();
    for f in &used {
        let (sym, arity) = closure_of(lib, &index, &mut irs, f)?;
        let rust = format!(
            "{}_closure",
            f.split('.')
                .map(|c| lean_abi_gen::types::snake(c)
                    .trim_start_matches("r#")
                    .to_string())
                .collect::<Vec<_>>()
                .join("_")
        );
        let n = fixed.get(f).copied().unwrap_or(0);
        let params: Vec<String> = (0..n).map(|i| format!("a{i}: lean_obj::Obj")).collect();
        imports.push_str(&format!(
            "    /// `{f}` as a value\n    pap fn {rust}({}) -> lean_obj::closure::Closure = \"{sym}\" / {arity};\n",
            params.join(", ")
        ));
        paps.insert(f.clone(), rust);
    }
    // Each `fun x => c x …` argument: the `initFn`'s compiled lambda, ported here and used as a
    // partial application of its symbol.
    let mut lam_fns = String::new();
    let mut lam_ports = Vec::new();
    for (n, rust, stmts) in &fns {
        let mut found = Vec::new();
        for (_, vals) in stmts {
            vals.iter().for_each(|v| lams(v, &mut found));
        }
        for (c, args) in found {
            let key = format!("λ{c}");
            if paps.contains_key(&key) {
                continue;
            }
            let (lam, k) = compiled_lambda(lib, &index, &mut irs, n, &c)?;
            let (sym, arity) = closure_in(
                lib,
                &mut irs,
                &index.module_of(n).unwrap_or_default().to_string(),
                &slean_ir::name::Name::parse_escaped(&lam),
            )?;
            let rust_fn = format!("{rust}_lam_{k}");
            imports.push_str(&format!(
                "    /// `{lam}` as a value\n    pap fn {rust_fn}_closure() -> lean_obj::closure::Closure = \"{sym}\" / {arity};\n"
            ));
            paps.insert(key, format!("{rust_fn}_closure"));
            let g = &calls[&c];
            let pass = |i: usize, s: String| {
                if g.borrowed.get(i) == Some(&true) {
                    format!("&{s}")
                } else {
                    s
                }
            };
            let mut xs = vec![pass(0, "lean_obj::Value::from_obj(x)".to_string())];
            xs.extend(
                args.iter()
                    .enumerate()
                    .map(|(i, v)| pass(i + 1, emit_value(v, &calls, &paps))),
            );
            lam_fns.push_str(&format!(
                "\n/// `{lam}`: `fun x => {c} x …`.\npub fn {rust_fn}(x: lean_obj::Obj) -> lean_obj::Obj {{\n    lean_obj::Value::into_obj({}({}))\n}}\n",
                g.path,
                xs.join(", ")
            ));
            lam_ports.push(format!("{lam} = {rust_fn}"));
        }
    }
    let src = format!("src/{}.lean", module.replace('.', "/"));
    let mut out = format!(
        "//! `{module}`'s `builtin_initialize` blocks ({src}, Copyright Microsoft Corporation, Apache\n\
         //! 2.0): its `initFn`s, generated by `cargo xtask grammar-gen --emit-init {module}` from their\n\
         //! definitions in its .olean (spec 024 FR4), as calls through lean-calls. Generated; do not edit.\n\n\
         #![forbid(unsafe_code)]\n#![allow(unused_imports)]\n\n\
         use lean_obj::{{LString, Value}};\n\
         use lean_types::containers::OptionApi;\n\
         use lean_types::init::prelude::{{Name, NameApi}};\n\
         use lean_types::lean::parser::extension::{{AliasValue, AliasValueApi, ParserAliasInfo, ParserAliasInfoApi}};\n\n\
         use slean_lean::core::rt::names::{{Part as P, name_parts as name}};\n"
    );
    if !imports.is_empty() {
        out.push_str(&format!("\nlean_obj::import! {{\n{imports}}}\n"));
    }
    let mut ports = Vec::new();
    for (n, rust, stmts) in &fns {
        out.push_str(&format!(
            "\n/// `{n}`\npub fn {rust}() -> Result<(), lean_types::init::system::io_error::Error> {{\n"
        ));
        for (f, vals) in stmts {
            let callee = &calls[f];
            let args: Vec<String> = vals
                .iter()
                .enumerate()
                .map(|(i, v)| {
                    let mut e = emit_value(v, &calls, &paps);
                    // an enumerator passed as its scalar (`u8`) to a lean-calls function; a port the
                    // record names directly takes the enum itself
                    if matches!(v, Value::Enum(_))
                        && callee.path.starts_with("lean_calls::")
                        && callee.types.get(i).is_some_and(|t| t.trim() == "u8")
                    {
                        e = format!("{e} as u8");
                    }
                    if callee.borrowed.get(i).copied().unwrap_or(false) {
                        format!("&{e}")
                    } else {
                        e
                    }
                })
                .collect();
            out.push_str(&format!("    {}({})?;\n", callee.path, args.join(", ")));
        }
        out.push_str("    Ok(())\n}\n");
        ports.push(format!("{n} = {rust}"));
    }
    out.push_str(&lam_fns);
    ports.extend(lam_ports);
    let left: Vec<(String, String)> = left_out
        .into_iter()
        .map(|s| {
            let (n, why) = s.split_once(": ").unwrap_or((&s, ""));
            (n.to_string(), why.to_string())
        })
        .collect();
    Ok((out, ports, left))
}
