//! Module skeletons (PORT-DESIGN.md §3): one typed Rust function per compiled definition of a
//! module, forwarding to its compiled code by its C symbol. Parameter and result types come from
//! the definition's Lean type ([`crate::types::TypeDb::rust_type_in`]); borrowing, boxing and
//! erasure come from its IR signature; a `MetaM` or `CoreM` function takes the monad's handle
//! (`lean_types::monad`) in place of the contexts and state cells its type unfolds to.

use super::sig::{Signature, signature};
use crate::types::{Abi, RustTy, TypeDb, rust_ident, snake};
use rustc_hash::FxHashSet;
use slean_ir::fileenv::FileEnv;
use slean_ir::interp::Env;
use slean_ir::name::{Comp, Name};
use slean_ir::types::{Decl, ExternEntry, IrType};
use slean_term::{ExprView, Local, Terms};
use std::fmt::Write as _;

/// A module's skeleton.
#[derive(Default)]
pub struct Skeleton {
    /// The functions, as Rust code at the module's scope.
    pub code: String,
    pub functions: usize,
    /// Compiled definitions without a function, with the reason.
    pub skipped: Vec<(String, String)>,
    /// `lean_obj::global!` items (lean-calls: the module's constants).
    pub globals: String,
}

/// A monad with a handle in `lean_types::monad`: its Lean name, the handle's type, and the fields
/// holding the arguments it stands for, in their order (crates/lean-abi-gen/handles.txt, spec 016
/// FR40).
pub(crate) static HANDLES: std::sync::LazyLock<
    Vec<(&'static str, &'static str, &'static [&'static str])>,
> = std::sync::LazyLock::new(|| {
    table_rows(include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/handles.txt"
    )))
    .map(|f| {
        let fields: Vec<&'static str> = f[2].split(' ').collect();
        (f[0], f[1], &*Box::leak(fields.into_boxed_slice()))
    })
    .collect()
});

/// The rows of a handle table file: its lines other than blank ones and `#` comments, each split
/// at its tabs (spec 016 FR40).
pub fn table_rows(text: &'static str) -> impl Iterator<Item = Vec<&'static str>> {
    text.lines()
        .filter(|l| !l.trim().is_empty() && !l.starts_with('#'))
        .map(|l| l.split('\t').collect())
}

/// A `_redArg` declaration: the reduced form of `full` that compiled callers use, taking only the
/// parameters its body needs.
#[derive(Clone, Debug)]
pub struct RedArg {
    pub name: Name,
    pub full: Name,
    /// For each parameter of the reduced form, in order: the index of the full form's parameter
    /// it is and whether the reduced form borrows it, or `None` for an erased argument (`◾`, such
    /// as the world token).
    pub kept: Vec<Option<(usize, bool)>>,
}

/// The `_redArg` declarations among `decls` with the parameters they keep, read off the full
/// form's body, which forwards to the reduced form with a subset of its own parameters, or, when
/// the simplifier inlined that call back, off the parameters the full form's body uses
/// ([`kept_by_use`]). A `_redArg` neither reading gives is left out.
pub fn red_args(decls: &[Decl]) -> Vec<RedArg> {
    use slean_ir::types::{Arg, Expr, Instr};
    let by_name: rustc_hash::FxHashMap<&Name, &Decl> =
        decls.iter().map(|d| (d.name(), d)).collect();
    let mut out = Vec::new();
    for r in decls {
        let comps = r.name().comps();
        if !matches!(comps.last(), Some(Comp::Str(s)) if &**s == "_redArg") {
            continue;
        }
        let mut full = Name::anonymous();
        for c in &comps[..comps.len() - 1] {
            full = match c {
                Comp::Str(s) => full.str(s),
                Comp::Num(k) => full.num(*k),
            };
        }
        let Some(Decl::Fdecl { params, body, .. }) = by_name.get(&full).copied() else {
            continue;
        };
        let call = body.instrs.iter().find_map(|i| match i {
            Instr::Vdecl(_, _, Expr::Fap(f, ys)) if f == r.name() => Some(ys),
            _ => None,
        });
        let kept: Option<Vec<Option<(usize, bool)>>> = match call {
            Some(ys) => ys
                .iter()
                .zip(r.params())
                .map(|(y, rp)| match y {
                    Arg::Var(v) => params
                        .iter()
                        .position(|p| p.x == *v)
                        .map(|i| Some((i, rp.borrow))),
                    _ => Some(None),
                })
                .collect(),
            None => kept_by_use(params, body, r.params()),
        };
        if let Some(kept) = kept
            && kept.len() == r.params().len()
        {
            out.push(RedArg {
                name: r.name().clone(),
                full,
                kept,
            });
        }
    }
    out
}

/// The reduced form's kept parameters when its full form no longer calls it (the simplifier
/// inlined the call back, as in `Grind.getRoot`): LCNF's ReduceArity keeps the parameters the
/// body uses, in their order, so they are the full form's used parameters, provided their number
/// and C types match the reduced form's non-`Void` parameters.
fn kept_by_use(
    params: &[slean_ir::types::Param],
    body: &slean_ir::types::FnBody,
    red: &[slean_ir::types::Param],
) -> Option<Vec<Option<(usize, bool)>>> {
    let mut used = FxHashSet::default();
    used_vars(body, &mut used);
    let mut full = params
        .iter()
        .enumerate()
        .filter(|(_, p)| p.ty != IrType::Void && used.contains(&p.x));
    let mut kept = Vec::new();
    for rp in red {
        if rp.ty == IrType::Void {
            kept.push(None);
            continue;
        }
        let (i, p) = full.next()?;
        if c_type(&p.ty)? != c_type(&rp.ty)? {
            return None;
        }
        kept.push(Some((i, rp.borrow)));
    }
    full.next().is_none().then_some(kept)
}

/// The variables `b` reads, in its instructions, join points, alternatives and terminal. Reference
/// counting instructions are not reads: LCNF's ReduceArity runs before they exist.
fn used_vars(b: &slean_ir::types::FnBody, out: &mut FxHashSet<slean_ir::types::VarId>) {
    use slean_ir::types::{Arg, Expr, Instr, Terminal, VarId};
    fn arg(a: &Arg, out: &mut FxHashSet<VarId>) {
        if let Arg::Var(v) = a {
            out.insert(*v);
        }
    }
    for i in &b.instrs {
        match i {
            Instr::Vdecl(_, _, e) => match e {
                Expr::Ctor(_, ys) | Expr::Fap(_, ys) | Expr::Pap(_, ys) => {
                    ys.iter().for_each(|y| arg(y, out))
                }
                Expr::Reuse(x, _, _, ys) | Expr::Ap(x, ys) => {
                    out.insert(*x);
                    ys.iter().for_each(|y| arg(y, out));
                }
                Expr::Reset(_, x)
                | Expr::Proj(_, x)
                | Expr::UProj(_, x)
                | Expr::SProj(_, _, x)
                | Expr::Box(_, x)
                | Expr::Unbox(x)
                | Expr::IsShared(x) => {
                    out.insert(*x);
                }
                Expr::Lit(..) => {}
            },
            Instr::Jdecl(_, _, body) => used_vars(body, out),
            Instr::Set(x, _, a) => {
                out.insert(*x);
                arg(a, out);
            }
            Instr::SetTag(x, _) => {
                out.insert(*x);
            }
            Instr::USet(x, _, y) | Instr::SSet(x, _, _, y, _) => {
                out.insert(*x);
                out.insert(*y);
            }
            Instr::Inc { .. } | Instr::Dec { .. } | Instr::Del(_) => {}
        }
    }
    match &b.term {
        Terminal::Case { x, alts, .. } => {
            out.insert(*x);
            for a in alts {
                used_vars(a.body(), out);
            }
        }
        Terminal::Ret(a) => arg(a, out),
        Terminal::Jmp(_, ys) => ys.iter().for_each(|y| arg(y, out)),
        Terminal::Unreachable => {}
    }
}

/// The C type of an IR type, `None` for `Void` (never passed) or an unsupported one.
pub(crate) fn c_type(t: &IrType) -> Option<&'static str> {
    Some(match t {
        IrType::Object | IrType::TObject | IrType::Tagged | IrType::Erased => {
            "*mut crate::lean_object"
        }
        IrType::UInt8 => "u8",
        IrType::UInt16 => "u16",
        IrType::UInt32 => "u32",
        IrType::UInt64 => "u64",
        IrType::USize => "usize",
        IrType::Float => "f64",
        IrType::Float32 => "f32",
        IrType::Void | IrType::Struct(..) | IrType::Union(..) => return None,
    })
}

/// Whether a Rust type crosses the ABI the way an IR type of that class does.
fn agrees(rt: &RustTy, t: &IrType) -> bool {
    match rt.abi() {
        Abi::Erased => false,
        Abi::Object | Abi::TObject => !t.is_scalar(),
        Abi::Unboxed(s) => c_type(t) == Some(s.rust()),
    }
}

/// The Rust type for a value whose Lean type maps to `rt` and whose IR type is `t`: `rt` when
/// they agree, else the IR's own (`crate::Obj` for an object, the scalar for a scalar).
pub(crate) fn fit(rt: RustTy, t: &IrType) -> RustTy {
    if agrees(&rt, t) {
        return rt;
    }
    match t {
        IrType::UInt8 => RustTy::Scalar(crate::types::Scalar::U8),
        IrType::UInt16 => RustTy::Scalar(crate::types::Scalar::U16),
        IrType::UInt32 => RustTy::Scalar(crate::types::Scalar::U32),
        IrType::UInt64 => RustTy::Scalar(crate::types::Scalar::U64),
        IrType::USize => RustTy::Scalar(crate::types::Scalar::USize),
        IrType::Float => RustTy::Scalar(crate::types::Scalar::F64),
        IrType::Float32 => RustTy::Scalar(crate::types::Scalar::F32),
        _ => RustTy::Obj,
    }
}

/// A name's string components before its macro scopes (`initFn._@.Lean.CoreM._hyg.12` has
/// `initFn`).
fn strs_before_macro_scopes(n: &Name) -> Vec<String> {
    let mut out = Vec::new();
    for c in n.comps() {
        match c {
            Comp::Str(s) if &**s == "_@" => break,
            Comp::Str(s) => out.push(s.to_string()),
            Comp::Num(_) => {}
        }
    }
    out
}

/// A Lean name component as a Rust identifier stem: the `?`, `!` and `'` that Lean uses for
/// `Option`-returning, panicking and alternative variants become `_q`, `_bang` and `_prime` (the
/// sanitizer would drop them, making `findDecl?` collide with `findDecl`), then snake case.
fn stem(s: &str) -> String {
    let s = s
        .replace('?', "_q")
        .replace('!', "_bang")
        .replace('\'', "_prime");
    snake(&s)
}

/// The function name of a declaration: its last component (after a private prefix), as a stem.
fn base_name(n: &Name) -> String {
    let strs = strs_before_macro_scopes(n);
    rust_ident(&stem(strs.last().map_or("anonymous", |s| s.as_str())))
}

/// The namespace component before the last one, snake case (for disambiguation).
fn parent_name(n: &Name) -> Option<String> {
    let strs = strs_before_macro_scopes(n);
    (strs.len() >= 2).then(|| stem(&strs[strs.len() - 2]))
}

/// A parameter's name: its binder name before macro scopes, snake case.
pub(crate) fn param_name(binder: &str) -> String {
    let base = binder.split("._@").next().unwrap_or(binder);
    let last = base.rsplit('.').next().unwrap_or(base);
    // As the views name fields (`objs?` is `objs_q`): a bare `_` would double with the index.
    let last = last.replace('?', "_q").replace('!', "_bang");
    snake(if last.is_empty() { "x" } else { &last })
}

/// The type parameters `T<i>` a Rust type mentions.
pub(crate) fn params_of(rt: &RustTy, out: &mut std::collections::BTreeSet<u32>) {
    match rt {
        RustTy::Param(i) => {
            out.insert(*i);
        }
        RustTy::View { args, .. } => args.iter().for_each(|a| params_of(a, out)),
        RustTy::Array(t) | RustTy::List(t) | RustTy::Option(t) => params_of(t, out),
        RustTy::Prod(a, b) => {
            params_of(a, out);
            params_of(b, out);
        }
        _ => {}
    }
}

/// How the compiled function returns: an `EIO ε α` result, a `BaseIO α` value, or a plain value.
pub(crate) enum Ret {
    Eio { value: RustTy, error: RustTy },
    Plain(RustTy),
}

/// How the compiled function `d` with signature `sig` returns.
pub(crate) fn ret_of(tdb: &TypeDb, st: &Local, sig: &Signature, d: &Decl) -> Ret {
    let arity = d.params().len() as u32;
    let rty = d.result_type();
    match spine(tdb, st, sig.result) {
        (Some(h), args) if h == "EST.Out" && args.len() == 3 && !rty.is_scalar() => Ret::Eio {
            value: tdb.rust_type_in(st, args[2], arity, arity),
            error: tdb.rust_type_in(st, args[0], arity, arity),
        },
        (Some(h), args) if h == "ST.Out" && args.len() == 2 => {
            Ret::Plain(fit(tdb.rust_type_in(st, args[1], arity, arity), rty))
        }
        _ => Ret::Plain(fit(tdb.rust_type_in(st, sig.result, arity, arity), rty)),
    }
}

/// The monad handle of a function's trailing parameters, if its monad has one and the IR takes
/// exactly the handle's arguments.
pub(crate) fn handle_of(
    tdb: &TypeDb,
    sig: &Signature,
    d: &Decl,
) -> Option<&'static (&'static str, &'static str, &'static [&'static str])> {
    let monad = sig.monad_name(tdb);
    HANDLES.iter().find(|(m, _, fields)| {
        monad.as_deref() == Some(*m)
            && sig
                .params
                .iter()
                .zip(d.params())
                .filter(|(p, q)| p.from_monad && q.ty != IrType::Void)
                .count()
                == fields.len()
    })
}

/// A type's spelling in a signature: scalars by value, handles with their scalar arguments boxed
/// (the views' convention).
pub(crate) fn spell(rt: &RustTy) -> String {
    crate::views::render_field(rt, &[])
}

/// Rust code turning the owned C-ABI value `x` into a value of `rt`.
pub(crate) fn decode(rt: &RustTy, x: &str) -> String {
    match rt {
        RustTy::Bool => format!("{x} != 0"),
        RustTy::Scalar(_) | RustTy::Char | RustTy::Enum { .. } | RustTy::Erased => rt.from_abi(x),
        _ => format!(
            "unsafe {{ <{} as crate::Handle>::from_raw({x}) }}",
            spell(rt)
        ),
    }
}

/// The head constant name and arguments of a type.
pub(crate) fn spine(
    tdb: &TypeDb,
    st: &Local,
    mut e: slean_term::ExprId,
) -> (Option<String>, Vec<slean_term::ExprId>) {
    let mut args = Vec::new();
    loop {
        match st.expr_view(e) {
            ExprView::App(f, a) => {
                args.push(a);
                e = f;
            }
            ExprView::MData(_, x) => e = x,
            ExprView::Const(c, _) => {
                args.reverse();
                return (Some(tdb.name(c)), args);
            }
            _ => {
                args.reverse();
                return (None, args);
            }
        }
    }
}

/// The skeleton of `module` from its IR declarations `decls`.
pub fn module_skeleton(tdb: &TypeDb, env: &FileEnv, st: &mut Local, decls: &[Decl]) -> Skeleton {
    module_render(tdb, env, st, decls, Render::Skeleton)
}

/// `module`'s compiled declarations as `lean_obj::import!` items (lean-calls, SAFETY.md tier 2):
/// the same declarations and names as [`module_skeleton`], typed with lean-types' handles. An
/// extern whose C function is in `inline` (lean.h's `static inline` functions,
/// [`lean_h_inline_functions`]) has no symbol to link and is skipped.
pub fn module_imports(
    tdb: &TypeDb,
    env: &FileEnv,
    st: &mut Local,
    decls: &[Decl],
    inline: &rustc_hash::FxHashSet<String>,
) -> Skeleton {
    module_imports_kept(tdb, env, st, decls, inline, &|_, _| true)
}

/// [`module_imports`] restricted to the items whose Rust names `keep` accepts (spec 016 FR47:
/// the ones the workspace reaches); the others are left out without a `skipped` entry.
pub fn module_imports_kept(
    tdb: &TypeDb,
    env: &FileEnv,
    st: &mut Local,
    decls: &[Decl],
    inline: &rustc_hash::FxHashSet<String>,
    keep: &dyn Fn(&str, &str) -> bool,
) -> Skeleton {
    let mut sk = module_render(tdb, env, st, decls, Render::Import(inline, keep));
    if sk.functions > 0 {
        sk.code = format!("lean_obj::import! {{\n{}}}\n", sk.code);
    }
    if !sk.globals.is_empty() {
        sk.code
            .push_str(&format!("lean_obj::global! {{\n{}}}\n", sk.globals));
    }
    sk
}

/// The functions lean.h defines `static inline` (`static inline lean_object * lean_ctor_get(`):
/// compiled code inlines them, so no symbol exists to import.
pub fn lean_h_inline_functions(lean_h: &str) -> rustc_hash::FxHashSet<String> {
    lean_h
        .lines()
        .filter_map(|l| {
            let rest = l.trim_start().strip_prefix("static inline ")?;
            let open = rest.find('(')?;
            let name = rest[..open]
                .trim_end()
                .rsplit(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                .next()?;
            (!name.is_empty()).then(|| name.to_string())
        })
        .collect()
}

#[derive(Clone, Copy)]
enum Render<'a> {
    Skeleton,
    /// lean.h's inline functions, and which items to generate, by item name and Lean declaration
    /// (spec 016 FR47).
    Import(
        &'a rustc_hash::FxHashSet<String>,
        &'a dyn Fn(&str, &str) -> bool,
    ),
}

fn module_render(
    tdb: &TypeDb,
    env: &FileEnv,
    st: &mut Local,
    decls: &[Decl],
    render: Render<'_>,
) -> Skeleton {
    let mut sk = Skeleton::default();
    // Names first, so that colliding ones are told apart by their namespace.
    let mut fns: Vec<(&Decl, u32)> = Vec::new();
    for d in decls {
        if d.name()
            .comps()
            .iter()
            .any(|c| matches!(c, Comp::Str(s) if &**s == "_@"))
        {
            sk.skipped.push((
                d.name().to_string(),
                "a hygienic name (macro-generated, run by the initializer or its callers)".into(),
            ));
            continue;
        }
        if let Some(rec) = tdb.record(&d.name().to_string()) {
            fns.push((d, rec));
        }
    }
    let mut count: rustc_hash::FxHashMap<String, usize> = rustc_hash::FxHashMap::default();
    for (d, _) in &fns {
        *count.entry(base_name(d.name())).or_insert(0) += 1;
    }
    let preferred = PREFERRED.lock().unwrap().clone().unwrap_or_default();
    let mut used: FxHashSet<String> = FxHashSet::default();
    for (d, _) in &fns {
        if let Some(n) = preferred.get(&d.name().to_string()) {
            used.insert(n.clone());
        }
    }
    for (d, rec) in fns {
        let lean = d.name().to_string();
        let name = match preferred.get(&lean) {
            Some(n) => n.clone(),
            None => {
                let mut name = base_name(d.name());
                if count[&name] > 1
                    && let Some(p) = parent_name(d.name())
                {
                    name = rust_ident(&format!("{}_{}", p, name.trim_start_matches("r#")));
                }
                let private =
                    matches!(d.name().comps().first(), Some(Comp::Str(s)) if &**s == "_private");
                if used.contains(&name) && private {
                    name = rust_ident(&format!("{}_private", name.trim_start_matches("r#")));
                }
                while !used.insert(name.clone()) {
                    name = format!("{}_", name);
                }
                name
            }
        };
        // spec 016 FR47: an item the workspace does not reach is left out (after naming, so the
        // names of the others do not depend on which are kept). A constant is a `global!` item,
        // its name upper-cased.
        if let Render::Import(_, keep) = render {
            let item = if d.params().is_empty() && matches!(d, Decl::Fdecl { .. }) {
                name.trim_start_matches("r#").to_uppercase()
            } else {
                name.clone()
            };
            if !keep(&item, &lean) {
                continue;
            }
        }
        let ty = slean_term::ExprId(tdb.db.consts()[rec as usize].ty);
        let arity = d.params().len();
        let Some(sig) = signature(tdb, st, ty, arity) else {
            sk.skipped.push((
                lean,
                format!("its type does not unfold to {arity} parameters"),
            ));
            continue;
        };
        let rendered = match render {
            Render::Skeleton => function(tdb, env, st, d, &sig, &name),
            Render::Import(_, _) if d.params().is_empty() && matches!(d, Decl::Fdecl { .. }) => {
                match global_item(tdb, env, st, d, &sig, &name) {
                    Ok(item) => {
                        sk.globals.push_str(&item);
                        continue;
                    }
                    Err(why) => Err(why),
                }
            }
            Render::Import(inline, _) => import_item(tdb, env, st, d, &sig, &name, inline),
        };
        match rendered {
            Ok(code) => {
                sk.code.push_str(&code);
                sk.functions += 1;
            }
            Err(why) => sk.skipped.push((lean, why)),
        }
    }
    sk
}

/// The monads whose trailing arguments a call into compiled Lean passes as one handle
/// (lean-types' `monad` layers), their numbers of trailing arguments, and what the check does
/// with each slot, in compiled order (`-` a context, `c` a state cell it compares, `r` a state
/// cell it only restores between its two runs: grind's goal, grind and sym states, spec 025 FR5).
/// The rows live in crates/lean-abi-gen/import-handles.txt (spec 016 FR40).
pub(crate) static IMPORT_HANDLES: std::sync::LazyLock<
    Vec<(&'static str, &'static str, usize, &'static str)>,
> = std::sync::LazyLock::new(|| {
    table_rows(include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/import-handles.txt"
    )))
    .map(|f| {
        (
            f[0],
            f[1],
            f[2].parse().expect("a handle's slot count"),
            f[3],
        )
    })
    .collect()
});

/// A type for lean-calls: lean-types' spelling (`safe_views`), from outside lean-types.
pub(crate) fn lt(s: String) -> String {
    s.replace("crate::", "lean_types::")
}

/// A value's lean-types type in an argument or result position: scalars unboxed (enums as their
/// representation), the rest handles, unit-like values as `Obj`.
fn lt_value(rt: &RustTy, g: &[u32]) -> String {
    match rt {
        RustTy::Erased | RustTy::Unit => "lean_obj::Obj".into(),
        RustTy::Enum { repr, .. } => repr.rust().into(),
        RustTy::Bool | RustTy::Scalar(_) | RustTy::Char => lt(crate::safe_views::fty(rt, g)),
        _ => lt(crate::safe_views::sty(rt, g)),
    }
}

/// One `global!` item: a constant's global variable (spec 016 FR7), for an object-typed constant.
fn global_item(
    tdb: &TypeDb,
    env: &FileEnv,
    st: &mut Local,
    d: &Decl,
    sig: &Signature,
    name: &str,
) -> Result<String, String> {
    if let Some(slean_ir::name::Comp::Str(s)) = d.name().comps().last()
        && s.starts_with('_')
    {
        return Err(format!("an auxiliary declaration (`{s}`)"));
    }
    if d.result_type().is_scalar() {
        return Err("a scalar constant (global! holds objects)".into());
    }
    let rt = match ret_of(tdb, st, sig, d) {
        Ret::Plain(rt) => rt,
        Ret::Eio { .. } => return Err("an EIO constant".into()),
    };
    let mut generics = std::collections::BTreeSet::new();
    params_of(&rt, &mut generics);
    let symbol = env
        .export_name(d.name())
        .unwrap_or_else(|| env.symbol_stem(d.name()));
    let ty = match rt {
        RustTy::Erased | RustTy::Unit => "lean_obj::Obj".to_string(),
        rt => lt(crate::safe_views::sty(&rt, &[])),
    };
    // A polymorphic constant has one value for every instance: its parameters read as `Obj`.
    let ty = ty
        .split_inclusive(|c: char| !c.is_alphanumeric() && c != '_')
        .map(|w| {
            let (word, sep) = w.split_at(
                w.trim_end_matches(|c: char| !c.is_alphanumeric() && c != '_')
                    .len(),
            );
            let param = word
                .strip_prefix('T')
                .and_then(|n| n.parse::<u32>().ok())
                .is_some_and(|n| generics.contains(&n));
            if param {
                format!("lean_obj::Obj{sep}")
            } else {
                w.to_string()
            }
        })
        .collect::<String>();
    Ok(format!(
        "    /// `{}`\n    pub static {}: {ty} = \"{symbol}\";\n",
        d.name(),
        name.trim_start_matches("r#").to_uppercase()
    ))
}

/// One `import!` item: the safe signature, the C symbol and the C argument list in compiled
/// order (spec 016's plan.md).
/// spec 016 FR26: whether the module being rendered is one being ported (not `Init` or `Std`),
/// whose imports get slots (`#[slot]`); set by the generator per module.
static SLOT_MODULE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Sets whether the next module's imports get slots ([`SLOT_MODULE`]).
pub fn set_slot_module(on: bool) {
    SLOT_MODULE.store(on, std::sync::atomic::Ordering::Relaxed);
}

/// spec 036 FR2: the item names a non-default Lean version's lean-calls keep, by declaration:
/// the default version's, so that a declaration the other version adds (v4.37's
/// `Lean.Kernel.Environment.getModuleIdxFor?` beside `Lean.Environment.getModuleIdxFor?`) does
/// not rename the items its name collides with; set by the generator per module.
static PREFERRED: std::sync::Mutex<Option<rustc_hash::FxHashMap<String, String>>> =
    std::sync::Mutex::new(None);

/// Sets the next module's preferred item names ([`PREFERRED`]); empty for the default version.
pub fn set_preferred_names(names: rustc_hash::FxHashMap<String, String>) {
    *PREFERRED.lock().unwrap() = Some(names);
}

/// The preferred item names of a generated lean-calls module file (`text`): each
/// ``/// `Lean.Decl` `` doc line's declaration, by the name of the `pub fn` that follows it (a
/// `pub static`'s lowercased, as constants are named upper-cased from the function name).
pub fn names_of_generated(text: &str) -> rustc_hash::FxHashMap<String, String> {
    let mut out = rustc_hash::FxHashMap::default();
    let mut decl: Option<&str> = None;
    for l in text.lines().map(str::trim) {
        if let Some(rest) = l.strip_prefix("/// `") {
            // Only a doc line that is the declaration's name alone names its item: a MacroM
            // wrapper's ("`X` over a `MacroM` handle: ...") is `<item>_m`, not the import of `X`.
            decl = rest.strip_suffix('`').filter(|d| !d.contains('`'));
            continue;
        }
        let Some(d) = decl else { continue };
        let name = if let Some(rest) = l.strip_prefix("pub fn ") {
            rest.split(['(', '<']).next().map(str::to_owned)
        } else if let Some(rest) = l.strip_prefix("pub static ") {
            rest.split(':').next().map(str::to_lowercase)
        } else {
            continue;
        };
        if let Some(n) = name {
            out.insert(d.to_owned(), n.trim().to_owned());
        }
        decl = None;
    }
    out
}

fn is_slot_module() -> bool {
    SLOT_MODULE.load(std::sync::atomic::Ordering::Relaxed)
}

fn import_item(
    tdb: &TypeDb,
    env: &FileEnv,
    st: &mut Local,
    d: &Decl,
    sig: &Signature,
    name: &str,
    inline: &rustc_hash::FxHashSet<String>,
) -> Result<String, String> {
    let arity = d.params().len() as u32;
    let lean = d.name().to_string();
    let (symbol, extern_c) = match d {
        Decl::Extern { ext, .. } => match ext.iter().find(|e| {
            matches!(e, ExternEntry::Adhoc(b) | ExternEntry::Inline(b, _) | ExternEntry::Standard(b, _)
                if { let s = b.to_string(); s == "c" || s == "all" })
        }) {
            Some(ExternEntry::Standard(_, c)) => (c.clone(), true),
            Some(ExternEntry::Inline(..)) => return Err("an inline C extern".into()),
            _ => (env.export_name(d.name()).unwrap_or_else(|| env.symbol_stem(d.name())), false),
        },
        _ => (env.export_name(d.name()).unwrap_or_else(|| env.symbol_stem(d.name())), false),
    };
    if extern_c && inline.contains(&symbol) {
        return Err("an extern whose C function lean.h defines static inline (no symbol)".into());
    }
    if d.params().is_empty() && matches!(d, Decl::Fdecl { .. }) {
        return Err("a constant (a global, for global!)".into());
    }
    // Compiler-made or macro-made declarations (`_override` constructors, which lean-glue has,
    // `_aux_…_macroRules_…`, …) are not what ports call.
    if let Some(slean_ir::name::Comp::Str(s)) = d.name().comps().last()
        && s.starts_with('_')
    {
        return Err(format!("an auxiliary declaration (`{s}`)"));
    }
    let monad = sig.monad_name(tdb);
    let monad_args = sig
        .params
        .iter()
        .zip(d.params())
        .filter(|(p, q)| p.from_monad && q.ty != IrType::Void)
        .count();
    let found = IMPORT_HANDLES
        .iter()
        .find(|(m, _, n, _)| monad.as_deref() == Some(*m) && *n == monad_args);
    // spec 016 FR33: a value-state monad (`MacroM`) keeps its raw import under the declaration's
    // name, as before it had a handle, with a wrapper over its handle beside it (`<name>_m`).
    let value_state = found.is_some_and(|(_, _, _, roles)| roles.contains('v'));
    let handle = found.filter(|_| !value_state);
    let mut generics: std::collections::BTreeSet<u32> = std::collections::BTreeSet::new();
    let mut rust_params: Vec<String> = Vec::new();
    let mut call: Vec<String> = Vec::new();
    let mut slots = 0;
    let mut owned_slots: Vec<usize> = Vec::new();
    // The value-state monad's context and state: whether each is borrowed.
    let mut vs_borrows: Vec<bool> = Vec::new();
    if let Some((_, h, _, _)) = handle {
        rust_params.push(format!("m: &mut lean_types::monad::{h}<'_>"));
    }
    for (i, (p, q)) in sig.params.iter().zip(d.params()).enumerate() {
        if q.ty == IrType::Void {
            continue;
        }
        if slots > 0 && !(p.from_monad && handle.is_some()) {
            return Err("the monad's arguments are not the last ones".into());
        }
        if q.ty == IrType::Erased {
            if !extern_c {
                call.push("_".into());
            }
            continue;
        }
        if p.from_monad && handle.is_some() {
            // A scalar (a scalar reader's value) has no reference to take.
            if !q.borrow && !q.ty.is_scalar() {
                owned_slots.push(slots);
            }
            slots += 1;
            continue;
        }
        let rt = tdb.rust_type_in(st, p.ty, p.depth, arity);
        if rt == RustTy::Erased {
            if q.ty.is_scalar() {
                return Err("an erased scalar argument".into());
            }
            call.push("_".into());
            continue;
        }
        let rt = fit(rt, &q.ty);
        params_of(&rt, &mut generics);
        let g: Vec<u32> = generics.iter().copied().collect();
        let pname = format!(
            "{}{}",
            rust_ident(&param_name(&tdb.name(p.name))).trim_start_matches("r#"),
            i
        );
        let ty = lt_value(&rt, &g);
        if q.borrow && !q.ty.is_scalar() {
            rust_params.push(format!("{pname}: &{ty}"));
        } else {
            rust_params.push(format!("{pname}: {ty}"));
        }
        if value_state && p.from_monad {
            vs_borrows.push(q.borrow && !q.ty.is_scalar());
        }
        call.push(pname);
    }
    if handle.is_some() {
        let owned = if owned_slots.is_empty() {
            String::new()
        } else {
            format!(
                " owned({})",
                owned_slots
                    .iter()
                    .map(|k| k.to_string())
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        };
        // A scalar reader's value (`s` in the handle's roles), passed unboxed.
        let scalar_slots: Vec<String> = handle
            .map(|(_, _, _, roles)| {
                roles
                    .bytes()
                    .enumerate()
                    .filter(|(_, r)| *r == b's')
                    .map(|(k, _)| k.to_string())
                    .collect()
            })
            .unwrap_or_default();
        let scalar = if scalar_slots.is_empty() {
            String::new()
        } else {
            format!(" scalar({})", scalar_slots.join(", "))
        };
        call.push(format!("m..{slots}{owned}{scalar}"));
    }
    let ret_ty = match ret_of(tdb, st, sig, d) {
        Ret::Plain(rt) => {
            params_of(&rt, &mut generics);
            let g: Vec<u32> = generics.iter().copied().collect();
            lt_value(&rt, &g)
        }
        Ret::Eio { value, error } => {
            params_of(&value, &mut generics);
            params_of(&error, &mut generics);
            let g: Vec<u32> = generics.iter().copied().collect();
            format!(
                "core::result::Result<{}, {}>",
                lt_value(&value, &g),
                lt_value(&error, &g)
            )
        }
    };
    let generic_ids: Vec<u32> = generics.iter().copied().collect();
    let arg_names: Vec<String> = call.iter().filter(|c| *c != "_").cloned().collect();
    let call_list: Vec<String> = call.clone();
    let generics = if generics.is_empty() {
        String::new()
    } else {
        format!(
            "<{}>",
            generics
                .iter()
                .map(|i| format!("T{i}: lean_obj::Value"))
                .collect::<Vec<_>>()
                .join(", ")
        )
    };
    let in_order = call.len() == rust_params.len() - usize::from(handle.is_some())
        && handle.is_none()
        && !call.iter().any(|c| c == "_");
    let call = if in_order {
        String::new()
    } else {
        format!("({})", call.join(", "))
    };
    let slot = if is_slot_module() {
        "    #[slot]\n"
    } else {
        ""
    };
    let line = format!(
        "    /// `{lean}`\n{slot}    pub fn {name}{generics}({}) -> {ret_ty} = \"{symbol}\"{call};\n",
        rust_params.join(", ")
    );
    if !value_state {
        return Ok(line);
    }
    // spec 016 FR33: `<name>_m` over a `MacroM` handle: it passes the handle's context and state
    // (the raw import's last two arguments) and keeps the result's state as the handle's.
    let (head, args) = spine(tdb, st, sig.result);
    let n = rust_params.len();
    if head.as_deref() != Some("EStateM.Result")
        || args.len() != 3
        || vs_borrows.len() != 2
        || arg_names.len() != n
    {
        return Err("a MacroM function whose result is not an EStateM.Result".into());
    }
    let mut g_set: std::collections::BTreeSet<u32> = generic_ids.iter().copied().collect();
    let value = tdb.rust_type_in(st, args[2], arity, arity);
    let error = tdb.rust_type_in(st, args[0], arity, arity);
    params_of(&value, &mut g_set);
    params_of(&error, &mut g_set);
    if g_set.len() != generic_ids.len() {
        return Err("a MacroM result naming type parameters its raw import does not".into());
    }
    let stored = |rt: &RustTy| match rt {
        RustTy::Erased | RustTy::Unit => "lean_obj::Obj".to_string(),
        _ => lt(crate::safe_views::sty(rt, &generic_ids)),
    };
    let (vt, et) = (stored(&value), stored(&error));
    if vs_borrows[1] {
        // A borrowed state cannot be moved out for the call: the raw import only.
        return Ok(line);
    }
    // The C arguments: the declaration's own (`_` for an erased one), then the handle's context
    // (owned when the IR takes it owned) and its state, moved out (`m..2 value`).
    let own_call: String = call_list[..call_list.len() - 2]
        .iter()
        .map(|a| format!("{a}, "))
        .collect();
    let owned_ctx = if vs_borrows[0] { "" } else { " owned(0)" };
    let m_line = format!(
        "    /// `{lean}` over a `MacroM` handle: its context and state, the result's state kept as\n    /// the handle's (spec 016 FR33).\n    pub fn {name}_m{generics}(m: &mut lean_types::monad::MacroM<'_>{}) -> core::result::Result<{vt}, {et}> = \"{symbol}\"({own_call}m..2 value{owned_ctx});\n",
        rust_params[..n - 2]
            .iter()
            .map(|p| format!(", {p}"))
            .collect::<String>(),
    );
    Ok(format!("{line}{m_line}"))
}

/// One forwarding function.
fn function(
    tdb: &TypeDb,
    env: &FileEnv,
    st: &mut Local,
    d: &Decl,
    sig: &Signature,
    name: &str,
) -> Result<String, String> {
    let arity = d.params().len() as u32;
    let lean = d.name().to_string();
    // The C symbol, and whether it is an extern's C function (which takes no erased arguments).
    let (symbol, extern_c) = match d {
        Decl::Extern { ext, .. } => match ext.iter().find(|e| {
            matches!(e, ExternEntry::Adhoc(b) | ExternEntry::Inline(b, _) | ExternEntry::Standard(b, _)
                if { let s = b.to_string(); s == "c" || s == "all" })
        }) {
            Some(ExternEntry::Standard(_, c)) => (c.clone(), true),
            Some(ExternEntry::Inline(..)) => return Err("an inline C extern".into()),
            _ => (env.export_name(d.name()).unwrap_or_else(|| env.symbol_stem(d.name())), false),
        },
        _ => (env.export_name(d.name()).unwrap_or_else(|| env.symbol_stem(d.name())), false),
    };
    let handle = handle_of(tdb, sig, d);
    let mut rust_params: Vec<String> = Vec::new();
    let mut c_params: Vec<String> = Vec::new();
    let mut c_args: Vec<String> = Vec::new();
    let mut generics = std::collections::BTreeSet::new();
    let mut monad_k = 0;
    if let Some((_, hty, _)) = handle {
        rust_params.push(format!("m: {hty}"));
    }
    for (i, (p, q)) in sig.params.iter().zip(d.params()).enumerate() {
        if q.ty == IrType::Void {
            continue;
        }
        let cty = c_type(&q.ty).ok_or_else(|| format!("IR type {:?}", q.ty))?;
        if q.ty == IrType::Erased {
            if !extern_c {
                c_params.push(format!("x{i}: {cty}"));
                c_args.push("crate::Obj::boxed(0).into_raw()".into());
            }
            continue;
        }
        c_params.push(format!("x{i}: {cty}"));
        if p.from_monad
            && let Some((_, _, fields)) = handle
        {
            let f = format!("m.{}", fields[monad_k]);
            monad_k += 1;
            c_args.push(if q.borrow {
                format!("crate::Handle::as_raw({f})")
            } else {
                format!("crate::Handle::into_raw({f}.clone())")
            });
            continue;
        }
        let rt = tdb.rust_type_in(st, p.ty, p.depth, arity);
        if rt == RustTy::Erased {
            // A type, a proof or another erased value the IR still takes.
            c_args.push(if q.ty.is_scalar() {
                "0".into()
            } else {
                "crate::Obj::boxed(0).into_raw()".into()
            });
            continue;
        }
        let rt = fit(rt, &q.ty);
        params_of(&rt, &mut generics);
        let pname = format!(
            "{}{}",
            rust_ident(&param_name(&tdb.name(p.name))).trim_start_matches("r#"),
            i
        );
        if q.borrow && !q.ty.is_scalar() {
            rust_params.push(format!("{pname}: &{}", spell(&rt)));
            c_args.push(format!("crate::Handle::as_raw({pname})"));
        } else {
            rust_params.push(format!("{pname}: {}", spell(&rt)));
            c_args.push(rt.to_abi(&pname));
        }
    }
    let rty = d.result_type();
    let c_ret = c_type(rty).ok_or_else(|| format!("IR result type {rty:?}"))?;
    let ret = ret_of(tdb, st, sig, d);
    let (ret_ty, decode) = match &ret {
        Ret::Plain(rt) if *rt == RustTy::Erased => ("()".to_string(), "let _ = r;".to_string()),
        Ret::Plain(rt) => {
            params_of(rt, &mut generics);
            (spell(rt), decode(rt, "r"))
        }
        Ret::Eio { value, error } => {
            params_of(value, &mut generics);
            params_of(error, &mut generics);
            let error = if *error == RustTy::Erased {
                RustTy::Obj
            } else {
                error.clone()
            };
            let (vty, map) = match value {
                RustTy::Erased => ("()".to_string(), ".map(|_: crate::Obj| ())".to_string()),
                RustTy::Bool | RustTy::Scalar(_) => (
                    value.rust(),
                    format!(".map(|b: crate::Boxed<{}>| b.get())", value.rust()),
                ),
                RustTy::Char => (
                    "char".into(),
                    ".map(|b: crate::Boxed<u32>| char::from_u32(b.get()).unwrap_or('\\0'))".into(),
                ),
                RustTy::Enum { repr, .. } => (
                    value.rust(),
                    format!(
                        ".map(|b: crate::Boxed<{}>| {}::from_repr(b.get()))",
                        repr.rust(),
                        value.rust()
                    ),
                ),
                _ => (spell(value), String::new()),
            };
            let inner = if map.is_empty() {
                vty.clone()
            } else {
                "_".into()
            };
            (
                format!("core::result::Result<{vty}, {}>", spell(&error)),
                format!(
                    "unsafe {{ crate::monad::eio::<{inner}, {}>(r) }}{map}",
                    spell(&error)
                ),
            )
        }
    };
    let generics = if generics.is_empty() {
        String::new()
    } else {
        format!(
            "<{}>",
            generics
                .iter()
                .map(|i| format!("T{i}: crate::Handle"))
                .collect::<Vec<_>>()
                .join(", ")
        )
    };
    let mut s = String::new();
    let _ = writeln!(s, "/// `{lean}` (compiled: `{symbol}`)");
    let _ = writeln!(
        s,
        "pub fn {name}{generics}({}) -> {ret_ty} {{",
        rust_params.join(", ")
    );
    let _ = writeln!(s, "    unsafe extern \"C\" {{");
    let _ = writeln!(s, "        #[link_name = \"{symbol}\"]");
    if d.params().is_empty() && matches!(d, Decl::Fdecl { .. }) {
        // A constant compiles to a global variable (computed by the module's initializer, or
        // static data), not a function: read it, with a new reference for the caller.
        let _ = writeln!(s, "        static G: {c_ret};");
        let _ = writeln!(s, "    }}");
        if rty.is_scalar() {
            let _ = writeln!(s, "    let r = unsafe {{ G }};");
        } else {
            let _ = writeln!(
                s,
                "    let r = unsafe {{\n        slean_rt::lean::lean_inc(G);\n        G\n    }};"
            );
        }
    } else {
        let _ = writeln!(s, "        fn f({}) -> {c_ret};", c_params.join(", "));
        let _ = writeln!(s, "    }}");
        let _ = writeln!(s, "    let r = unsafe {{ f({}) }};", c_args.join(", "));
    }
    let _ = writeln!(s, "    {decode}");
    let _ = writeln!(s, "}}\n");
    Ok(s)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 036 FR2: another Lean version keeps the default version's item names; a MacroM
    /// wrapper's doc line (`X` over a `MacroM` handle) does not rename the import of `X`.
    #[test]
    fn wrapper_doc_lines_keep_the_import_name() {
        let text = "    /// `Lean.Macro.getCurrNamespace`\n    pub fn get_curr_namespace(a0: &C, a1: S) -> R = \"l_x\";\n    /// `Lean.Macro.getCurrNamespace` over a `MacroM` handle: its context and state\n    /// kept (spec 016 FR33).\n    pub fn get_curr_namespace_m(m: &mut M<'_>) -> R = \"l_x\"(..);\n";
        let names = names_of_generated(text);
        assert_eq!(
            names.get("Lean.Macro.getCurrNamespace").map(String::as_str),
            Some("get_curr_namespace")
        );
    }

    /// spec 016 FR20: the functions lean.h defines `static inline` (return types with pointers
    /// included) are found, so that lean-calls skips the externs they implement; declarations
    /// with a symbol (`LEAN_EXPORT`) are not.
    #[test]
    fn lean_h_inline_functions_are_found() {
        let h = "static inline bool lean_is_scalar(lean_object * o) { return true; }\n\
                 static inline lean_object * lean_ctor_get(b_lean_obj_arg o, unsigned i) {\n\
                 static inline uint8_t* lean_ctor_scalar_cptr(lean_object * o) {\n\
                 LEAN_EXPORT lean_object * lean_nat_big_add(lean_object * a1, lean_object * a2);\n\
                 static inline unsigned lean_get_max_ctor_tag(void) { return 244; }\n";
        let found = lean_h_inline_functions(h);
        for f in [
            "lean_is_scalar",
            "lean_ctor_get",
            "lean_ctor_scalar_cptr",
            "lean_get_max_ctor_tag",
        ] {
            assert!(found.contains(f), "{f}: {found:?}");
        }
        assert!(!found.contains("lean_nat_big_add"), "{found:?}");
        assert_eq!(found.len(), 4, "{found:?}");
    }

    /// spec 016 FR40: the handle tables parse from their data files, comments skipped: each import
    /// handle has one role character per slot, and each view handle names its fields.
    #[test]
    fn handle_tables_parse_with_one_role_per_slot() {
        assert!(super::IMPORT_HANDLES.len() > 50);
        for (m, h, slots, roles) in super::IMPORT_HANDLES.iter() {
            assert_eq!(roles.len(), *slots, "{m} ({h})");
        }
        assert!(
            super::IMPORT_HANDLES
                .iter()
                .any(|r| *r == ("Lean.MacroM", "MacroM", 2, "-v"))
        );
        for (m, h, fields) in super::HANDLES.iter() {
            assert!(h.starts_with("crate::monad::") && !fields.is_empty(), "{m}");
        }
        let rows: Vec<Vec<&str>> =
            super::table_rows("# a comment\nA\tB\t2\t-c\n\nC\tD\t1\tc\n").collect();
        assert_eq!(rows, [vec!["A", "B", "2", "-c"], vec!["C", "D", "1", "c"]]);
    }
}
