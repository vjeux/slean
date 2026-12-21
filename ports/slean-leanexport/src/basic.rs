//! Port of lean4 `src/LeanExport/Basic.lean` (v4.37.0; Copyright (c) 2025 Lean FRO, LLC,
//! Apache 2.0): the lean4export NDJSON writer.

use lean_obj::{LString, Nat};
use lean_types::lean::data::json::basic::{Json, JsonApi};
use lean_types::lean::declaration::{
    DefinitionSafety, QuotKind, ReducibilityHints, ReducibilityHintsView,
};
use lean_types::lean::expr::BinderInfo;
use lean_types::prelude::*;

fn str_json(s: &str) -> Json {
    Json::str(LString::new(s))
}

/// `BinderInfo.toJson`.
pub fn binder_info_to_json(bi: BinderInfo) -> Json {
    str_json(match bi {
        BinderInfo::Default => "default",
        BinderInfo::Implicit => "implicit",
        BinderInfo::StrictImplicit => "strictImplicit",
        BinderInfo::InstImplicit => "instImplicit",
    })
}

/// `ReducibilityHints.toJson`.
pub fn reducibility_hints_to_json(h: &ReducibilityHints) -> Json {
    match h.view() {
        ReducibilityHintsView::Opaque => str_json("opaque"),
        ReducibilityHintsView::Abbrev => str_json("abbrev"),
        ReducibilityHintsView::Regular { a0 } => {
            let n = Json::num(slean_lean::data::data::json::from_nat(Nat::from_u64(
                a0 as u64,
            )));
            let field = lean_types::Prod::new(LString::new("regular"), n);
            let fields = lean_types::List::cons(field, lean_types::List::nil());
            slean_lean::data::data::json::mk_obj(&fields)
        }
        ReducibilityHintsView::_Phantom(..) => unreachable!(),
    }
}

/// `ReducibilityHints` as `slean_ndjson`'s.
pub(crate) fn ndjson_hints(h: &ReducibilityHints) -> slean_olean::ndjson::ReducibilityHints {
    match h.view() {
        ReducibilityHintsView::Opaque => slean_olean::ndjson::ReducibilityHints::Opaque,
        ReducibilityHintsView::Abbrev => slean_olean::ndjson::ReducibilityHints::Abbrev,
        ReducibilityHintsView::Regular { a0 } => {
            slean_olean::ndjson::ReducibilityHints::Regular(a0)
        }
        ReducibilityHintsView::_Phantom(..) => unreachable!(),
    }
}

/// `QuotKind` as `slean_ndjson`'s.
pub(crate) fn ndjson_quot_kind(k: QuotKind) -> slean_olean::ndjson::QuotKind {
    match k {
        QuotKind::Type => slean_olean::ndjson::QuotKind::Type,
        QuotKind::Ctor => slean_olean::ndjson::QuotKind::Ctor,
        QuotKind::Lift => slean_olean::ndjson::QuotKind::Lift,
        QuotKind::Ind => slean_olean::ndjson::QuotKind::Ind,
    }
}

/// `DefinitionSafety` as `slean_ndjson`'s.
pub(crate) fn ndjson_safety(s: DefinitionSafety) -> slean_olean::ndjson::DefinitionSafety {
    match s {
        DefinitionSafety::Unsafe => slean_olean::ndjson::DefinitionSafety::Unsafe,
        DefinitionSafety::Safe => slean_olean::ndjson::DefinitionSafety::Safe,
        DefinitionSafety::Partial => slean_olean::ndjson::DefinitionSafety::Partial,
    }
}

/// A `Nat` field kept for `slean_olean::ndjson::write` ([`Num`](slean_olean::ndjson::write::Num) borrows the
/// digits of a number without a `u64`).
pub(crate) enum NumField {
    Small(u64),
    Digits(String),
}

impl NumField {
    pub(crate) fn of(n: &Nat) -> NumField {
        match n.to_u64() {
            Some(v) => NumField::Small(v),
            None => NumField::Digits(n.to_string()),
        }
    }

    pub(crate) fn get(&self) -> slean_olean::ndjson::write::Num<'_> {
        match self {
            NumField::Small(v) => slean_olean::ndjson::write::Num::Small(*v),
            NumField::Digits(d) => slean_olean::ndjson::write::Num::Digits(d),
        }
    }
}

/// `QuotKind.toJson`.
pub fn quot_kind_to_json(k: QuotKind) -> Json {
    str_json(match k {
        QuotKind::Type => "type",
        QuotKind::Ctor => "ctor",
        QuotKind::Lift => "lift",
        QuotKind::Ind => "ind",
    })
}

/// `DefinitionSafety.toJson`.
pub fn definition_safety_to_json(s: DefinitionSafety) -> Json {
    str_json(match s {
        DefinitionSafety::Unsafe => "unsafe",
        DefinitionSafety::Safe => "safe",
        DefinitionSafety::Partial => "partial",
    })
}

pub(crate) type IoError = lean_types::init::system::io_error::Error;
pub(crate) type M<T> = Result<lean_types::Prod<T, State>, IoError>;

use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean_export::basic::{Context, State, StateApi};

/// `removeMData e`: `e` without metadata nodes (and with `nonDep := false` on `let`s),
/// memoized in `noMDataExprs`.
pub(crate) fn remove_m_data_go(e: &Expr, s: State) -> (Expr, State) {
    use slean_rt::containers::HashMapExt;
    if let Some(x) = s.no_m_data_exprs().get(e) {
        let x = x.clone();
        return (x, s);
    }
    let (e2, s) = match e.view() {
        ExprView::Mdata { expr, .. } => remove_m_data_go(expr, s),
        ExprView::Fvar { .. } | ExprView::Mvar { .. } => {
            lean_panic(
                "PANIC at _private.LeanExport.Basic.0.LeanExport.removeMData LeanExport.Basic:170:26: unreachable code has been reached",
            );
            (
                slean_lean::lean_globals::lean::expr::INST_INHABITED_EXPR
                    .get()
                    .default()
                    .clone(),
                s,
            )
        }
        ExprView::Bvar { .. }
        | ExprView::Sort { .. }
        | ExprView::Const { .. }
        | ExprView::Lit { .. } => (e.clone(), s),
        ExprView::App { r#fn, arg } => {
            let (f, s) = remove_m_data_go(r#fn, s);
            let (a, s) = remove_m_data_go(arg, s);
            (
                slean_lean::data::vocab::expr_odb::app_spine_entries::update_app_bang_impl(e, f, a),
                s,
            )
        }
        ExprView::Lam {
            binder_type, body, ..
        } => {
            let (d, s) = remove_m_data_go(binder_type, s);
            let (b, s) = remove_m_data_go(body, s);
            (
                slean_lean::data::vocab::expr3::update_lambda_e_bang(e.clone(), d, b),
                s,
            )
        }
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => {
            let (d, s) = remove_m_data_go(r#type, s);
            let (v, s) = remove_m_data_go(value, s);
            let (b, s) = remove_m_data_go(body, s);
            (
                slean_lean::data::vocab::expr_odb::update_let_bang_impl(e.clone(), d, v, b, false),
                s,
            )
        }
        ExprView::ForallE {
            binder_type, body, ..
        } => {
            let (d, s) = remove_m_data_go(binder_type, s);
            let (b, s) = remove_m_data_go(body, s);
            (
                slean_lean::data::vocab::expr3::update_forall_e_bang(e.clone(), d, b),
                s,
            )
        }
        ExprView::Proj { r#struct, .. } => {
            let (x, s) = remove_m_data_go(r#struct, s);
            (
                slean_lean::data::vocab::expr_odb::more_entries::update_proj_bang_impl(
                    e.clone(),
                    x,
                ),
                s,
            )
        }
        ExprView::_Phantom(..) => unreachable!(),
    };
    let s = modify_field(
        s,
        NO_M_DATA_EXPRS,
        |m: lean_types::lean_std::data::hash_map::basic::HashMap<Expr, Expr>| {
            m.insert(e.clone(), e2.clone())
        },
    );
    (e2, s)
}

/// `removeMData e`.
#[lean_obj::lean_export("_private.LeanExport.Basic.0.LeanExport.removeMData", io, boxed)]
pub fn remove_m_data(e: Expr, _ctx: &Context, s: State) -> M<Expr> {
    let (r, s) = remove_m_data_go(&e, s);
    Ok(lean_types::Prod::new(r, s))
}

/// `panic! msg` (the message is printed; the caller returns the default value).
pub(crate) fn lean_panic(msg: &str) {
    let none = lean_types::init::prelude::Inhabited::mk(lean_obj::Obj::boxed(0));
    let _ = slean_init::core_data::init::prelude::panic(&none, lean_obj::LString::new(msg));
}

lean_obj::global! {
    /// `instToStringString` (Init's compiled instance object).
    pub static INST_TO_STRING_STRING: lean_obj::Obj = "l_instToStringString";
}

pub(crate) fn nat_json(n: Nat) -> Json {
    Json::num(slean_lean::data::data::json::from_nat(n))
}

/// `Json.mkObj fields`.
pub(crate) fn mk_obj(fields: Vec<(&str, Json)>) -> Json {
    let list = fields
        .into_iter()
        .rev()
        .fold(lean_types::List::nil(), |l, (k, v)| {
            lean_types::List::cons(lean_types::Prod::new(LString::new(k), v), l)
        });
    slean_lean::data::data::json::mk_obj(&list)
}

/// `IO.println (j.setObjVal! namespaced idx).compress`.
fn print_entry(j: Json, namespaced: &str, idx: &Nat) -> Result<(), IoError> {
    let j = slean_lean::data::data::json::set_obj_val_bang(
        j,
        LString::new(namespaced),
        nat_json(idx.clone()),
    );
    let line = slean_lean::data::data::json::compress(j);
    let inst = lean_types::init::data::to_string::basic::ToString::from_obj(
        INST_TO_STRING_STRING.get().clone(),
    );
    slean_init::system::init::system::io::println(inst, ::lean_obj::retype(line))?;
    Ok(())
}

/// A name, level or expression record of `getIdx`: its fields, the indices of what it refers
/// to already dumped. Its own index is added when it is printed (`getIdx`'s
/// `s.setObjVal! namespaced idx`), and it is written by `slean_olean::ndjson::write` with the bytes
/// `Json.compress` gives the JSON Lean builds for it, without building that JSON.
pub(crate) enum Line {
    /// `.str pre s`.
    NameStr(u64, LString),
    /// `.num pre i`.
    NameNum(u64, Nat),
    /// `.succ l`.
    Succ(u64),
    /// `.max a b` (`false`) or `.imax a b` (`true`).
    Max(bool, u64, u64),
    /// `.param n`.
    Param(u64),
    /// `.bvar i`.
    BVar(Nat),
    /// `.sort l`.
    Sort(u64),
    /// `.const n us`.
    Const(u64, Vec<u64>),
    /// `.app f a`.
    App(u64, u64),
    /// `.lam` (`true`) or `.forallE`: name, type, body and binder info.
    Binder(bool, u64, u64, u64, slean_olean::ndjson::BinderInfo),
    /// `.letE`: name, type, value, body and `nondep`.
    Let(u64, u64, u64, u64, bool),
    /// `.proj s i e`.
    Proj(u64, Nat, u64),
    /// `.lit (.natVal n)`.
    NatLit(Nat),
    /// `.lit (.strVal s)`.
    StrLit(LString),
    /// `.lit (.byteArrayVal bs)` (Lean v4.38).
    ByteArrayLit(lean_types::ByteArray),
    /// `.mdata d e`: `KVMap.toJson d` and `e`'s index.
    MData(Json, u64),
    /// The JSON of a case that panicked (its default, `Json.null`), printed through Lean's
    /// `setObjVal!` and `compress`, which panic and print `null` as Lean's do.
    Json(Json),
}

/// A `Nat` field as `slean_ndjson` writes it: its decimal digits when it has no `u64`.
fn with_num<R>(n: &Nat, f: impl FnOnce(slean_olean::ndjson::write::Num<'_>) -> R) -> R {
    match n.to_u64() {
        Some(v) => f(slean_olean::ndjson::write::Num::Small(v)),
        None => f(slean_olean::ndjson::write::Num::Digits(&n.to_string())),
    }
}

/// An index `getIdx` returned (a `HashMap`'s size, so it has a `u64`).
pub(crate) fn idx_u64(n: &Nat) -> u64 {
    n.to_u64().expect("an export index is a map's size")
}

thread_local! {
    /// The line being written (kept, so lines reuse its allocation).
    static LINE: std::cell::RefCell<Vec<u8>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// `IO.println line` of the line `f` writes: `IO.print` of it with its newline, as `println`
/// is defined.
pub(crate) fn print_with(f: impl FnOnce(&mut Vec<u8>)) -> Result<(), IoError> {
    let s = LINE.with(|b| {
        let mut b = b.borrow_mut();
        b.clear();
        f(&mut b);
        b.push(b'\n');
        LString::new(std::str::from_utf8(&b).expect("a record is UTF-8"))
    });
    let inst = lean_types::init::data::to_string::basic::ToString::from_obj(
        INST_TO_STRING_STRING.get().clone(),
    );
    slean_init::system::init::system::io::print(inst, ::lean_obj::retype(s))?;
    Ok(())
}

/// `IO.println (rec.setObjVal! namespaced idx).compress` for a record `rec` of `getIdx`.
fn print_line(line: Line, namespaced: &str, idx: &Nat) -> Result<(), IoError> {
    use slean_olean::ndjson::write as w;
    let id = idx_u64(idx);
    match line {
        Line::Json(j) => print_entry(j, namespaced, idx),
        Line::NameStr(pre, s) => print_with(|o| w::name_str(o, id, pre, s.as_str())),
        Line::NameNum(pre, i) => print_with(|o| with_num(&i, |i| w::name_num(o, id, pre, i))),
        Line::Succ(l) => print_with(|o| w::level_succ(o, id, l)),
        Line::Max(imax, a, b) => print_with(|o| w::level_max(o, id, imax, a, b)),
        Line::Param(n) => print_with(|o| w::level_param(o, id, n)),
        Line::BVar(i) => print_with(|o| with_num(&i, |i| w::expr_bvar(o, id, i))),
        Line::Sort(l) => print_with(|o| w::expr_sort(o, id, l)),
        Line::Const(n, us) => print_with(|o| w::expr_const(o, id, n, &us)),
        Line::App(f, a) => print_with(|o| w::expr_app(o, id, f, a)),
        Line::Binder(true, n, t, b, bi) => print_with(|o| w::expr_lam(o, id, n, t, b, bi)),
        Line::Binder(false, n, t, b, bi) => print_with(|o| w::expr_pi(o, id, n, t, b, bi)),
        Line::Let(n, t, v, b, nd) => print_with(|o| w::expr_let(o, id, n, t, v, b, nd)),
        Line::Proj(s, i, e) => print_with(|o| with_num(&i, |i| w::expr_proj(o, id, s, i, e))),
        Line::NatLit(v) => print_with(|o| with_num(&v, |v| w::expr_nat(o, id, v))),
        Line::StrLit(s) => print_with(|o| w::expr_str(o, id, s.as_str())),
        Line::ByteArrayLit(bs) => {
            let ba = <lean_obj::LByteArray as lean_obj::Value>::from_obj(bs.into_obj());
            print_with(|o| w::expr_byte_array(o, id, ba.as_slice()))
        }
        Line::MData(d, e) => {
            let d = slean_lean::data::data::json::compress(d);
            print_with(|o| w::expr_mdata(o, id, d.as_str().as_bytes(), e))
        }
    }
}

/// `BinderInfo` as `slean_ndjson`'s.
pub(crate) fn ndjson_binder_info(bi: BinderInfo) -> slean_olean::ndjson::BinderInfo {
    match bi {
        BinderInfo::Default => slean_olean::ndjson::BinderInfo::Default,
        BinderInfo::Implicit => slean_olean::ndjson::BinderInfo::Implicit,
        BinderInfo::StrictImplicit => slean_olean::ndjson::BinderInfo::StrictImplicit,
        BinderInfo::InstImplicit => slean_olean::ndjson::BinderInfo::InstImplicit,
    }
}

/// `getIdx x namespaced getM setM rec` for a visited map: the cached index, or `rec`'s JSON
/// printed with the next index.
fn get_idx<K: slean_rt::containers::Key + Clone>(
    x: &K,
    namespaced: &str,
    get_m: fn(&State) -> &lean_types::lean_std::data::hash_map::basic::HashMap<K, Nat>,
    field: usize,
    kind: fn(&mut crate::visited::Session) -> &mut crate::visited::Visited<K>,
    s: State,
    rec: impl FnOnce(State) -> Result<(Line, State), IoError>,
) -> Result<(Nat, State), IoError> {
    use slean_rt::containers::HashMapExt;
    // Under `dumpEnv`, the indices are the session's (crate::visited), the state's maps unused.
    if let Some(found) = crate::visited::with(kind, |v| v.get(x)) {
        if let Some(i) = found {
            return Ok((Nat::from_u64(i), s));
        }
        let (j, s) = rec(s)?;
        let idx = crate::visited::with(kind, |v| v.len() as u64).expect("the session runs");
        let idx = Nat::from_u64(idx);
        print_line(j, namespaced, &idx)?;
        crate::visited::with(kind, |v| v.insert(x.clone(), idx_u64(&idx)));
        return Ok((idx, s));
    }
    if let Some(idx) = get_m(&s).get(x) {
        let idx = idx.clone();
        return Ok((idx, s));
    }
    let (j, s) = rec(s)?;
    let idx = Nat::from_u64(get_m(&s).size() as u64);
    print_line(j, namespaced, &idx)?;
    let s = modify_field(
        s,
        field,
        |m: lean_types::lean_std::data::hash_map::basic::HashMap<K, Nat>| {
            m.insert(x.clone(), idx.clone())
        },
    );
    Ok((idx, s))
}

/// `dumpName n`.
pub(crate) fn dump_name_go(
    n: &lean_types::init::prelude::Name,
    s: State,
) -> Result<(Nat, State), IoError> {
    use lean_types::init::prelude::NameView;
    get_idx(
        n,
        "in",
        |s| s.visited_names(),
        VISITED_NAMES,
        |v| &mut v.names,
        s,
        |s| match n.view() {
            NameView::Anonymous => {
                lean_panic(
                    "PANIC at _private.LeanExport.Basic.0.LeanExport.dumpName LeanExport.Basic:143:18: unreachable code has been reached",
                );
                Ok((Line::Json(Json::null()), s))
            }
            NameView::Str { pre, str } => {
                let (p, s) = dump_name_go(pre, s)?;
                Ok((Line::NameStr(idx_u64(&p), str.clone()), s))
            }
            NameView::Num { pre, i } => {
                let (p, s) = dump_name_go(pre, s)?;
                Ok((Line::NameNum(idx_u64(&p), i.clone()), s))
            }
            NameView::_Phantom(..) => unreachable!(),
        },
    )
}

/// `dumpLevel l`.
pub(crate) fn dump_level_go(
    l: &lean_types::lean::level::Level,
    s: State,
) -> Result<(Nat, State), IoError> {
    use lean_types::lean::level::LevelView;
    get_idx(
        l,
        "il",
        |s| s.visited_levels(),
        VISITED_LEVELS,
        |v| &mut v.levels,
        s,
        |s| match l.view() {
            LevelView::Zero | LevelView::Mvar { .. } => {
                lean_panic(
                    "PANIC at _private.LeanExport.Basic.0.LeanExport.dumpLevel LeanExport.Basic:151:23: unreachable code has been reached",
                );
                Ok((Line::Json(Json::null()), s))
            }
            LevelView::Succ { a0 } => {
                let (i, s) = dump_level_go(a0, s)?;
                Ok((Line::Succ(idx_u64(&i)), s))
            }
            LevelView::Max { a0, a1 } | LevelView::Imax { a0, a1 } => {
                let imax = matches!(l.view(), LevelView::Imax { .. });
                let (i1, s) = dump_level_go(a0, s)?;
                let (i2, s) = dump_level_go(a1, s)?;
                Ok((Line::Max(imax, idx_u64(&i1), idx_u64(&i2)), s))
            }
            LevelView::Param { a0 } => {
                let (i, s) = dump_name_go(a0, s)?;
                Ok((Line::Param(idx_u64(&i)), s))
            }
            LevelView::_Phantom(..) => unreachable!(),
        },
    )
}

/// `dumpName n`.
#[lean_obj::lean_export("_private.LeanExport.Basic.0.LeanExport.dumpName", io, boxed)]
pub fn dump_name(n: lean_types::init::prelude::Name, _ctx: &Context, s: State) -> M<Nat> {
    let (i, s) = dump_name_go(&n, s)?;
    Ok(lean_types::Prod::new(i, s))
}

/// `dumpLevel l`.
#[lean_obj::lean_export("_private.LeanExport.Basic.0.LeanExport.dumpLevel", io, boxed)]
pub fn dump_level(l: lean_types::lean::level::Level, _ctx: &Context, s: State) -> M<Nat> {
    let (i, s) = dump_level_go(&l, s)?;
    Ok(lean_types::Prod::new(i, s))
}

/// `dumpExprAux.dumpNatDeps` / `dumpStrDeps`: `c` dumped first when the environment has it
/// and it is not exported yet.
fn dump_const_dep(c: &str, ctx: &Context, s: State) -> Result<State, IoError> {
    use lean_types::lean_export::basic::ContextApi;
    use slean_rt::containers::HashSetExt;
    let n = dotted(c);
    if s.visited_constants().contains(&n) {
        return Ok(s);
    }
    if slean_lean::env::environment::find_q(ctx.env().clone(), n.clone(), false)
        .get()
        .is_none()
    {
        return Ok(s);
    }
    crate::constant::dump_constant_go(&n, ctx, s)
}

/// `dumpExprAux e`.
pub(crate) fn dump_expr_aux_go(e: &Expr, ctx: &Context, s: State) -> Result<(Nat, State), IoError> {
    get_idx(
        e,
        "ie",
        |s| s.visited_exprs(),
        VISITED_EXPRS,
        |v| &mut v.exprs,
        s,
        |s| match e.view() {
            ExprView::Fvar { .. } | ExprView::Mvar { .. } => {
                lean_panic(
                    "PANIC at LeanExport.dumpExprAux LeanExport.Basic:203:29: cannot export free variables or metavariables",
                );
                Ok((Line::Json(Json::null()), s))
            }
            ExprView::Mdata { data_0, expr } => {
                let (i, s) = dump_expr_aux_go(expr, ctx, s)?;
                Ok((Line::MData(kv_map_to_json(data_0.clone()), idx_u64(&i)), s))
            }
            ExprView::Bvar { de_bruijn_index } => Ok((Line::BVar(de_bruijn_index.clone()), s)),
            ExprView::Lit { a0 } => {
                use lean_types::lean::expr::LiteralView;
                match a0.view() {
                    LiteralView::NatVal { val } => {
                        let s = dump_const_dep("Nat", ctx, s)?;
                        Ok((Line::NatLit(val.clone()), s))
                    }
                    LiteralView::StrVal { val } => {
                        let s = dump_const_dep("Char.ofNat", ctx, s)?;
                        let s = dump_const_dep("String.ofList", ctx, s)?;
                        let s = dump_const_dep("String", ctx, s)?;
                        let s = dump_const_dep("ByteArray", ctx, s)?;
                        let s = dump_const_dep("UInt8.ofNat", ctx, s)?;
                        Ok((Line::StrLit(val.clone()), s))
                    }
                    LiteralView::ByteArrayVal { val } => {
                        let s = dump_const_dep("ByteArray", ctx, s)?;
                        let s = dump_const_dep("UInt8.ofNat", ctx, s)?;
                        Ok((Line::ByteArrayLit(val.clone()), s))
                    }
                    LiteralView::_Phantom(..) => unreachable!(),
                }
            }
            ExprView::Sort { u } => {
                let (i, s) = dump_level_go(u, s)?;
                Ok((Line::Sort(idx_u64(&i)), s))
            }
            ExprView::Const { decl_name, us } => {
                let (n, mut s) = dump_name_go(decl_name, s)?;
                let mut ls = Vec::new();
                for u in us.iter() {
                    let (i, s2) = dump_level_go(u, s)?;
                    s = s2;
                    ls.push(idx_u64(&i));
                }
                Ok((Line::Const(idx_u64(&n), ls), s))
            }
            ExprView::App { r#fn, arg } => {
                let (f, s) = dump_expr_aux_go(r#fn, ctx, s)?;
                let (a, s) = dump_expr_aux_go(arg, ctx, s)?;
                Ok((Line::App(idx_u64(&f), idx_u64(&a)), s))
            }
            ExprView::Lam {
                binder_name,
                binder_type,
                body,
                binder_info,
            }
            | ExprView::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let lam = matches!(e.view(), ExprView::Lam { .. });
                let (n, s) = dump_name_go(binder_name, s)?;
                let (d, s) = dump_expr_aux_go(binder_type, ctx, s)?;
                let (b, s) = dump_expr_aux_go(body, ctx, s)?;
                let bi = ndjson_binder_info(binder_info);
                Ok((
                    Line::Binder(lam, idx_u64(&n), idx_u64(&d), idx_u64(&b), bi),
                    s,
                ))
            }
            ExprView::LetE {
                decl_name,
                r#type,
                value,
                body,
                nondep,
            } => {
                let (n, s) = dump_name_go(decl_name, s)?;
                let (d, s) = dump_expr_aux_go(r#type, ctx, s)?;
                let (v, s) = dump_expr_aux_go(value, ctx, s)?;
                let (b, s) = dump_expr_aux_go(body, ctx, s)?;
                Ok((
                    Line::Let(idx_u64(&n), idx_u64(&d), idx_u64(&v), idx_u64(&b), nondep),
                    s,
                ))
            }
            ExprView::Proj {
                type_name,
                idx,
                r#struct,
            } => {
                let (n, s) = dump_name_go(type_name, s)?;
                let (x, s) = dump_expr_aux_go(r#struct, ctx, s)?;
                Ok((Line::Proj(idx_u64(&n), idx.clone(), idx_u64(&x)), s))
            }
            ExprView::_Phantom(..) => unreachable!(),
        },
    )
}

/// `dumpExprAux e`.
#[lean_obj::lean_export("LeanExport.dumpExprAux", io, boxed)]
pub fn dump_expr_aux(e: Expr, ctx: &Context, s: State) -> M<Nat> {
    let (i, s) = dump_expr_aux_go(&e, ctx, s)?;
    Ok(lean_types::Prod::new(i, s))
}

/// The `Name` of a dotted string (`Nat`, `Char.ofNat`).
pub(crate) fn dotted(s: &str) -> lean_types::init::prelude::Name {
    use lean_types::init::prelude::{Name, NameApi};
    s.split('.')
        .fold(Name::anonymous(), |p, c| Name::str(p, LString::new(c)))
}

pub(crate) fn dump_names_go(
    names: &lean_types::List<lean_types::init::prelude::Name>,
    s: State,
) -> Result<(Vec<Nat>, State), IoError> {
    let mut s = s;
    let mut idxs = Vec::new();
    for n in names.iter() {
        let (i, s2) = dump_name_go(n, s)?;
        s = s2;
        idxs.push(i);
    }
    Ok((idxs, s))
}

pub(crate) fn nats_json(idxs: Vec<Nat>) -> Json {
    Json::arr(lean_obj::LArray::from_vec(
        idxs.into_iter().map(nat_json).collect(),
    ))
}

/// `dumpUparams uparams`: the names, then their `Level.param`s, dumped; the names' indices.
#[lean_obj::lean_export("_private.LeanExport.Basic.0.LeanExport.dumpUparams", io, boxed)]
pub fn dump_uparams(
    uparams: lean_types::List<lean_types::init::prelude::Name>,
    _ctx: &Context,
    s: State,
) -> M<Json> {
    use lean_types::lean::level::{Level, LevelApi};
    let (idxs, mut s) = dump_names_go(&uparams, s)?;
    for n in uparams.iter() {
        let (_, s2) = dump_level_go(&Level::param(n.clone()), s)?;
        s = s2;
    }
    Ok(lean_types::Prod::new(nats_json(idxs), s))
}

/// `dumpNames names`.
#[lean_obj::lean_export("_private.LeanExport.Basic.0.LeanExport.dumpNames", io, boxed)]
pub fn dump_names(
    names: lean_types::List<lean_types::init::prelude::Name>,
    _ctx: &Context,
    s: State,
) -> M<Json> {
    let (idxs, s) = dump_names_go(&names, s)?;
    Ok(lean_types::Prod::new(nats_json(idxs), s))
}

/// `dumpExpr e`: metadata removed first (with a fresh `noMDataExprs`) unless it is exported.
#[lean_obj::lean_export("LeanExport.dumpExpr", io, boxed)]
pub fn dump_expr(e: Expr, ctx: &Context, s: State) -> M<Nat> {
    use slean_rt::containers::HashMapExt;
    let (e, s) = if s.export_m_data() {
        (e, s)
    } else {
        let s = s.with_no_m_data_exprs(HashMapExt::empty());
        remove_m_data_go(&e, s)
    };
    let (i, s) = dump_expr_aux_go(&e, ctx, s)?;
    Ok(lean_types::Prod::new(i, s))
}

/// `dumpExpr e` threading the state (shared with `dumpConstant`).
pub(crate) fn dump_expr_go(e: &Expr, ctx: &Context, s: State) -> Result<(Nat, State), IoError> {
    use slean_rt::containers::HashMapExt;
    let (e, s) = if s.export_m_data() {
        (e.clone(), s)
    } else {
        let s = s.with_no_m_data_exprs(HashMapExt::empty());
        remove_m_data_go(e, s)
    };
    dump_expr_aux_go(&e, ctx, s)
}

/// `IO.println (Json.mkObj fields).compress` (`dumpConstant.dumpObj`).
pub(crate) fn print_json(j: Json) -> Result<(), IoError> {
    let line = slean_lean::data::data::json::compress(j);
    let inst = lean_types::init::data::to_string::basic::ToString::from_obj(
        INST_TO_STRING_STRING.get().clone(),
    );
    slean_init::system::init::system::io::println(inst, ::lean_obj::retype(line))?;
    Ok(())
}

/// `dumpExprAux.dumpNatDeps`.
#[lean_obj::lean_export(
    "_private.LeanExport.Basic.0.LeanExport.dumpExprAux.dumpNatDeps",
    io,
    boxed
)]
pub fn dump_nat_deps(ctx: &Context, s: State) -> M<lean_obj::Obj> {
    let s = dump_const_dep("Nat", ctx, s)?;
    Ok(lean_types::Prod::new(lean_obj::Obj::boxed(0), s))
}

/// `dumpExprAux.dumpStrDeps`.
#[lean_obj::lean_export(
    "_private.LeanExport.Basic.0.LeanExport.dumpExprAux.dumpStrDeps",
    io,
    boxed
)]
pub fn dump_str_deps(ctx: &Context, s: State) -> M<lean_obj::Obj> {
    let s = dump_const_dep("Char.ofNat", ctx, s)?;
    let s = dump_const_dep("String.ofList", ctx, s)?;
    let s = dump_const_dep("String", ctx, s)?;
    let s = dump_const_dep("ByteArray", ctx, s)?;
    let s = dump_const_dep("UInt8.ofNat", ctx, s)?;
    Ok(lean_types::Prod::new(lean_obj::Obj::boxed(0), s))
}

/// `KVMap.toJson kvs`: each entry as `k.toString` ↦ `reprStr v`.
#[lean_obj::lean_export("_private.LeanExport.Basic.0.Lean.KVMap.toJson")]
pub fn kv_map_to_json(kvs: lean_types::lean::data::kv_map::KVMap) -> Json {
    use lean_types::lean::data::kv_map::KVMapApi;
    let zero = Nat::from_u64(0);
    let width = Nat::from_u64(120);
    let fields: Vec<(LString, Json)> = kvs
        .entries()
        .iter()
        .map(|p| {
            let k = slean_init::core_data::init::data::to_string::name::name_to_string(
                p.fst().clone(),
                true,
            );
            let f = ::lean_types::lean::data::kv_map::lean_inst_repr_data_value_repr::<
                ::slean_lean::data::derive_rt::Rt,
            >(p.snd().clone(), &zero);
            let v = slean_init::core_data::init::data::format::basic::pretty(
                f,
                &width,
                zero.clone(),
                zero.clone(),
            );
            (k, Json::str(v))
        })
        .collect();
    let list = fields
        .into_iter()
        .rev()
        .fold(lean_types::List::nil(), |l, (k, v)| {
            lean_types::List::cons(lean_types::Prod::new(k, v), l)
        });
    slean_lean::data::data::json::mk_obj(&list)
}

/// `exportMetadata`: the `meta` line (exporter `lean4export` 3.1.0, format 3.1.0, and Lean's
/// version and githash).
#[lean_obj::lean_export(
    "_private.LeanExport.Basic.0.LeanExport.exportMetadata",
    module = "LeanExport.Basic"
)]
pub fn export_metadata() -> Json {
    let s = |x: &str| Json::str(LString::new(x));
    let lean_meta = mk_obj(vec![
        (
            "version",
            Json::str(
                slean_init::lean_globals::init::meta::defs::VERSION_STRING
                    .get()
                    .clone(),
            ),
        ),
        (
            "githash",
            Json::str(
                slean_init::lean_globals::init::meta::defs::GITHASH
                    .get()
                    .clone(),
            ),
        ),
    ]);
    let exporter_meta = mk_obj(vec![("name", s("lean4export")), ("version", s("3.2.0"))]);
    let format_meta = mk_obj(vec![("version", s("3.2.0"))]);
    mk_obj(vec![(
        "meta",
        mk_obj(vec![
            ("exporter", exporter_meta),
            ("lean", lean_meta),
            ("format", format_meta),
        ]),
    )])
}

/// `LeanExport.chunkSize`: `1 <<< 20`.
lean_obj::lean_const! {
    #[lean_obj::lean_export("_private.LeanExport.Basic.0.LeanExport.chunkSize", module = "LeanExport.Basic")]
    pub c_leanexport_chunk_size "_private.LeanExport.Basic.0.LeanExport.chunkSize" = {
        lean_obj::Value::into_obj(lean_obj::Nat::from_u64(1u64 << 20))
    }
}

/// `dumpMetadata`.
#[lean_obj::lean_export("LeanExport.dumpMetadata", io, boxed)]
pub fn dump_metadata(_ctx: &Context, s: State) -> M<lean_obj::Obj> {
    let version = slean_init::lean_globals::init::meta::defs::VERSION_STRING
        .get()
        .clone();
    let githash = slean_init::lean_globals::init::meta::defs::GITHASH
        .get()
        .clone();
    print_with(|o| slean_olean::ndjson::write::meta(o, version.as_str(), githash.as_str()))?;
    Ok(lean_types::Prod::new(lean_obj::Obj::boxed(0), s))
}

// The object fields of `State` (`visitedNames`, `visitedLevels`, `visitedExprs`,
// `visitedConstants`, `noMDataExprs`, `recursorMap`, then the three flags as scalars).
pub(crate) const VISITED_NAMES: usize = 0;
pub(crate) const VISITED_LEVELS: usize = 1;
pub(crate) const VISITED_EXPRS: usize = 2;
pub(crate) const VISITED_CONSTANTS: usize = 3;
pub(crate) const NO_M_DATA_EXPRS: usize = 4;

/// `{ s with field := f s.field }`, the field taken out of the (unshared) state while `f` runs,
/// so a map `f` inserts into is updated in place, as in Lean's compiled `modify`: a copy of the
/// field would share the map and make every insertion copy it.
pub(crate) fn modify_field<V: lean_obj::Value>(
    s: State,
    field: usize,
    f: impl FnOnce(V) -> V,
) -> State {
    let mut o = s.into_obj();
    {
        let mut c = o.make_mut().expect("a State");
        let v = V::from_obj(c.take(field));
        c.set(field, f(v).into_obj());
    }
    State::from_obj(o)
}
