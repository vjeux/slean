//! Port of lean4 `src/LeanExport/Basic.lean` (v4.36.0; Copyright (c) 2025 Lean FRO, LLC,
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
            let n = Json::num(lean_calls::lean::data::json::basic::from_nat(
                Nat::from_u64(a0 as u64),
            ));
            let field = lean_types::Prod::new(LString::new("regular"), n);
            let fields = lean_types::List::cons(field, lean_types::List::nil());
            lean_calls::lean::data::json::basic::mk_obj(&fields)
        }
        ReducibilityHintsView::_Phantom(..) => unreachable!(),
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
    use lean_containers::HashMapExt;
    if let Some(x) = s.no_m_data_exprs().get(e) {
        let x = x.clone();
        return (x, s);
    }
    let (e2, s) = match e.view() {
        ExprView::Mdata { expr, .. } => remove_m_data_go(expr, s),
        ExprView::Fvar { .. } | ExprView::Mvar { .. } => {
            lean_panic(
                "PANIC at _private.LeanExport.Basic.0.LeanExport.removeMData LeanExport.Basic:152:26: unreachable code has been reached",
            );
            (
                lean_calls::lean::expr::INST_INHABITED_EXPR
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
            (lean_calls::lean::expr::update_app_bang_impl(e, f, a), s)
        }
        ExprView::Lam {
            binder_type, body, ..
        } => {
            let (d, s) = remove_m_data_go(binder_type, s);
            let (b, s) = remove_m_data_go(body, s);
            (
                lean_calls::lean::expr::update_lambda_e_bang(e.clone(), d, b),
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
                lean_calls::lean::expr::update_let_bang_impl(e.clone(), d, v, b, false),
                s,
            )
        }
        ExprView::ForallE {
            binder_type, body, ..
        } => {
            let (d, s) = remove_m_data_go(binder_type, s);
            let (b, s) = remove_m_data_go(body, s);
            (
                lean_calls::lean::expr::update_forall_e_bang(e.clone(), d, b),
                s,
            )
        }
        ExprView::Proj { r#struct, .. } => {
            let (x, s) = remove_m_data_go(r#struct, s);
            (
                lean_calls::lean::expr::update_proj_bang_impl(e.clone(), x),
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
pub fn remove_m_data(e: Expr, _ctx: &Context, s: State) -> M<Expr> {
    let (r, s) = remove_m_data_go(&e, s);
    Ok(lean_types::Prod::new(r, s))
}

/// `panic! msg` (the message is printed; the caller returns the default value).
pub(crate) fn lean_panic(msg: &str) {
    let none = lean_types::init::prelude::Inhabited::mk(lean_obj::Obj::boxed(0));
    let _ = lean_calls::init::prelude::panic::<lean_obj::Obj>(&none, lean_obj::LString::new(msg));
}

lean_obj::global! {
    /// `instToStringString` (Init's compiled instance object).
    pub static INST_TO_STRING_STRING: lean_obj::Obj = "l_instToStringString";
}

pub(crate) fn nat_json(n: Nat) -> Json {
    Json::num(lean_calls::lean::data::json::basic::from_nat(n))
}

/// `Json.mkObj fields`.
pub(crate) fn mk_obj(fields: Vec<(&str, Json)>) -> Json {
    let list = fields
        .into_iter()
        .rev()
        .fold(lean_types::List::nil(), |l, (k, v)| {
            lean_types::List::cons(lean_types::Prod::new(LString::new(k), v), l)
        });
    lean_calls::lean::data::json::basic::mk_obj(&list)
}

/// `IO.println (j.setObjVal! namespaced idx).compress`.
fn print_entry(j: Json, namespaced: &str, idx: &Nat) -> Result<(), IoError> {
    let j = lean_calls::lean::data::json::basic::set_obj_val_bang(
        j,
        LString::new(namespaced),
        nat_json(idx.clone()),
    );
    let line = lean_calls::lean::data::json::printer::compress(j);
    let inst = lean_types::init::data::to_string::basic::ToString::from_obj(
        INST_TO_STRING_STRING.get().clone(),
    );
    lean_calls::init::system::io::println::<LString>(inst, line)?;
    Ok(())
}

/// `getIdx x namespaced getM setM rec` for a visited map: the cached index, or `rec`'s JSON
/// printed with the next index.
fn get_idx<K: lean_containers::Key + Clone>(
    x: &K,
    namespaced: &str,
    get_m: fn(&State) -> &lean_types::lean_std::data::hash_map::basic::HashMap<K, Nat>,
    field: usize,
    s: State,
    rec: impl FnOnce(State) -> Result<(Json, State), IoError>,
) -> Result<(Nat, State), IoError> {
    use lean_containers::HashMapExt;
    if let Some(idx) = get_m(&s).get(x) {
        let idx = idx.clone();
        return Ok((idx, s));
    }
    let (j, s) = rec(s)?;
    let idx = Nat::from_u64(get_m(&s).size() as u64);
    print_entry(j, namespaced, &idx)?;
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
        s,
        |s| match n.view() {
            NameView::Anonymous => {
                lean_panic(
                    "PANIC at _private.LeanExport.Basic.0.LeanExport.dumpName LeanExport.Basic:114:18: unreachable code has been reached",
                );
                Ok((Json::null(), s))
            }
            NameView::Str { pre, str } => {
                let (p, s) = dump_name_go(pre, s)?;
                let inner = mk_obj(vec![("pre", nat_json(p)), ("str", Json::str(str.clone()))]);
                Ok((mk_obj(vec![("str", inner)]), s))
            }
            NameView::Num { pre, i } => {
                let (p, s) = dump_name_go(pre, s)?;
                let inner = mk_obj(vec![("pre", nat_json(p)), ("i", nat_json(i.clone()))]);
                Ok((mk_obj(vec![("num", inner)]), s))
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
        s,
        |s| match l.view() {
            LevelView::Zero | LevelView::Mvar { .. } => {
                lean_panic(
                    "PANIC at _private.LeanExport.Basic.0.LeanExport.dumpLevel LeanExport.Basic:132:23: unreachable code has been reached",
                );
                Ok((Json::null(), s))
            }
            LevelView::Succ { a0 } => {
                let (i, s) = dump_level_go(a0, s)?;
                Ok((mk_obj(vec![("succ", nat_json(i))]), s))
            }
            LevelView::Max { a0, a1 } | LevelView::Imax { a0, a1 } => {
                let key = if matches!(l.view(), LevelView::Max { .. }) {
                    "max"
                } else {
                    "imax"
                };
                let (i1, s) = dump_level_go(a0, s)?;
                let (i2, s) = dump_level_go(a1, s)?;
                let arr = Json::arr(lean_obj::LArray::from_vec(vec![nat_json(i1), nat_json(i2)]));
                Ok((mk_obj(vec![(key, arr)]), s))
            }
            LevelView::Param { a0 } => {
                let (i, s) = dump_name_go(a0, s)?;
                Ok((mk_obj(vec![("param", nat_json(i))]), s))
            }
            LevelView::_Phantom(..) => unreachable!(),
        },
    )
}

/// `dumpName n`.
pub fn dump_name(n: lean_types::init::prelude::Name, _ctx: &Context, s: State) -> M<Nat> {
    let (i, s) = dump_name_go(&n, s)?;
    Ok(lean_types::Prod::new(i, s))
}

/// `dumpLevel l`.
pub fn dump_level(l: lean_types::lean::level::Level, _ctx: &Context, s: State) -> M<Nat> {
    let (i, s) = dump_level_go(&l, s)?;
    Ok(lean_types::Prod::new(i, s))
}

/// `dumpExprAux.dumpNatDeps` / `dumpStrDeps`: `c` dumped first when the environment has it
/// and it is not exported yet.
fn dump_const_dep(c: &str, ctx: &Context, s: State) -> Result<State, IoError> {
    use lean_containers::HashSetExt;
    use lean_types::lean_export::basic::ContextApi;
    let n = dotted(c);
    if s.visited_constants().contains(&n) {
        return Ok(s);
    }
    if lean_calls::lean::environment::environment_find_q_(ctx.env().clone(), n.clone(), false)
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
        s,
        |s| match e.view() {
            ExprView::Fvar { .. } | ExprView::Mvar { .. } => {
                lean_panic(
                    "PANIC at LeanExport.dumpExprAux LeanExport.Basic:177:29: cannot export free variables or metavariables",
                );
                Ok((Json::null(), s))
            }
            ExprView::Mdata { data_0, expr } => {
                let (i, s) = dump_expr_aux_go(expr, ctx, s)?;
                let d = kv_map_to_json(data_0.clone());
                let inner = mk_obj(vec![("data", d), ("expr", nat_json(i))]);
                Ok((mk_obj(vec![("mdata", inner)]), s))
            }
            ExprView::Bvar { de_bruijn_index } => {
                Ok((mk_obj(vec![("bvar", nat_json(de_bruijn_index.clone()))]), s))
            }
            ExprView::Lit { a0 } => {
                use lean_types::lean::expr::LiteralView;
                match a0.view() {
                    LiteralView::NatVal { val } => {
                        let s = dump_const_dep("Nat", ctx, s)?;
                        Ok((
                            mk_obj(vec![("natVal", Json::str(LString::new(&val.to_string())))]),
                            s,
                        ))
                    }
                    LiteralView::StrVal { val } => {
                        let s = dump_const_dep("Char.ofNat", ctx, s)?;
                        let s = dump_const_dep("String.ofList", ctx, s)?;
                        Ok((mk_obj(vec![("strVal", Json::str(val.clone()))]), s))
                    }
                    LiteralView::_Phantom(..) => unreachable!(),
                }
            }
            ExprView::Sort { u } => {
                let (i, s) = dump_level_go(u, s)?;
                Ok((mk_obj(vec![("sort", nat_json(i))]), s))
            }
            ExprView::Const { decl_name, us } => {
                let (n, mut s) = dump_name_go(decl_name, s)?;
                let mut ls = Vec::new();
                for u in us.iter() {
                    let (i, s2) = dump_level_go(u, s)?;
                    s = s2;
                    ls.push(nat_json(i));
                }
                let inner = mk_obj(vec![
                    ("name", nat_json(n)),
                    ("us", Json::arr(lean_obj::LArray::from_vec(ls))),
                ]);
                Ok((mk_obj(vec![("const", inner)]), s))
            }
            ExprView::App { r#fn, arg } => {
                let (f, s) = dump_expr_aux_go(r#fn, ctx, s)?;
                let (a, s) = dump_expr_aux_go(arg, ctx, s)?;
                Ok((
                    mk_obj(vec![(
                        "app",
                        mk_obj(vec![("fn", nat_json(f)), ("arg", nat_json(a))]),
                    )]),
                    s,
                ))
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
                let key = if matches!(e.view(), ExprView::Lam { .. }) {
                    "lam"
                } else {
                    "forallE"
                };
                let (n, s) = dump_name_go(binder_name, s)?;
                let (d, s) = dump_expr_aux_go(binder_type, ctx, s)?;
                let (b, s) = dump_expr_aux_go(body, ctx, s)?;
                let inner = mk_obj(vec![
                    ("name", nat_json(n)),
                    ("type", nat_json(d)),
                    ("body", nat_json(b)),
                    ("binderInfo", binder_info_to_json(binder_info)),
                ]);
                Ok((mk_obj(vec![(key, inner)]), s))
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
                let inner = mk_obj(vec![
                    ("name", nat_json(n)),
                    ("type", nat_json(d)),
                    ("value", nat_json(v)),
                    ("body", nat_json(b)),
                    ("nondep", Json::bool(nondep)),
                ]);
                Ok((mk_obj(vec![("letE", inner)]), s))
            }
            ExprView::Proj {
                type_name,
                idx,
                r#struct,
            } => {
                let (n, s) = dump_name_go(type_name, s)?;
                let (x, s) = dump_expr_aux_go(r#struct, ctx, s)?;
                let inner = mk_obj(vec![
                    ("typeName", nat_json(n)),
                    ("idx", nat_json(idx.clone())),
                    ("struct", nat_json(x)),
                ]);
                Ok((mk_obj(vec![("proj", inner)]), s))
            }
            ExprView::_Phantom(..) => unreachable!(),
        },
    )
}

/// `dumpExprAux e`.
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
pub fn dump_names(
    names: lean_types::List<lean_types::init::prelude::Name>,
    _ctx: &Context,
    s: State,
) -> M<Json> {
    let (idxs, s) = dump_names_go(&names, s)?;
    Ok(lean_types::Prod::new(nats_json(idxs), s))
}

/// `dumpExpr e`: metadata removed first (with a fresh `noMDataExprs`) unless it is exported.
pub fn dump_expr(e: Expr, ctx: &Context, s: State) -> M<Nat> {
    use lean_containers::HashMapExt;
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
    use lean_containers::HashMapExt;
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
    let line = lean_calls::lean::data::json::printer::compress(j);
    let inst = lean_types::init::data::to_string::basic::ToString::from_obj(
        INST_TO_STRING_STRING.get().clone(),
    );
    lean_calls::init::system::io::println::<LString>(inst, line)?;
    Ok(())
}

/// `dumpExprAux.dumpNatDeps`.
pub fn dump_nat_deps(ctx: &Context, s: State) -> M<lean_obj::Obj> {
    let s = dump_const_dep("Nat", ctx, s)?;
    Ok(lean_types::Prod::new(lean_obj::Obj::boxed(0), s))
}

/// `dumpExprAux.dumpStrDeps`.
pub fn dump_str_deps(ctx: &Context, s: State) -> M<lean_obj::Obj> {
    let s = dump_const_dep("Char.ofNat", ctx, s)?;
    let s = dump_const_dep("String.ofList", ctx, s)?;
    Ok(lean_types::Prod::new(lean_obj::Obj::boxed(0), s))
}

/// `KVMap.toJson kvs`: each entry as `k.toString` ↦ `reprStr v`.
pub fn kv_map_to_json(kvs: lean_types::lean::data::kv_map::KVMap) -> Json {
    use lean_types::lean::data::kv_map::KVMapApi;
    let zero = Nat::from_u64(0);
    let width = Nat::from_u64(120);
    let fields: Vec<(LString, Json)> = kvs
        .entries()
        .iter()
        .map(|p| {
            let k = lean_calls::init::data::to_string::name::to_string(p.fst().clone(), true);
            let f =
                lean_calls::lean::data::kv_map::inst_repr_data_value_repr(p.snd().clone(), &zero);
            let v = lean_calls::init::data::format::basic::pretty(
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
    lean_calls::lean::data::json::basic::mk_obj(&list)
}

/// `exportMetadata`: the `meta` line (exporter `lean4export` 3.1.0, format 3.1.0, and Lean's
/// version and githash).
pub fn export_metadata() -> Json {
    let s = |x: &str| Json::str(LString::new(x));
    let lean_meta = mk_obj(vec![
        (
            "version",
            Json::str(lean_calls::init::meta::defs::VERSION_STRING.get().clone()),
        ),
        (
            "githash",
            Json::str(lean_calls::init::meta::defs::GITHASH.get().clone()),
        ),
    ]);
    let exporter_meta = mk_obj(vec![("name", s("lean4export")), ("version", s("3.1.0"))]);
    let format_meta = mk_obj(vec![("version", s("3.1.0"))]);
    mk_obj(vec![(
        "meta",
        mk_obj(vec![
            ("exporter", exporter_meta),
            ("lean", lean_meta),
            ("format", format_meta),
        ]),
    )])
}

/// `dumpMetadata`.
pub fn dump_metadata(_ctx: &Context, s: State) -> M<lean_obj::Obj> {
    print_json(export_metadata())?;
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
