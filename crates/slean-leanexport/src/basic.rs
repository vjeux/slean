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

type IoError = lean_types::init::system::io_error::Error;
type M<T> = Result<lean_types::Prod<T, State>, IoError>;

use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean_export::basic::{Context, State, StateApi};

/// `removeMData e`: `e` without metadata nodes (and with `nonDep := false` on `let`s),
/// memoized in `noMDataExprs`.
fn remove_m_data_go(e: &Expr, s: State) -> (Expr, State) {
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
    let map = s.no_m_data_exprs().clone().insert(e.clone(), e2.clone());
    (e2, s.with_no_m_data_exprs(map))
}

/// `removeMData e`.
pub fn remove_m_data(e: Expr, _ctx: &Context, s: State) -> M<Expr> {
    let (r, s) = remove_m_data_go(&e, s);
    Ok(lean_types::Prod::new(r, s))
}

/// `panic! msg` (the message is printed; the caller returns the default value).
fn lean_panic(msg: &str) {
    let none = lean_types::init::prelude::Inhabited::mk(lean_obj::Obj::boxed(0));
    let _ = lean_calls::init::prelude::panic::<lean_obj::Obj>(&none, lean_obj::LString::new(msg));
}

lean_obj::global! {
    /// `instToStringString` (Init's compiled instance object).
    pub static INST_TO_STRING_STRING: lean_obj::Obj = "l_instToStringString";
}

fn nat_json(n: Nat) -> Json {
    Json::num(lean_calls::lean::data::json::basic::from_nat(n))
}

/// `Json.mkObj fields`.
fn mk_obj(fields: Vec<(&str, Json)>) -> Json {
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
    set_m: fn(State, lean_types::lean_std::data::hash_map::basic::HashMap<K, Nat>) -> State,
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
    let m = get_m(&s).clone().insert(x.clone(), idx.clone());
    Ok((idx, set_m(s, m)))
}

/// `dumpName n`.
fn dump_name_go(n: &lean_types::init::prelude::Name, s: State) -> Result<(Nat, State), IoError> {
    use lean_types::init::prelude::NameView;
    get_idx(
        n,
        "in",
        |s| s.visited_names(),
        |s, m| s.with_visited_names(m),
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
fn dump_level_go(l: &lean_types::lean::level::Level, s: State) -> Result<(Nat, State), IoError> {
    use lean_types::lean::level::LevelView;
    get_idx(
        l,
        "il",
        |s| s.visited_levels(),
        |s, m| s.with_visited_levels(m),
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
