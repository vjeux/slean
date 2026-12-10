//! Port of Lean v4.36.0's `src/Lean/Elab/Idbg.lean` (Copyright Lean FRO, LLC, Apache 2.0): the
//! `idbg e; body` interactive debugger. The expression and its type travel between the language
//! server and the running program as JSON (exact `Name`s, metadata stripped).
//! The `@[builtin_term_elab]`/`@[builtin_doElem_*]` registrations are compiler-ir's startup code.

use crate::util::*;
use lean_obj::{LArray, LString, Nat, Value};
use lean_types::init::prelude::{Except, ExceptApi, ExceptView, Name, NameView};
use lean_types::lean::data::json::basic::{Json, JsonApi, JsonView};
use lean_types::lean::expr::{BinderInfo, Expr, ExprView, Literal, LiteralApi, LiteralView};
use lean_types::lean::level::{Level, LevelApi, LevelView};
use lean_types::prelude::*;
use lean_types::{List, ListApi, Prod, ProdApi};

/// `s!"{msg}"` errors of the `Except String` deserializers.
type JR<T> = Except<LString, T>;

/// `(e : Except String α)` as a Rust result (the error passed through).
fn res<T: Value + Clone>(e: JR<T>) -> Result<T, LString> {
    match e.view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => Err(a0.clone()),
    }
}

/// A Rust result as an `Except String α`.
fn exc<T: Value>(r: Result<T, LString>) -> JR<T> {
    match r {
        Ok(v) => Except::ok(v),
        Err(e) => Except::error(e),
    }
}

/// `Json.mkObj kvs`.
fn obj(kvs: Vec<(&str, Json)>) -> Json {
    let l: Vec<Prod<LString, Json>> = kvs
        .into_iter()
        .map(|(k, v)| Prod::new(LString::new(k), v))
        .collect();
    lean_calls::lean::data::json::basic::mk_obj(&List::from_vec(l))
}

/// `(n : Json)` for a natural number.
fn json_nat(n: Nat) -> Json {
    Json::num(lean_calls::lean::data::json::basic::from_nat(n))
}

/// `(s : Json)`.
fn json_str(s: &str) -> Json {
    Json::str(LString::new(s))
}

/// `toString j` (`Json.pretty j`, width 80).
fn json_to_string(j: &Json) -> String {
    lean_calls::lean::data::json::printer::pretty(j.clone(), &nat(80))
        .as_str()
        .to_string()
}

/// `(j.getObjVal? k).toOption`.
fn field_q(j: &Json, k: &str) -> Option<Json> {
    res(lean_calls::lean::data::json::basic::get_obj_val_q(
        j.clone(),
        &LString::new(k),
    ))
    .ok()
}

/// `← j.getObjVal? k` (its error propagated).
fn field(j: &Json, k: &str) -> Result<Json, LString> {
    res(lean_calls::lean::data::json::basic::get_obj_val_q(
        j.clone(),
        &LString::new(k),
    ))
}

/// `(← fromJson? j : Array Json)`.
fn array_from_json(j: &Json) -> Result<LArray<Json>, LString> {
    match j.view() {
        JsonView::Arr { elems } => Ok(elems.clone()),
        _ => Err(LString::new(&format!(
            "expected JSON array, got '{}'",
            json_to_string(j)
        ))),
    }
}

/// `let #[a, b] := (← fromJson? arr : Array Json) | .error msg`.
fn pair_from_json(j: &Json, msg: &str) -> Result<(Json, Json), LString> {
    let a = array_from_json(j)?;
    if a.len() != 2 {
        return Err(LString::new(msg));
    }
    Ok((
        a.get(0).cloned().expect("two elements"),
        a.get(1).cloned().expect("two elements"),
    ))
}

/// `(← fromJson? j : Nat)`.
fn nat_from_json(j: &Json) -> Result<Nat, LString> {
    res(lean_calls::lean::data::json::basic::get_nat_q(j.clone()))
}

/// `(← fromJson? j : String)`.
fn str_from_json(j: &Json) -> Result<LString, LString> {
    res(lean_calls::lean::data::json::basic::get_str_q(j.clone()))
}

/// `nameToJson n`: a `Name` serialized with its exact structure (`ToJson Name` goes through
/// `toString`, which does not round-trip hygienic names).
pub fn name_to_json(n: Name) -> Json {
    match n.view() {
        NameView::Anonymous => Json::null(),
        NameView::Str { pre, str } => obj(vec![(
            "str",
            Json::arr(LArray::from_vec(vec![
                name_to_json(pre.clone()),
                Json::str(str.clone()),
            ])),
        )]),
        NameView::Num { pre, i } => obj(vec![(
            "num",
            Json::arr(LArray::from_vec(vec![
                name_to_json(pre.clone()),
                json_nat(i.clone()),
            ])),
        )]),
    }
}

fn name_from_json(j: &Json) -> Result<Name, LString> {
    if lean_calls::lean::data::json::basic::is_null(j) {
        return Ok(Name::anonymous());
    }
    if let Some(arr) = field_q(j, "str") {
        let (p, s) = pair_from_json(&arr, "str expects 2 elements")?;
        return Ok(Name::str(name_from_json(&p)?, str_from_json(&s)?));
    }
    if let Some(arr) = field_q(j, "num") {
        let (p, n) = pair_from_json(&arr, "num expects 2 elements")?;
        return Ok(Name::num(name_from_json(&p)?, nat_from_json(&n)?));
    }
    Err(LString::new(&format!(
        "expected Name, got {}",
        json_to_string(j)
    )))
}

/// `nameFromJson? j`: the inverse of [`name_to_json`].
pub fn name_from_json_q(j: Json) -> JR<Name> {
    exc(name_from_json(&j))
}

/// `binderInfoToJson bi`.
pub fn binder_info_to_json(bi: BinderInfo) -> Json {
    json_str(match bi {
        BinderInfo::Default => "default",
        BinderInfo::Implicit => "implicit",
        BinderInfo::StrictImplicit => "strictImplicit",
        BinderInfo::InstImplicit => "instImplicit",
    })
}

fn binder_info_from_json(j: &Json) -> Result<BinderInfo, LString> {
    if let JsonView::Str { s } = j.view() {
        match s.as_str() {
            "default" => return Ok(BinderInfo::Default),
            "implicit" => return Ok(BinderInfo::Implicit),
            "strictImplicit" => return Ok(BinderInfo::StrictImplicit),
            "instImplicit" => return Ok(BinderInfo::InstImplicit),
            _ => {}
        }
    }
    Err(LString::new(&format!(
        "expected BinderInfo, got {}",
        json_to_string(j)
    )))
}

/// `binderInfoFromJson? j`.
pub fn binder_info_from_json_q(j: Json) -> JR<lean_types::Boxed<BinderInfo>> {
    use lean_types::BoxedApi;
    exc(binder_info_from_json(&j).map(lean_types::Boxed::new))
}

/// `literalToJson l`.
pub fn literal_to_json(l: Literal) -> Json {
    match l.view() {
        LiteralView::NatVal { val } => obj(vec![("natVal", json_nat(val.clone()))]),
        LiteralView::StrVal { val } => obj(vec![("strVal", Json::str(val.clone()))]),
    }
}

fn literal_from_json(j: &Json) -> Result<Literal, LString> {
    if let Some(n) = field_q(j, "natVal") {
        return Ok(Literal::nat_val(nat_from_json(&n)?));
    }
    if let Some(s) = field_q(j, "strVal") {
        return Ok(Literal::str_val(str_from_json(&s)?));
    }
    Err(LString::new(&format!(
        "expected Literal, got {}",
        json_to_string(j)
    )))
}

/// `literalFromJson? j`.
pub fn literal_from_json_q(j: Json) -> JR<Literal> {
    exc(literal_from_json(&j))
}

/// `levelToJson l`.
pub fn level_to_json(l: Level) -> Json {
    match l.view() {
        LevelView::Zero => obj(vec![("zero", Json::null())]),
        LevelView::Succ { a0 } => obj(vec![("succ", level_to_json(a0.clone()))]),
        LevelView::Max { a0, a1 } => obj(vec![(
            "max",
            Json::arr(LArray::from_vec(vec![
                level_to_json(a0.clone()),
                level_to_json(a1.clone()),
            ])),
        )]),
        LevelView::Imax { a0, a1 } => obj(vec![(
            "imax",
            Json::arr(LArray::from_vec(vec![
                level_to_json(a0.clone()),
                level_to_json(a1.clone()),
            ])),
        )]),
        LevelView::Param { a0 } => obj(vec![("param", name_to_json(a0.clone()))]),
        LevelView::Mvar { a0 } => {
            use lean_types::lean::level::LevelMVarIdApi;
            obj(vec![("mvar", name_to_json(a0.name().clone()))])
        }
    }
}

fn level_from_json(j: &Json) -> Result<Level, LString> {
    if field_q(j, "zero").is_some() {
        return Ok(Level::zero());
    }
    if let Some(l) = field_q(j, "succ") {
        return Ok(Level::succ(level_from_json(&l)?));
    }
    if let Some(arr) = field_q(j, "max") {
        let (a, b) = pair_from_json(&arr, "max expects 2 elements")?;
        return Ok(Level::max(level_from_json(&a)?, level_from_json(&b)?));
    }
    if let Some(arr) = field_q(j, "imax") {
        let (a, b) = pair_from_json(&arr, "imax expects 2 elements")?;
        return Ok(Level::imax(level_from_json(&a)?, level_from_json(&b)?));
    }
    if let Some(n) = field_q(j, "param") {
        return Ok(Level::param(name_from_json(&n)?));
    }
    if let Some(n) = field_q(j, "mvar") {
        use lean_types::lean::level::{LevelMVarId, LevelMVarIdApi};
        return Ok(Level::mvar(LevelMVarId::mk(name_from_json(&n)?)));
    }
    Err(LString::new(&format!(
        "expected Level, got {}",
        json_to_string(j)
    )))
}

/// `levelFromJson? j`.
pub fn level_from_json_q(j: Json) -> JR<Level> {
    exc(level_from_json(&j))
}

/// `exprToJson e`: metadata stripped, free variables kept.
pub fn expr_to_json(e: Expr) -> Json {
    use lean_types::lean::expr::{FVarIdApi, MVarIdApi};
    let binder = |n: &Name, ty: &Expr, b: &Expr, bi: BinderInfo| {
        obj(vec![
            ("name", name_to_json(n.clone())),
            ("type", expr_to_json(ty.clone())),
            ("body", expr_to_json(b.clone())),
            ("bi", binder_info_to_json(bi)),
        ])
    };
    match e.view() {
        ExprView::Bvar { de_bruijn_index } => {
            obj(vec![("bvar", json_nat(de_bruijn_index.clone()))])
        }
        ExprView::Fvar { fvar_id } => obj(vec![("fvar", name_to_json(fvar_id.name().clone()))]),
        ExprView::Mvar { mvar_id } => obj(vec![("mvar", name_to_json(mvar_id.name().clone()))]),
        ExprView::Sort { u } => obj(vec![("sort", level_to_json(u.clone()))]),
        ExprView::Const { decl_name, us } => obj(vec![
            ("const", name_to_json(decl_name.clone())),
            (
                "levels",
                Json::arr(LArray::from_vec(
                    us.iter().map(|l| level_to_json(l.clone())).collect(),
                )),
            ),
        ]),
        ExprView::App { r#fn, arg } => obj(vec![(
            "app",
            Json::arr(LArray::from_vec(vec![
                expr_to_json(r#fn.clone()),
                expr_to_json(arg.clone()),
            ])),
        )]),
        ExprView::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => obj(vec![(
            "lam",
            binder(binder_name, binder_type, body, binder_info),
        )]),
        ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => obj(vec![(
            "forallE",
            binder(binder_name, binder_type, body, binder_info),
        )]),
        ExprView::LetE {
            decl_name,
            r#type,
            value,
            body,
            nondep,
        } => obj(vec![(
            "letE",
            obj(vec![
                ("name", name_to_json(decl_name.clone())),
                ("type", expr_to_json(r#type.clone())),
                ("value", expr_to_json(value.clone())),
                ("body", expr_to_json(body.clone())),
                ("nondep", Json::bool(nondep)),
            ]),
        )]),
        ExprView::Lit { a0 } => obj(vec![("lit", literal_to_json(a0.clone()))]),
        ExprView::Mdata { expr, .. } => expr_to_json(expr.clone()),
        ExprView::Proj {
            type_name,
            idx,
            r#struct,
        } => obj(vec![(
            "proj",
            obj(vec![
                ("typeName", name_to_json(type_name.clone())),
                ("idx", json_nat(idx.clone())),
                ("struct", expr_to_json(r#struct.clone())),
            ]),
        )]),
    }
}

fn expr_from_json(j: &Json) -> Result<Expr, LString> {
    use lean_types::lean::expr::{FVarId, FVarIdApi, MVarId, MVarIdApi};
    if let Some(i) = field_q(j, "bvar") {
        return Ok(Expr::bvar(nat_from_json(&i)?));
    }
    if let Some(id) = field_q(j, "fvar") {
        return Ok(Expr::fvar(FVarId::mk(name_from_json(&id)?)));
    }
    if let Some(id) = field_q(j, "mvar") {
        return Ok(Expr::mvar(MVarId::mk(name_from_json(&id)?)));
    }
    if let Some(l) = field_q(j, "sort") {
        return Ok(Expr::sort(level_from_json(&l)?));
    }
    if field_q(j, "const").is_some() {
        let n = name_from_json(&field(j, "const")?)?;
        let ls = array_from_json(&field(j, "levels")?)?;
        let mut us = Vec::with_capacity(ls.len());
        for l in ls.iter() {
            us.push(level_from_json(l)?);
        }
        return Ok(Expr::r#const(n, List::from_vec(us)));
    }
    if let Some(arr) = field_q(j, "app") {
        let (f, a) = pair_from_json(&arr, "app expects 2 elements")?;
        return Ok(Expr::app(expr_from_json(&f)?, expr_from_json(&a)?));
    }
    for (key, is_lam) in [("lam", true), ("forallE", false)] {
        if let Some(o) = field_q(j, key) {
            let n = name_from_json(&field(&o, "name")?)?;
            let ty = expr_from_json(&field(&o, "type")?)?;
            let b = expr_from_json(&field(&o, "body")?)?;
            let bi = binder_info_from_json(&field(&o, "bi")?)?;
            return Ok(if is_lam {
                Expr::lam(n, ty, b, bi)
            } else {
                Expr::forall_e(n, ty, b, bi)
            });
        }
    }
    if let Some(o) = field_q(j, "letE") {
        let n = name_from_json(&field(&o, "name")?)?;
        let ty = expr_from_json(&field(&o, "type")?)?;
        let v = expr_from_json(&field(&o, "value")?)?;
        let b = expr_from_json(&field(&o, "body")?)?;
        let nd = {
            use lean_types::BoxedApi;
            res(lean_calls::lean::data::json::basic::get_bool_q(&field(
                &o, "nondep",
            )?))?
            .get()
        };
        return Ok(Expr::let_e(n, ty, v, b, nd));
    }
    if let Some(l) = field_q(j, "lit") {
        return Ok(Expr::lit(literal_from_json(&l)?));
    }
    if let Some(o) = field_q(j, "proj") {
        let tn = name_from_json(&field(&o, "typeName")?)?;
        let i = nat_from_json(&field(&o, "idx")?)?;
        let s = expr_from_json(&field(&o, "struct")?)?;
        return Ok(Expr::proj(tn, i, s));
    }
    Err(LString::new(&format!(
        "expected Expr, got {}",
        json_to_string(j)
    )))
}

/// `exprFromJson? j`.
pub fn expr_from_json_q(j: Json) -> JR<Expr> {
    exc(expr_from_json(&j))
}

/// `idbgPort siteId`: the site's deterministic port in [10000, 65535].
pub fn idbg_port(site_id: &LString) -> u16 {
    let h = lean_calls::init::prelude::hash(site_id);
    (h % 55535).wrapping_add(10000) as u16
}
