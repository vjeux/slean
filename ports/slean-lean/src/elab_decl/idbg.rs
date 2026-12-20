//! Port of Lean v4.37.0's `src/Lean/Idbg.lean` (the runtime support compiled programs use: the
//! JSON codecs, the TCP exchange, the client loop) and `src/Lean/Elab/Idbg.lean` (the elaborator)
//! (Copyright Lean FRO, LLC, Apache 2.0): the `idbg e; body` interactive debugger. The expression
//! and its type travel between the language server and the running program as JSON (exact
//! `Name`s, metadata stripped). v4.37 moved the runtime part out of `Lean.Elab.Idbg` into the
//! public `Lean.Idbg`, unchanged.
//! The `@[builtin_term_elab]`/`@[builtin_doElem_*]` registrations are compiler-ir's startup code.

use crate::elab_decl::util::*;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Except, ExceptApi, ExceptView, Name, NameView};
use lean_types::lean::core_m::ContextApi as _;
use lean_types::lean::data::json::basic::{Json, JsonApi, JsonView};
use lean_types::lean::expr::{BinderInfo, Expr, ExprView, Literal, LiteralApi, LiteralView};
use lean_types::lean::level::{Level, LevelApi, LevelView};
use lean_types::prelude::*;
use lean_types::{List, ListApi, Option as LOption, OptionApi, Prod, ProdApi};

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
    crate::data::data::json::mk_obj(&List::from_vec(l))
}

/// `(n : Json)` for a natural number.
fn json_nat(n: Nat) -> Json {
    Json::num(crate::data::data::json::from_nat(n))
}

/// `(s : Json)`.
fn json_str(s: &str) -> Json {
    Json::str(LString::new(s))
}

/// `toString j` (`Json.pretty j`, width 80).
fn json_to_string(j: &Json) -> String {
    crate::data::data::json::pretty(j.clone(), &nat(80))
        .as_str()
        .to_string()
}

/// `(j.getObjVal? k).toOption`.
fn field_q(j: &Json, k: &str) -> Option<Json> {
    res(crate::data::data::json::get_obj_val_q(
        j.clone(),
        &LString::new(k),
    ))
    .ok()
}

/// `← j.getObjVal? k` (its error propagated).
fn field(j: &Json, k: &str) -> Result<Json, LString> {
    res(crate::data::data::json::get_obj_val_q(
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
    res(crate::data::data::json::get_nat_q(j.clone()))
}

/// `(← fromJson? j : String)`.
fn str_from_json(j: &Json) -> Result<LString, LString> {
    res(crate::data::data::json::get_str_q(j.clone()))
}

/// `nameToJson n`: a `Name` serialized with its exact structure (`ToJson Name` goes through
/// `toString`, which does not round-trip hygienic names).
#[lean_obj::lean_export("Lean.Idbg.nameToJson")]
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
    if crate::data::data::json::is_null(j) {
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
#[lean_obj::lean_export("Lean.Idbg.nameFromJson?")]
pub fn name_from_json_q(j: Json) -> JR<Name> {
    exc(name_from_json(&j))
}

/// `binderInfoToJson bi`.
#[lean_obj::lean_export("Lean.Idbg.binderInfoToJson", boxed, repr(x0 = u8))]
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
#[lean_obj::lean_export("Lean.Idbg.binderInfoFromJson?")]
pub fn binder_info_from_json_q(j: Json) -> JR<lean_types::Boxed<BinderInfo>> {
    use lean_types::BoxedApi;
    exc(binder_info_from_json(&j).map(lean_types::Boxed::new))
}

/// `literalToJson l`.
#[lean_obj::lean_export("Lean.Idbg.literalToJson")]
pub fn literal_to_json(l: Literal) -> Json {
    match l.view() {
        LiteralView::NatVal { val } => obj(vec![("natVal", json_nat(val.clone()))]),
        LiteralView::StrVal { val } => obj(vec![("strVal", Json::str(val.clone()))]),
        LiteralView::ByteArrayVal { val } => {
            let ba = lean_obj::LByteArray::from_obj(val.obj().clone());
            let q = crate::compiler_ir::compiler::ir::format::byte_array_quote(ba.as_slice());
            obj(vec![("byteArrayVal", Json::str(LString::new(&q)))])
        }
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
#[lean_obj::lean_export("Lean.Idbg.literalFromJson?")]
pub fn literal_from_json_q(j: Json) -> JR<Literal> {
    exc(literal_from_json(&j))
}

/// `levelToJson l`.
#[lean_obj::lean_export("Lean.Idbg.levelToJson")]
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
#[lean_obj::lean_export("Lean.Idbg.levelFromJson?")]
pub fn level_from_json_q(j: Json) -> JR<Level> {
    exc(level_from_json(&j))
}

/// `exprToJson e`: metadata stripped, free variables kept.
#[lean_obj::lean_export("Lean.Idbg.exprToJson")]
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
            res(crate::data::data::json::get_bool_q(&field(&o, "nondep")?))?.get()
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
#[lean_obj::lean_export("Lean.Idbg.exprFromJson?")]
pub fn expr_from_json_q(j: Json) -> JR<Expr> {
    exc(expr_from_json(&j))
}

/// `idbgPort siteId`: the site's deterministic port in [10000, 65535].
#[lean_obj::lean_export("Lean.Idbg.idbgPort", boxed)]
pub fn idbg_port(site_id: &LString) -> u16 {
    let h = slean_rt::string::hash(site_id);
    (h % 55535).wrapping_add(10000) as u16
}
// ------------------------------------------------------------------ the `idbg` elaborators

use lean_obj::closure::Closure;
use lean_types::init::prelude::{Syntax, SyntaxApi, TSyntax};
use lean_types::monad::TermM;

static_names! {
    PARSER_TERM_IDBG = "Lean.Parser.Term.idbg";
    PARSER_TERM_DO_IDBG = "Lean.Parser.Term.doIdbg";
    PARSER_TERM_APP = "Lean.Parser.Term.app";
    PARSER_TERM_FUN = "Lean.Parser.Term.fun";
    PARSER_TERM_BASIC_FUN = "Lean.Parser.Term.basicFun";
    PARSER_TERM_HOLE = "Lean.Parser.Term.hole";
    TERM_BIND = "term_>>=_";
    IDBG_CLIENT_LOOP = "Lean.Idbg.idbgClientLoop";
}

/// An IO error lifted into `TermElabM` (`Exception.error ref (toString err)`).
fn io_err(
    m: &TermM<'_>,
    e: lean_types::init::system::io_error::Error,
) -> lean_types::lean::exception::Exception {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    use lean_types::lean::core_m::ContextApi as _;
    let msg = crate::data::vocab::message::message_of_format(Format::text(
        slean_init::system::init::system::io_error::to_string(e),
    ));
    lean_types::lean::exception::Exception::error(m.inner().inner().ctx().r#ref().clone(), msg)
}

/// `controlInfoIdbg` (`@[builtin_doElem_control_info Lean.Parser.Term.doIdbg]`): `return default`.
#[lean_obj::builtin_do_elem_control_info(
    "Lean.Parser.Term.doIdbg",
    decl = "_private.Lean.Elab.Idbg.0.Lean.Elab.Do.controlInfoIdbg",
    lean_src = "Lean/Elab/Idbg.lean:26"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Idbg.0.Lean.Elab.Do.controlInfoIdbg",
    boxed,
    red_arg(void),
    red_arg_boxed
)]
pub fn control_info_idbg(
    _m: &mut TermM<'_>,
    _stx: &TSyntax,
) -> R<lean_types::lean::elab::r#do::infer_control_info::ControlInfo> {
    use lean_types::init::prelude::InhabitedApi;
    Ok(
        crate::lean_globals::lean::elab::r#do::infer_control_info::INST_INHABITED_CONTROL_INFO
            .get()
            .default()
            .clone(),
    )
}

/// `elabIdbgTerm` (`@[builtin_term_elab Lean.Parser.Term.idbg]`): `idbg e; body`.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.idbg",
    decl = "_private.Lean.Elab.Idbg.0.Lean.Elab.Do.elabIdbgTerm",
    lean_src = "Lean/Elab/Idbg.lean:116"
)]
#[lean_obj::lean_export("_private.Lean.Elab.Idbg.0.Lean.Elab.Do.elabIdbgTerm", boxed)]
pub fn elab_idbg_term(m: &mut TermM<'_>, stx: Syntax, expected_type_q: LOption<Expr>) -> R<Expr> {
    if !is_of_kind(&stx, PARSER_TERM_IDBG.get()) {
        return throw_unsupported_syntax();
    }
    let e = arg(&stx, 1);
    let body = arg(&stx, 3);
    elab_idbg_core(
        m,
        e,
        TSyntax::from_obj(body.into_obj()),
        stx,
        expected_type_q,
    )
}

/// `elabDoIdbg` (`@[builtin_doElem_elab Lean.Parser.Term.doIdbg]`): `idbg e` as a `do` element,
/// the rest of the block as its body.
#[lean_obj::builtin_do_elem_elab(
    "Lean.Parser.Term.doIdbg",
    decl = "_private.Lean.Elab.Idbg.0.Lean.Elab.Do.elabDoIdbg",
    lean_src = "Lean/Elab/Idbg.lean:121"
)]
#[lean_obj::lean_export("_private.Lean.Elab.Idbg.0.Lean.Elab.Do.elabDoIdbg", boxed)]
pub fn elab_do_idbg(
    m: &mut lean_types::monad::DoElabM<'_>,
    stx: TSyntax,
    dec: lean_types::lean::elab::r#do::basic::DoElemCont,
) -> R<Expr> {
    {
        use lean_types::lean::elab::r#do::basic::ContextApi as DoContextApi;
        let raw = Syntax::from_obj(stx.clone().into_obj());
        if !is_of_kind(&raw, PARSER_TERM_DO_IDBG.get()) {
            return throw_unsupported_syntax();
        }
        let tk = arg(&raw, 0);
        let e = arg(&raw, 1);
        let result_type = m.ctx().do_block_result_type().clone();
        let m_ty = crate::elab_decl::do_::basic::mk_monad_app(m, result_type)?;
        let dec = crate::elab_decl::do_::basic::do_elem_cont_ensure_unit_at(m, dec, &tk)?;
        let (e2, raw2) = (e.clone(), raw.clone());
        let (k, _scope_k) = crate::elab::scoped::scoped_monadic_fn::<lean_types::monad::DoElabFamily>(
            1,
            move |m, args| {
                let body = TSyntax::from_obj(args.into_iter().next().expect("the body"));
                elab_idbg_core(
                    m.inner_mut(),
                    e2.clone(),
                    body,
                    raw2.clone(),
                    LOption::some(m_ty.clone()),
                )
                .map(Value::into_obj)
                .map_err(|e| e.into_obj())
            },
        );
        let (continue_with_unit, _scope_continue_with_unit) =
            crate::elab::scoped::scoped_monadic_fn::<lean_types::monad::DoElabFamily>(
                0,
                move |m, _| {
                    crate::elab_decl::do_::basic::do_elem_cont_continue_with_unit(m, dec.clone())
                        .map(Value::into_obj)
                        .map_err(|e| e.into_obj())
                },
            );
        let r = crate::elab_decl::do_::basic::do_elab_to_syntax(
                m,
                crate::data::vocab::message::message_of_format(
                    <lean_types::init::data::format::basic::Format as lean_types::init::data::format::basic::FormatApi>::text(
                        LString::new("idbg body"),
                    ),
                ),
                continue_with_unit.into_obj(),
                k.into_obj(),
                &Syntax::missing(),
            )?;
        Ok(::lean_obj::retype(r))
    }
}

/// `elabIdbgCore e body ref expectedType?`: `e` elaborated under `toString ∘ repr` and abstracted
/// over every local; in the server, the abstraction served to the running program in a background
/// snapshot task; the program's code `Lean.Idbg.idbgClientLoop siteId imports apply >>= fun _ =>
/// body`.
#[lean_obj::lean_export("_private.Lean.Elab.Idbg.0.Lean.Elab.Do.elabIdbgCore", boxed)]
pub fn elab_idbg_core(
    m: &mut TermM<'_>,
    e: Syntax,
    body: TSyntax,
    r: Syntax,
    expected_type_q: LOption<Expr>,
) -> R<Expr> {
    use crate::core::rt::CoreOps;
    use lean_types::lean::core_m::ContextApi as CoreContextApi;
    use lean_types::lean::local_context::LocalContextApi;
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    let file_name = {
        use lean_types::lean::core_m::ColdApi;
        CoreContextApi::to_cold(m.inner().inner().ctx())
            .file_name()
            .clone()
    };
    let file_name = lean_types::externs::init::system::io::real_path(
        lean_types::init::system::file_path::FilePath::from_obj(file_name.into_obj()),
    )
    .map_err(|e| io_err(m, e))?;
    let pos = match slean_init::core_data::init::prelude::syntax_get_pos_q(&r, false).get() {
        Some(p) => {
            use lean_types::init::prelude::PosRawApi;
            p.byte_idx().clone()
        }
        None => nat(0),
    };
    let site_key = format!(
        "{}:{}",
        LString::from_obj(file_name.into_obj()).as_str(),
        slean_init::core_data::init::data::repr::nat_repr_fast(pos).as_str()
    );
    let site_id = LString::new(&slean_rt::string::hash(&LString::new(&site_key)).to_string());
    // every local declaration but the auxiliary ones
    let lctx = m.inner().ctx().lctx().clone();
    let mut local_decls: Vec<lean_types::lean::local_context::LocalDecl> = Vec::new();
    {
        use slean_rt::containers::persistent_array::PersistentArrayExt;
        let decls = lctx.decls();
        for i in 0..PersistentArrayExt::size(decls) {
            if let Some(d) = PersistentArrayExt::get(decls, i).and_then(|o| o.get().cloned()) {
                if !crate::data::vocab::local_context::is_aux_decl(&d) {
                    local_decls.push(d);
                }
            }
        }
    }
    let local_fvars: Vec<Expr> = local_decls
        .iter()
        .map(|d| crate::data::vocab::expr::mk_fvar(crate::data::vocab::local_context::fvar_id(d)))
        .collect();
    let e_expr = crate::elab::term::term_elab_m::elab_term(m, e, LOption::none(), true, true)?;
    crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_no_postponing(m, false)?;
    let e_expr = crate::elab_decl::term::term_instantiate_mvars(m, e_expr)?;
    let repr_expr = crate::meta::app_builder::exports::mk_app_m(
        m.inner_mut(),
        name_of("repr"),
        LArray::from_vec(vec![e_expr]),
    )?;
    let repr_str = crate::meta::app_builder::exports::mk_app_m(
        m.inner_mut(),
        name_of("ToString.toString"),
        LArray::from_vec(vec![repr_expr]),
    )?;
    crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_no_postponing(m, false)?;
    let repr_str = crate::elab_decl::term::term_instantiate_mvars(m, repr_str)?;
    // the locals made non-dependent, so that the abstraction makes lambdas of them all
    let (set_nondep, _scope_set_nondep) = crate::elab::scoped::scoped_fn(1, |args| {
        let d = lean_types::lean::local_context::LocalDecl::from_obj(
            args.into_iter().next().expect("a local declaration"),
        );
        crate::data::vocab::local_context::set_nondep(d, true).into_obj()
    });
    let mut lctx2 = m.inner().ctx().lctx().clone();
    for d in local_decls.iter() {
        lctx2 = crate::data::vocab::local_context::odb_entries::modify_local_decl(
            lctx2,
            crate::data::vocab::local_context::fvar_id(d),
            set_nondep.clone().into_obj(),
        );
    }
    let (abstracted_value, abstracted_type) = {
        let ctx = m.inner().ctx().clone().with_lctx(lctx2);
        crate::elab_decl::term::with_meta_ctx(m, &ctx, |m| -> R<(Expr, Expr)> {
            let mm = m.inner_mut();
            let v = crate::meta::binding::exports::mk_lambda_fvars(
                mm,
                &LArray::from_vec(local_fvars.clone()),
                repr_str,
                false,
                true,
                false,
                true,
                BinderInfo::Implicit,
            )?;
            let t = crate::meta::infer_type::exports::infer_type_imp(mm, v.clone())?;
            Ok((
                crate::elab_decl::term::instantiate_mvars(mm, v),
                crate::elab_decl::term::instantiate_mvars(mm, t),
            ))
        })?
    };
    if crate::data::vocab::expr::has_mvar(&abstracted_value) {
        return throw_error(
            m.inner_mut(),
            text("idbg: abstracted value still has metavariables"),
        );
    }
    if crate::data::vocab::expr::has_mvar(&abstracted_type) {
        return throw_error(
            m.inner_mut(),
            text("idbg: abstracted type still has metavariables"),
        );
    }
    // the server's side, in a background snapshot task (not on partial input)
    let opts = crate::env::core_m_ops::checked_options(m.inner().inner().ctx());
    let in_server = {
        use lean_types::lean::data::options::OptionApi;
        let o = crate::lean_globals::lean::core_m::IN_SERVER.get().clone();
        crate::data::data::options::get_bool(&opts, o.name(), o.def_value().get())
    };
    if in_server && !crate::data::util::sorry::has_sorry(&abstracted_value) {
        let json = obj(vec![
            ("type", expr_to_json(abstracted_type.clone())),
            ("value", expr_to_json(abstracted_value.clone())),
        ]);
        let cancel_tk = slean_init::system::init::system::cancel_token::new();
        // the action runs on another thread: what it captures is shared
        let (site_sh, json_sh, ref_sh) = (
            lean_obj::Shared::new(site_id.clone()),
            lean_obj::Shared::new(json),
            lean_obj::Shared::new(r.clone()),
        );
        let act = Closure::from_monadic_fn::<lean_types::monad::CoreFamily>(1, move |m, _| {
            (|| -> R<()> {
                // an IO error lifted into `CoreM` (at the action's reference)
                let core_ref = {
                    use lean_types::lean::core_m::ContextApi as _;
                    m.ctx().r#ref().clone()
                };
                let res = idbg_server(site_sh.get(), json_sh.get().clone()).map_err(|e| {
                    lean_types::lean::exception::Exception::error(
                        core_ref,
                        crate::data::vocab::message::message_of_format(<lean_types::init::data::format::basic::Format as lean_types::init::data::format::basic::FormatApi>::text(slean_init::system::init::system::io_error::to_string(e))),
                    )
                })?;
                if let Some(result) = res.get() {
                    let msg = cat(text("idbg: "), crate::data::vocab::message_format::string_to_message_data_port(result.clone()));
                    crate::core::rt::log::log_at(
                        m,
                        ref_sh.get(),
                        msg,
                        lean_types::lean::message::MessageSeverity::Information,
                        false,
                    )?;
                }
                Ok(())
            })()
            .map(|_| unit())
            .map_err(|e| e.into_obj())
        });
        let desc = slean_init::core_data::init::data::to_string::name::name_to_string(
            crate::core::private_name::mk_private_name_core(
                name_of("Lean.Elab.Idbg"),
                name_of("Lean.Elab.Do.elabIdbgCore"),
            ),
            true,
        );
        let f = crate::env::core_m_ops::wrap_async_as_snapshot(
            m.inner_mut().inner_mut(),
            act.into_obj(),
            LOption::some(cancel_tk.clone()),
            desc,
        )?;
        let task_act = Closure::from_obj(f).apply1(unit());
        let task = lean_types::externs::init::system::io::base_io_as_task::<
            lean_types::lean::language::basic::SnapshotTree,
        >(task_act, nat(0));
        let stx_q = LOption::some(r.clone());
        let range = crate::elab::language::basic::default_reporting_range(&stx_q);
        let snap = <lean_types::lean::language::basic::SnapshotTask<
            lean_types::lean::language::basic::SnapshotTree,
        > as lean_types::lean::language::basic::SnapshotTaskApi<_>>::mk(
            stx_q,
            range,
            LOption::some(cancel_tk),
            task,
        );
        crate::env::core_m_ops::log_snapshot_task(m.inner_mut().inner_mut(), snap)?;
    }
    // the program's side: `Lean.Idbg.idbgClientLoop siteId imports apply >>= fun _ => body`
    let site_lit = slean_init::core_data::init::meta::defs::syntax_mk_str_lit(
        site_id,
        lean_types::init::prelude::SourceInfo::none(),
    );
    let apply_closure = crate::elab_decl::term::with_local_decl(
        m,
        name_of("f"),
        BinderInfo::Default as u8,
        abstracted_type,
        lean_types::lean::local_context::LocalDeclKind::Default as u8,
        |m, f_var| {
            let app_body = local_fvars
                .iter()
                .fold(f_var.clone(), |f, x| Expr::app(f, x.clone()));
            crate::meta::binding::exports::mk_lambda_fvars(
                m.inner_mut(),
                &LArray::from_vec(vec![f_var]),
                app_body,
                false,
                true,
                false,
                true,
                BinderInfo::Implicit,
            )
        },
    )?;
    let closure_stx = ::lean_obj::retype(crate::elab::term::term_elab_m::expr_to_syntax(
        m,
        apply_closure,
    )?);
    let env = m.inner().inner().env().clone();
    let imports = {
        use lean_types::lean::environment::EnvironmentHeaderApi;
        use lean_types::lean::setup::{Import, ImportApi};
        let mut v: Vec<Import> = crate::env::environment::header(&env)
            .imports()
            .iter()
            .cloned()
            .collect();
        v.push(Import::mk(
            crate::env::environment::main_module(&env),
            false,
            true,
            false,
        ));
        v
    };
    let to_expr_name = {
        use lean_types::lean::to_expr::ToExprApi;
        Closure::from_obj(
            crate::lean_globals::lean::to_expr::INST_TO_EXPR_NAME
                .get()
                .to_expr()
                .clone(),
        )
    };
    let bool_expr = |b: bool| {
        Expr::r#const(
            name_of(if b { "Bool.true" } else { "Bool.false" }),
            List::nil(),
        )
    };
    let import_exprs: Vec<Expr> = imports
        .iter()
        .map(|imp| {
            use lean_types::lean::setup::ImportApi;
            let name_expr = Expr::from_obj(to_expr_name.apply1(imp.module().clone().into_obj()));
            [
                name_expr,
                bool_expr(imp.import_all()),
                bool_expr(imp.is_exported()),
                bool_expr(imp.is_meta()),
            ]
            .into_iter()
            .fold(
                Expr::r#const(name_of("Lean.Import.mk"), List::nil()),
                Expr::app,
            )
        })
        .collect();
    let import_ty = Expr::r#const(name_of("Lean.Import"), List::nil());
    let zero = List::from_vec(vec![Level::zero()]);
    let nil = Expr::app(
        Expr::r#const(name_of("List.nil"), zero.clone()),
        import_ty.clone(),
    );
    let list = import_exprs.into_iter().rev().fold(nil, |acc, e| {
        Expr::app(
            Expr::app(
                Expr::app(
                    Expr::r#const(name_of("List.cons"), zero.clone()),
                    import_ty.clone(),
                ),
                e,
            ),
            acc,
        )
    });
    let imports_expr = Expr::app(
        Expr::app(Expr::r#const(name_of("List.toArray"), zero), import_ty),
        list,
    );
    let imports_stx = ::lean_obj::retype(crate::elab::term::term_elab_m::expr_to_syntax(
        m,
        imports_expr,
    )?);
    let stx = quote_client_loop(m, site_lit, imports_stx, closure_stx, body);
    crate::elab::term::term_elab_m::elab_term(m, stx, expected_type_q, true, true)
}

/// `(Lean.Idbg.idbgClientLoop $siteLit $importsStx $closureStx >>= fun _ => $body)` as the
/// quotation builds it.
fn quote_client_loop(
    m: &TermM<'_>,
    site_lit: TSyntax,
    imports: TSyntax,
    closure: TSyntax,
    body: TSyntax,
) -> Syntax {
    use lean_types::init::prelude::{Preresolved, PreresolvedApi};
    use lean_types::lean::core_m::{ColdApi, ContextApi as CoreContextApi};
    let rf = m.inner().inner().ctx().r#ref().clone();
    let info = slean_init::core_data::init::prelude::source_info_from_ref(&rf, false);
    let cold = CoreContextApi::to_cold(m.inner().inner().ctx());
    let val = slean_init::core_data::init::prelude::add_macro_scope(
        cold.quot_context().clone(),
        IDBG_CLIENT_LOOP.get().clone(),
        cold.curr_macro_scope().clone(),
    );
    let ident = Syntax::ident(
        info.clone(),
        slean_init::core_data::init::prelude::string_to_raw_substring_prime(LString::new(
            "Lean.Idbg.idbgClientLoop",
        )),
        val,
        List::from_vec(vec![Preresolved::decl(
            IDBG_CLIENT_LOOP.get().clone(),
            List::nil(),
        )]),
    );
    let null = name_of("null");
    let raw = |s: TSyntax| Syntax::from_obj(s.into_obj());
    let args = slean_init::core_data::init::prelude::syntax_node3(
        info.clone(),
        null.clone(),
        raw(site_lit),
        raw(imports),
        raw(closure),
    );
    let app = slean_init::core_data::init::prelude::syntax_node2(
        info.clone(),
        PARSER_TERM_APP.get().clone(),
        ident,
        args,
    );
    let hole = slean_init::core_data::init::prelude::syntax_node1(
        info.clone(),
        PARSER_TERM_HOLE.get().clone(),
        Syntax::atom(info.clone(), LString::new("_")),
    );
    let binders =
        slean_init::core_data::init::prelude::syntax_node1(info.clone(), null.clone(), hole);
    let basic = slean_init::core_data::init::prelude::syntax_node4(
        info.clone(),
        PARSER_TERM_BASIC_FUN.get().clone(),
        binders,
        Syntax::node(info.clone(), null, LArray::new()),
        Syntax::atom(info.clone(), LString::new("=>")),
        raw(body),
    );
    let fun = slean_init::core_data::init::prelude::syntax_node2(
        info.clone(),
        PARSER_TERM_FUN.get().clone(),
        Syntax::atom(info.clone(), LString::new("fun")),
        basic,
    );
    slean_init::core_data::init::prelude::syntax_node3(
        info.clone(),
        TERM_BIND.get().clone(),
        app,
        Syntax::atom(info, LString::new(">>=")),
        fun,
    )
}

/// `idbgServer siteId exprJson` (the TCP exchange below).
fn idbg_server(
    site_id: &LString,
    json: Json,
) -> Result<LOption<LString>, lean_types::init::system::io_error::Error> {
    idbg_server_port(site_id, json)
}

/// `throwUnsupportedSyntax`.
fn throw_unsupported_syntax<T>() -> R<T> {
    use lean_types::lean::exception::{Exception, ExceptionApi};
    Err(Exception::internal(
        crate::lean_globals::lean::elab::exception::UNSUPPORTED_SYNTAX_EXCEPTION_ID
            .get()
            .clone(),
        crate::lean_globals::lean::data::kv_map::EMPTY.get().clone(),
    ))
}

/// `idbgLoadEnv imports`: the program's environment from its imports (the current module last);
/// without the current module's `.olean` (running `lean` directly), from the others.
#[lean_obj::lean_export("Lean.Idbg.idbgLoadEnv", io, boxed)]
pub fn idbg_load_env(
    imports: LArray<lean_types::lean::setup::Import>,
) -> Result<lean_types::lean::environment::LeanEnvironment, lean_types::init::system::io_error::Error>
{
    use slean_rt::containers::TreeMapExt as _;
    let load = |imports: LArray<lean_types::lean::setup::Import>| {
        crate::env::module_data::import_modules(
            imports,
            crate::lean_globals::lean::data::options::EMPTY
                .get()
                .clone(),
            0,
            LArray::new(),
            false,
            false,
            // `OLeanLevel.private`
            lean_types::lean::environment::OLeanLevel::from_repr(2),
            lean_types::lean_std::data::tree_map::basic::TreeMap::<Name, Obj>::empty().into_obj(),
        )
    };
    match load(imports.clone()) {
        Ok(env) => Ok(env),
        Err(_) => {
            let mut v: Vec<lean_types::lean::setup::Import> = imports.iter().cloned().collect();
            v.pop();
            load(LArray::from_vec(v))
        }
    }
}

// ------------------------------------------------------------------ the TCP exchange

type IoErr = lean_types::init::system::io_error::Error;

lean_obj::import! {
    /// `Std.Internal.UV.TCP.Socket.new`.
    fn uv_tcp_new() -> core::result::Result<Obj, IoErr> = "lean_uv_tcp_new";
    /// `Std.Internal.UV.TCP.Socket.bind socket addr`.
    fn uv_tcp_bind(s: &Obj, addr: &lean_types::lean_std::net::addr::SocketAddress) -> core::result::Result<Obj, IoErr> = "lean_uv_tcp_bind";
    /// `Std.Internal.UV.TCP.Socket.listen socket backlog`.
    fn uv_tcp_listen(s: &Obj, backlog: u32) -> core::result::Result<Obj, IoErr> = "lean_uv_tcp_listen";
    /// `Std.Internal.UV.TCP.Socket.accept socket`: a promise of the client socket.
    fn uv_tcp_accept(s: &Obj) -> core::result::Result<Obj, IoErr> = "lean_uv_tcp_accept";
    /// `Std.Internal.UV.TCP.Socket.send socket data`: a promise of the send's outcome.
    fn uv_tcp_send(s: &Obj, data: LArray<lean_types::ByteArray>) -> core::result::Result<Obj, IoErr> = "lean_uv_tcp_send";
    /// `Std.Internal.UV.TCP.Socket.recv? socket size`: a promise of the bytes (`none` at the end).
    fn uv_tcp_recv(s: &Obj, size: u64) -> core::result::Result<Obj, IoErr> = "lean_uv_tcp_recv";
    /// `Std.Internal.UV.TCP.Socket.shutdown socket`.
    fn uv_tcp_shutdown(s: &Obj) -> core::result::Result<Obj, IoErr> = "lean_uv_tcp_shutdown";
    /// `Std.Internal.UV.TCP.Socket.connect socket addr`: a promise of the connection.
    fn uv_tcp_connect(s: &Obj, addr: &lean_types::lean_std::net::addr::SocketAddress) -> core::result::Result<Obj, IoErr> = "lean_uv_tcp_connect";
    /// `ST.Prim.Ref.get` (a global `IO.Ref`).
    fn st_ref_get_c(r: &Obj) -> Obj = "lean_st_ref_get";
    /// `IO.Promise.result? promise`.
    fn promise_result_opt(p: &Obj) -> Obj = "lean_io_promise_result_opt";
    /// `IO.wait task` (a `BaseIO` value).
    fn io_wait(t: Obj) -> Obj = "lean_io_wait"(t, _);
    /// `IO.sleep ms`.
    fn io_sleep(ms: u32) -> Obj = "l_IO_sleep"(ms);
}

/// `Std.Net.IPv4Addr.ofParts a b c d` (Std/Net/Addr.lean): `{ octets := #v[a, b, c, d] }`.
fn ipv4_of_parts(a: u8, b: u8, c: u8, d: u8) -> lean_types::lean_std::net::addr::IPv4Addr {
    use lean_types::init::data::vector::basic::{Vector, VectorApi as _};
    use lean_types::lean_std::net::addr::{IPv4Addr, IPv4AddrApi as _};
    use lean_types::{Boxed, BoxedApi as _};
    let octets = [a, b, c, d].map(Boxed::new);
    IPv4Addr::mk(Vector::mk(LArray::from_vec(octets.to_vec())))
}

/// `(Async.ofPromise action).toIO >>= AsyncTask.block`: the promise's value, its error, or Lean's
/// error for a dropped promise.
fn await_promise(action: core::result::Result<Obj, IoErr>) -> core::result::Result<Obj, IoErr> {
    use lean_types::init::system::io_error::ErrorApi;
    let p = action?;
    let r = LOption::<Except<IoErr, Obj>>::from_obj(io_wait(promise_result_opt(&p)));
    match r.get() {
        None => Err(IoErr::user_error(LString::new(
            "the promise linked to the Async was dropped",
        ))),
        Some(e) => match e.view() {
            ExceptView::Ok { a0 } => Ok(a0.clone()),
            ExceptView::Error { a0 } => Err(a0.clone()),
        },
    }
}

/// A `ByteArray`'s bytes.
fn bytes_of(b: &lean_types::ByteArray) -> Vec<u8> {
    use lean_types::BoxedApi;
    lean_types::externs::init::prelude::data(b.clone())
        .iter()
        .map(|x| x.get())
        .collect()
}

/// A `ByteArray` of `bytes`.
fn byte_array(bytes: &[u8]) -> lean_types::ByteArray {
    use lean_types::BoxedApi;
    lean_types::externs::init::prelude::byte_array_mk(LArray::from_vec(
        bytes.iter().map(|b| lean_types::Boxed::new(*b)).collect(),
    ))
}

fn user_error(msg: &str) -> IoErr {
    use lean_types::init::system::io_error::ErrorApi;
    IoErr::user_error(LString::new(msg))
}

/// `String.toNat? s` (digits with single `_` separators between them).
fn string_to_nat_q(s: &str) -> Option<Nat> {
    let mut last_was_digit = false;
    for c in s.chars() {
        if c == '_' {
            if !last_was_digit {
                return None;
            }
            last_was_digit = false;
        } else if c.is_ascii_digit() {
            last_was_digit = true;
        } else {
            return None;
        }
    }
    if !last_was_digit {
        return None;
    }
    let ten = Nat::from_u64(10);
    let mut n = Nat::from_u64(0);
    for c in s.chars().filter(|c| *c != '_') {
        n = n.mul(&ten).add(&Nat::from_u64(c as u64 - '0' as u64));
    }
    Some(n)
}

/// `sendMsg client msg`: the message's byte length and a newline, then its bytes.
#[lean_obj::lean_export("Lean.Idbg.sendMsg", io, boxed)]
pub fn send_msg(
    client: &lean_types::lean_std::r#async::tcp::Client,
    msg: LString,
) -> core::result::Result<(), IoErr> {
    let client = client.as_obj();
    let bytes = lean_types::externs::init::prelude::string_to_byte_array(msg);
    let size = bytes_of(&bytes).len();
    let header = lean_types::externs::init::prelude::string_to_byte_array(LString::new(&format!(
        "{size}\n"
    )));
    await_promise(uv_tcp_send(client, LArray::from_vec(vec![header, bytes])))?;
    Ok(())
}

/// `recvMsg client`: a message `sendMsg` framed.
#[lean_obj::lean_export("Lean.Idbg.recvMsg", io, boxed)]
pub fn recv_msg(
    client: &lean_types::lean_std::r#async::tcp::Client,
) -> core::result::Result<LString, IoErr> {
    let client = client.as_obj();
    let recv = |size: u64| -> core::result::Result<Option<lean_types::ByteArray>, IoErr> {
        let r =
            LOption::<lean_types::ByteArray>::from_obj(await_promise(uv_tcp_recv(client, size))?);
        Ok(r.get().cloned())
    };
    // the decimal length, up to a newline
    let mut header: Vec<u8> = Vec::new();
    loop {
        let Some(chunk) = recv(1)? else {
            return Err(user_error("idbg: connection closed"));
        };
        let chunk = bytes_of(&chunk);
        // `chunk[0]!` (0 when empty)
        if chunk.first().copied().unwrap_or(0) == b'\n' {
            break;
        }
        header.extend_from_slice(&chunk);
    }
    let Some(len_str) =
        slean_init::core_data::init::data::string::basic::string_from_utf8_q(byte_array(&header))
            .get()
            .cloned()
    else {
        return Err(user_error("idbg: invalid header"));
    };
    let Some(len) = string_to_nat_q(len_str.as_str()) else {
        return Err(user_error("idbg: invalid length"));
    };
    let mut payload: Vec<u8> = Vec::new();
    while Nat::from_u64(payload.len() as u64) < len {
        // `(len - payload.size).toUInt64`
        let want = len.sub(&Nat::from_u64(payload.len() as u64));
        // `Nat.toUInt64`: modulo 2^64
        let want = want
            .modulo(&Nat::from_u64(u64::MAX).add(&Nat::from_u64(1)))
            .to_u64()
            .expect("below 2^64");
        let Some(chunk) = recv(want)? else {
            return Err(user_error("idbg: connection closed"));
        };
        payload.extend_from_slice(&bytes_of(&chunk));
    }
    match slean_init::core_data::init::data::string::basic::string_from_utf8_q(byte_array(&payload))
        .get()
        .cloned()
    {
        Some(s) => Ok(s),
        None => Err(user_error("idbg: invalid UTF-8")),
    }
}

/// `idbgServer siteId exprJson`: a server on the site's port (retried for up to 10 s while a
/// cancelled server still holds it), one client sent the expression and its result received.
#[lean_obj::lean_export("Lean.Idbg.idbgServer", io, boxed)]
pub fn idbg_server_port(
    site_id: &LString,
    expr_json: Json,
) -> core::result::Result<LOption<LString>, IoErr> {
    use lean_types::lean_std::net::addr::{
        SocketAddress, SocketAddressApi, SocketAddressV4, SocketAddressV4Api,
    };
    let port = idbg_port(site_id);
    let addr = SocketAddress::v4(SocketAddressV4::mk(ipv4_of_parts(127, 0, 0, 1), port));
    let mut server: Option<Obj> = None;
    for _ in 0..100 {
        let attempt = (|| -> core::result::Result<Obj, IoErr> {
            let s = uv_tcp_new()?;
            uv_tcp_bind(&s, &addr)?;
            uv_tcp_listen(&s, 1)?;
            Ok(s)
        })();
        match attempt {
            Ok(s) => {
                server = Some(s);
                break;
            }
            Err(_) => {
                io_sleep(100);
            }
        }
    }
    let Some(server) = server else {
        return Ok(LOption::none());
    };
    // `Client.ofNative` (a one-field structure: the socket itself)
    let client = lean_types::lean_std::r#async::tcp::Client::from_obj(await_promise(
        uv_tcp_accept(&server),
    )?);
    send_msg(&client, crate::data::data::json::compress(expr_json))?;
    let result = recv_msg(&client)?;
    await_promise(uv_tcp_shutdown(client.as_obj()))?;
    Ok(LOption::some(result))
}

// ----- `idbgCompileAndEval` and `idbgClientLoopImpl`

/// `CoreM.toIO`'s rendering of an exception (`IO.userError`): the message, or the internal
/// exception's name.
fn core_exception_io_error(e: lean_types::lean::exception::Exception) -> IoErr {
    use lean_types::init::system::io_error::ErrorApi as _;
    use lean_types::lean::exception::ExceptionView;
    let msg = match e.view() {
        ExceptionView::Error { msg, .. } => {
            crate::data::vocab::message_format::message_to_string(msg.clone())
                .as_str()
                .to_string()
        }
        ExceptionView::Internal { id, .. } => {
            match crate::env::internal_exception_id::get_name(id) {
                Ok(n) => format!(
                    "internal exception {}",
                    slean_init::core_data::init::data::to_string::name::name_to_string(n, true)
                        .as_str()
                ),
                Err(_) => {
                    use lean_types::lean::internal_exception_id::InternalExceptionIdApi as _;
                    format!("internal exception #{} (unknown)", id.idx())
                }
            }
        }
    };
    IoErr::user_error(LString::new(&msg))
}

/// `(x : CoreM α).toIO { fileName := "<idbg>", fileMap := default, options := {} } { env }`, as
/// `CoreM.run` sets it up: the context's option-derived fields from the empty options, the kernel's
/// diagnostics switched off when the environment has them on (the cache reset with it). The
/// result and the final environment.
fn idbg_run_core(
    x: &Obj,
    env: lean_types::lean::environment::LeanEnvironment,
) -> core::result::Result<(Obj, lean_types::lean::environment::LeanEnvironment), IoErr> {
    use lean_types::init::meta_types::{NameGenerator, NameGeneratorApi as _};
    use lean_types::lean::core_m::{
        DeclNameGenerator, DeclNameGeneratorApi as _, State, StateApi as _,
    };
    use lean_types::lean::data::options::OptionApi as _;
    let state = lean_types::lean::core_m::State::mk(
        env,
        slean_init::lean_globals::init::prelude::FIRST_FRONTEND_MACRO_SCOPE
            .get()
            .add(&Nat::small(1)),
        NameGenerator::mk(
            lean_types::init::prelude::Name::str(Name::anonymous(), LString::new("_uniq")),
            Nat::small(1),
        ),
        DeclNameGenerator::mk(Name::anonymous(), Nat::small(1), List::nil()),
        crate::lean_globals::lean::util::trace::INST_INHABITED_TRACE_STATE_DEFAULT
            .get()
            .clone(),
        crate::lean_globals::lean::core_m::INST_INHABITED_CACHE_DEFAULT
            .get()
            .clone(),
        lean_obj::Value::from_obj(
            crate::lean_globals::lean::core_m::INST_INHABITED_RECORDED_DEPS_DEFAULT
                .get()
                .clone()
                .into_obj(),
        ),
        crate::lean_globals::lean::message::EMPTY.get().clone(),
        crate::lean_globals::lean::elab::info_tree::types::INST_INHABITED_INFO_STATE_DEFAULT
            .get()
            .clone(),
        LArray::new(),
    );
    let init_heartbeats = lean_types::externs::init::system::io::get_num_heartbeats();
    let st = lean_obj::monad::LeanRef::<Obj>::alloc(state.into_obj());
    let inherited =
        st_ref_get_c(crate::lean_globals::lean::util::trace::INHERITED_TRACE_OPTIONS.get());
    let empty = crate::lean_globals::lean::data::options::EMPTY
        .get()
        .clone();
    let flags = crate::env::core_m::option_flags_of_options(&empty);
    // `CoreM.run`'s prologue: the kernel's diagnostics as the (empty) options ask
    let diag = flags & 512 != 0;
    {
        let s = State::from_obj(st.get());
        if crate::env::environment::kernel_is_diagnostics_enabled(s.env()) != diag {
            let env = crate::env::environment::kernel_enable_diag(s.env().clone(), diag);
            st.set(
                s.with_env(env)
                    .with_cache(
                        crate::lean_globals::lean::core_m::INST_INHABITED_CACHE_DEFAULT
                            .get()
                            .clone(),
                    )
                    .into_obj(),
            );
        }
    }
    let rec_decl = crate::lean_globals::lean::util::rec_depth::MAX_REC_DEPTH.get();
    let max_rec = crate::data::data::options::get_nat(
        &empty,
        rec_decl.name(),
        rec_decl.def_value().to_u64().unwrap_or(512),
    );
    let cold = lean_types::lean::core_m::Cold::mk(
        LString::new("<idbg>"),
        crate::lean_globals::lean::data::position::INST_INHABITED_FILE_MAP_DEFAULT
            .get()
            .clone(),
        empty.clone(),
        max_rec,
        Name::anonymous(),
        List::nil(),
        init_heartbeats,
        crate::env::core_m::get_max_heartbeats(&empty),
        Name::anonymous(),
        slean_init::lean_globals::init::prelude::FIRST_FRONTEND_MACRO_SCOPE
            .get()
            .clone(),
        LOption::none(),
        lean_types::lean_std::data::hash_set::basic::HashSet::from_obj(inherited),
    );
    let ctx = lean_types::lean::core_m::Context::mk(
        cold,
        Nat::small(0),
        Syntax::missing(),
        flags,
        false,
        lean_types::lean::core_m::DeprecationCheck::All,
        false,
    );
    let r = Closure::cast_ref(x).apply3(ctx.into_obj(), st.as_obj().clone(), Obj::boxed(0));
    match lean_obj::closure::decode_est_out(r) {
        Ok(a) => Ok((a, State::from_obj(st.get()).env().clone())),
        Err(e) => Err(core_exception_io_error(
            lean_types::lean::exception::Exception::from_obj(e),
        )),
    }
}

lean_obj::import! {
    /// `addAndCompile decl logCompileErrors markMeta` as a `CoreM` action.
    pap fn add_and_compile_pap(decl: Obj, log_compile_errors: Obj, mark_meta: Obj) -> Closure =
        "l_Lean_addAndCompile___boxed" / 6;
}

/// `idbgCompileAndEval α env type value`: `_idbg : type := value` (unsafe, opaque) added and
/// compiled over `env`, then evaluated (`evalConst`, without the `meta` check).
#[lean_obj::lean_export("Lean.Idbg.idbgCompileAndEval", erased = [0, 1], io, boxed, red_arg(x2, x3, x4, void), red_arg_boxed)]
pub fn idbg_compile_and_eval(
    env: lean_types::lean::environment::LeanEnvironment,
    ty: Expr,
    value: Expr,
) -> core::result::Result<Obj, IoErr> {
    use lean_types::init::system::io_error::ErrorApi as _;
    use lean_types::lean::declaration::{
        ConstantVal, ConstantValApi as _, Declaration, DeclarationApi as _, DefinitionSafety,
        DefinitionVal, DefinitionValApi as _, ReducibilityHints, ReducibilityHintsApi as _,
    };
    let name = Name::str(Name::anonymous(), LString::new("_idbg"));
    let decl = Declaration::defn_decl(DefinitionVal::mk(
        ConstantVal::mk(name.clone(), List::nil(), ty),
        value,
        ReducibilityHints::opaque(),
        DefinitionSafety::Unsafe,
        List::cons(name.clone(), List::nil()),
    ));
    let x = add_and_compile_pap(decl.into_obj(), Obj::boxed(1), Obj::boxed(0));
    let (_, env) = idbg_run_core(&x.into_obj(), env)?;
    let r = crate::env::environment::eval_const(
        &env,
        crate::lean_globals::lean::data::options::EMPTY.get(),
        &name,
        false,
    );
    match r.view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => Err(IoErr::user_error(LString::new(&format!(
            "idbg evalConst failed: {}",
            a0.as_str()
        )))),
    }
}

/// `IO.ofExcept` of a string error.
fn of_except<T: Value + Clone>(r: Except<LString, T>) -> core::result::Result<T, IoErr> {
    use lean_types::init::system::io_error::ErrorApi as _;
    match r.view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => Err(IoErr::user_error(a0.clone())),
    }
}

/// One exchange of the client loop: connect, receive the expression, evaluate it, apply, reply.
fn idbg_client_exchange(
    base_env: &lean_types::lean::environment::LeanEnvironment,
    addr: &lean_types::lean_std::net::addr::SocketAddress,
    apply: &Obj,
) -> core::result::Result<(), IoErr> {
    let s = uv_tcp_new()?;
    await_promise(uv_tcp_connect(&s, addr))?;
    let client = lean_types::lean_std::r#async::tcp::Client::from_obj(s);
    let msg = recv_msg(&client)?;
    let json = of_except(crate::data::data::json_parse::parse(msg))?;
    let get = |k: &str| {
        of_except(crate::data::data::json::get_obj_val_q(
            json.clone(),
            &LString::new(k),
        ))
    };
    let ty = of_except(expr_from_json_q(get("type")?))?;
    let value = of_except(expr_from_json_q(get("value")?))?;
    let fn_val = idbg_compile_and_eval(base_env.clone(), ty, value)?;
    let result = LString::from_obj(Closure::cast_ref(apply).apply1(fn_val));
    send_msg(&client, result)?;
    await_promise(uv_tcp_shutdown(client.as_obj()))?;
    Ok(())
}

/// `idbgClientLoopImpl siteId imports apply` (`@[export lean_idbg_client_loop]`): the program's
/// environment loaded, then forever: an exchange with the debug server on the site's port, its
/// error reported (unless the connection was refused) and half a second's pause.
#[lean_obj::lean_export(
    "Lean.Idbg.idbgClientLoopImpl",
    symbol = "lean_idbg_client_loop",
    io,
    boxed
)]
pub fn idbg_client_loop_impl(
    site_id: LString,
    imports: LArray<lean_types::lean::setup::Import>,
    apply: Obj,
) -> core::result::Result<(), IoErr> {
    use lean_types::lean_std::net::addr::{
        SocketAddress, SocketAddressApi as _, SocketAddressV4, SocketAddressV4Api as _,
    };
    let base_env = idbg_load_env(imports)?;
    let port = idbg_port(&site_id);
    let addr = SocketAddress::v4(SocketAddressV4::mk(ipv4_of_parts(127, 0, 0, 1), port));
    loop {
        if let Err(e) = idbg_client_exchange(&base_env, &addr, &apply) {
            let msg = slean_init::system::init::system::io_error::to_string(e);
            if !msg.as_str().contains("connection refused") {
                let line = LString::new(&format!("idbg client: {}", msg.as_str()));
                let _ = slean_init::system::init::system::io::eprintln_aux(line);
            }
            io_sleep(500);
        }
    }
}
