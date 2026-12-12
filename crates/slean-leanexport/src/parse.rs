//! Port of lean4 `src/LeanExport/Parse.lean` (v4.36.0; Copyright (c) 2025 Lean FRO, LLC,
//! Apache 2.0): the reader for the lean4export NDJSON format, rebuilding a constant map (a plain
//! `Std.HashMap`, not an `Environment`) from an export `LeanExport.Basic` wrote.

use crate::basic::IoError;
use lean_containers::HashMapExt;
use lean_containers::tree_map::TreeMapExt;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, NameApi};
use lean_types::init::system::io_error::ErrorApi;
use lean_types::lean::data::json::basic::{Json, JsonNumberApi, JsonView};
use lean_types::lean::declaration::*;
use lean_types::lean::expr::{BinderInfo, Expr, ExprApi, Literal, LiteralApi};
use lean_types::lean::level::{Level, LevelApi};
use lean_types::lean_export::parse::{ExportedEnv, ExportedEnvApi, State, StateApi};
use lean_types::lean_std::data::tree_map::raw::basic::Raw;
use lean_types::prelude::*;

type P<T> = Result<(T, State), IoError>;
type Out<T> = Result<lean_types::Prod<T, State>, IoError>;
type JsonObj = Raw<LString, Json>;

fn out<T: Value>(r: P<T>) -> Out<T> {
    r.map(|(v, s)| lean_types::Prod::new(v, s))
}

fn unit(s: State) -> P<Obj> {
    Ok((Obj::boxed(0), s))
}

/// `fail msg`: `throw (.userError msg)`.
fn fail<T>(msg: &str) -> Result<T, IoError> {
    Err(IoError::user_error(LString::new(msg)))
}

/// `data[k]?` on a JSON object (`Std.TreeMap.Raw String Json compare`).
fn field(data: &JsonObj, k: &str) -> Option<Json> {
    let m: lean_types::lean_std::data::tree_map::basic::TreeMap<LString, Json> =
        lean_types::lean_std::data::tree_map::basic::TreeMap::from_obj(data.obj().clone());
    m.get(
        |a: &LString, b: &LString| a.as_str().cmp(b.as_str()),
        &LString::new(k),
    )
    .cloned()
}

/// The JSON object's entries in key order (`obj.toList`).
fn entries(data: &JsonObj) -> Vec<(LString, Json)> {
    let m: lean_types::lean_std::data::tree_map::basic::TreeMap<LString, Json> =
        lean_types::lean_std::data::tree_map::basic::TreeMap::from_obj(data.obj().clone());
    m.foldl(Vec::new(), |mut v, k, x| {
        v.push((k.clone(), x.clone()));
        v
    })
}

/// The pattern `.num (n : Nat)`: a number with a nonnegative mantissa and exponent 0.
fn as_nat(j: &Json) -> Option<Nat> {
    let JsonView::Num { n } = j.view() else {
        return None;
    };
    let m = n.mantissa();
    let neg = match m.to_small() {
        Some(v) => v < 0,
        None => m.parts().is_some_and(|(neg, _)| neg),
    };
    if neg || !n.exponent().is_zero() {
        return None;
    }
    Some(m.to_nat())
}

fn as_str(j: &Json) -> Option<LString> {
    match j.view() {
        JsonView::Str { s } => Some(s.clone()),
        _ => None,
    }
}

fn as_bool(j: &Json) -> Option<bool> {
    match j.view() {
        JsonView::Bool { b } => Some(b),
        _ => None,
    }
}

fn as_arr(j: &Json) -> Option<LArray<Json>> {
    match j.view() {
        JsonView::Arr { elems } => Some(elems.clone()),
        _ => None,
    }
}

fn as_obj(j: &Json) -> Option<JsonObj> {
    match j.view() {
        JsonView::Obj { kv_pairs } => Some(kv_pairs.clone()),
        _ => None,
    }
}

fn nat_field(data: &JsonObj, k: &str) -> Option<Nat> {
    field(data, k).as_ref().and_then(as_nat)
}

fn name_str(n: &Name) -> String {
    lean_calls::init::data::to_string::name::to_string(n.clone(), true)
        .as_str()
        .to_string()
}

// ----- the maps

type NatMap<V> = lean_types::lean_std::data::hash_map::basic::HashMap<Nat, V>;

// The object fields of `State`.
const NAME_MAP: usize = 1;
const LEVEL_MAP: usize = 2;
const EXPR_MAP: usize = 3;
const RECURSOR_RULE_MAP: usize = 4;
const CONST_MAP: usize = 5;
const CONST_ORDER: usize = 6;

/// `{ s with field := f s.field }`, the field taken out of the (unshared) state while `f` runs, so
/// a map or array `f` extends is updated in place, as in Lean's compiled `modify`.
fn modify<V: Value>(s: State, field: usize, f: impl FnOnce(V) -> V) -> State {
    let mut o = s.into_obj();
    {
        let mut c = o.make_mut().expect("a State");
        let v = V::from_obj(c.take(field));
        c.set(field, f(v).into_obj());
    }
    State::from_obj(o)
}

/// `getName nidx`.
fn get_name_go(nidx: &Nat, s: State) -> P<Name> {
    match s.name_map().get(nidx) {
        Some(n) => {
            let n = n.clone();
            Ok((n, s))
        }
        None => fail(&format!("Name not found {nidx}")),
    }
}

/// `addName nidx n`.
fn add_name_go(nidx: Nat, n: Name, s: State) -> P<Obj> {
    if s.name_map().contains(&nidx) {
        return fail(&format!("Name index {nidx} bound twice"));
    }
    unit(modify(s, NAME_MAP, |m: NatMap<Name>| m.insert(nidx, n)))
}

/// `getLevel uidx`.
fn get_level_go(uidx: &Nat, s: State) -> P<Level> {
    match s.level_map().get(uidx) {
        Some(l) => {
            let l = l.clone();
            Ok((l, s))
        }
        None => fail(&format!("Level not found {uidx}")),
    }
}

/// `addLevel uidx l`.
fn add_level_go(uidx: Nat, l: Level, s: State) -> P<Obj> {
    if s.level_map().contains(&uidx) {
        return fail(&format!("Level index {uidx} bound twice"));
    }
    unit(modify(s, LEVEL_MAP, |m: NatMap<Level>| m.insert(uidx, l)))
}

/// `getExpr eidx`.
fn get_expr_go(eidx: &Nat, s: State) -> P<Expr> {
    match s.expr_map().get(eidx) {
        Some(e) => {
            let e = e.clone();
            Ok((e, s))
        }
        None => fail(&format!("Expr not found {eidx}")),
    }
}

/// `addExpr eidx e`.
fn add_expr_go(eidx: Nat, e: Expr, s: State) -> P<Obj> {
    if s.expr_map().contains(&eidx) {
        return fail(&format!("Expr index {eidx} bound twice"));
    }
    unit(modify(s, EXPR_MAP, |m: NatMap<Expr>| m.insert(eidx, e)))
}

/// `getRecursorRule ridx`.
fn get_recursor_rule_go(ridx: &Nat, s: State) -> P<RecursorRule> {
    match s.recursor_rule_map().get(ridx) {
        Some(r) => {
            let r = r.clone();
            Ok((r, s))
        }
        None => fail(&format!("RecursorRule not found {ridx}")),
    }
}

/// `addRecursorRule ridx r`.
fn add_recursor_rule_go(ridx: Nat, r: RecursorRule, s: State) -> P<Obj> {
    if s.recursor_rule_map().contains(&ridx) {
        return fail(&format!("RecursorRule index {ridx} bound twice"));
    }
    unit(modify(s, RECURSOR_RULE_MAP, |m: NatMap<RecursorRule>| {
        m.insert(ridx, r)
    }))
}

/// `addConst name d`.
fn add_const_go(name: Name, d: ConstantInfo, s: State) -> P<Obj> {
    if s.const_map().contains(&name) {
        return fail(&format!("Duplicate declaration: {}", name_str(&name)));
    }
    let s = modify(
        s,
        CONST_MAP,
        |m: lean_types::lean_std::data::hash_map::basic::HashMap<Name, ConstantInfo>| {
            m.insert(name.clone(), d)
        },
    );
    unit(modify(s, CONST_ORDER, |o: LArray<Name>| o.push(name)))
}

/// `Std.DHashMap.Internal.Raw₀.insert` at `Std.HashMap Name ConstantInfo` (the compiled
/// specialization in `parseAxiomInfo`, `_redArg`): the constant map with `name ↦ d`, where Lean
/// places it (lean-containers' insert is Lean's).
pub fn const_map_insert_red_arg(m: Obj, name: Obj, d: Obj) -> Obj {
    lean_types::lean_std::data::hash_map::basic::HashMap::<Name, Obj>::from_obj(m)
        .insert(Name::from_obj(name), d)
        .into_obj()
}

/// `List.toString` at `List String` (the compiled specialization in `parseItem`): `[]`, or the
/// strings between brackets, separated by `, `.
pub fn list_string_to_string(xs: &Obj) -> Obj {
    let xs = lean_types::List::<LString>::cast_ref(xs);
    let mut out = String::from("[");
    for (i, s) in xs.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(s.as_str());
    }
    out.push(']');
    LString::new(&out).into_obj()
}

/// `parseJsonObj line`.
fn parse_json_obj_go(line: LString, s: State) -> P<JsonObj> {
    use lean_types::init::prelude::ExceptView;
    match lean_calls::lean::data::json::parser::parse(line).view() {
        ExceptView::Ok { a0 } => match as_obj(a0) {
            Some(o) => Ok((o, s)),
            None => fail("Expected JSON object"),
        },
        ExceptView::Error { a0 } => fail(&format!("Invalid JSON: {}", a0.as_str())),
        ExceptView::_Phantom(..) => unreachable!(),
    }
}

// ----- names, levels, expressions

fn parse_name_str_go(json: &Json, s: State) -> P<Name> {
    let Some(data) = as_obj(json) else {
        return fail("Name.str invalid");
    };
    let Some(pre) = nat_field(&data, "pre") else {
        return fail("Name.str invalid");
    };
    let Some(str) = field(&data, "str").as_ref().and_then(as_str) else {
        return fail("Name.str invalid");
    };
    let (p, s) = get_name_go(&pre, s)?;
    Ok((Name::str(p, str), s))
}

fn parse_name_num_go(json: &Json, s: State) -> P<Name> {
    let Some(data) = as_obj(json) else {
        return fail("Name.num invalid");
    };
    let Some(pre) = nat_field(&data, "pre") else {
        return fail("Name.str invalid");
    };
    let Some(i) = nat_field(&data, "i") else {
        return fail("Name.num invalid");
    };
    let (p, s) = get_name_go(&pre, s)?;
    Ok((Name::num(p, i), s))
}

fn parse_level_succ_go(json: &Json, s: State) -> P<Level> {
    let Some(i) = as_nat(json) else {
        return fail("Level.succ invalid");
    };
    let (l, s) = get_level_go(&i, s)?;
    Ok((Level::succ(l), s))
}

/// The pattern `.arr #[.num (lhs : Nat), .num (rhs : Nat)]`.
fn nat_pair(json: &Json) -> Option<(Nat, Nat)> {
    let a = as_arr(json)?;
    if a.len() != 2 {
        return None;
    }
    let v: Vec<&Json> = a.iter().collect();
    Some((as_nat(v[0])?, as_nat(v[1])?))
}

fn parse_level_max_go(json: &Json, s: State) -> P<Level> {
    let Some((l, r)) = nat_pair(json) else {
        return fail("Level.max invalid");
    };
    let (l, s) = get_level_go(&l, s)?;
    let (r, s) = get_level_go(&r, s)?;
    Ok((Level::max(l, r), s))
}

fn parse_level_imax_go(json: &Json, s: State) -> P<Level> {
    let Some((l, r)) = nat_pair(json) else {
        return fail("Level.imax invalid");
    };
    let (l, s) = get_level_go(&l, s)?;
    let (r, s) = get_level_go(&r, s)?;
    Ok((Level::imax(l, r), s))
}

fn parse_level_param_go(json: &Json, s: State) -> P<Level> {
    let Some(i) = as_nat(json) else {
        return fail("Level.param invalid");
    };
    let (n, s) = get_name_go(&i, s)?;
    Ok((Level::param(n), s))
}

fn parse_expr_bvar_go(json: &Json, s: State) -> P<Expr> {
    let Some(i) = as_nat(json) else {
        return fail("Expr.bvar invalid");
    };
    Ok((Expr::bvar(i), s))
}

fn parse_expr_sort_go(json: &Json, s: State) -> P<Expr> {
    let Some(i) = as_nat(json) else {
        return fail("Expr.sort invalid");
    };
    let (l, s) = get_level_go(&i, s)?;
    Ok((Expr::sort(l), s))
}

fn parse_expr_const_go(json: &Json, s: State) -> P<Expr> {
    let Some(data) = as_obj(json) else {
        return fail("Expr.const invalid");
    };
    let Some(n) = nat_field(&data, "name") else {
        return fail("Expr.const invalid");
    };
    let Some(us) = field(&data, "us").as_ref().and_then(as_arr) else {
        return fail("Expr.const invalid");
    };
    let (name, mut s) = get_name_go(&n, s)?;
    let mut levels = Vec::new();
    for u in us.iter() {
        let Some(u) = as_nat(u) else {
            return fail("Expr.const invalid");
        };
        let (l, s2) = get_level_go(&u, s)?;
        s = s2;
        levels.push(l);
    }
    let list = levels
        .into_iter()
        .rev()
        .fold(lean_types::List::nil(), |l, x| lean_types::List::cons(x, l));
    Ok((Expr::r#const(name, list), s))
}

fn parse_expr_app_go(json: &Json, s: State) -> P<Expr> {
    let Some(data) = as_obj(json) else {
        return fail("Expr.app invalid");
    };
    let Some(f) = nat_field(&data, "fn") else {
        return fail("Expr.app invalid");
    };
    let Some(a) = nat_field(&data, "arg") else {
        return fail("Expr.app invalid");
    };
    let (f, s) = get_expr_go(&f, s)?;
    let (a, s) = get_expr_go(&a, s)?;
    Ok((Expr::app(f, a), s))
}

fn parse_binder_info_go(info: &str) -> Result<BinderInfo, IoError> {
    match info {
        "default" => Ok(BinderInfo::Default),
        "implicit" => Ok(BinderInfo::Implicit),
        "strictImplicit" => Ok(BinderInfo::StrictImplicit),
        "instImplicit" => Ok(BinderInfo::InstImplicit),
        _ => fail(&format!("Invalid binder info: {info}")),
    }
}

/// `parseExprLam` / `parseExprForallE`.
fn parse_binder_go(json: &Json, s: State, what: &str, forall: bool) -> P<Expr> {
    let bad = || fail(&format!("Expr.{what} invalid"));
    let Some(data) = as_obj(json) else {
        return bad();
    };
    let Some(n) = nat_field(&data, "name") else {
        return bad();
    };
    let Some(t) = nat_field(&data, "type") else {
        return bad();
    };
    let Some(b) = nat_field(&data, "body") else {
        return bad();
    };
    let Some(bi) = field(&data, "binderInfo").as_ref().and_then(as_str) else {
        return bad();
    };
    let (n, s) = get_name_go(&n, s)?;
    let (t, s) = get_expr_go(&t, s)?;
    let (b, s) = get_expr_go(&b, s)?;
    let bi = parse_binder_info_go(bi.as_str())?;
    Ok((
        if forall {
            Expr::forall_e(n, t, b, bi)
        } else {
            Expr::lam(n, t, b, bi)
        },
        s,
    ))
}

fn parse_expr_let_e_go(json: &Json, s: State) -> P<Expr> {
    let bad = || fail("Expr.letE invalid");
    let Some(data) = as_obj(json) else {
        return bad();
    };
    let Some(n) = nat_field(&data, "name") else {
        return bad();
    };
    let Some(t) = nat_field(&data, "type") else {
        return bad();
    };
    let Some(v) = nat_field(&data, "value") else {
        return bad();
    };
    let Some(b) = nat_field(&data, "body") else {
        return bad();
    };
    let Some(nondep) = field(&data, "nondep").as_ref().and_then(as_bool) else {
        return bad();
    };
    let (n, s) = get_name_go(&n, s)?;
    let (t, s) = get_expr_go(&t, s)?;
    let (v, s) = get_expr_go(&v, s)?;
    let (b, s) = get_expr_go(&b, s)?;
    Ok((Expr::let_e(n, t, v, b, nondep), s))
}

fn parse_expr_proj_go(json: &Json, s: State) -> P<Expr> {
    let bad = || fail("Expr.proj invalid");
    let Some(data) = as_obj(json) else {
        return bad();
    };
    let Some(tn) = nat_field(&data, "typeName") else {
        return bad();
    };
    let Some(idx) = nat_field(&data, "idx") else {
        return bad();
    };
    let Some(st) = nat_field(&data, "struct") else {
        return bad();
    };
    let (tn, s) = get_name_go(&tn, s)?;
    let (st, s) = get_expr_go(&st, s)?;
    Ok((Expr::proj(tn, idx, st), s))
}

/// `String.toNat?` (digits with `_` separators between them).
fn string_to_nat(s: &str) -> Option<Nat> {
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

fn parse_expr_nat_lit_go(json: &Json, s: State) -> P<Expr> {
    let Some(v) = as_str(json) else {
        return fail("Expr.lit natVal invalid");
    };
    let Some(n) = string_to_nat(v.as_str()) else {
        return fail("Expr.lit natVal invalid");
    };
    Ok((Expr::lit(Literal::nat_val(n)), s))
}

fn parse_expr_str_lit_go(json: &Json, s: State) -> P<Expr> {
    let Some(v) = as_str(json) else {
        return fail("Expr.lit strVal invalid");
    };
    Ok((Expr::lit(Literal::str_val(v)), s))
}

fn parse_expr_mdata_go(json: &Json, s: State) -> P<Expr> {
    use lean_types::lean::data::kv_map::{KVMap, KVMapApi};
    let bad = || fail("Expr.mdata invalid");
    let Some(data) = as_obj(json) else {
        return bad();
    };
    let Some(e) = nat_field(&data, "expr") else {
        return bad();
    };
    if field(&data, "data").as_ref().and_then(as_obj).is_none() {
        return bad();
    }
    let (e, s) = get_expr_go(&e, s)?;
    Ok((Expr::mdata(KVMap::mk(lean_types::List::nil()), e), s))
}

fn get_name_list_go(idxs: &LArray<Json>, s: State) -> P<lean_types::List<Name>> {
    let mut s = s;
    let mut names = Vec::new();
    for j in idxs.iter() {
        let Some(i) = as_nat(j) else {
            return fail("failed to convert to name idx");
        };
        let (n, s2) = get_name_go(&i, s)?;
        s = s2;
        names.push(n);
    }
    Ok((
        names
            .into_iter()
            .rev()
            .fold(lean_types::List::nil(), |l, x| lean_types::List::cons(x, l)),
        s,
    ))
}

// ----- declarations

/// The `name`, `levelParams` and `type` every declaration has, looked up after the
/// declaration's other fields are read.
struct Header {
    name: Nat,
    level_params: LArray<Json>,
    ty: Nat,
}

fn header(data: &JsonObj) -> Option<Header> {
    Some(Header {
        name: nat_field(data, "name")?,
        level_params: field(data, "levelParams").as_ref().and_then(as_arr)?,
        ty: nat_field(data, "type")?,
    })
}

fn constant_val(h: &Header, s: State) -> P<ConstantVal> {
    let (name, s) = get_name_go(&h.name, s)?;
    let (lps, s) = get_name_list_go(&h.level_params, s)?;
    let (ty, s) = get_expr_go(&h.ty, s)?;
    Ok((ConstantVal::mk(name, lps, ty), s))
}

fn parse_axiom_info_go(data: &JsonObj, s: State) -> P<Obj> {
    let bad = || fail("axiomInfo invalid");
    let Some(h) = header(data) else { return bad() };
    let Some(is_unsafe) = field(data, "isUnsafe").as_ref().and_then(as_bool) else {
        return bad();
    };
    let (cv, s) = constant_val(&h, s)?;
    let name = cv.name().clone();
    add_const_go(
        name,
        ConstantInfo::axiom_info(AxiomVal::mk(cv, is_unsafe)),
        s,
    )
}

fn parse_defn_info_go(data: &JsonObj, s: State) -> P<Obj> {
    let bad = || fail("defnInfo invalid");
    let Some(h) = header(data) else { return bad() };
    let Some(value) = nat_field(data, "value") else {
        return bad();
    };
    let Some(hints) = field(data, "hints") else {
        return bad();
    };
    let Some(safety) = field(data, "safety").as_ref().and_then(as_str) else {
        return bad();
    };
    let Some(all) = field(data, "all").as_ref().and_then(as_arr) else {
        return bad();
    };
    let (cv, s) = constant_val(&h, s)?;
    let (value, s) = get_expr_go(&value, s)?;
    let hints = match hints.view() {
        JsonView::Str { s } if s.as_str() == "opaque" => ReducibilityHints::opaque(),
        JsonView::Str { s } if s.as_str() == "abbrev" => ReducibilityHints::abbrev(),
        JsonView::Obj { kv_pairs } => {
            let Some(level) = nat_field(kv_pairs, "regular") else {
                return bad();
            };
            let low = level.modulo(&Nat::from_u64(1 << 32)).to_u64().unwrap_or(0) as u32;
            ReducibilityHints::regular(low)
        }
        _ => return bad(),
    };
    let safety = match safety.as_str() {
        "unsafe" => DefinitionSafety::Unsafe,
        "safe" => DefinitionSafety::Safe,
        "partial" => DefinitionSafety::Partial,
        other => return fail(&format!("Unknown safety parameter: {other}")),
    };
    let (all, s) = get_name_list_go(&all, s)?;
    let name = cv.name().clone();
    add_const_go(
        name,
        ConstantInfo::defn_info(DefinitionVal::mk(cv, value, hints, safety, all)),
        s,
    )
}

fn parse_thm_info_go(data: &JsonObj, s: State) -> P<Obj> {
    let bad = || fail("thmInfo invalid");
    let Some(h) = header(data) else { return bad() };
    let Some(value) = nat_field(data, "value") else {
        return bad();
    };
    let Some(all) = field(data, "all").as_ref().and_then(as_arr) else {
        return bad();
    };
    let (cv, s) = constant_val(&h, s)?;
    let (value, s) = get_expr_go(&value, s)?;
    let (all, s) = get_name_list_go(&all, s)?;
    let name = cv.name().clone();
    add_const_go(
        name,
        ConstantInfo::thm_info(TheoremVal::mk(cv, value, all)),
        s,
    )
}

fn parse_opaque_info_go(data: &JsonObj, s: State) -> P<Obj> {
    let bad = || fail("opaqueInfo invalid");
    let Some(h) = header(data) else { return bad() };
    let Some(value) = nat_field(data, "value") else {
        return bad();
    };
    // `data["isUnsafe"]?.getD (.bool false)`, then the pattern `.bool isUnsafe`.
    let is_unsafe = match field(data, "isUnsafe") {
        None => false,
        Some(j) => match as_bool(&j) {
            Some(b) => b,
            None => return fail("axiomInfo invalid"),
        },
    };
    let Some(all) = field(data, "all").as_ref().and_then(as_arr) else {
        return bad();
    };
    let (cv, s) = constant_val(&h, s)?;
    let (value, s) = get_expr_go(&value, s)?;
    let (all, s) = get_name_list_go(&all, s)?;
    let name = cv.name().clone();
    add_const_go(
        name,
        ConstantInfo::opaque_info(OpaqueVal::mk(cv, value, is_unsafe, all)),
        s,
    )
}

fn parse_quot_info_go(data: &JsonObj, s: State) -> P<Obj> {
    let bad = || fail("quotInfo invalid");
    let Some(h) = header(data) else { return bad() };
    let Some(kind) = field(data, "kind").as_ref().and_then(as_str) else {
        return bad();
    };
    let (cv, s) = constant_val(&h, s)?;
    let kind = match kind.as_str() {
        "type" => QuotKind::Type,
        "ctor" => QuotKind::Ctor,
        "lift" => QuotKind::Lift,
        "ind" => QuotKind::Ind,
        other => return fail(&format!("unknown quot kind: {other}")),
    };
    let name = cv.name().clone();
    add_const_go(name, ConstantInfo::quot_info(QuotVal::mk(cv, kind)), s)
}

fn parse_induct_info_go(json: &Json, s: State) -> P<Obj> {
    let Some(data) = as_obj(json) else {
        return fail("inductInfo invalid: Expected JSON object");
    };
    let bad = || fail("inductInfo invalid");
    let Some(h) = header(&data) else { return bad() };
    let Some(num_params) = nat_field(&data, "numParams") else {
        return bad();
    };
    let Some(num_indices) = nat_field(&data, "numIndices") else {
        return bad();
    };
    let Some(all) = field(&data, "all").as_ref().and_then(as_arr) else {
        return bad();
    };
    let Some(ctors) = field(&data, "ctors").as_ref().and_then(as_arr) else {
        return bad();
    };
    let Some(num_nested) = nat_field(&data, "numNested") else {
        return bad();
    };
    let Some(is_rec) = field(&data, "isRec").as_ref().and_then(as_bool) else {
        return bad();
    };
    let Some(is_unsafe) = field(&data, "isUnsafe").as_ref().and_then(as_bool) else {
        return bad();
    };
    let Some(is_reflexive) = field(&data, "isReflexive").as_ref().and_then(as_bool) else {
        return bad();
    };
    let (cv, s) = constant_val(&h, s)?;
    let (all, s) = get_name_list_go(&all, s)?;
    let (ctors, s) = get_name_list_go(&ctors, s)?;
    let name = cv.name().clone();
    let val = InductiveVal::mk(
        cv,
        num_params,
        num_indices,
        all,
        ctors,
        num_nested,
        is_rec,
        is_unsafe,
        is_reflexive,
    );
    add_const_go(name, ConstantInfo::induct_info(val), s)
}

fn parse_ctor_info_go(json: &Json, s: State) -> P<Obj> {
    let bad = || fail("ctorInfo invalid");
    let Some(data) = as_obj(json) else {
        return bad();
    };
    let Some(h) = header(&data) else { return bad() };
    let Some(induct) = nat_field(&data, "induct") else {
        return bad();
    };
    let Some(cidx) = nat_field(&data, "cidx") else {
        return bad();
    };
    let Some(num_params) = nat_field(&data, "numParams") else {
        return bad();
    };
    let Some(num_fields) = nat_field(&data, "numFields") else {
        return bad();
    };
    let Some(is_unsafe) = field(&data, "isUnsafe").as_ref().and_then(as_bool) else {
        return bad();
    };
    let (cv, s) = constant_val(&h, s)?;
    let (induct, s) = get_name_go(&induct, s)?;
    let name = cv.name().clone();
    let val = ConstructorVal::mk(cv, induct, cidx, num_params, num_fields, is_unsafe);
    add_const_go(name, ConstantInfo::ctor_info(val), s)
}

fn parse_rec_info_go(json: &Json, s: State) -> P<Obj> {
    let bad = || fail("recInfo invalid");
    let Some(data) = as_obj(json) else {
        return bad();
    };
    let Some(h) = header(&data) else { return bad() };
    let Some(all) = field(&data, "all").as_ref().and_then(as_arr) else {
        return bad();
    };
    let Some(num_params) = nat_field(&data, "numParams") else {
        return bad();
    };
    let Some(num_indices) = nat_field(&data, "numIndices") else {
        return bad();
    };
    let Some(num_motives) = nat_field(&data, "numMotives") else {
        return bad();
    };
    let Some(num_minors) = nat_field(&data, "numMinors") else {
        return bad();
    };
    let Some(k) = field(&data, "k").as_ref().and_then(as_bool) else {
        return bad();
    };
    let Some(rules) = field(&data, "rules").as_ref().and_then(as_arr) else {
        return bad();
    };
    let Some(is_unsafe) = field(&data, "isUnsafe").as_ref().and_then(as_bool) else {
        return bad();
    };
    let (cv, s) = constant_val(&h, s)?;
    let (all, mut s) = get_name_list_go(&all, s)?;
    let mut rs = Vec::new();
    for rule in rules.iter() {
        let Some(rule) = as_obj(rule) else {
            return bad();
        };
        let Some(ctor) = nat_field(&rule, "ctor") else {
            return bad();
        };
        let Some(nfields) = nat_field(&rule, "nfields") else {
            return bad();
        };
        let Some(rhs) = nat_field(&rule, "rhs") else {
            return bad();
        };
        let (ctor, s2) = get_name_go(&ctor, s)?;
        let (rhs, s3) = get_expr_go(&rhs, s2)?;
        s = s3;
        rs.push(RecursorRule::mk(ctor, nfields, rhs));
    }
    let rules = rs
        .into_iter()
        .rev()
        .fold(lean_types::List::nil(), |l, x| lean_types::List::cons(x, l));
    let name = cv.name().clone();
    let val = RecursorVal::mk(
        cv,
        all,
        num_params,
        num_indices,
        num_motives,
        num_minors,
        rules,
        k,
        is_unsafe,
    );
    add_const_go(name, ConstantInfo::rec_info(val), s)
}

fn parse_inductive_go(data: &JsonObj, s: State) -> P<Obj> {
    let Some(types) = field(data, "types").as_ref().and_then(as_arr) else {
        return fail("Inductive invalid, no `types`");
    };
    let Some(ctors) = field(data, "ctors").as_ref().and_then(as_arr) else {
        return fail("Inductive invalid, no `ctors`");
    };
    let Some(recs) = field(data, "recs").as_ref().and_then(as_arr) else {
        return fail("Inductive invalid, no `recs`");
    };
    let mut s = s;
    for t in types.iter() {
        s = parse_induct_info_go(t, s)?.1;
    }
    for c in ctors.iter() {
        s = parse_ctor_info_go(c, s)?.1;
    }
    for r in recs.iter() {
        s = parse_rec_info_go(r, s)?.1;
    }
    unit(s)
}

/// `parseItem line`.
fn parse_item_go(line: LString, s: State) -> P<Obj> {
    let (obj, s) = parse_json_obj_go(line, s)?;
    let mut kv = entries(&obj);
    // Normalize the key order, so that the index comes first.
    if kv.len() == 2 && matches!(kv[1].0.as_str(), "in" | "ie" | "il") {
        kv.swap(0, 1);
    }
    if kv.len() == 2
        && let Some(idx) = as_nat(&kv[0].1)
    {
        let data = &kv[1].1;
        match (kv[0].0.as_str(), kv[1].0.as_str()) {
            ("in", "str") => {
                let (n, s) = parse_name_str_go(data, s)?;
                return add_name_go(idx, n, s);
            }
            ("in", "num") => {
                let (n, s) = parse_name_num_go(data, s)?;
                return add_name_go(idx, n, s);
            }
            ("il", "succ") => {
                let (l, s) = parse_level_succ_go(data, s)?;
                return add_level_go(idx, l, s);
            }
            ("il", "max") => {
                let (l, s) = parse_level_max_go(data, s)?;
                return add_level_go(idx, l, s);
            }
            ("il", "imax") => {
                let (l, s) = parse_level_imax_go(data, s)?;
                return add_level_go(idx, l, s);
            }
            ("il", "param") => {
                let (l, s) = parse_level_param_go(data, s)?;
                return add_level_go(idx, l, s);
            }
            ("ie", key) => {
                let parsed = match key {
                    "bvar" => Some(parse_expr_bvar_go(data, s)),
                    "sort" => Some(parse_expr_sort_go(data, s)),
                    "const" => Some(parse_expr_const_go(data, s)),
                    "app" => Some(parse_expr_app_go(data, s)),
                    "lam" => Some(parse_binder_go(data, s, "lam", false)),
                    "forallE" => Some(parse_binder_go(data, s, "forallE", true)),
                    "letE" => Some(parse_expr_let_e_go(data, s)),
                    "proj" => Some(parse_expr_proj_go(data, s)),
                    "natVal" => Some(parse_expr_nat_lit_go(data, s)),
                    "strVal" => Some(parse_expr_str_lit_go(data, s)),
                    "mdata" => Some(parse_expr_mdata_go(data, s)),
                    _ => None,
                };
                if let Some(r) = parsed {
                    let (e, s) = r?;
                    return add_expr_go(idx, e, s);
                }
                return unknown(&obj);
            }
            _ => {}
        }
    }
    if kv.len() == 1
        && let Some(data) = as_obj(&kv[0].1)
    {
        match kv[0].0.as_str() {
            "axiom" => return parse_axiom_info_go(&data, s),
            "def" => return parse_defn_info_go(&data, s),
            "thm" => return parse_thm_info_go(&data, s),
            "opaque" => return parse_opaque_info_go(&data, s),
            "quot" => return parse_quot_info_go(&data, s),
            "inductive" => return parse_inductive_go(&data, s),
            _ => {}
        }
    }
    unknown(&obj)
}

/// `fail s!"Unknown export object with keys {obj.keys}"`.
fn unknown<T>(obj: &JsonObj) -> Result<T, IoError> {
    let keys: Vec<String> = entries(obj)
        .into_iter()
        .map(|(k, _)| k.as_str().to_string())
        .collect();
    fail(&format!(
        "Unknown export object with keys [{}]",
        keys.join(", ")
    ))
}

/// `(← get).stream.getLine`.
fn get_line(s: &State) -> Result<LString, IoError> {
    use lean_types::init::system::io::StreamApi;
    let f = lean_obj::closure::Closure::from_obj(s.stream().get_line().clone());
    match lean_obj::closure::decode_est_out(f.apply1(Obj::boxed(0))) {
        Ok(l) => Ok(LString::from_obj(l)),
        Err(e) => Err(IoError::from_obj(e)),
    }
}

/// `parseItems`: every remaining line, until an empty one (the end of the stream).
fn parse_items_go(s: State) -> P<Obj> {
    let mut s = s;
    loop {
        let line = get_line(&s)?;
        if line.as_str().is_empty() {
            return unit(s);
        }
        s = parse_item_go(line, s)?.1;
    }
}

/// `parseFile`: the metadata line, skipped, then the items.
fn parse_file_go(s: State) -> P<Obj> {
    let _ = get_line(&s)?;
    parse_items_go(s)
}

/// The structure-instance default `{ stream := stream }` of `State`.
fn initial_state(stream: lean_types::init::system::io::Stream) -> State {
    type Map<V> = lean_types::lean_std::data::hash_map::basic::HashMap<Nat, V>;
    let names =
        <Map<Name> as HashMapExt<Nat, Name>>::empty().insert(Nat::from_u64(0), Name::anonymous());
    let levels =
        <Map<Level> as HashMapExt<Nat, Level>>::empty().insert(Nat::from_u64(0), Level::zero());
    State::mk(
        stream,
        names,
        levels,
        HashMapExt::empty(),
        HashMapExt::empty(),
        HashMapExt::empty(),
        LArray::new(),
    )
}

// ----- entries

/// `fail msg`.
pub fn fail_entry(msg: LString, _s: &State) -> Out<Obj> {
    Err(IoError::user_error(msg))
}

/// `getName nidx`.
pub fn get_name(nidx: Nat, s: State) -> Out<Name> {
    out(get_name_go(&nidx, s))
}
/// `addName nidx n`.
pub fn add_name(nidx: Nat, n: Name, s: State) -> Out<Obj> {
    out(add_name_go(nidx, n, s))
}
/// `getLevel uidx`.
pub fn get_level(uidx: Nat, s: State) -> Out<Level> {
    out(get_level_go(&uidx, s))
}
/// `addLevel uidx l`.
pub fn add_level(uidx: Nat, l: Level, s: State) -> Out<Obj> {
    out(add_level_go(uidx, l, s))
}
/// `getExpr eidx`.
pub fn get_expr(eidx: Nat, s: State) -> Out<Expr> {
    out(get_expr_go(&eidx, s))
}
/// `addExpr eidx e`.
pub fn add_expr(eidx: Nat, e: Expr, s: State) -> Out<Obj> {
    out(add_expr_go(eidx, e, s))
}
/// `getRecursorRule ridx`.
pub fn get_recursor_rule(ridx: Nat, s: State) -> Out<RecursorRule> {
    out(get_recursor_rule_go(&ridx, s))
}
/// `addRecursorRule ridx r`.
pub fn add_recursor_rule(ridx: Nat, r: RecursorRule, s: State) -> Out<Obj> {
    out(add_recursor_rule_go(ridx, r, s))
}
/// `addConst name d`.
pub fn add_const(name: Name, d: ConstantInfo, s: State) -> Out<Obj> {
    out(add_const_go(name, d, s))
}
/// `parseJsonObj line`.
pub fn parse_json_obj(line: LString, s: State) -> Out<JsonObj> {
    out(parse_json_obj_go(line, s))
}
/// `parseNameStr json`.
pub fn parse_name_str(json: &Json, s: State) -> Out<Name> {
    out(parse_name_str_go(json, s))
}
/// `parseNameNum json`.
pub fn parse_name_num(json: &Json, s: State) -> Out<Name> {
    out(parse_name_num_go(json, s))
}
/// `parseLevelSucc json`.
pub fn parse_level_succ(json: Json, s: State) -> Out<Level> {
    out(parse_level_succ_go(&json, s))
}
/// `parseLevelMax json`.
pub fn parse_level_max(json: &Json, s: State) -> Out<Level> {
    out(parse_level_max_go(json, s))
}
/// `parseLevelImax json`.
pub fn parse_level_imax(json: &Json, s: State) -> Out<Level> {
    out(parse_level_imax_go(json, s))
}
/// `parseLevelParam json`.
pub fn parse_level_param(json: Json, s: State) -> Out<Level> {
    out(parse_level_param_go(&json, s))
}
/// `parseExprBVar json`.
pub fn parse_expr_b_var(json: Json, s: State) -> Out<Expr> {
    out(parse_expr_bvar_go(&json, s))
}
/// `parseExprSort json`.
pub fn parse_expr_sort(json: Json, s: State) -> Out<Expr> {
    out(parse_expr_sort_go(&json, s))
}
/// `parseExprConst json`.
pub fn parse_expr_const(json: &Json, s: State) -> Out<Expr> {
    out(parse_expr_const_go(json, s))
}
/// `parseExprApp json`.
pub fn parse_expr_app(json: &Json, s: State) -> Out<Expr> {
    out(parse_expr_app_go(json, s))
}
/// `parseBinderInfo info`.
pub fn parse_binder_info(info: &LString, s: State) -> Out<lean_types::Boxed<BinderInfo>> {
    let bi = parse_binder_info_go(info.as_str())?;
    Ok(lean_types::Prod::new(lean_types::Boxed::new(bi), s))
}
/// `parseExprLam json`.
pub fn parse_expr_lam(json: &Json, s: State) -> Out<Expr> {
    out(parse_binder_go(json, s, "lam", false))
}
/// `parseExprForallE json`.
pub fn parse_expr_forall_e(json: &Json, s: State) -> Out<Expr> {
    out(parse_binder_go(json, s, "forallE", true))
}
/// `parseExprLetE json`.
pub fn parse_expr_let_e(json: &Json, s: State) -> Out<Expr> {
    out(parse_expr_let_e_go(json, s))
}
/// `parseExprProj json`.
pub fn parse_expr_proj(json: &Json, s: State) -> Out<Expr> {
    out(parse_expr_proj_go(json, s))
}
/// `parseExprNatLit json`.
pub fn parse_expr_nat_lit(json: Json, s: State) -> Out<Expr> {
    out(parse_expr_nat_lit_go(&json, s))
}
/// `parseExprStrLit json`.
pub fn parse_expr_str_lit(json: Json, s: State) -> Out<Expr> {
    out(parse_expr_str_lit_go(&json, s))
}
/// `parseExprMdata json`.
pub fn parse_expr_mdata(json: &Json, s: State) -> Out<Expr> {
    out(parse_expr_mdata_go(json, s))
}
/// `getNameList idxs`.
pub fn get_name_list(idxs: LArray<Json>, s: State) -> Out<lean_types::List<Name>> {
    out(get_name_list_go(&idxs, s))
}
/// `parseAxiomInfo data`.
pub fn parse_axiom_info(data: &JsonObj, s: State) -> Out<Obj> {
    out(parse_axiom_info_go(data, s))
}
/// `parseDefnInfo data`.
pub fn parse_defn_info(data: &JsonObj, s: State) -> Out<Obj> {
    out(parse_defn_info_go(data, s))
}
/// `parseThmInfo data`.
pub fn parse_thm_info(data: &JsonObj, s: State) -> Out<Obj> {
    out(parse_thm_info_go(data, s))
}
/// `parseOpaqueInfo data`.
pub fn parse_opaque_info(data: &JsonObj, s: State) -> Out<Obj> {
    out(parse_opaque_info_go(data, s))
}
/// `parseQuotInfo data`.
pub fn parse_quot_info(data: &JsonObj, s: State) -> Out<Obj> {
    out(parse_quot_info_go(data, s))
}
/// `parseInductInfo json`.
pub fn parse_induct_info(json: &Json, s: State) -> Out<Obj> {
    out(parse_induct_info_go(json, s))
}
/// `parseCtorInfo json`.
pub fn parse_ctor_info(json: &Json, s: State) -> Out<Obj> {
    out(parse_ctor_info_go(json, s))
}
/// `parseRecInfo json`.
pub fn parse_rec_info(json: &Json, s: State) -> Out<Obj> {
    out(parse_rec_info_go(json, s))
}
/// `parseInductive data`.
pub fn parse_inductive(data: &JsonObj, s: State) -> Out<Obj> {
    out(parse_inductive_go(data, s))
}
/// `parseItem line`.
pub fn parse_item(line: LString, s: State) -> Out<Obj> {
    out(parse_item_go(line, s))
}
/// `parseItems`.
pub fn parse_items(s: State) -> Out<Obj> {
    out(parse_items_go(s))
}
/// `parseItems.go`.
pub fn parse_items_loop(s: State) -> Out<Obj> {
    out(parse_items_go(s))
}
/// `parseMdata`: the metadata line, skipped.
pub fn parse_mdata(s: State) -> Out<Obj> {
    let _ = get_line(&s)?;
    out(unit(s))
}
/// `parseFile`.
pub fn parse_file(s: State) -> Out<Obj> {
    out(parse_file_go(s))
}

/// `M.run x stream`: `x` from the state `{ stream := stream }`.
pub fn m_run(x: Obj, stream: lean_types::init::system::io::Stream) -> Out<Obj> {
    let f = lean_obj::closure::Closure::from_obj(x);
    match lean_obj::closure::decode_est_out(
        f.apply2(initial_state(stream).into_obj(), Obj::boxed(0)),
    ) {
        Ok(p) => Ok(lean_types::Prod::<Obj, State>::from_obj(p)),
        Err(e) => Err(IoError::from_obj(e)),
    }
}

/// `parseStream stream`: the constants of the export `stream` reads, and their order.
pub fn parse_stream(stream: lean_types::init::system::io::Stream) -> Result<ExportedEnv, IoError> {
    let (_, s) = parse_file_go(initial_state(stream))?;
    Ok(ExportedEnv::mk(
        s.const_map().clone(),
        s.const_order().clone(),
    ))
}
