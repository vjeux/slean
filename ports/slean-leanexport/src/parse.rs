//! Port of lean4 `src/LeanExport/Parse.lean` (v4.37.0; Copyright (c) 2025 Lean FRO, LLC,
//! Apache 2.0): the reader for the lean4export NDJSON format, rebuilding a constant map (a plain
//! `Std.HashMap`, not an `Environment`) from an export `LeanExport.Basic` wrote.
//!
//! Each line is decoded by slean-ndjson ([`slean_olean::ndjson::parse::parse_line`]), slean's one codec of
//! the format, in place of `Lean.Json`'s parser and `Parse.lean`'s field lookups: this module only
//! builds Lean's objects, the export's names, levels and expressions by their ids into the
//! state's maps, then its declarations' `ConstantInfo`s, as `Parse.lean` builds them, with its
//! errors for ids (`Name not found 3`, `Expr index 7 bound twice`, `Duplicate declaration: Nat`).
//! A line the codec refuses is reported in its words, and the codec reads a few records Lean's
//! reader refuses or the other way around (DIFFERENCES.md, "Reading exports"). The module's
//! compiled functions other modules could name are the entries below, over Lean's `Parse.State`.

use crate::basic::IoError;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, NameApi};
use lean_types::init::system::io_error::ErrorApi;
use lean_types::lean::data::kv_map::{KVMap, KVMapApi};
use lean_types::lean::declaration::*;
use lean_types::lean::expr::{BinderInfo, Expr, ExprApi, Literal, LiteralApi};
use lean_types::lean::level::{Level, LevelApi};
use lean_types::lean_export::parse::{ExportedEnv, ExportedEnvApi, State, StateApi};
use lean_types::prelude::*;
use slean_olean::ndjson::parse::{
    Arenas, CVal, Comp, DRec, ERec, LRec, NumSpan, Rec, Span, parse_line,
};
use slean_rt::containers::HashMapExt;

type P<T> = Result<(T, State), IoError>;
type Out<T> = Result<lean_types::Prod<T, State>, IoError>;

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

fn name_str(n: &Name) -> String {
    slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
        .as_str()
        .to_string()
}

fn list<T: Value>(v: Vec<T>) -> lean_types::List<T> {
    v.into_iter()
        .rev()
        .fold(lean_types::List::nil(), |l, x| lean_types::List::cons(x, l))
}

// ----- the maps

// The object fields of `State` (Lean v4.38: dense arrays for names/levels/exprs).
const NAMES: usize = 0;
const LEVELS: usize = 1;
const EXPRS: usize = 2;
const CONST_MAP: usize = 3;
const CONST_ORDER: usize = 4;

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
fn get_name(nidx: u64, s: &State) -> Result<Name, IoError> {
    match s.names().get(nidx as usize) {
        Some(n) => Ok(n.clone()),
        None => fail(&format!("Name not found {nidx}")),
    }
}

/// `addName nidx n`.
fn add_name(nidx: u64, n: Name, s: State) -> P<Obj> {
    if nidx as usize != s.names().len() {
        return fail(&format!(
            "Name index {nidx} out of order (expected {})",
            s.names().len()
        ));
    }
    unit(modify(s, NAMES, |a: LArray<Name>| a.push(n)))
}

/// `getLevel uidx`.
fn get_level(uidx: u64, s: &State) -> Result<Level, IoError> {
    match s.levels().get(uidx as usize) {
        Some(l) => Ok(l.clone()),
        None => fail(&format!("Level not found {uidx}")),
    }
}

/// `addLevel uidx l`.
fn add_level(uidx: u64, l: Level, s: State) -> P<Obj> {
    if uidx as usize != s.levels().len() {
        return fail(&format!(
            "Level index {uidx} out of order (expected {})",
            s.levels().len()
        ));
    }
    unit(modify(s, LEVELS, |a: LArray<Level>| a.push(l)))
}

/// `getExpr eidx`.
fn get_expr(eidx: u64, s: &State) -> Result<Expr, IoError> {
    match s.exprs().get(eidx as usize) {
        Some(e) => Ok(e.clone()),
        None => fail(&format!("Expr not found {eidx}")),
    }
}

/// `addExpr eidx e`.
fn add_expr(eidx: u64, e: Expr, s: State) -> P<Obj> {
    if eidx as usize != s.exprs().len() {
        return fail(&format!(
            "Expr index {eidx} out of order (expected {})",
            s.exprs().len()
        ));
    }
    unit(modify(s, EXPRS, |a: LArray<Expr>| a.push(e)))
}

/// `addConst name d`.
fn add_const(name: Name, d: ConstantInfo, s: State) -> P<Obj> {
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

/// `getNameList idxs`.
fn get_name_list(idxs: &[u64], s: &State) -> Result<lean_types::List<Name>, IoError> {
    let mut v = Vec::with_capacity(idxs.len());
    for &i in idxs {
        v.push(get_name(i, s)?);
    }
    Ok(list(v))
}

// ----- one line

/// A line's strings and number lists (slean-ndjson's arenas), its records pointing into them.
struct Line<'a> {
    ar: &'a Arenas,
}

impl Line<'_> {
    fn str(&self, s: Span) -> &str {
        &self.ar.text[s.start as usize..(s.start + s.len) as usize]
    }

    fn nums(&self, s: NumSpan) -> &[u64] {
        &self.ar.nums[s.start as usize..(s.start + s.len) as usize]
    }
}

/// A natural number written in decimal (the codec checked the digits): 18 digits at a time.
fn decimal(s: &str) -> Nat {
    let mut n = Nat::from_u64(0);
    for chunk in s.as_bytes().chunks(18) {
        let v = chunk
            .iter()
            .fold(0u64, |v, &c| v * 10 + u64::from(c - b'0'));
        n = n
            .mul(&Nat::from_u64(10u64.pow(chunk.len() as u32)))
            .add(&Nat::from_u64(v));
    }
    n
}

fn binder(bi: slean_olean::ndjson::BinderInfo) -> BinderInfo {
    match bi {
        slean_olean::ndjson::BinderInfo::Default => BinderInfo::Default,
        slean_olean::ndjson::BinderInfo::Implicit => BinderInfo::Implicit,
        slean_olean::ndjson::BinderInfo::StrictImplicit => BinderInfo::StrictImplicit,
        slean_olean::ndjson::BinderInfo::InstImplicit => BinderInfo::InstImplicit,
    }
}

/// `parseExprBVar` .. `parseExprMdata`: the expression a record describes.
fn expr_of(l: &Line<'_>, e: ERec, s: &State) -> Result<Expr, IoError> {
    let x = |i| get_expr(i, s);
    Ok(match e {
        ERec::BVar(i) => Expr::bvar(Nat::from_u64(i)),
        ERec::Sort(u) => Expr::sort(get_level(u, s)?),
        ERec::Const(n, us) => {
            let name = get_name(n, s)?;
            let mut ls = Vec::new();
            for &u in l.nums(us) {
                ls.push(get_level(u, s)?);
            }
            Expr::r#const(name, list(ls))
        }
        ERec::App(f, a) => Expr::app(x(f)?, x(a)?),
        ERec::Lam(n, t, b, bi) => Expr::lam(get_name(n, s)?, x(t)?, x(b)?, binder(bi)),
        ERec::Pi(n, t, b, bi) => Expr::forall_e(get_name(n, s)?, x(t)?, x(b)?, binder(bi)),
        ERec::Let(n, t, v, b, nondep) => Expr::let_e(get_name(n, s)?, x(t)?, x(v)?, x(b)?, nondep),
        ERec::Proj(tn, i, st) => Expr::proj(get_name(tn, s)?, Nat::from_u64(i), x(st)?),
        ERec::NatSmall(k) => Expr::lit(Literal::nat_val(Nat::from_u64(k))),
        ERec::NatBig(d) => Expr::lit(Literal::nat_val(decimal(l.str(d)))),
        ERec::Str(t) => Expr::lit(Literal::str_val(LString::new(l.str(t)))),
        ERec::ByteArray(b) => {
            let Some(bytes) = slean_olean::ndjson::parse::decode_hex(l.str(b)) else {
                return fail("invalid byteArrayVal literal");
            };
            let ba = lean_obj::LByteArray::from_slice(&bytes);
            Expr::lit(Literal::byte_array_val(lean_obj::Lean::from_obj(
                ba.into_obj(),
            )))
        }
        // `.mdata {} expr`: the format does not say how to rebuild the data.
        ERec::MData(e) => Expr::mdata(KVMap::mk(lean_types::List::nil()), x(e)?),
    })
}

/// The name, universe parameters and type a declaration starts with.
fn constant_val(c: &CVal, s: &State) -> Result<ConstantVal, IoError> {
    let name = get_name(c.name, s)?;
    let lps = get_name_list(&c.lps, s)?;
    let ty = get_expr(c.ty, s)?;
    Ok(ConstantVal::mk(name, lps, ty))
}

/// `parseAxiomInfo` .. `parseInductive`.
fn decl(d: DRec, s: State) -> P<Obj> {
    match d {
        DRec::Axiom { cval, is_unsafe } => {
            let cv = constant_val(&cval, &s)?;
            let name = cv.name().clone();
            add_const(
                name,
                ConstantInfo::axiom_info(AxiomVal::mk(cv, is_unsafe)),
                s,
            )
        }
        DRec::Def {
            cval,
            value,
            hints,
            safety,
            all,
        } => {
            let cv = constant_val(&cval, &s)?;
            let value = get_expr(value, &s)?;
            let hints = match hints {
                slean_olean::ndjson::ReducibilityHints::Opaque => ReducibilityHints::opaque(),
                slean_olean::ndjson::ReducibilityHints::Abbrev => ReducibilityHints::abbrev(),
                slean_olean::ndjson::ReducibilityHints::Regular(h) => ReducibilityHints::regular(h),
            };
            let safety = match safety {
                slean_olean::ndjson::DefinitionSafety::Unsafe => DefinitionSafety::Unsafe,
                slean_olean::ndjson::DefinitionSafety::Safe => DefinitionSafety::Safe,
                slean_olean::ndjson::DefinitionSafety::Partial => DefinitionSafety::Partial,
            };
            let all = get_name_list(&all, &s)?;
            let name = cv.name().clone();
            let v = DefinitionVal::mk(cv, value, hints, safety, all);
            add_const(name, ConstantInfo::defn_info(v), s)
        }
        DRec::Thm { cval, value, all } => {
            let cv = constant_val(&cval, &s)?;
            let value = get_expr(value, &s)?;
            let all = get_name_list(&all, &s)?;
            let name = cv.name().clone();
            add_const(
                name,
                ConstantInfo::thm_info(TheoremVal::mk(cv, value, all)),
                s,
            )
        }
        DRec::Opaque {
            cval,
            value,
            is_unsafe,
            all,
        } => {
            let cv = constant_val(&cval, &s)?;
            let value = get_expr(value, &s)?;
            let all = get_name_list(&all, &s)?;
            let name = cv.name().clone();
            let v = OpaqueVal::mk(cv, value, is_unsafe, all);
            add_const(name, ConstantInfo::opaque_info(v), s)
        }
        DRec::Quot { cval, kind } => {
            let cv = constant_val(&cval, &s)?;
            let kind = match kind {
                slean_olean::ndjson::QuotKind::Type => QuotKind::Type,
                slean_olean::ndjson::QuotKind::Ctor => QuotKind::Ctor,
                slean_olean::ndjson::QuotKind::Lift => QuotKind::Lift,
                slean_olean::ndjson::QuotKind::Ind => QuotKind::Ind,
            };
            let name = cv.name().clone();
            add_const(name, ConstantInfo::quot_info(QuotVal::mk(cv, kind)), s)
        }
        DRec::Inductive { types, ctors, recs } => {
            let mut s = s;
            for t in &types {
                let cv = constant_val(&t.cval, &s)?;
                let all = get_name_list(&t.all, &s)?;
                let cs = get_name_list(&t.ctors, &s)?;
                let name = cv.name().clone();
                let v = InductiveVal::mk(
                    cv,
                    Nat::from_u64(t.num_params),
                    Nat::from_u64(t.num_indices),
                    all,
                    cs,
                    Nat::from_u64(t.num_nested),
                    t.is_rec,
                    t.is_unsafe,
                    t.is_impredicative,
                    t.is_k,
                    t.has_projections,
                    t.has_eta,
                    t.has_large_elim,
                );
                s = add_const(name, ConstantInfo::induct_info(v), s)?.1;
            }
            for c in &ctors {
                let cv = constant_val(&c.cval, &s)?;
                let induct = get_name(c.induct, &s)?;
                let name = cv.name().clone();
                let v = ConstructorVal::mk(
                    cv,
                    induct,
                    Nat::from_u64(c.cidx),
                    Nat::from_u64(c.num_params),
                    Nat::from_u64(c.num_fields),
                    c.is_unsafe,
                );
                s = add_const(name, ConstantInfo::ctor_info(v), s)?.1;
            }
            for r in &recs {
                let cv = constant_val(&r.cval, &s)?;
                let all = get_name_list(&r.all, &s)?;
                let mut rules = Vec::with_capacity(r.rules.len());
                for rule in &r.rules {
                    let ctor = get_name(rule.ctor, &s)?;
                    let rhs = get_expr(rule.rhs, &s)?;
                    rules.push(RecursorRule::mk(ctor, Nat::from_u64(rule.nfields), rhs));
                }
                let name = cv.name().clone();
                let v = RecursorVal::mk(
                    cv,
                    all,
                    Nat::from_u64(r.num_params),
                    Nat::from_u64(r.num_indices),
                    Nat::from_u64(r.num_motives),
                    Nat::from_u64(r.num_minors),
                    list(rules),
                    r.k,
                    r.is_unsafe,
                );
                s = add_const(name, ConstantInfo::rec_info(v), s)?.1;
            }
            unit(s)
        }
    }
}

/// `parseItem line`: a line after the metadata, decoded by slean-ndjson.
fn parse_item_go(line: &str, s: State) -> P<Obj> {
    let mut ar = Arenas::default();
    let rec = match parse_line(line.trim_end_matches('\n').as_bytes(), &mut ar) {
        Ok(r) => r,
        Err(e) => return fail(&format!("Invalid export line: {} at byte {}", e.msg, e.at)),
    };
    let l = Line { ar: &ar };
    match rec {
        Rec::Name { id, pre, comp } => {
            let p = get_name(pre, &s)?;
            let n = match comp {
                Comp::Str(t) => Name::str(p, LString::new(l.str(t))),
                Comp::Num(k) => Name::num(p, Nat::from_u64(k)),
                // Only the bulk reader's fast path interns strings as it parses.
                Comp::Sid(_) => return fail("Name.str invalid"),
            };
            add_name(id, n, s)
        }
        Rec::Level { id, l: u } => {
            let u = match u {
                LRec::Succ(a) => Level::succ(get_level(a, &s)?),
                LRec::Max(a, b) => Level::max(get_level(a, &s)?, get_level(b, &s)?),
                LRec::IMax(a, b) => Level::imax(get_level(a, &s)?, get_level(b, &s)?),
                LRec::Param(n) => Level::param(get_name(n, &s)?),
            };
            add_level(id, u, s)
        }
        Rec::Expr { id, e } => {
            let e = expr_of(&l, e, &s)?;
            add_expr(id, e, s)
        }
        Rec::Decl(d) => decl(*d, s),
        Rec::FastDecl(f) => decl(f.drec(&ar), s),
        Rec::Meta(_) => fail("Unknown export object with keys [meta]"),
    }
}

/// `stream.getLine`.
fn get_line(stream: &lean_types::init::system::io::Stream) -> Result<LString, IoError> {
    use lean_types::init::system::io::StreamApi;
    let f = lean_obj::closure::Closure::from_obj(stream.get_line().clone());
    match lean_obj::closure::decode_est_out(f.apply1(Obj::boxed(0))) {
        Ok(l) => Ok(LString::from_obj(l)),
        Err(e) => Err(IoError::from_obj(e)),
    }
}

/// `parseItems`: every remaining line, until an empty one (the end of the stream).
fn parse_items_go(stream: &lean_types::init::system::io::Stream, s: State) -> P<Obj> {
    let mut s = s;
    loop {
        let line = get_line(stream)?;
        if line.as_str().is_empty() {
            return unit(s);
        }
        s = parse_item_go(line.as_str(), s)?.1;
    }
}

/// `parseFile`: the metadata line, skipped, then the items.
fn parse_file_go(stream: &lean_types::init::system::io::Stream, s: State) -> P<Obj> {
    let _ = get_line(stream)?;
    parse_items_go(stream, s)
}

/// The default initial `State` (Lean v4.38).
fn initial_state() -> State {
    State::mk(
        LArray::from_vec(vec![Name::anonymous()]),
        LArray::from_vec(vec![Level::zero()]),
        LArray::new(),
        HashMapExt::empty(),
        LArray::new(),
        Nat::from_u64(0),
    )
}

// ----- entries

/// `LeanExport.Parse.chunkSize`: `1024 * 1024` (`USize`).
#[lean_obj::lean_export(
    "_private.LeanExport.Parse.0.LeanExport.Parse.chunkSize",
    module = "LeanExport.Parse"
)]
pub fn c_leanexport_parse_chunk_size() -> usize {
    1024 * 1024
}

/// `parseItem line` (internal helper).
pub fn parse_item(line: LString, s: State) -> Out<Obj> {
    out(parse_item_go(line.as_str(), s))
}

/// `parseStream stream`: the constants of the export `stream` reads, and their order.
#[lean_obj::lean_export("LeanExport.parseStream", io, boxed)]
pub fn parse_stream(stream: lean_types::init::system::io::Stream) -> Result<ExportedEnv, IoError> {
    let (_, s) = parse_file_go(&stream, initial_state())?;
    Ok(ExportedEnv::mk(
        s.const_map().clone(),
        s.const_order().clone(),
    ))
}
