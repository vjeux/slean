//! Port of `LeanExport.dumpConstant` from lean4 `src/LeanExport/Basic.lean` (v4.37.0;
//! Copyright (c) 2025 Lean FRO, LLC, Apache 2.0): a constant and, first, every constant it
//! uses, as lean4export NDJSON lines; inductive types with their constructors and recursors as
//! one block.

use crate::basic::{
    IoError, M, NumField, dotted, dump_expr_go, dump_name_go, dump_names_go, idx_u64, lean_panic,
    mk_obj, nat_json, ndjson_hints, ndjson_quot_kind, ndjson_safety, print_json, print_with,
};
use slean_olean::ndjson::write as w;
use slean_rt::containers::HashSetExt;
use slean_rt::containers::tree_map::TreeMapExt;
use slean_rt::containers::tree_set::TreeSetExt;

use lean_types::init::prelude::Name;
use lean_types::lean::data::json::basic::Json;
use lean_types::lean::declaration::*;
use lean_types::lean::expr::Expr;
use lean_types::lean_export::basic::{Context, ContextApi, State, StateApi};
use lean_types::prelude::*;

type R<T> = Result<(T, State), IoError>;
use crate::env::{NameSet, RecursorMap};

const DECL: &str = "LeanExport.dumpConstant";

fn panic_at(line: u32, col: u32, msg: &str) {
    lean_panic(&format!(
        "PANIC at {DECL} LeanExport.Basic:{line}:{col}: {msg}"
    ));
}

fn cmp(a: &Name, b: &Name) -> std::cmp::Ordering {
    slean_rt::containers::name::quick_cmp(a, b)
}

fn find(ctx: &Context, n: &Name) -> Option<ConstantInfo> {
    slean_lean::env::environment::find_q(ctx.env().clone(), n.clone(), false)
        .get()
        .cloned()
}

/// `(env.find? n).get!`: the constant, or a panic and the default `ConstantInfo`.
fn find_bang(ctx: &Context, n: &Name) -> ConstantInfo {
    match find(ctx, n) {
        Some(c) => c,
        None => {
            lean_panic("PANIC at Option.get! Init.Data.Option.BasicAux:22:14: value is none");
            slean_lean::lean_globals::lean::declaration::INST_INHABITED_CONSTANT_INFO
                .get()
                .default()
                .clone()
        }
    }
}

fn name(cv: &ConstantVal) -> Name {
    cv.name().clone()
}

/// The indices `getIdx` returned for `names`.
fn ids(idxs: &[lean_obj::Nat]) -> Vec<u64> {
    idxs.iter().map(idx_u64).collect()
}

/// `dumpUparams`, threading the state: the names' indices.
fn uparams(ps: &lean_types::List<Name>, s: State) -> R<Vec<u64>> {
    use lean_types::lean::level::{Level, LevelApi};
    let (idxs, mut s) = dump_names_go(ps, s)?;
    for n in ps.iter() {
        let (_, s2) = crate::basic::dump_level_go(&Level::param(n.clone()), s)?;
        s = s2;
    }
    Ok((ids(&idxs), s))
}

/// `dumpNames`, threading the state: the names' indices.
fn names(ns: &lean_types::List<Name>, s: State) -> R<Vec<u64>> {
    let (idxs, s) = dump_names_go(ns, s)?;
    Ok((ids(&idxs), s))
}

/// `dumpConstant.dumpDeps e`: every constant `e` uses.
fn dump_deps(e: &Expr, ctx: &Context, s: State) -> Result<State, IoError> {
    let mut s = s;
    for c in slean_lean::data::util::fold_consts::get_used_constants(e.clone()).iter() {
        s = dump_constant_go(c, ctx, s)?;
    }
    Ok(s)
}

/// A constant's `name`, `levelParams` and `type` indices (`slean_olean::ndjson::write::Cval`).
struct Header {
    name: u64,
    level_params: Vec<u64>,
    ty: u64,
}

impl Header {
    fn cval(&self) -> w::Cval<'_> {
        w::Cval {
            name: self.name,
            level_params: &self.level_params,
            ty: self.ty,
        }
    }
}

/// `name`, `levelParams` and `type` dumped, in that order.
fn header(cv: &ConstantVal, ctx: &Context, s: State) -> R<Header> {
    let (n, s) = dump_name_go(&name(cv), s)?;
    let (ups, s) = uparams(cv.level_params(), s)?;
    let (t, s) = dump_expr_go(cv.r#type(), ctx, s)?;
    Ok((
        Header {
            name: idx_u64(&n),
            level_params: ups,
            ty: idx_u64(&t),
        },
        s,
    ))
}

/// `dumpConstant.dumpRecRule rule`: the rule's `ctor` and `rhs` indices.
fn dump_rec_rule_ids(rule: &RecursorRule, ctx: &Context, s: State) -> R<(u64, u64)> {
    let (c, s) = dump_name_go(rule.ctor(), s)?;
    let (rhs, s) = dump_expr_go(rule.rhs(), ctx, s)?;
    Ok(((idx_u64(&c), idx_u64(&rhs)), s))
}

/// `dumpConstant.dumpRecRule rule`.
fn dump_rec_rule(rule: &RecursorRule, ctx: &Context, s: State) -> R<Json> {
    let ((c, rhs), s) = dump_rec_rule_ids(rule, ctx, s)?;
    Ok((
        mk_obj(vec![
            ("ctor", nat_json(lean_obj::Nat::from_u64(c))),
            ("nfields", nat_json(rule.nfields().clone())),
            ("rhs", nat_json(lean_obj::Nat::from_u64(rhs))),
        ]),
        s,
    ))
}

fn not_found(c: &Name, s: State, line: u32, col: u32) -> Result<State, IoError> {
    if s.ignore_missing() {
        return Ok(s);
    }
    let n = slean_init::core_data::init::data::to_string::name::name_to_string(c.clone(), true);
    panic_at(
        line,
        col,
        &format!("Constant {} not found in environment.", n.as_str()),
    );
    Ok(s)
}

fn visit(s: State, c: &Name) -> State {
    crate::basic::modify_field(
        s,
        crate::basic::VISITED_CONSTANTS,
        |v: lean_types::lean_std::data::hash_set::basic::HashSet<Name>| v.insert(c.clone()),
    )
}

/// `dumpConstant c`.
pub(crate) fn dump_constant_go(c: &Name, ctx: &Context, s: State) -> Result<State, IoError> {
    let Some(declar) = find(ctx, c) else {
        return not_found(c, s, 257, 48);
    };
    let is_partial = matches!(
        declar.view(),
        ConstantInfoView::DefnInfo { val }
            if val.safety() == lean_types::lean::declaration::DefinitionSafety::Partial
    );
    if ((slean_lean::data::vocab::declaration::is_unsafe(&declar) || is_partial)
        && !s.export_unsafe())
        || s.visited_constants().contains(c)
    {
        return Ok(s);
    }
    let s = visit(s, c);
    match declar.view() {
        ConstantInfoView::AxiomInfo { val } => {
            let cv = val.to_constant_val().clone();
            let s = dump_deps(cv.r#type(), ctx, s)?;
            let (h, s) = header(&cv, ctx, s)?;
            print_with(|o| w::axiom(o, &h.cval(), val.is_unsafe()))?;
            Ok(s)
        }
        ConstantInfoView::DefnInfo { val } => {
            let cv = val.to_constant_val().clone();
            let s = dump_deps(cv.r#type(), ctx, s)?;
            let s = dump_deps(val.value(), ctx, s)?;
            let (h, s) = header(&cv, ctx, s)?;
            let (v, s) = dump_expr_go(val.value(), ctx, s)?;
            let (all, s) = names(val.all(), s)?;
            let (hints, safety) = (ndjson_hints(val.hints()), ndjson_safety(val.safety()));
            print_with(|o| w::def(o, &h.cval(), idx_u64(&v), hints, safety, &all))?;
            Ok(s)
        }
        ConstantInfoView::OpaqueInfo { val } => {
            let cv = val.to_constant_val().clone();
            let s = dump_deps(cv.r#type(), ctx, s)?;
            let s = dump_deps(val.value(), ctx, s)?;
            let (h, s) = header(&cv, ctx, s)?;
            let (v, s) = dump_expr_go(val.value(), ctx, s)?;
            let (all, s) = names(val.all(), s)?;
            print_with(|o| w::opaque(o, &h.cval(), idx_u64(&v), &all, val.is_unsafe()))?;
            Ok(s)
        }
        ConstantInfoView::ThmInfo { val } => {
            let cv = val.to_constant_val().clone();
            let s = dump_deps(cv.r#type(), ctx, s)?;
            let s = dump_deps(val.value(), ctx, s)?;
            let (h, s) = header(&cv, ctx, s)?;
            let (v, s) = dump_expr_go(val.value(), ctx, s)?;
            let (all, s) = names(val.all(), s)?;
            print_with(|o| w::thm(o, &h.cval(), idx_u64(&v), &all))?;
            Ok(s)
        }
        ConstantInfoView::QuotInfo { .. } => {
            let mut s = dump_constant_go(&dotted("Eq"), ctx, s)?;
            for q in ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"] {
                let qn = dotted(q);
                let found = find(ctx, &qn);
                let Some(ConstantInfoView::QuotInfo { val }) = found.as_ref().map(|f| f.view())
                else {
                    return not_found(&qn, s, 289, 52);
                };
                let val = val.clone();
                s = visit(s, &qn);
                let cv = val.to_constant_val().clone();
                let (h, s2) = header(&cv, ctx, s)?;
                print_with(|o| w::quot(o, &h.cval(), ndjson_quot_kind(val.kind())))?;
                s = s2;
            }
            Ok(s)
        }
        ConstantInfoView::InductInfo { val: base } => dump_inductive(base, ctx, s),
        ConstantInfoView::CtorInfo { val } => dump_constant_go(val.induct(), ctx, s),
        ConstantInfoView::RecInfo { val } => {
            let mut s = s;
            for ind in val.all().iter() {
                s = dump_constant_go(ind, ctx, s)?;
            }
            Ok(s)
        }
        ConstantInfoView::_Phantom(..) => unreachable!(),
    }
}

const ASSERT_VAL: &str = "assertion violation: ((!val.isUnsafe) || ( __do_lift._@.LeanExport.Basic.2173241011._hygCtx._hyg.1797.0 ).exportUnsafe)\n      ";
const ASSERT_CTOR: &str = "assertion violation: ((!ctorVal.isUnsafe) || ( __do_lift._@.LeanExport.Basic.2173241011._hygCtx._hyg.1873.0 ).exportUnsafe)\n          ";
const ASSERT_NO_CTORS: &str = "assertion violation: ctorVals.size == 0\n\n    /- We dump the constructor dependencies (which will not include the inductives in this block since we've\n    added the names to `visitedConstants`) before actually outputting anything in this inductive block to\n    ensure e.g. the `LT` in `Fin.mk` is dumped before this inductive block appears in the export file. -/\n    ";
const ASSERT_REC: &str = "assertion violation: ((!recVal.isUnsafe) || ( __do_lift._@.LeanExport.Basic.2173241011._hygCtx._hyg.2114.0 ).exportUnsafe)\n        ";

/// The `.inductInfo` case: the block's types, constructors and recursors.
fn dump_inductive(base: &InductiveVal, ctx: &Context, s: State) -> Result<State, IoError> {
    let base_name = name(base.to_constant_val());
    let mut s = s;
    let mut ind_vals: Vec<InductiveVal> = Vec::new();
    let mut ctor_vals: Vec<ConstructorVal> = Vec::new();
    let mut rec_names: NameSet = TreeSetExt::empty();
    for ind_name in base.all().iter() {
        let info = find_bang(ctx, ind_name);
        let val = slean_lean::data::vocab::declaration::inductive_val_bang(&info);
        if !(!val.is_unsafe() || s.export_unsafe()) {
            panic_at(298, 6, ASSERT_VAL);
        }
        ind_vals.push(val.clone());
        for ctor in val.ctors().iter() {
            match find_bang(ctx, ctor).view() {
                ConstantInfoView::CtorInfo { val: cv } => {
                    if !(!cv.is_unsafe() || s.export_unsafe()) {
                        panic_at(303, 10, ASSERT_CTOR);
                    }
                    ctor_vals.push(cv.clone());
                }
                _ => panic_at(305, 15, "Expected a `ConstantInfo.ctorInfo`."),
            }
        }
        s = visit(s, ind_name);
        s = dump_deps(val.to_constant_val().r#type(), ctx, s)?;
        let rmap = RecursorMap::from_obj(s.recursor_map().clone());
        match rmap.get(cmp, &base_name) {
            // `recursorNames.union names`.
            Some(ns) => {
                rec_names = ns.foldl(rec_names, |acc, k| acc.insert(cmp, k.clone()));
            }
            None => {
                if !ctor_vals.is_empty() {
                    panic_at(310, 11, ASSERT_NO_CTORS);
                }
            }
        }
    }
    for cv in &ctor_vals {
        s = visit(s, &name(cv.to_constant_val()));
        s = dump_deps(cv.to_constant_val().r#type(), ctx, s)?;
    }
    let mut rec_vals: Vec<RecursorVal> = Vec::new();
    for rn in rec_names.foldl(Vec::new(), |mut v, k: &Name| {
        v.push(k.clone());
        v
    }) {
        match find_bang(ctx, &rn).view() {
            ConstantInfoView::RecInfo { val } => {
                if !(!val.is_unsafe() || s.export_unsafe()) {
                    panic_at(323, 8, ASSERT_REC);
                }
                rec_vals.push(val.clone());
            }
            _ => panic_at(325, 13, "expected a `constantinfo.recinfo`."),
        }
    }
    for rv in &rec_vals {
        s = visit(s, &name(rv.to_constant_val()));
        s = dump_deps(rv.to_constant_val().r#type(), ctx, s)?;
    }
    for rv in &rec_vals {
        for rule in rv.rules().iter() {
            s = dump_deps(rule.rhs(), ctx, s)?;
        }
    }
    struct TypeF {
        h: Header,
        num_params: NumField,
        num_indices: NumField,
        all: Vec<u64>,
        ctors: Vec<u64>,
        num_nested: NumField,
        is_rec: bool,
        is_impredicative: bool,
        is_k: bool,
        has_projections: bool,
        has_eta: bool,
        has_large_elim: bool,
        is_unsafe: bool,
    }
    struct CtorF {
        h: Header,
        induct: u64,
        cidx: NumField,
        num_params: NumField,
        num_fields: NumField,
        is_unsafe: bool,
    }
    struct RecF {
        h: Header,
        all: Vec<u64>,
        num_params: NumField,
        num_indices: NumField,
        num_motives: NumField,
        num_minors: NumField,
        rules: Vec<(u64, NumField, u64)>,
        k: bool,
        is_unsafe: bool,
    }
    let mut types = Vec::new();
    for iv in &ind_vals {
        let (h, s2) = header(iv.to_constant_val(), ctx, s)?;
        let (all, s2) = names(iv.all(), s2)?;
        let (ctors, s3) = names(iv.ctors(), s2)?;
        s = s3;
        types.push(TypeF {
            h,
            num_params: NumField::of(iv.num_params()),
            num_indices: NumField::of(iv.num_indices()),
            all,
            ctors,
            num_nested: NumField::of(iv.num_nested()),
            is_rec: iv.is_rec(),
            is_impredicative: iv.is_impredicative(),
            is_k: iv.is_k(),
            has_projections: iv.has_projections(),
            has_eta: iv.has_eta(),
            has_large_elim: iv.has_large_elim(),
            is_unsafe: iv.is_unsafe(),
        });
    }
    let mut ctors = Vec::new();
    for cv in &ctor_vals {
        let (h, s2) = header(cv.to_constant_val(), ctx, s)?;
        let (ind, s3) = dump_name_go(cv.induct(), s2)?;
        s = s3;
        ctors.push(CtorF {
            h,
            induct: idx_u64(&ind),
            cidx: NumField::of(cv.cidx()),
            num_params: NumField::of(cv.num_params()),
            num_fields: NumField::of(cv.num_fields()),
            is_unsafe: cv.is_unsafe(),
        });
    }
    let mut recs = Vec::new();
    for rv in &rec_vals {
        let (h, s2) = header(rv.to_constant_val(), ctx, s)?;
        let (all, s3) = names(rv.all(), s2)?;
        s = s3;
        let mut rules = Vec::new();
        for rule in rv.rules().iter() {
            let ((c, rhs), s2) = dump_rec_rule_ids(rule, ctx, s)?;
            s = s2;
            rules.push((c, NumField::of(rule.nfields()), rhs));
        }
        recs.push(RecF {
            h,
            all,
            num_params: NumField::of(rv.num_params()),
            num_indices: NumField::of(rv.num_indices()),
            num_motives: NumField::of(rv.num_motives()),
            num_minors: NumField::of(rv.num_minors()),
            rules,
            k: rv.k(),
            is_unsafe: rv.is_unsafe(),
        });
    }
    let types: Vec<w::Inductive<'_>> = types
        .iter()
        .map(|t| w::Inductive {
            cval: t.h.cval(),
            num_params: t.num_params.get(),
            num_indices: t.num_indices.get(),
            all: &t.all,
            ctors: &t.ctors,
            num_nested: t.num_nested.get(),
            is_rec: t.is_rec,
            is_unsafe: t.is_unsafe,
            is_impredicative: t.is_impredicative,
            is_k: t.is_k,
            has_projections: t.has_projections,
            has_eta: t.has_eta,
            has_large_elim: t.has_large_elim,
        })
        .collect();
    let ctors: Vec<w::Ctor<'_>> = ctors
        .iter()
        .map(|c| w::Ctor {
            cval: c.h.cval(),
            induct: c.induct,
            cidx: c.cidx.get(),
            num_params: c.num_params.get(),
            num_fields: c.num_fields.get(),
            is_unsafe: c.is_unsafe,
        })
        .collect();
    let rules: Vec<Vec<w::Rule<'_>>> = recs
        .iter()
        .map(|r| {
            r.rules
                .iter()
                .map(|(c, n, rhs)| w::Rule {
                    ctor: *c,
                    nfields: n.get(),
                    rhs: *rhs,
                })
                .collect()
        })
        .collect();
    let recs: Vec<w::Recursor<'_>> = recs
        .iter()
        .zip(&rules)
        .map(|(r, rules)| w::Recursor {
            cval: r.h.cval(),
            all: &r.all,
            num_params: r.num_params.get(),
            num_indices: r.num_indices.get(),
            num_motives: r.num_motives.get(),
            num_minors: r.num_minors.get(),
            rules,
            k: r.k,
            is_unsafe: r.is_unsafe,
        })
        .collect();
    print_with(|o| w::inductive(o, &types, &ctors, &recs))?;
    Ok(s)
}

/// `dumpConstant c`.
#[lean_obj::lean_export("LeanExport.dumpConstant", io, boxed)]
pub fn dump_constant(c: Name, ctx: &Context, s: State) -> M<lean_obj::Obj> {
    let s = dump_constant_go(&c, ctx, s)?;
    Ok(lean_types::Prod::new(lean_obj::Obj::boxed(0), s))
}

/// `dumpConstant.dumpRecRule rule`.
#[lean_obj::lean_export(
    "_private.LeanExport.Basic.0.LeanExport.dumpConstant.dumpRecRule",
    io,
    boxed
)]
pub fn dump_rec_rule_entry(rule: RecursorRule, ctx: &Context, s: State) -> M<Json> {
    let (j, s) = dump_rec_rule(&rule, ctx, s)?;
    Ok(lean_types::Prod::new(j, s))
}

/// `dumpConstant.dumpDeps e`.
#[lean_obj::lean_export(
    "_private.LeanExport.Basic.0.LeanExport.dumpConstant.dumpDeps",
    io,
    boxed
)]
pub fn dump_deps_entry(e: Expr, ctx: &Context, s: State) -> M<lean_obj::Obj> {
    let s = dump_deps(&e, ctx, s)?;
    Ok(lean_types::Prod::new(lean_obj::Obj::boxed(0), s))
}

/// `dumpConstant.dumpObj` (v4.38 takes `DeclRec`, kept as internal Rust helper).
pub fn dump_obj_entry(
    fields: &lean_types::List<lean_types::Prod<lean_obj::LString, Json>>,
    _ctx: &Context,
    s: State,
) -> M<lean_obj::Obj> {
    print_json(slean_lean::data::data::json::mk_obj(fields))?;
    Ok(lean_types::Prod::new(lean_obj::Obj::boxed(0), s))
}
