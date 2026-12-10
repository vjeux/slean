//! Port of `LeanExport.dumpConstant` from lean4 `src/LeanExport/Basic.lean` (v4.36.0;
//! Copyright (c) 2025 Lean FRO, LLC, Apache 2.0): a constant and, first, every constant it
//! uses, as lean4export NDJSON lines; inductive types with their constructors and recursors as
//! one block.

use crate::basic::{
    IoError, M, definition_safety_to_json, dotted, dump_expr_go, dump_name_go, dump_names_go,
    lean_panic, mk_obj, nat_json, nats_json, print_json, quot_kind_to_json,
    reducibility_hints_to_json,
};
use lean_containers::HashSetExt;
use lean_containers::tree_map::TreeMapExt;
use lean_containers::tree_set::TreeSetExt;

use lean_types::init::prelude::Name;
use lean_types::lean::data::json::basic::{Json, JsonApi};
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
    lean_containers::name::quick_cmp(a, b)
}

fn find(ctx: &Context, n: &Name) -> Option<ConstantInfo> {
    lean_calls::lean::environment::environment_find_q_(ctx.env().clone(), n.clone(), false)
        .get()
        .cloned()
}

/// `(env.find? n).get!`: the constant, or a panic and the default `ConstantInfo`.
fn find_bang(ctx: &Context, n: &Name) -> ConstantInfo {
    match find(ctx, n) {
        Some(c) => c,
        None => {
            lean_panic("PANIC at Option.get! Init.Data.Option.BasicAux:22:14: value is none");
            lean_calls::lean::declaration::INST_INHABITED_CONSTANT_INFO
                .get()
                .default()
                .clone()
        }
    }
}

fn bool_json(b: bool) -> Json {
    Json::bool(b)
}

fn name(cv: &ConstantVal) -> Name {
    cv.name().clone()
}

/// `dumpUparams`, threading the state.
fn uparams(ps: &lean_types::List<Name>, s: State) -> R<Json> {
    use lean_types::lean::level::{Level, LevelApi};
    let (idxs, mut s) = dump_names_go(ps, s)?;
    for n in ps.iter() {
        let (_, s2) = crate::basic::dump_level_go(&Level::param(n.clone()), s)?;
        s = s2;
    }
    Ok((nats_json(idxs), s))
}

fn names(ns: &lean_types::List<Name>, s: State) -> R<Json> {
    let (idxs, s) = dump_names_go(ns, s)?;
    Ok((nats_json(idxs), s))
}

/// `dumpConstant.dumpDeps e`: every constant `e` uses.
fn dump_deps(e: &Expr, ctx: &Context, s: State) -> Result<State, IoError> {
    let mut s = s;
    for c in lean_calls::lean::util::fold_consts::get_used_constants(e.clone()).iter() {
        s = dump_constant_go(c, ctx, s)?;
    }
    Ok(s)
}

/// The JSON of `name`, `levelParams` and `type`, then the kind-specific fields.
fn header(
    cv: &ConstantVal,
    ctx: &Context,
    s: State,
) -> Result<(Vec<(&'static str, Json)>, State), IoError> {
    let (n, s) = dump_name_go(&name(cv), s)?;
    let (ups, s) = uparams(cv.level_params(), s)?;
    let (t, s) = dump_expr_go(cv.r#type(), ctx, s)?;
    Ok((
        vec![
            ("name", nat_json(n)),
            ("levelParams", ups),
            ("type", nat_json(t)),
        ],
        s,
    ))
}

/// `dumpConstant.dumpRecRule rule`.
fn dump_rec_rule(rule: &RecursorRule, ctx: &Context, s: State) -> R<Json> {
    let (c, s) = dump_name_go(rule.ctor(), s)?;
    let (rhs, s) = dump_expr_go(rule.rhs(), ctx, s)?;
    Ok((
        mk_obj(vec![
            ("ctor", nat_json(c)),
            ("nfields", nat_json(rule.nfields().clone())),
            ("rhs", nat_json(rhs)),
        ]),
        s,
    ))
}

fn not_found(c: &Name, s: State, line: u32, col: u32) -> Result<State, IoError> {
    if s.ignore_missing() {
        return Ok(s);
    }
    let n = lean_calls::init::data::to_string::name::to_string(c.clone(), true);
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
        return not_found(c, s, 254, 48);
    };
    if (lean_calls::lean::declaration::is_unsafe(&declar) && !s.export_unsafe())
        || s.visited_constants().contains(c)
    {
        return Ok(s);
    }
    let s = visit(s, c);
    match declar.view() {
        ConstantInfoView::AxiomInfo { val } => {
            let cv = val.to_constant_val().clone();
            let s = dump_deps(cv.r#type(), ctx, s)?;
            let (mut fs, s) = header(&cv, ctx, s)?;
            fs.push(("isUnsafe", bool_json(val.is_unsafe())));
            print_json(mk_obj(vec![("axiom", mk_obj(fs))]))?;
            Ok(s)
        }
        ConstantInfoView::DefnInfo { val } => {
            let cv = val.to_constant_val().clone();
            let s = dump_deps(cv.r#type(), ctx, s)?;
            let s = dump_deps(val.value(), ctx, s)?;
            let (mut fs, s) = header(&cv, ctx, s)?;
            let (v, s) = dump_expr_go(val.value(), ctx, s)?;
            fs.push(("value", nat_json(v)));
            fs.push(("hints", reducibility_hints_to_json(val.hints())));
            fs.push(("safety", definition_safety_to_json(val.safety())));
            let (all, s) = names(val.all(), s)?;
            fs.push(("all", all));
            print_json(mk_obj(vec![("def", mk_obj(fs))]))?;
            Ok(s)
        }
        ConstantInfoView::OpaqueInfo { val } => {
            let cv = val.to_constant_val().clone();
            let s = dump_deps(cv.r#type(), ctx, s)?;
            let s = dump_deps(val.value(), ctx, s)?;
            let (mut fs, s) = header(&cv, ctx, s)?;
            let (v, s) = dump_expr_go(val.value(), ctx, s)?;
            fs.push(("value", nat_json(v)));
            let (all, s) = names(val.all(), s)?;
            fs.push(("all", all));
            fs.push(("isUnsafe", bool_json(val.is_unsafe())));
            print_json(mk_obj(vec![("opaque", mk_obj(fs))]))?;
            Ok(s)
        }
        ConstantInfoView::ThmInfo { val } => {
            let cv = val.to_constant_val().clone();
            let s = dump_deps(cv.r#type(), ctx, s)?;
            let s = dump_deps(val.value(), ctx, s)?;
            let (mut fs, s) = header(&cv, ctx, s)?;
            let (v, s) = dump_expr_go(val.value(), ctx, s)?;
            fs.push(("value", nat_json(v)));
            let (all, s) = names(val.all(), s)?;
            fs.push(("all", all));
            print_json(mk_obj(vec![("thm", mk_obj(fs))]))?;
            Ok(s)
        }
        ConstantInfoView::QuotInfo { .. } => {
            let mut s = dump_constant_go(&dotted("Eq"), ctx, s)?;
            for q in ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"] {
                let qn = dotted(q);
                let found = find(ctx, &qn);
                let Some(ConstantInfoView::QuotInfo { val }) = found.as_ref().map(|f| f.view())
                else {
                    return not_found(&qn, s, 313, 52);
                };
                let val = val.clone();
                s = visit(s, &qn);
                let cv = val.to_constant_val().clone();
                let (mut fs, s2) = header(&cv, ctx, s)?;
                fs.push(("kind", quot_kind_to_json(val.kind())));
                print_json(mk_obj(vec![("quot", mk_obj(fs))]))?;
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
        let val = lean_calls::lean::declaration::inductive_val_bang(&info);
        if !(!val.is_unsafe() || s.export_unsafe()) {
            panic_at(329, 6, ASSERT_VAL);
        }
        ind_vals.push(val.clone());
        for ctor in val.ctors().iter() {
            match find_bang(ctx, ctor).view() {
                ConstantInfoView::CtorInfo { val: cv } => {
                    if !(!cv.is_unsafe() || s.export_unsafe()) {
                        panic_at(334, 10, ASSERT_CTOR);
                    }
                    ctor_vals.push(cv.clone());
                }
                _ => panic_at(336, 15, "Expected a `ConstantInfo.ctorInfo`."),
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
                    panic_at(341, 11, ASSERT_NO_CTORS);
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
                    panic_at(354, 8, ASSERT_REC);
                }
                rec_vals.push(val.clone());
            }
            _ => panic_at(356, 13, "expected a `constantinfo.recinfo`."),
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
    let mut types = Vec::new();
    for iv in &ind_vals {
        let (mut fs, s2) = header(iv.to_constant_val(), ctx, s)?;
        s = s2;
        fs.push(("numParams", nat_json(iv.num_params().clone())));
        fs.push(("numIndices", nat_json(iv.num_indices().clone())));
        let (all, s2) = names(iv.all(), s)?;
        let (ctors, s3) = names(iv.ctors(), s2)?;
        s = s3;
        fs.push(("all", all));
        fs.push(("ctors", ctors));
        fs.push(("numNested", nat_json(iv.num_nested().clone())));
        fs.push(("isRec", bool_json(iv.is_rec())));
        fs.push(("isReflexive", bool_json(iv.is_reflexive())));
        fs.push(("isUnsafe", bool_json(iv.is_unsafe())));
        types.push(mk_obj(fs));
    }
    let mut ctors = Vec::new();
    for cv in &ctor_vals {
        let (mut fs, s2) = header(cv.to_constant_val(), ctx, s)?;
        let (ind, s3) = dump_name_go(cv.induct(), s2)?;
        s = s3;
        fs.push(("induct", nat_json(ind)));
        fs.push(("cidx", nat_json(cv.cidx().clone())));
        fs.push(("numParams", nat_json(cv.num_params().clone())));
        fs.push(("numFields", nat_json(cv.num_fields().clone())));
        fs.push(("isUnsafe", bool_json(cv.is_unsafe())));
        ctors.push(mk_obj(fs));
    }
    let mut recs = Vec::new();
    for rv in &rec_vals {
        let (mut fs, s2) = header(rv.to_constant_val(), ctx, s)?;
        let (all, s3) = names(rv.all(), s2)?;
        s = s3;
        fs.push(("all", all));
        fs.push(("numParams", nat_json(rv.num_params().clone())));
        fs.push(("numIndices", nat_json(rv.num_indices().clone())));
        fs.push(("numMotives", nat_json(rv.num_motives().clone())));
        fs.push(("numMinors", nat_json(rv.num_minors().clone())));
        let mut rules = Vec::new();
        for rule in rv.rules().iter() {
            let (j, s2) = dump_rec_rule(rule, ctx, s)?;
            s = s2;
            rules.push(j);
        }
        fs.push(("rules", Json::arr(lean_obj::LArray::from_vec(rules))));
        fs.push(("k", bool_json(rv.k())));
        fs.push(("isUnsafe", bool_json(rv.is_unsafe())));
        recs.push(mk_obj(fs));
    }
    let arr = |v: Vec<Json>| Json::arr(lean_obj::LArray::from_vec(v));
    print_json(mk_obj(vec![(
        "inductive",
        mk_obj(vec![
            ("types", arr(types)),
            ("ctors", arr(ctors)),
            ("recs", arr(recs)),
        ]),
    )]))?;
    Ok(s)
}

/// `dumpConstant c`.
pub fn dump_constant(c: Name, ctx: &Context, s: State) -> M<lean_obj::Obj> {
    let s = dump_constant_go(&c, ctx, s)?;
    Ok(lean_types::Prod::new(lean_obj::Obj::boxed(0), s))
}

/// `dumpConstant.dumpRecRule rule`.
pub fn dump_rec_rule_entry(rule: RecursorRule, ctx: &Context, s: State) -> M<Json> {
    let (j, s) = dump_rec_rule(&rule, ctx, s)?;
    Ok(lean_types::Prod::new(j, s))
}

/// `dumpConstant.dumpDeps e`.
pub fn dump_deps_entry(e: Expr, ctx: &Context, s: State) -> M<lean_obj::Obj> {
    let s = dump_deps(&e, ctx, s)?;
    Ok(lean_types::Prod::new(lean_obj::Obj::boxed(0), s))
}

/// `dumpConstant.dumpObj fields`: `IO.println (Json.mkObj fields).compress`.
pub fn dump_obj_entry(
    fields: &lean_types::List<lean_types::Prod<lean_obj::LString, Json>>,
    _ctx: &Context,
    s: State,
) -> M<lean_obj::Obj> {
    print_json(lean_calls::lean::data::json::basic::mk_obj(fields))?;
    Ok(lean_types::Prod::new(lean_obj::Obj::boxed(0), s))
}
