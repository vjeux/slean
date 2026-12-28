//! Port of `LeanExport.dumpConstant` from lean4 `src/LeanExport/Basic.lean` (v4.36.0;
//! Copyright (c) 2025 Lean FRO, LLC, Apache 2.0): a constant and, first, every constant it
//! uses, as lean4export NDJSON lines; inductive types with their constructors and recursors as
//! one block.

use crate::basic::{
    IoError, M, NumField, dump_expr_go, dump_name_go, dump_names_go, idx_u64, lean_panic,
    print_json, print_with,
};
use lean_types::names;
use slean_base::name;
use slean_lean::data::data::json::{jnat, jobj};
use slean_leanobj::decl;
use slean_olean::ndjson::write as w;
use slean_rt::containers::HashSetExt;
use slean_rt::containers::tree_map::TreeMapExt;
use slean_rt::containers::tree_set::TreeSetExt;

use lean_types::init::prelude::Name;
use lean_types::lean::data::json::basic::Json;
use lean_types::lean::declaration::{
    ConstantInfo as LConstantInfo, ConstantInfoView, ConstantVal, ConstructorVal, InductiveVal,
    RecursorRule, RecursorRuleApi, RecursorVal, *,
};
use lean_types::lean::expr::Expr;
use lean_types::lean_export::basic::{Context, ContextApi, State, StateApi};
use lean_types::prelude::*;
use slean_term::decl::{ConstantInfo, ExportDecl, Parts};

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

fn find(ctx: &Context, n: &Name) -> Option<LConstantInfo> {
    slean_lean::env::environment::find_q(ctx.env().clone(), n.clone(), false)
        .get()
        .cloned()
}

/// `(env.find? n).get!`: the constant, or a panic and the default `ConstantInfo`.
fn find_bang(ctx: &Context, n: &Name) -> LConstantInfo {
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
fn uparams(ps: &[&Name], s: State) -> R<Vec<u64>> {
    use lean_types::lean::level::{Level, LevelApi};
    let (idxs, mut s) = dump_names_go(ps.iter().copied(), s)?;
    for &n in ps {
        let (_, s2) = crate::basic::dump_level_go(&Level::param(n.clone()), s)?;
        s = s2;
    }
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

/// What a constant is made of, as the numbers that the export has for it, each written before the number is there
/// (`dumpName`, `dumpUparams`, `dumpNames`, `dumpExpr`).
struct Dump<'c> {
    ctx: &'c Context,
    s: Option<State>,
}

impl Dump<'_> {
    fn step<T>(&mut self, f: impl FnOnce(&Context, State) -> R<T>) -> Result<T, IoError> {
        // (moved through each step: a state that nothing else holds is changed in place)
        let s = self.s.take().expect("the state, but after an error");
        let (r, s) = f(self.ctx, s)?;
        self.s = Some(s);
        Ok(r)
    }
}

impl Parts<&Name, &Expr, &lean_obj::Nat> for Dump<'_> {
    type Name = u64;
    type Expr = u64;
    type Count = NumField;
    type Error = IoError;
    fn name(&mut self, n: &Name) -> Result<u64, IoError> {
        self.step(|_, s| dump_name_go(n, s).map(|(n, s)| (idx_u64(&n), s)))
    }
    fn level_params(&mut self, ps: Vec<&Name>) -> Result<Vec<u64>, IoError> {
        self.step(|_, s| uparams(&ps, s))
    }
    fn expr(&mut self, e: &Expr) -> Result<u64, IoError> {
        self.step(|ctx, s| dump_expr_go(e, ctx, s).map(|(e, s)| (idx_u64(&e), s)))
    }
    fn count(&mut self, c: &lean_obj::Nat, _: &'static str) -> Result<NumField, IoError> {
        Ok(NumField::of(c))
    }
}

/// The record of `d`, after what it's made of.
fn dump_record(
    d: ExportDecl<&Name, &Expr, &lean_obj::Nat>,
    ctx: &Context,
    s: State,
) -> Result<State, IoError> {
    let mut dump = Dump { ctx, s: Some(s) };
    let d = d.map(&mut dump)?;
    print_with(|o| w::decl(o, &d, NumField::get))?;
    Ok(dump.s.expect("the state, after no error"))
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
        jobj(vec![
            ("ctor", jnat(lean_obj::Nat::from_u64(c))),
            ("nfields", jnat(rule.nfields().clone())),
            ("rhs", jnat(lean_obj::Nat::from_u64(rhs))),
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
        return not_found(c, s, 254, 48);
    };
    if (slean_lean::data::vocab::declaration::is_unsafe(&declar) && !s.export_unsafe())
        || s.visited_constants().contains(c)
    {
        return Ok(s);
    }
    let s = visit(s, c);
    let parts = decl::constant(&declar);
    match &parts {
        ConstantInfo::Axiom(_)
        | ConstantInfo::Defn(_)
        | ConstantInfo::Thm(_)
        | ConstantInfo::Opaque(_) => {
            let mut s = dump_deps(parts.cval().ty, ctx, s)?;
            if let Some(value) = parts.value() {
                s = dump_deps(value, ctx, s)?;
            }
            dump_record(ExportDecl::Constant(parts), ctx, s)
        }
        ConstantInfo::Quot(_) => {
            let mut s = dump_constant_go(&names::of(name!("Eq")), ctx, s)?;
            for q in [
                name!("Quot"),
                name!("Quot.mk"),
                name!("Quot.lift"),
                name!("Quot.ind"),
            ] {
                let qn = names::of(q);
                let found = find(ctx, &qn);
                let Some(parts @ ConstantInfo::Quot(_)) = found.as_ref().map(decl::constant) else {
                    return not_found(&qn, s, 313, 52);
                };
                s = visit(s, &qn);
                s = dump_record(ExportDecl::Constant(parts), ctx, s)?;
            }
            Ok(s)
        }
        ConstantInfo::Induct(v) => dump_inductive(v.cval.name, &v.all, ctx, s),
        ConstantInfo::Ctor(v) => dump_constant_go(v.induct, ctx, s),
        ConstantInfo::Rec(v) => v
            .all
            .iter()
            .try_fold(s, |s, ind| dump_constant_go(ind, ctx, s)),
    }
}

const ASSERT_VAL: &str = "assertion violation: ((!val.isUnsafe) || ( __do_lift._@.LeanExport.Basic.2173241011._hygCtx._hyg.1797.0 ).exportUnsafe)\n      ";
const ASSERT_CTOR: &str = "assertion violation: ((!ctorVal.isUnsafe) || ( __do_lift._@.LeanExport.Basic.2173241011._hygCtx._hyg.1873.0 ).exportUnsafe)\n          ";
const ASSERT_NO_CTORS: &str = "assertion violation: ctorVals.size == 0\n\n    /- We dump the constructor dependencies (which will not include the inductives in this block since we've\n    added the names to `visitedConstants`) before actually outputting anything in this inductive block to\n    ensure e.g. the `LT` in `Fin.mk` is dumped before this inductive block appears in the export file. -/\n    ";
const ASSERT_REC: &str = "assertion violation: ((!recVal.isUnsafe) || ( __do_lift._@.LeanExport.Basic.2173241011._hygCtx._hyg.2114.0 ).exportUnsafe)\n        ";

/// The `.inductInfo` case: the block's types, constructors and recursors.
fn dump_inductive(
    base: &Name,
    all: &[&Name],
    ctx: &Context,
    mut s: State,
) -> Result<State, IoError> {
    let mut ind_vals: Vec<InductiveVal> = Vec::new();
    let mut ctor_vals: Vec<ConstructorVal> = Vec::new();
    let mut rec_names: NameSet = TreeSetExt::empty();
    for &ind_name in all {
        let info = find_bang(ctx, ind_name);
        let val = slean_lean::data::vocab::declaration::inductive_val_bang(&info);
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
        match rmap.get(cmp, base) {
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
    let block = ExportDecl::Inductive {
        types: ind_vals.iter().map(decl::inductive).collect(),
        ctors: ctor_vals.iter().map(decl::constructor).collect(),
        recs: rec_vals.iter().map(decl::recursor).collect(),
    };
    dump_record(block, ctx, s)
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

/// `dumpConstant.dumpObj fields`: `IO.println (Json.mkObj fields).compress`.
#[lean_obj::lean_export("_private.LeanExport.Basic.0.LeanExport.dumpConstant.dumpObj", io, boxed, red_arg(x0 borrowed, x2, void), red_arg_boxed)]
pub fn dump_obj_entry(
    fields: &lean_types::List<lean_types::Prod<lean_obj::LString, Json>>,
    _ctx: &Context,
    s: State,
) -> M<lean_obj::Obj> {
    print_json(slean_lean::data::data::json::mk_obj(fields))?;
    Ok(lean_types::Prod::new(lean_obj::Obj::boxed(0), s))
}
