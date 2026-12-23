//! Port of part of Lean v4.36.0's `src/Lean/PrettyPrinter/Delaborator/TopDownAnalyze.lean`
//! (Copyright (c) 2021 Microsoft Corporation, Apache 2.0; see NOTICE): the MetaM helpers the
//! delaborator and the analysis share (`isNonConstFun`, `isType2Type`, `isFOLike`, `isIdLike`,
//! `isStructureInstance`, and `TopDownAnalyze`'s predicates on expressions). `returnsPi` and
//! `isSimpleHOFun` (whose `lambdaTelescope` advances the name generator) stay compiled. The analysis
//! (`topDownAnalyze` and the `AnalyzeM` functions it runs) follows below.

use crate::core::rt::names::name;
use lean_obj::Nat;
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::level::{Level, LevelView};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;

/// `isNonConstFun motive`.
pub fn is_non_const_fun(motive: &Expr) -> bool {
    match motive.view() {
        ExprView::Lam { body, .. } => is_non_const_fun(body),
        _ => crate::data::vocab::expr::has_loose_bvars(motive),
    }
}

/// `isType2Type motive`: its type is `Sort u → Sort v`.
pub fn is_type2_type(m: &mut MetaM<'_>, motive: &Expr) -> R<bool> {
    let ty = crate::meta::infer_type::exports::infer_type_imp(m, motive.clone())?;
    Ok(match ty.view() {
        ExprView::ForallE {
            binder_type, body, ..
        } => {
            matches!(binder_type.view(), ExprView::Sort { .. })
                && matches!(body.view(), ExprView::Sort { .. })
        }
        _ => false,
    })
}

/// `isFOLike motive`: its head is a free variable or a constant.
pub fn is_fo_like(motive: &Expr) -> bool {
    let f = crate::data::vocab::expr::get_app_fn(motive);
    matches!(f.view(), ExprView::Fvar { .. } | ExprView::Const { .. })
}

/// `isIdLike arg`: `fun x => x`.
pub fn is_id_like(arg: &Expr) -> bool {
    match arg.view() {
        ExprView::Lam { body, .. } => matches!(body.view(), ExprView::Bvar { .. }),
        _ => false,
    }
}

/// `isStructureInstance e`: a constructor application of a structure.
pub fn is_structure_instance(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
    use lean_types::lean::declaration::ConstructorValApi;
    let s = crate::meta::dec_level::exports::is_constructor_app_q(m, e.clone())?;
    Ok(match s.get() {
        Some(s) => {
            let env = m.inner().with_state(|st| {
                use lean_types::lean::core_m::StateApi as _;
                st.env().clone()
            });
            crate::env::structure::is_structure(env, s.induct().clone())
        }
        None => false,
    })
}

/// Whether `e` has a metavariable `p` accepts (`Expr.findMVar? e p |>.isSome`).
fn exists_mvar(e: &Expr, p: &dyn Fn(&lean_types::lean::expr::MVarId) -> bool) -> bool {
    if !lean_types::expr_data::ExprDataApi::has_expr_mvar(e) {
        return false;
    }
    match e.view() {
        ExprView::Proj { r#struct, .. } => exists_mvar(r#struct, p),
        ExprView::ForallE {
            binder_type, body, ..
        }
        | ExprView::Lam {
            binder_type, body, ..
        } => exists_mvar(binder_type, p) || exists_mvar(body, p),
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => exists_mvar(r#type, p) || exists_mvar(value, p) || exists_mvar(body, p),
        ExprView::App { r#fn, arg } => exists_mvar(r#fn, p) || exists_mvar(arg, p),
        ExprView::Mdata { expr, .. } => exists_mvar(expr, p),
        ExprView::Mvar { mvar_id } => p(mvar_id),
        _ => false,
    }
}

fn exists_level_mvar_in_level(
    l: &Level,
    p: &dyn Fn(&lean_types::lean::level::LevelMVarId) -> bool,
) -> bool {
    if !crate::data::vocab::level::has_mvar_ex(l.clone()) {
        return false;
    }
    match l.view() {
        LevelView::Succ { a0: a } => exists_level_mvar_in_level(a, p),
        LevelView::Max { a0: a, a1: b } | LevelView::Imax { a0: a, a1: b } => {
            exists_level_mvar_in_level(a, p) || exists_level_mvar_in_level(b, p)
        }
        LevelView::Mvar { a0: id } => p(id),
        _ => false,
    }
}

/// Whether `e` has a universe metavariable `p` accepts (`Expr.findLevelMVar? e p |>.isSome`).
fn exists_level_mvar(e: &Expr, p: &dyn Fn(&lean_types::lean::level::LevelMVarId) -> bool) -> bool {
    if !lean_types::expr_data::ExprDataApi::has_level_mvar(e) {
        return false;
    }
    match e.view() {
        ExprView::Sort { u } => exists_level_mvar_in_level(u, p),
        ExprView::Const { us, .. } => us.iter().any(|l| exists_level_mvar_in_level(l, p)),
        ExprView::ForallE {
            binder_type, body, ..
        }
        | ExprView::Lam {
            binder_type, body, ..
        } => exists_level_mvar(binder_type, p) || exists_level_mvar(body, p),
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => {
            exists_level_mvar(r#type, p)
                || exists_level_mvar(value, p)
                || exists_level_mvar(body, p)
        }
        ExprView::App { r#fn, arg } => exists_level_mvar(r#fn, p) || exists_level_mvar(arg, p),
        ExprView::Mdata { expr, .. } => exists_level_mvar(expr, p),
        ExprView::Proj { r#struct, .. } => exists_level_mvar(r#struct, p),
        _ => false,
    }
}

/// `TopDownAnalyze.hasMVarAtCurrDepth e`: a metavariable declared at the current depth.
pub fn has_mvar_at_curr_depth(m: &MetaM<'_>, e: &Expr) -> bool {
    use lean_types::lean::meta::basic::StateApi as _;
    use lean_types::lean::metavar_context::{MetavarContextApi, MetavarDeclApi};
    let mctx = m.with_state(|s| s.mctx().clone());
    let depth = mctx.depth().clone();
    exists_mvar(
        e,
        &|id| match crate::data::vocab::metavar_context::find_decl_q(&mctx, id).get() {
            Some(d) => *d.depth() == depth,
            None => false,
        },
    )
}

/// `TopDownAnalyze.hasLevelMVarAtCurrDepth e`.
pub fn has_level_mvar_at_curr_depth(m: &MetaM<'_>, e: &Expr) -> bool {
    use lean_types::lean::meta::basic::StateApi as _;
    use lean_types::lean::metavar_context::MetavarContextApi;
    let mctx = m.with_state(|s| s.mctx().clone());
    let depth = mctx.depth().clone();
    exists_level_mvar(e, &|id| {
        crate::data::vocab::metavar_context::find_level_depth_q(&mctx, id).get() == Some(&depth)
    })
}

/// `TopDownAnalyze.valUnknown e` (private).
pub fn val_unknown(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
    let e = {
        use crate::meta::basic::MetaOps;
        m.instantiate_mvars(e.clone())
    };
    Ok(has_mvar_at_curr_depth(m, &e))
}

/// `TopDownAnalyze.typeUnknown e` (private).
pub fn type_unknown(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
    let ty = crate::meta::infer_type::exports::infer_type_imp(m, e.clone())?;
    val_unknown(m, &ty)
}

/// `TopDownAnalyze.isHBinOp e`: a heterogeneous binary operator application with six arguments.
pub fn is_h_bin_op(e: &Expr) -> bool {
    if crate::data::vocab::expr::get_app_num_args(e) != Nat::small(6) {
        return false;
    }
    let f = crate::data::vocab::expr::get_app_fn(e);
    let ExprView::Const { decl_name, .. } = f.view() else {
        return false;
    };
    const OPS: [&[&str]; 13] = [
        &["HOr", "hOr"],
        &["HXor", "hXor"],
        &["HAnd", "hAnd"],
        &["HAppend", "hAppend"],
        &["HOrElse", "hOrElse"],
        &["HAndThen", "hAndThen"],
        &["HAdd", "hAdd"],
        &["HSub", "hSub"],
        &["HMul", "hMul"],
        &["HDiv", "hDiv"],
        &["HMod", "hMod"],
        &["HShiftLeft", "hShiftLeft"],
        &["HShiftRight"],
    ];
    OPS.iter().any(|op| name(op) == *decl_name)
}

/// `TopDownAnalyze.isHigherOrder type`: `∀ xs, Sort u` with at least one binder.
pub fn is_higher_order(m: &mut MetaM<'_>, ty: &Expr) -> R<bool> {
    use crate::meta::basic::MetaOps;
    m.forall_telescope_reducing(ty.clone(), false, false, |_, xs, b| {
        Ok(!xs.is_empty() && matches!(b.view(), ExprView::Sort { .. }))
    })
}

/// `TopDownAnalyze.isFunLike e`: its type has at least one binder (after reduction).
pub fn is_fun_like(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
    use crate::meta::basic::MetaOps;
    let ty = crate::meta::infer_type::exports::infer_type_imp(m, e.clone())?;
    m.forall_telescope_reducing(ty, false, false, |_, xs, _| Ok(!xs.is_empty()))
}

/// `TopDownAnalyze.isSubstLike e`: `Eq.ndrec` or `Eq.rec` with six arguments.
pub fn is_subst_like(e: &Expr) -> bool {
    crate::data::vocab::expr::is_app_of_arity(e, &name(&["Eq", "ndrec"]), Nat::small(6))
        || crate::data::vocab::expr::is_app_of_arity(e, &name(&["Eq", "rec"]), Nat::small(6))
}

/// `TopDownAnalyze.nameNotRoundtrippable.containsNum`.
fn contains_num(n: &Name) -> bool {
    use lean_types::init::prelude::NameView;
    match n.view() {
        NameView::Str { pre, .. } => contains_num(pre),
        NameView::Num { .. } => true,
        NameView::Anonymous => false,
    }
}

/// `TopDownAnalyze.nameNotRoundtrippable n`.
pub fn name_not_roundtrippable(n: &Name) -> bool {
    slean_init::core_data::init::prelude::name_has_macro_scopes(n)
        || crate::core::private_name::is_private_name(n)
        || contains_num(n)
}

/// `TopDownAnalyze.mvarName mvar`: the metavariable's user name.
pub fn mvar_name(m: &mut MetaM<'_>, mvar: &Expr) -> R<Name> {
    use lean_types::lean::metavar_context::MetavarDeclApi;
    let id = crate::data::vocab::expr::mvar_id_bang(mvar);
    let decl = crate::meta::meta_basic::exports::mvar_id_get_decl(m, id)?;
    Ok(decl.user_name().clone())
}

/// `TopDownAnalyze.containsBadMax l`: a `max`/`imax` of two levels with parameters.
pub fn contains_bad_max(l: &Level) -> bool {
    match l.view() {
        LevelView::Succ { a0: a } => contains_bad_max(a),
        LevelView::Max { a0: a, a1: b } | LevelView::Imax { a0: a, a1: b } => {
            (crate::data::vocab::level::has_param_ex(a.clone())
                && crate::data::vocab::level::has_param_ex(b.clone()))
                || contains_bad_max(a)
                || contains_bad_max(b)
        }
        _ => false,
    }
}

/// Port entries of `TopDownAnalyze`'s helpers.
pub mod entries {
    use super::*;

    /// `isNonConstFun`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.isNonConstFun", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
    pub fn is_non_const_fun(_m: &mut MetaM<'_>, motive: &Expr) -> R<bool> {
        Ok(super::is_non_const_fun(motive))
    }
    /// `isType2Type`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.isType2Type", boxed)]
    pub fn is_type2_type(m: &mut MetaM<'_>, motive: Expr) -> R<bool> {
        super::is_type2_type(m, &motive)
    }
    /// `isFOLike`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.isFOLike", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
    pub fn is_fo_like(_m: &mut MetaM<'_>, motive: &Expr) -> R<bool> {
        Ok(super::is_fo_like(motive))
    }
    /// `isIdLike`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.isIdLike", boxed)]
    pub fn is_id_like(arg: &Expr) -> bool {
        super::is_id_like(arg)
    }
    /// `isStructureInstance`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.isStructureInstance", boxed)]
    pub fn is_structure_instance(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::is_structure_instance(m, &e)
    }
    /// `TopDownAnalyze.hasMVarAtCurrDepth`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.TopDownAnalyze.hasMVarAtCurrDepth", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn has_mvar_at_curr_depth(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        Ok(super::has_mvar_at_curr_depth(m, &e))
    }
    /// `TopDownAnalyze.hasLevelMVarAtCurrDepth`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.TopDownAnalyze.hasLevelMVarAtCurrDepth", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn has_level_mvar_at_curr_depth(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        Ok(super::has_level_mvar_at_curr_depth(m, &e))
    }
    /// `TopDownAnalyze.isHBinOp`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.TopDownAnalyze.isHBinOp", boxed)]
    pub fn is_h_bin_op(e: &Expr) -> bool {
        super::is_h_bin_op(e)
    }
    /// `TopDownAnalyze.isHigherOrder`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.TopDownAnalyze.isHigherOrder", boxed)]
    pub fn is_higher_order(m: &mut MetaM<'_>, ty: Expr) -> R<bool> {
        super::is_higher_order(m, &ty)
    }
    /// `TopDownAnalyze.isFunLike`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.TopDownAnalyze.isFunLike", boxed)]
    pub fn is_fun_like(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::is_fun_like(m, &e)
    }
    /// `TopDownAnalyze.isSubstLike`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.TopDownAnalyze.isSubstLike", boxed)]
    pub fn is_subst_like(e: &Expr) -> bool {
        super::is_subst_like(e)
    }
    /// `TopDownAnalyze.nameNotRoundtrippable`.
    #[lean_obj::lean_export(
        "Lean.PrettyPrinter.Delaborator.TopDownAnalyze.nameNotRoundtrippable",
        boxed
    )]
    pub fn name_not_roundtrippable(n: &Name) -> bool {
        super::name_not_roundtrippable(n)
    }
    /// `TopDownAnalyze.mvarName`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.TopDownAnalyze.mvarName", boxed)]
    pub fn mvar_name(m: &mut MetaM<'_>, mvar: &Expr) -> R<Name> {
        super::mvar_name(m, mvar)
    }
    /// `TopDownAnalyze.containsBadMax`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.TopDownAnalyze.containsBadMax", boxed)]
    pub fn contains_bad_max(l: &Level) -> bool {
        super::contains_bad_max(l)
    }
}

// ---------------------------------------------------------------------------------------------
// The analysis (TopDownAnalyze.lean: replaceLPsWithVars, isDefEqAssigning, checkpointDefEq,
// tryUnify, inspectOutParams, isTrivialBottomUp, canBottomUp, checkKnowsType, annotateBool(At),
// analyze, analyzeAppStagedCore, topDownAnalyze). `AnalyzeM`'s reader and state are Rust values
// threaded through the functions; every Meta operation runs in Lean's order, nested actions of a
// condition included (they run before it, as `do` notation hoists them).

use crate::core::rt::views::LevelExt as _;
use crate::meta::basic::MetaOps;
use lean_obj::{LArray, Obj, Value};
use lean_types::lean::data::options::Options;
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use slean_rt::containers::tree_map::TreeMapExt;

type Annotations = TreeMap<Nat, Options>;

/// `TopDownAnalyze.Context` (its `subExpr` as `expr` and `pos`).
#[derive(Clone)]
struct ACtx {
    knows_type: bool,
    knows_level: bool,
    in_bottom_up: bool,
    parent_is_app: bool,
    expr: Expr,
    pos: Nat,
}

/// `TopDownAnalyze.State`.
struct AState {
    annotations: Annotations,
    postponed: Vec<(Expr, Expr)>,
}

fn nat_cmp(a: &Nat, b: &Nat) -> std::cmp::Ordering {
    a.cmp(b)
}

fn pow4(n: usize) -> Nat {
    let mut r = Nat::small(1);
    for _ in 0..n {
        r = r.mul(&Nat::small(4));
    }
    r
}

/// `e.getAppFn` and `e.getAppArgs`.
fn app_fn_args(e: &Expr) -> (Expr, Vec<Expr>) {
    let mut args = Vec::new();
    let mut f = e.clone();
    loop {
        let next = match f.view() {
            ExprView::App { r#fn, arg } => {
                args.push(arg.clone());
                r#fn.clone()
            }
            _ => break,
        };
        f = next;
    }
    args.reverse();
    (f, args)
}

/// `a[i]!`: the element, or `default` (after Lean's panic message) when out of range.
fn get_bang(a: &[Expr], i: usize) -> Expr {
    match a.get(i) {
        Some(e) => e.clone(),
        None => {
            let inst = crate::lean_globals::lean::expr::INST_INHABITED_EXPR
                .get()
                .clone();
            let msg =
                lean_obj::LString::new("PANIC at Array.get! Init.GetElem: index out of bounds");
            lean_types::externs::init::prelude::panic_core(&inst, msg)
        }
    }
}

fn mk_app_n(f: &Expr, args: &[Expr]) -> Expr {
    args.iter()
        .fold(f.clone(), |acc, a| Expr::app(acc, a.clone()))
}

impl ACtx {
    /// `descend child childIdx`.
    fn descend(&self, child: Expr, idx: usize) -> ACtx {
        let mut c = self.clone();
        c.pos = self.pos.mul(&Nat::small(4)).add(&Nat::small(idx));
        c.expr = child;
        c
    }
    /// `withKnowing knowsType knowsLevel`.
    fn knowing(&self, knows_type: bool, knows_level: bool) -> ACtx {
        let mut c = self.clone();
        c.knows_type = knows_type;
        c.knows_level = knows_level;
        c
    }
    /// `withNaryFn`.
    fn nary_fn(&self) -> ACtx {
        let (f, args) = app_fn_args(&self.expr);
        let mut c = self.clone();
        c.pos = self.pos.mul(&pow4(args.len()));
        c.expr = f;
        c
    }
    /// `withNaryArg argIdx`.
    fn nary_arg(&self, idx: usize) -> ACtx {
        let (_, args) = app_fn_args(&self.expr);
        let mut c = self.clone();
        c.pos = self
            .pos
            .mul(&pow4(args.len().saturating_sub(idx)))
            .add(&Nat::small(1));
        c.expr = get_bang(&args, idx);
        c
    }
}

fn analyze_opts(m: &MetaM<'_>) -> Options {
    crate::env::core_m_ops::checked_options(m.inner().ctx())
}

mod tda_opts {
    pub use crate::pp::delab_options::{
        get_pp_analyze_check_instances, get_pp_analyze_explicit_holes, get_pp_analyze_knows_type,
        get_pp_analyze_omit_max, get_pp_analyze_trust_id,
        get_pp_analyze_trust_known_fo_type2_type_ho_funs, get_pp_analyze_trust_of_nat,
        get_pp_analyze_trust_of_scientific, get_pp_analyze_trust_subst,
        get_pp_analyze_trust_subtype_mk,
    };
    pub use crate::pp::delab_options::{
        get_pp_field_notation, get_pp_field_notation_generalized, get_pp_instance_types,
        get_pp_instances, get_pp_proofs, get_pp_proofs_with_type,
    };
}

/// `replaceLPsWithVars e`: each universe parameter replaced by a fresh level metavariable.
pub fn replace_lps_with_vars(m: &mut MetaM<'_>, e: Expr) -> R<Expr> {
    use lean_types::lean::util::collect_level_params::{State as LpState, StateApi as _};
    if !e.has_level_param() {
        return Ok(e);
    }
    let st = crate::data::util::collect_level_params::collect_level_params(
        LpState::mk(
            slean_rt::containers::hash_set::HashSetExt::empty(),
            slean_rt::containers::hash_set::HashSetExt::empty(),
            LArray::new(),
        ),
        e.clone(),
    );
    let mut map: Vec<(Name, Level)> = Vec::new();
    for lp in st.params().iter() {
        let l = m.mk_fresh_level_mvar()?;
        match map.iter_mut().find(|(n, _)| n == lp) {
            Some(entry) => entry.1 = l,
            None => map.push((lp.clone(), l)),
        }
    }
    // `e.replaceLevel fun | .param n => replaceMap[n]! | l => if !l.hasParam then some l else none`
    let (names, levels): (Vec<Name>, Vec<Level>) = map.into_iter().unzip();
    let caps = vec![
        lean_obj::LArray::from_vec(names).into_obj(),
        lean_obj::LArray::from_vec(levels).into_obj(),
    ];
    let f = lean_obj::closure::Closure::from_fn_with(caps, 1, |c, args: Vec<Obj>| {
        let names = lean_obj::LArray::<Name>::cast_ref(&c[0]);
        let levels = lean_obj::LArray::<Level>::cast_ref(&c[1]);
        let l = Level::from_obj(args[0].clone());
        let r = match l.view() {
            LevelView::Param { a0: n } => match names.iter().position(|k| k == n) {
                Some(i) => levels.get(i).cloned(),
                None => Some(Level::zero()),
            },
            _ if !l.has_param() => Some(l.clone()),
            _ => None,
        };
        match r {
            Some(v) => lean_types::Option::some(v).into_obj(),
            None => lean_types::Option::<Level>::none().into_obj(),
        }
    });
    Ok(crate::data::util::replace_level::replace_level(
        f.into_obj(),
        e,
    ))
}

/// `isDefEqAssigning t s`: `isDefEq` with `assignSyntheticOpaque`.
pub fn is_def_eq_assigning(m: &mut MetaM<'_>, t: Expr, s: Expr) -> R<bool> {
    let cfg = m.config().with_assign_synthetic_opaque(true);
    crate::meta::imports::with_config(m, cfg, |m| m.is_def_eq(t, s))
}

/// `TopDownAnalyze.checkpointDefEq t s`.
pub fn checkpoint_def_eq_assigning(m: &mut MetaM<'_>, t: Expr, s: Expr) -> R<bool> {
    crate::meta::meta_basic::checkpoint_def_eq(m, false, |m| is_def_eq_assigning(m, t, s))
}

/// `tryUnify e₁ e₂`: postponed (never read again) when not defeq or failing.
fn try_unify(m: &mut MetaM<'_>, st: &mut AState, e1: Expr, e2: Expr) -> R<()> {
    let r = lean_obj::except::try_catch(
        m,
        |m| is_def_eq_assigning(m, e1.clone(), e2.clone()).map(Some),
        |_, _| Ok(None),
    )?;
    if r != Some(true) {
        st.postponed.push((e1, e2));
    }
    Ok(())
}

/// `inspectOutParams arg mvar`: unifies the out-params of `arg`'s and `mvar`'s class types.
fn inspect_out_params(m: &mut MetaM<'_>, st: &mut AState, arg: &Expr, mvar: &Expr) -> R<()> {
    let arg_type = m.infer_type(arg.clone())?;
    let mvar_type = m.infer_type(mvar.clone())?;
    let (af, args) = app_fn_args(&arg_type);
    let f_type = m.infer_type(af)?;
    let (mf, mvars) = app_fn_args(&mvar_type);
    let m_type = m.infer_type(mf)?;
    let (mut f_type, mut m_type, mut i) = (f_type, m_type, 0usize);
    loop {
        let ft = m.whnf(f_type)?;
        let mt = m.whnf(m_type)?;
        if i >= args.len() {
            return Ok(());
        }
        let (fd, fb, mb) = match (ft.view(), mt.view()) {
            (
                ExprView::ForallE {
                    binder_type: fd,
                    body: fb,
                    ..
                },
                ExprView::ForallE { body: mb, .. },
            ) => (fd.clone(), fb.clone(), mb.clone()),
            _ => return Ok(()),
        };
        if crate::data::vocab::expr2::is_out_param(&fd) {
            try_unify(m, st, get_bang(&args, i), get_bang(&mvars, i))?;
        }
        f_type = slean_leanobj::instantiate::instantiate1(&fb, &get_bang(&args, i));
        m_type = slean_leanobj::instantiate::instantiate1(&mb, &get_bang(&mvars, i));
        i += 1;
    }
}

/// `isTrivialBottomUp e`.
fn is_trivial_bottom_up(m: &MetaM<'_>, e: &Expr) -> bool {
    use lean_types::lean::expr::LiteralView;
    let opts = analyze_opts(m);
    matches!(
        e.view(),
        ExprView::Fvar { .. }
            | ExprView::Const { .. }
            | ExprView::Mvar { .. }
            | ExprView::Sort { .. }
    ) || matches!(e.view(), ExprView::Lit { a0 } if matches!(a0.view(), LiteralView::NatVal { .. } | LiteralView::StrVal { .. }))
        || (tda_opts::get_pp_analyze_trust_of_nat(&opts)
            && crate::data::vocab::expr::is_app_of_arity(
                e,
                &name(&["OfNat", "ofNat"]),
                Nat::small(3),
            ))
        || (tda_opts::get_pp_analyze_trust_of_scientific(&opts)
            && crate::data::vocab::expr::is_app_of_arity(
                e,
                &name(&["OfScientific", "ofScientific"]),
                Nat::small(5),
            ))
}

/// `forallMetaBoundedTelescope fType n`: the metavariables, their binder infos and the result type.
fn forall_meta_bounded(m: &mut MetaM<'_>, f_type: Expr, n: usize) -> R<(Vec<Expr>, Vec<u8>, Expr)> {
    use lean_types::ProdApi;
    let r = crate::meta::meta_telescope::exports::forall_meta_bounded_telescope(
        m,
        f_type,
        Nat::small(n),
        lean_types::lean::metavar_context::MetavarKind::from_repr(0),
    )?;
    let mvars: Vec<Expr> = r.fst().iter().cloned().collect();
    let rest = r.snd();
    let binfos: Vec<u8> = rest.fst().iter().map(|b| b.get() as u8).collect();
    Ok((mvars, binfos, rest.snd().clone()))
}

const BI_DEFAULT: u8 = 0;
const BI_IMPLICIT: u8 = 1;
const BI_STRICT_IMPLICIT: u8 = 2;
const BI_INST_IMPLICIT: u8 = 3;

/// `canBottomUp e mvar? fuel`: whether `e` elaborates without its expected type (heuristics).
fn can_bottom_up(
    m: &mut MetaM<'_>,
    st: &mut AState,
    e: &Expr,
    mvar: Option<&Expr>,
    fuel: usize,
) -> R<bool> {
    if fuel == 0 {
        return Ok(false);
    }
    let fuel = fuel - 1;
    if is_trivial_bottom_up(m, e) {
        return Ok(true);
    }
    let (f, args) = app_fn_args(e);
    if !matches!(f.view(), ExprView::Const { .. } | ExprView::Fvar { .. }) {
        return Ok(false);
    }
    let f_type = m.infer_type(f)?;
    let f_type = replace_lps_with_vars(m, f_type)?;
    let (mvars, binfos, result_type) = forall_meta_bounded(m, f_type, args.len())?;
    for i in 0..mvars.len() {
        if binfos.get(i).copied() == Some(BI_INST_IMPLICIT) {
            inspect_out_params(m, st, &get_bang(&args, i), &mvars[i])?;
        } else if binfos.get(i).copied() == Some(BI_DEFAULT) {
            let a = get_bang(&args, i);
            if is_trivial_bottom_up(m, &a) {
                try_unify(m, st, a, mvars[i].clone())?;
            } else if type_unknown(m, &mvars[i])?
                && can_bottom_up(m, st, &a, Some(&mvars[i]), fuel)?
            {
                try_unify(m, st, a, mvars[i].clone())?;
            }
        }
    }
    if is_h_bin_op(e)
        && (val_unknown(m, &get_bang(&mvars, 0))? || val_unknown(m, &get_bang(&mvars, 1))?)
    {
        try_unify(m, st, get_bang(&mvars, 0), get_bang(&mvars, 1))?;
    }
    if let Some(mv) = mvar {
        let ty = m.infer_type(mv.clone())?;
        try_unify(m, st, result_type.clone(), ty)?;
    }
    Ok(!val_unknown(m, &result_type)?)
}

/// `annotateBoolAt n pos`.
fn annotate_bool_at(m: &mut MetaM<'_>, st: &mut AState, n: Name, pos: &Nat) -> R<()> {
    use lean_types::lean::data::kv_map::{DataValue, DataValueApi};
    let opts = st
        .annotations
        .get(nat_cmp, pos)
        .cloned()
        .unwrap_or_else(|| {
            crate::lean_globals::lean::data::options::EMPTY
                .get()
                .clone()
        });
    let opts = crate::data::data::options::insert(opts, n.clone(), DataValue::of_bool(true));
    let cls = name(&["pp", "analyze", "annotate"]);
    let text = format!(
        "{} {}",
        crate::data::vocab::sub_expr::to_string(pos).as_str(),
        slean_init::core_data::init::data::to_string::name::name_to_string(n, true).as_str()
    );
    crate::core::rt::trace::trace(m, &cls, move || crate::core::rt::message::of_str(&text))?;
    let a = std::mem::replace(&mut st.annotations, Annotations::empty());
    st.annotations = a.insert(nat_cmp, pos.clone(), opts);
    Ok(())
}

/// `annotateBool n`.
fn annotate_bool(m: &mut MetaM<'_>, cx: &ACtx, st: &mut AState, n: &[&str]) -> R<()> {
    annotate_bool_at(m, st, name(n), &cx.pos)
}

/// `withType x`.
fn with_type(
    m: &mut MetaM<'_>,
    cx: &ACtx,
    k: impl FnOnce(&mut MetaM<'_>, &ACtx) -> R<()>,
) -> R<()> {
    let ty = m.infer_type(cx.expr.clone())?;
    k(m, &cx.descend(ty, 3))
}

/// `withBindingBody .anonymous x`: `x` on the body, under a local declaration for the binder.
fn with_binding_body(
    m: &mut MetaM<'_>,
    cx: &ACtx,
    k: impl FnOnce(&mut MetaM<'_>, &ACtx) -> R<bool>,
) -> R<bool> {
    let e = cx.expr.clone();
    let bi = lean_types::lean::expr::BinderInfo::from_repr(
        crate::data::vocab::expr::binding_info_bang(&e) as u8,
    );
    let dom = crate::data::vocab::expr::binding_domain_bang(&e);
    let body = crate::data::vocab::expr::binding_body_bang(&e);
    m.with_local_decl(Name::anonymous(), bi, dom, |m, fvar| {
        k(
            m,
            &cx.descend(slean_leanobj::instantiate::instantiate1(&body, &fvar), 1),
        )
    })
}

/// `analyze parentIsApp`.
fn analyze(m: &mut MetaM<'_>, cx: &ACtx, st: &mut AState, parent_is_app: bool) -> R<()> {
    m.check_system("Delaborator.topDownAnalyze")?;
    let cls = name(&["pp", "analyze"]);
    let text = format!("{}.{}", cx.knows_type, cx.knows_level);
    crate::core::rt::trace::trace(m, &cls, move || crate::core::rt::message::of_str(&text))?;
    let e = cx.expr.clone();
    let opts = analyze_opts(m);
    let atomic = matches!(
        e.view(),
        ExprView::Const { .. }
            | ExprView::Sort { .. }
            | ExprView::Bvar { .. }
            | ExprView::Lit { .. }
            | ExprView::Mvar { .. }
            | ExprView::Fvar { .. }
    );
    let is_proof = !atomic
        && !tda_opts::get_pp_proofs(&opts)
        && lean_obj::except::try_catch(
            m,
            |m| crate::meta::infer_type::is_proof(m, &e),
            |_, _| Ok(false),
        )?;
    if is_proof {
        if tda_opts::get_pp_proofs_with_type(&opts) {
            with_type(m, cx, |m, cx| {
                analyze(m, &cx.knowing(true, true), st, false)
            })?;
        }
        return Ok(());
    }
    let mut cx = cx.clone();
    cx.parent_is_app = parent_is_app;
    match e.view() {
        ExprView::App { .. } => analyze_app(m, &cx, st),
        ExprView::ForallE { .. } => analyze_pi(m, &cx, st),
        ExprView::Lam { .. } => analyze_lam(m, &cx, st),
        ExprView::Const { .. } => analyze_const(m, &cx, st),
        ExprView::Sort { .. } => analyze_sort(m, &cx, st),
        ExprView::Proj { .. } => analyze_proj(m, &cx, st),
        ExprView::Fvar { .. } => analyze_fvar(m, &cx, st),
        ExprView::Mdata { .. } => analyze_mdata(m, &cx, st),
        ExprView::LetE { .. } => analyze_let(m, &cx, st),
        _ => Ok(()),
    }
}

/// `analyze.analyzePi`.
fn analyze_pi(m: &mut MetaM<'_>, cx: &ACtx, st: &mut AState) -> R<()> {
    let d = crate::data::vocab::expr::binding_domain_bang(&cx.expr);
    analyze(m, &cx.descend(d, 0).knowing(true, false), st, false)?;
    with_binding_body(m, cx, |m, cx| analyze(m, cx, st, false).map(|_| false)).map(|_| ())
}

/// `analyze.analyzeLam`.
fn analyze_lam(m: &mut MetaM<'_>, cx: &ACtx, st: &mut AState) -> R<()> {
    if !cx.knows_type {
        annotate_bool(m, cx, st, &["pp", "funBinderTypes"])?;
    }
    let d = crate::data::vocab::expr::binding_domain_bang(&cx.expr);
    analyze(m, &cx.descend(d, 0).knowing(true, false), st, false)?;
    with_binding_body(m, cx, |m, cx| analyze(m, cx, st, false).map(|_| false)).map(|_| ())
}

/// `analyze.analyzeConst`.
fn analyze_const(m: &mut MetaM<'_>, cx: &ACtx, st: &mut AState) -> R<()> {
    let ExprView::Const { us, .. } = cx.expr.view() else {
        crate::compiler::unreachable_unit(
            "_private.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.0.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.analyze.analyzeConst",
            "Lean.PrettyPrinter.Delaborator.TopDownAnalyze",
            430,
            41,
        );
        return Ok(());
    };
    if !cx.knows_level && us.iter().next().is_some() {
        let omit =
            tda_opts::get_pp_analyze_omit_max(&analyze_opts(m)) && us.iter().any(contains_bad_max);
        if !omit {
            annotate_bool(m, cx, st, &["pp", "universes"])?;
        }
    }
    maybe_add_block_implicit(m, cx, st)
}

/// `analyze.analyzeSort`: nothing.
fn analyze_sort(_m: &mut MetaM<'_>, _cx: &ACtx, _st: &mut AState) -> R<()> {
    Ok(())
}

/// `analyze.analyzeProj`.
fn analyze_proj(m: &mut MetaM<'_>, cx: &ACtx, st: &mut AState) -> R<()> {
    let ExprView::Proj { r#struct, .. } = cx.expr.view() else {
        crate::compiler::unreachable_unit(
            "Lean.PrettyPrinter.Delaborator.SubExpr.withProj",
            "Lean.PrettyPrinter.Delaborator.SubExpr",
            110,
            34,
        );
        return Ok(());
    };
    let s = r#struct.clone();
    analyze(m, &cx.descend(s, 0), st, false)
}

/// `analyze.analyzeFVar`.
fn analyze_fvar(m: &mut MetaM<'_>, cx: &ACtx, st: &mut AState) -> R<()> {
    maybe_add_block_implicit(m, cx, st)
}

/// `analyze.analyzeMData`.
fn analyze_mdata(m: &mut MetaM<'_>, cx: &ACtx, st: &mut AState) -> R<()> {
    let ExprView::Mdata { expr, .. } = cx.expr.view() else {
        crate::compiler::unreachable_unit(
            "Lean.PrettyPrinter.Delaborator.SubExpr.withMDataExpr",
            "Lean.PrettyPrinter.Delaborator.SubExpr",
            114,
            33,
        );
        return Ok(());
    };
    let mut c = cx.clone();
    c.expr = expr.clone();
    analyze(m, &c, st, false)
}

/// `analyze.analyzeLet`.
fn analyze_let(m: &mut MetaM<'_>, cx: &ACtx, st: &mut AState) -> R<()> {
    let ExprView::LetE {
        r#type,
        value,
        body,
        decl_name,
        nondep,
    } = cx.expr.view()
    else {
        crate::compiler::unreachable_unit(
            "_private.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.0.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.analyze.analyzeLet",
            "Lean.PrettyPrinter.Delaborator.TopDownAnalyze",
            447,
            46,
        );
        return Ok(());
    };
    let (n, t, v, b, nondep) = (
        decl_name.clone(),
        r#type.clone(),
        value.clone(),
        body.clone(),
        nondep,
    );
    if !can_bottom_up(m, st, &v, None, 10)? {
        annotate_bool(m, cx, st, &["pp", "analysis", "letVarType"])?;
        analyze(m, &cx.descend(t.clone(), 0).knowing(true, false), st, false)?;
        analyze(m, &cx.descend(v.clone(), 1).knowing(true, true), st, false)?;
    } else {
        let mut c = cx.clone();
        c.in_bottom_up = true;
        analyze(m, &c.descend(v.clone(), 1).knowing(true, true), st, false)?;
    }
    // `withLetBody analyze`
    m.with_let_decl(n, t, v, nondep, 0, |m, fvar| {
        analyze(
            m,
            &cx.descend(slean_leanobj::instantiate::instantiate1(&b, &fvar), 2),
            st,
            false,
        )
    })
}

/// `analyze.maybeAddBlockImplicit`.
fn maybe_add_block_implicit(m: &mut MetaM<'_>, cx: &ACtx, st: &mut AState) -> R<()> {
    if !cx.parent_is_app {
        let ty = m.infer_type(cx.expr.clone())?;
        if matches!(ty.view(), ExprView::ForallE { .. })
            && (crate::data::vocab::expr::binding_info_bang(&ty) as u8) == BI_IMPLICIT
        {
            annotate_bool(m, cx, st, &["pp", "analysis", "blockImplicit"])?;
        }
    }
    Ok(())
}

/// `analyze.analyzeApp`.
fn analyze_app(m: &mut MetaM<'_>, cx: &ACtx, st: &mut AState) -> R<()> {
    let mut will_know_type = cx.knows_type;
    // `canBottomUp` runs before the condition is evaluated (a nested action)
    let bottom_up = can_bottom_up(m, st, &cx.expr, None, 10)?;
    if !cx.knows_type && !bottom_up {
        annotate_bool(m, cx, st, &["pp", "analysis", "needsType"])?;
        with_type(m, cx, |m, cx| {
            analyze(m, &cx.knowing(true, false), st, false)
        })?;
        will_know_type = true;
    } else if (!cx.knows_type || cx.in_bottom_up) && is_structure_instance(m, &cx.expr)? {
        with_type(m, cx, |m, cx| {
            annotate_bool(m, cx, st, &["pp", "structureInstanceTypes"])?;
            analyze(m, &cx.knowing(true, false), st, false)
        })?;
        will_know_type = true;
    }
    let (f, args) = app_fn_args(&cx.expr);
    analyze_app_staged(m, &cx.knowing(will_know_type, true), st, f, args)
}

/// `analyze.analyzeAppStaged f args`.
fn analyze_app_staged(
    m: &mut MetaM<'_>,
    cx: &ACtx,
    st: &mut AState,
    f: Expr,
    args: Vec<Expr>,
) -> R<()> {
    let f_type = m.infer_type(f.clone())?;
    let f_type = replace_lps_with_vars(m, f_type)?;
    let (mvars, binfos, result_type) = forall_meta_bounded(m, f_type.clone(), args.len())?;
    let rest: Vec<Expr> = args.iter().skip(mvars.len()).cloned().collect();
    let args: Vec<Expr> = args.into_iter().take(mvars.len()).collect();
    if cx.knows_type {
        let ty = m.infer_type(mk_app_n(&f, &args))?;
        try_unify(m, st, ty, result_type)?;
    }
    let opts = analyze_opts(m);
    if tda_opts::get_pp_field_notation(&opts) {
        let generalized = tda_opts::get_pp_field_notation_generalized(&analyze_opts(m));
        if let Some((_, idx)) =
            crate::pp::delab_field_notation::field_notation_candidate_q(m, &f, &args, generalized)?
        {
            if idx < args.len() {
                let c = cx.knowing(false, false);
                if !can_bottom_up(m, st, &args[idx], None, 10)? {
                    annotate_bool(m, &c, st, &["pp", "analysis", "noDot"])?;
                }
            } else {
                annotate_bool(m, cx, st, &["pp", "analysis", "noDot"])?;
            }
        }
    }
    let opts = analyze_opts(m);
    let force_regular_app = (tda_opts::get_pp_analyze_trust_subst(&opts)
        && is_subst_like(&cx.expr))
        || (tda_opts::get_pp_analyze_trust_subtype_mk(&analyze_opts(m))
            && crate::data::vocab::expr::is_app_of_arity(
                &cx.expr,
                &name(&["Subtype", "mk"]),
                Nat::small(4),
            ));
    let n = args.len();
    let app = AppCx {
        f: f.clone(),
        f_type,
        args: args.clone(),
        mvars,
        binfos,
        force_regular_app,
    };
    let mut ast = AppState {
        bottom_ups: vec![false; n],
        higher_orders: vec![false; n],
        provideds: vec![false; n],
        fun_binders: vec![false; n],
        named_args: Vec::new(),
    };
    analyze_app_staged_core(m, cx, st, &app, &mut ast)?;
    if !rest.is_empty() && !args.is_empty() {
        analyze_app_staged(m, cx, st, mk_app_n(&f, &args), rest)?;
    }
    Ok(())
}

/// `App.Context`.
struct AppCx {
    f: Expr,
    f_type: Expr,
    args: Vec<Expr>,
    mvars: Vec<Expr>,
    binfos: Vec<u8>,
    force_regular_app: bool,
}

/// `App.State`.
struct AppState {
    bottom_ups: Vec<bool>,
    higher_orders: Vec<bool>,
    provideds: Vec<bool>,
    fun_binders: Vec<bool>,
    named_args: Vec<Name>,
}

fn bi(app: &AppCx, i: usize) -> Option<u8> {
    app.binfos.get(i).copied()
}

fn set_flag(v: &mut [bool], i: usize, b: bool) {
    if let Some(x) = v.get_mut(i) {
        *x = b;
    }
}

/// `analyzeAppStagedCore`.
fn analyze_app_staged_core(
    m: &mut MetaM<'_>,
    cx: &ACtx,
    st: &mut AState,
    app: &AppCx,
    ast: &mut AppState,
) -> R<()> {
    let n = app.args.len();
    // collectBottomUps
    for with_target in [false, true] {
        for i in 0..n {
            if bi(app, i) == Some(BI_DEFAULT) {
                let mv = get_bang(&app.mvars, i);
                let target = if with_target {
                    Some(get_bang(&app.mvars, i))
                } else {
                    None
                };
                if type_unknown(m, &mv)? && can_bottom_up(m, st, &app.args[i], target.as_ref(), 10)?
                {
                    try_unify(m, st, get_bang(&app.args, i), mv)?;
                    set_flag(&mut ast.bottom_ups, i, true);
                }
            }
        }
    }
    // checkOutParams
    for i in 0..n {
        if bi(app, i) == Some(BI_INST_IMPLICIT) {
            inspect_out_params(m, st, &app.args[i], &get_bang(&app.mvars, i))?;
        }
    }
    // collectHigherOrders
    for i in 0..n {
        if !(bi(app, i) == Some(BI_IMPLICIT) || bi(app, i) == Some(BI_STRICT_IMPLICIT)) {
            continue;
        }
        let ty = m.infer_type(app.args[i].clone())?;
        if !is_higher_order(m, &ty)? {
            continue;
        }
        if tda_opts::get_pp_analyze_trust_id(&analyze_opts(m))
            && is_id_like(&get_bang(&app.args, i))
        {
            continue;
        }
        // the condition's nested actions all run before it is evaluated
        let trust = tda_opts::get_pp_analyze_trust_known_fo_type2_type_ho_funs(&analyze_opts(m));
        let vu = val_unknown(m, &get_bang(&app.mvars, i))?;
        let t2t = is_type2_type(m, &get_bang(&app.args, i))?;
        let fo = is_fo_like(&get_bang(&app.args, i));
        if trust && !vu && t2t && fo {
            continue;
        }
        try_unify(m, st, get_bang(&app.args, i), get_bang(&app.mvars, i))?;
        set_flag(&mut ast.higher_orders, i, true);
    }
    // hBinOpHeuristic
    if is_h_bin_op(&cx.expr)
        && (val_unknown(m, &get_bang(&app.mvars, 0))? || val_unknown(m, &get_bang(&app.mvars, 1))?)
    {
        try_unify(m, st, get_bang(&app.mvars, 0), get_bang(&app.mvars, 1))?;
    }
    // collectTrivialBottomUps
    for i in 0..n {
        if bi(app, i) == Some(BI_DEFAULT) {
            if val_unknown(m, &get_bang(&app.mvars, i))? && is_trivial_bottom_up(m, &app.args[i]) {
                try_unify(m, st, get_bang(&app.args, i), get_bang(&app.mvars, i))?;
                set_flag(&mut ast.bottom_ups, i, true);
            }
        }
    }
    let _ = crate::meta::meta_basic::exports::process_postponed(m, true, false)?;
    // applyFunBinderHeuristic
    for i in 0..n {
        if bi(app, i) == Some(BI_DEFAULT) {
            let mt = m.infer_type(get_bang(&app.mvars, i))?;
            let b = fun_binder_core(m, &cx.nary_arg(i), st, app, i, mt)?;
            if b {
                set_flag(&mut ast.fun_binders, i, true);
            }
        }
    }
    // analyzeFn
    if !matches!(app.f.view(), ExprView::App { .. }) {
        let ft = m.instantiate_mvars(app.f_type.clone());
        let lv = has_level_mvar_at_curr_depth(m, &ft);
        let c = cx.knowing(false, app.force_regular_app || !lv);
        analyze(m, &c.nary_fn(), st, true)?;
    }
    for i in 0..n {
        analyze_arg(m, cx, st, app, ast, i)?;
    }
    // maybeSetExplicit
    if ast.named_args.iter().any(name_not_roundtrippable) {
        annotate_bool(m, cx, st, &["pp", "explicit"])?;
        let base = app_fn_args(&app.f).1.len();
        for i in 0..n {
            if !ast.provideds.get(i).copied().unwrap_or(false) {
                annotate_bool(m, &cx.nary_arg(base + i), st, &["pp", "analysis", "hole"])?;
            }
            if bi(app, i) == Some(BI_INST_IMPLICIT)
                && tda_opts::get_pp_instance_types(&analyze_opts(m))
            {
                with_type(m, cx, |m, cx| {
                    analyze(m, &cx.knowing(true, false), st, false)
                })?;
            }
        }
    }
    Ok(())
}

/// `applyFunBinderHeuristic.core argIdx mvarType`.
fn fun_binder_core(
    m: &mut MetaM<'_>,
    cx: &ACtx,
    st: &mut AState,
    app: &AppCx,
    arg_idx: usize,
    mvar_type: Expr,
) -> R<bool> {
    let (t, b) = match (cx.expr.view(), mvar_type.view()) {
        (
            ExprView::Lam { .. },
            ExprView::ForallE {
                binder_type, body, ..
            },
        ) => (binder_type.clone(), body.clone()),
        _ => return Ok(false),
    };
    let mut annotated = false;
    for i in 0..arg_idx {
        if bi(app, i) == Some(BI_IMPLICIT) && val_unknown(m, &get_bang(&app.mvars, i))? {
            let mv = get_bang(&app.mvars, i);
            let t2 = t.clone();
            if m.with_new_mctx_depth(false, |m| checkpoint_def_eq_assigning(m, t2, mv))? {
                annotate_bool(m, cx, st, &["pp", "funBinderTypes"])?;
                try_unify(m, st, get_bang(&app.args, i), get_bang(&app.mvars, i))?;
                annotated = true;
                break;
            }
        }
    }
    let annotated_body =
        with_binding_body(m, cx, |m, cx| fun_binder_core(m, cx, st, app, arg_idx, b))?;
    Ok(annotated || annotated_body)
}

/// `analyzeAppStagedCore.analyzeArg i`.
fn analyze_arg(
    m: &mut MetaM<'_>,
    cx: &ACtx,
    st: &mut AState,
    app: &AppCx,
    ast: &mut AppState,
    i: usize,
) -> R<()> {
    let bottom_ups = ast.bottom_ups.clone();
    let higher_orders = ast.higher_orders.clone();
    let fun_binders = ast.fun_binders.clone();
    let arg = get_bang(&app.args, i);
    let arg_type = m.infer_type(arg.clone())?;
    let base = app_fn_args(&app.f).1.len();
    let mut c = cx.nary_arg(base + i);
    c.in_bottom_up = c.in_bottom_up || bottom_ups.get(i).copied().unwrap_or(false);
    let cx = &c;
    match bi(app, i) {
        Some(BI_DEFAULT) => {
            // the nested actions of the condition run before it; `checkpointDefEq` is short-circuited
            let explicit_holes = tda_opts::get_pp_analyze_explicit_holes(&analyze_opts(m));
            let vu = val_unknown(m, &get_bang(&app.mvars, i))?;
            let in_bottom_up = cx.in_bottom_up;
            let fun_like = is_fun_like(m, &arg)?;
            let hole = explicit_holes
                && !vu
                && !in_bottom_up
                && !fun_like
                && !fun_binders.get(i).copied().unwrap_or(false)
                && checkpoint_def_eq_assigning(m, get_bang(&app.mvars, i), arg.clone())?;
            if hole {
                annotate_bool(m, cx, st, &["pp", "analysis", "hole"])?;
            } else {
                set_flag(&mut ast.provideds, i, true);
            }
        }
        Some(BI_IMPLICIT) | Some(BI_STRICT_IMPLICIT) => {
            // processNaturalImplicit
            let vu = val_unknown(m, &get_bang(&app.mvars, i))?;
            if (vu || higher_orders.get(i).copied().unwrap_or(false)) && !app.force_regular_app {
                let n = mvar_name(m, &get_bang(&app.mvars, i))?;
                annotate_named_arg(m, cx, st, ast, n)?;
                set_flag(&mut ast.provideds, i, true);
            } else {
                annotate_bool(m, cx, st, &["pp", "analysis", "skip"])?;
            }
        }
        Some(BI_INST_IMPLICIT) => {
            let mut provided = true;
            if !tda_opts::get_pp_instances(&analyze_opts(m)) {
                annotate_bool(m, cx, st, &["pp", "analysis", "skip"])?;
                provided = false;
            } else if tda_opts::get_pp_analyze_check_instances(&analyze_opts(m)) {
                use crate::meta::basic::LOption as MLOption;
                let inst = lean_obj::except::try_catch(
                    m,
                    |m| crate::meta::synth_instance::try_synth_instance(m, arg_type.clone(), None),
                    |_, _| Ok(MLOption::Undef),
                )?;
                match inst {
                    MLOption::Some(inst) => {
                        if checkpoint_def_eq_assigning(m, inst, arg.clone())? {
                            annotate_bool(m, cx, st, &["pp", "analysis", "skip"])?;
                            provided = false;
                        } else {
                            let n = mvar_name(m, &get_bang(&app.mvars, i))?;
                            annotate_named_arg(m, cx, st, ast, n)?;
                        }
                    }
                    _ => {
                        let n = mvar_name(m, &get_bang(&app.mvars, i))?;
                        annotate_named_arg(m, cx, st, ast, n)?;
                    }
                }
            } else {
                annotate_bool(m, cx, st, &["pp", "analysis", "skip"])?;
                provided = false;
            }
            set_flag(&mut ast.provideds, i, provided);
        }
        _ => {}
    }
    if ast.provideds.get(i).copied().unwrap_or(false) {
        let tu = type_unknown(m, &get_bang(&app.mvars, i))?;
        analyze(m, &cx.knowing(!tu, true), st, false)?;
    }
    try_unify(m, st, get_bang(&app.mvars, i), get_bang(&app.args, i))
}

/// `annotateNamedArg n`.
fn annotate_named_arg(
    m: &mut MetaM<'_>,
    cx: &ACtx,
    st: &mut AState,
    ast: &mut AppState,
    n: Name,
) -> R<()> {
    annotate_bool(m, cx, st, &["pp", "analysis", "namedArg"])?;
    ast.named_args.push(n);
    Ok(())
}

/// `topDownAnalyze e`: the options the delaborator needs at each position to print `e` so that it
/// elaborates back (`pp.analyze`), the Meta state put back afterwards.
pub fn top_down_analyze(m: &mut MetaM<'_>, e: Expr) -> R<Annotations> {
    let s0 = m.get_state();
    let cls = name(&["pp", "analyze"]);
    let e_msg = e.clone();
    let r = crate::core::rt::trace::with_trace_node(
        m,
        &cls,
        crate::core::rt::trace::default_trace_result,
        move |_, _| Ok(crate::data::vocab::message_format::of_expr_port(e_msg)),
        |m| {
            // `withConfig Elab.Term.setElabConfig` (Lean/Elab/Config.lean)
            let cfg = m
                .config()
                .with_fo_approx(true)
                .with_ctx_approx(true)
                .with_quasi_pattern_approx(false)
                .with_const_approx(false);
            crate::meta::imports::with_config(m, cfg, |m| {
                let r = lean_obj::except::try_catch(
                    m,
                    |m| {
                        let knows_type = tda_opts::get_pp_analyze_knows_type(&analyze_opts(m));
                        let cx = ACtx {
                            knows_type,
                            knows_level: knows_type,
                            in_bottom_up: false,
                            parent_is_app: false,
                            expr: e.clone(),
                            pos: Nat::small(1),
                        };
                        let mut st = AState {
                            annotations: Annotations::empty(),
                            postponed: Vec::new(),
                        };
                        m.with_new_mctx_depth(false, |m| analyze(m, &cx, &mut st, false))?;
                        let _ = &st.postponed;
                        Ok(st.annotations)
                    },
                    |m, ex| {
                        let cls = name(&["pp", "analyze", "error"]);
                        crate::core::rt::trace::trace(m, &cls, move || {
                            lean_types::lean::message::MessageData::compose(
                                crate::core::rt::message::of_str("failed "),
                                crate::env::exception::to_message_data(ex),
                            )
                        })?;
                        Ok(Annotations::empty())
                    },
                );
                // `finally set s₀`, inside the trace node
                m.state().set(s0);
                r
            })
        },
        true,
        "",
    );
    r
}

/// Port entries of the analysis.
pub mod entries2 {
    use super::*;

    /// `TopDownAnalyze.replaceLPsWithVars`.
    #[lean_obj::lean_export(
        "Lean.PrettyPrinter.Delaborator.TopDownAnalyze.replaceLPsWithVars",
        boxed
    )]
    pub fn replace_lps_with_vars(m: &mut MetaM<'_>, e: Expr) -> R<Expr> {
        super::replace_lps_with_vars(m, e)
    }
    /// `TopDownAnalyze.isDefEqAssigning`.
    #[lean_obj::lean_export(
        "Lean.PrettyPrinter.Delaborator.TopDownAnalyze.isDefEqAssigning",
        boxed
    )]
    pub fn is_def_eq_assigning(m: &mut MetaM<'_>, t: Expr, s: Expr) -> R<bool> {
        super::is_def_eq_assigning(m, t, s)
    }
    /// `TopDownAnalyze.checkpointDefEq`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.TopDownAnalyze.checkpointDefEq", boxed)]
    pub fn checkpoint_def_eq(m: &mut MetaM<'_>, t: Expr, s: Expr) -> R<bool> {
        super::checkpoint_def_eq_assigning(m, t, s)
    }
    /// `topDownAnalyze`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.topDownAnalyze", boxed)]
    pub fn top_down_analyze(m: &mut MetaM<'_>, e: Expr) -> R<TreeMap<Nat, Options>> {
        super::top_down_analyze(m, e)
    }
}

/// `returnsPi motive` (`src/Lean/PrettyPrinter/Delaborator/TopDownAnalyze.lean`): whether the
/// motive's body under its lambdas is a function type.
#[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.returnsPi", boxed)]
pub fn returns_pi(m: &mut MetaM<'_>, motive: Expr) -> R<bool> {
    // `lambdaTelescope` = `lambdaTelescopeImp e true false true false none k`
    crate::meta::imports::lambda_telescope_imp(
        m,
        motive,
        true,
        false,
        true,
        false,
        None,
        false,
        |_, _, b| Ok(matches!(b.view(), ExprView::ForallE { .. })),
    )
}

/// Entries of the rest of TopDownAnalyze.lean's MetaM helpers (tactic-meta track, module handed
/// over by runtime on Dec 10).
pub mod entries3 {
    use super::*;

    /// `isSimpleHOFun motive`: `!(← returnsPi motive) && !(← isNonConstFun motive)`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.isSimpleHOFun", boxed)]
    pub fn is_simple_ho_fun(m: &mut MetaM<'_>, motive: Expr) -> R<bool> {
        let returns_pi = super::returns_pi(m, motive.clone())?;
        let non_const = super::is_non_const_fun(&motive);
        Ok(!returns_pi && !non_const)
    }
    /// `valUnknown e`.
    #[lean_obj::lean_export(
        "_private.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.0.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.valUnknown",
        boxed
    )]
    pub fn val_unknown(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::val_unknown(m, &e)
    }
    /// `typeUnknown e`.
    #[lean_obj::lean_export(
        "_private.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.0.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.typeUnknown",
        boxed
    )]
    pub fn type_unknown(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::type_unknown(m, &e)
    }
    /// `nameNotRoundtrippable.containsNum n`.
    #[lean_obj::lean_export(
        "_private.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.0.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.nameNotRoundtrippable.containsNum",
        boxed
    )]
    pub fn contains_num(n: &Name) -> bool {
        super::contains_num(n)
    }
}

/// Global ports of TopDownAnalyze.lean's `register_builtin_option` values (`Lean.Option Bool`
/// structures; the options' registration stays the compiled initializer's).
pub mod option_globals {
    use lean_obj::LString;
    use lean_types::Boxed;
    use lean_types::init::prelude::Name;
    use lean_types::lean::data::options::{Option as LeanOption, OptionApi as _};
    use lean_types::prelude::*;

    fn opt(parts: &[&str], def: bool) -> LeanOption<Boxed<bool>> {
        let n = parts
            .iter()
            .fold(Name::anonymous(), |n, s| Name::str(n, LString::new(s)));
        LeanOption::mk(n, Boxed::new(def))
    }

    /// `pp.analyze` (`false`).
    #[lean_obj::lean_export(
        "Lean.pp.analyze",
        module = "Lean.PrettyPrinter.Delaborator.TopDownAnalyze"
    )]
    pub fn analyze() -> LeanOption<Boxed<bool>> {
        opt(&["pp", "analyze"], false)
    }
    /// `pp.analyze.checkInstances` (`false`).
    #[lean_obj::lean_export(
        "Lean.pp.analyze.checkInstances",
        module = "Lean.PrettyPrinter.Delaborator.TopDownAnalyze"
    )]
    pub fn check_instances() -> LeanOption<Boxed<bool>> {
        opt(&["pp", "analyze", "checkInstances"], false)
    }
    /// `pp.analyze.typeAscriptions` (`true`).
    #[lean_obj::lean_export(
        "Lean.pp.analyze.typeAscriptions",
        module = "Lean.PrettyPrinter.Delaborator.TopDownAnalyze"
    )]
    pub fn type_ascriptions() -> LeanOption<Boxed<bool>> {
        opt(&["pp", "analyze", "typeAscriptions"], true)
    }
    /// `pp.analyze.trustSubst` (`false`).
    #[lean_obj::lean_export(
        "Lean.pp.analyze.trustSubst",
        module = "Lean.PrettyPrinter.Delaborator.TopDownAnalyze"
    )]
    pub fn trust_subst() -> LeanOption<Boxed<bool>> {
        opt(&["pp", "analyze", "trustSubst"], false)
    }
    /// `pp.analyze.trustOfNat` (`true`).
    #[lean_obj::lean_export(
        "Lean.pp.analyze.trustOfNat",
        module = "Lean.PrettyPrinter.Delaborator.TopDownAnalyze"
    )]
    pub fn trust_of_nat() -> LeanOption<Boxed<bool>> {
        opt(&["pp", "analyze", "trustOfNat"], true)
    }
    /// `pp.analyze.trustOfScientific` (`true`).
    #[lean_obj::lean_export(
        "Lean.pp.analyze.trustOfScientific",
        module = "Lean.PrettyPrinter.Delaborator.TopDownAnalyze"
    )]
    pub fn trust_of_scientific() -> LeanOption<Boxed<bool>> {
        opt(&["pp", "analyze", "trustOfScientific"], true)
    }
    /// `pp.analyze.trustSubtypeMk` (`true`).
    #[lean_obj::lean_export(
        "Lean.pp.analyze.trustSubtypeMk",
        module = "Lean.PrettyPrinter.Delaborator.TopDownAnalyze"
    )]
    pub fn trust_subtype_mk() -> LeanOption<Boxed<bool>> {
        opt(&["pp", "analyze", "trustSubtypeMk"], true)
    }
    /// `pp.analyze.trustId` (`true`).
    #[lean_obj::lean_export(
        "Lean.pp.analyze.trustId",
        module = "Lean.PrettyPrinter.Delaborator.TopDownAnalyze"
    )]
    pub fn trust_id() -> LeanOption<Boxed<bool>> {
        opt(&["pp", "analyze", "trustId"], true)
    }
    /// `pp.analyze.trustKnownFOType2TypeHOFuns` (`true`).
    #[lean_obj::lean_export(
        "Lean.pp.analyze.trustKnownFOType2TypeHOFuns",
        module = "Lean.PrettyPrinter.Delaborator.TopDownAnalyze"
    )]
    pub fn trust_known_fo_type2_type_ho_funs() -> LeanOption<Boxed<bool>> {
        opt(&["pp", "analyze", "trustKnownFOType2TypeHOFuns"], true)
    }
    /// `pp.analyze.omitMax` (`true`).
    #[lean_obj::lean_export(
        "Lean.pp.analyze.omitMax",
        module = "Lean.PrettyPrinter.Delaborator.TopDownAnalyze"
    )]
    pub fn omit_max() -> LeanOption<Boxed<bool>> {
        opt(&["pp", "analyze", "omitMax"], true)
    }
    /// `pp.analyze.knowsType` (`true`).
    #[lean_obj::lean_export(
        "Lean.pp.analyze.knowsType",
        module = "Lean.PrettyPrinter.Delaborator.TopDownAnalyze"
    )]
    pub fn knows_type() -> LeanOption<Boxed<bool>> {
        opt(&["pp", "analyze", "knowsType"], true)
    }
    /// `pp.analyze.explicitHoles` (`false`).
    #[lean_obj::lean_export(
        "Lean.pp.analyze.explicitHoles",
        module = "Lean.PrettyPrinter.Delaborator.TopDownAnalyze"
    )]
    pub fn explicit_holes() -> LeanOption<Boxed<bool>> {
        opt(&["pp", "analyze", "explicitHoles"], false)
    }
}
// ---------------------------------------------------------------------------------------------
// The analysis' functions at Lean's `AnalyzeM` (tactic-meta track): the Lean reader and state
// converted to the Rust `ACtx`/`AState` the functions above thread, the state written back
// whatever the outcome (a `StateRefT` cell keeps what ran before an exception).

use lean_types::lean::pretty_printer::delaborator::top_down_analyze::{
    TopDownAnalyzeContext, TopDownAnalyzeState,
};
use lean_types::monad::AnalyzeM;

lean_obj::global! {
    /// `TopDownAnalyze.analyzeFailureId : InternalExceptionId`.
    pub static ANALYZE_FAILURE_ID: lean_types::lean::internal_exception_id::InternalExceptionId =
        "l_Lean_PrettyPrinter_Delaborator_TopDownAnalyze_analyzeFailureId";
}

impl ACtx {
    fn of_lean(c: &TopDownAnalyzeContext) -> ACtx {
        use lean_types::lean::sub_expr::SubExprApi as _;
        ACtx {
            knows_type: c.knows_type(),
            knows_level: c.knows_level(),
            in_bottom_up: c.in_bottom_up(),
            parent_is_app: c.parent_is_app(),
            expr: c.sub_expr().expr().clone(),
            pos: c.sub_expr().pos().clone(),
        }
    }
}

impl AState {
    fn of_lean(s: &TopDownAnalyzeState) -> AState {
        use lean_types::ProdApi as _;
        AState {
            annotations: s.annotations().clone(),
            postponed: s
                .postponed()
                .iter()
                .map(|p| (p.fst().clone(), p.snd().clone()))
                .collect(),
        }
    }
    fn to_lean(&self) -> TopDownAnalyzeState {
        let postponed = self
            .postponed
            .iter()
            .map(|(a, b)| lean_types::Prod::new(a.clone(), b.clone()))
            .collect();
        TopDownAnalyzeState::mk(self.annotations.clone(), LArray::from_vec(postponed))
    }
}

/// A Rust analysis step at `AnalyzeM`.
fn at_analyze_m<T>(
    m: &mut AnalyzeM<'_>,
    f: impl FnOnce(&mut MetaM<'_>, &ACtx, &mut AState) -> R<T>,
) -> R<T> {
    let cx = ACtx::of_lean(m.ctx());
    let mut st = AState::of_lean(&m.with_state(|s| s.clone()));
    let r = f(m.inner_mut(), &cx, &mut st);
    m.state().set(st.to_lean());
    r
}

/// Entries for the generated exports of the `AnalyzeM` functions.
pub mod analyze_m_entries {
    use super::*;

    /// `tryUnify e₁ e₂`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.TopDownAnalyze.tryUnify", boxed)]
    pub fn try_unify(m: &mut AnalyzeM<'_>, e1: Expr, e2: Expr) -> R<()> {
        at_analyze_m(m, |m, _, st| super::try_unify(m, st, e1, e2))
    }
    /// `inspectOutParams arg mvar`.
    #[lean_obj::lean_export(
        "Lean.PrettyPrinter.Delaborator.TopDownAnalyze.inspectOutParams",
        boxed
    )]
    pub fn inspect_out_params(m: &mut AnalyzeM<'_>, arg: Expr, mvar: Expr) -> R<()> {
        at_analyze_m(m, |m, _, st| super::inspect_out_params(m, st, &arg, &mvar))
    }
    /// `isTrivialBottomUp e`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.TopDownAnalyze.isTrivialBottomUp", boxed, red_arg(x0 borrowed, x5 borrowed, void), red_arg_boxed)]
    pub fn is_trivial_bottom_up(m: &mut AnalyzeM<'_>, e: &Expr) -> R<bool> {
        Ok(super::is_trivial_bottom_up(m.inner(), e))
    }
    /// `canBottomUp e mvar? fuel`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.TopDownAnalyze.canBottomUp", boxed)]
    pub fn can_bottom_up(
        m: &mut AnalyzeM<'_>,
        e: Expr,
        mvar: lean_types::Option<Expr>,
        fuel: &Nat,
    ) -> R<bool> {
        use lean_types::prelude::*;
        let fuel = fuel.to_u64().map_or(usize::MAX, |n| n as usize);
        at_analyze_m(m, |m, _, st| {
            super::can_bottom_up(m, st, &e, mvar.get(), fuel)
        })
    }
    /// `withKnowing knowsType knowsLevel x` (its type argument erased): `x` under the reader
    /// with those two fields.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.TopDownAnalyze.withKnowing", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn with_knowing(
        m: &mut AnalyzeM<'_>,
        knows_type: bool,
        knows_level: bool,
        x: Obj,
    ) -> R<Obj> {
        let ctx = m
            .ctx()
            .clone()
            .with_knows_type(knows_type)
            .with_knows_level(knows_level);
        let mut m2 = m.rebind(&ctx);
        lean_obj::closure::Closure::from_obj(x)
            .into_call(&mut m2, vec![])
            .map_err(lean_types::lean::exception::Exception::from_obj)
    }
    /// `checkKnowsType`: throws `analyzeFailureId` unless the type is known.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.TopDownAnalyze.checkKnowsType", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
    pub fn check_knows_type(m: &mut AnalyzeM<'_>) -> R<()> {
        if !m.ctx().knows_type() {
            return Err(lean_types::lean::exception::Exception::internal(
                ANALYZE_FAILURE_ID.get().clone(),
                crate::lean_globals::lean::data::kv_map::EMPTY.get().clone(),
            ));
        }
        Ok(())
    }
    /// `annotateBoolAt n pos`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.TopDownAnalyze.annotateBoolAt", boxed)]
    pub fn annotate_bool_at(m: &mut AnalyzeM<'_>, n: Name, pos: Nat) -> R<()> {
        at_analyze_m(m, |m, _, st| super::annotate_bool_at(m, st, n, &pos))
    }
    /// `annotateBool n`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.TopDownAnalyze.annotateBool", boxed)]
    pub fn annotate_bool(m: &mut AnalyzeM<'_>, n: Name) -> R<()> {
        at_analyze_m(m, |m, cx, st| super::annotate_bool_at(m, st, n, &cx.pos))
    }
    /// `analyze parentIsApp`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.TopDownAnalyze.analyze", boxed)]
    pub fn analyze(m: &mut AnalyzeM<'_>, parent_is_app: bool) -> R<()> {
        at_analyze_m(m, |m, cx, st| super::analyze(m, cx, st, parent_is_app))
    }
    /// `analyze.analyzeApp`.
    #[lean_obj::lean_export(
        "_private.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.0.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.analyze.analyzeApp",
        boxed
    )]
    pub fn analyze_app(m: &mut AnalyzeM<'_>) -> R<()> {
        at_analyze_m(m, |m, cx, st| super::analyze_app(m, cx, st))
    }
    /// `analyze.analyzeAppStaged f args`.
    #[lean_obj::lean_export(
        "_private.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.0.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.analyze.analyzeAppStaged",
        boxed
    )]
    pub fn analyze_app_staged(m: &mut AnalyzeM<'_>, f: Expr, args: LArray<Expr>) -> R<()> {
        let args: Vec<Expr> = args.iter().cloned().collect();
        at_analyze_m(m, |m, cx, st| super::analyze_app_staged(m, cx, st, f, args))
    }
    /// `analyze.analyzeConst`.
    #[lean_obj::lean_export(
        "_private.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.0.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.analyze.analyzeConst",
        boxed
    )]
    pub fn analyze_const(m: &mut AnalyzeM<'_>) -> R<()> {
        at_analyze_m(m, |m, cx, st| super::analyze_const(m, cx, st))
    }
    /// `analyze.analyzeFVar`.
    #[lean_obj::lean_export(
        "_private.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.0.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.analyze.analyzeFVar",
        boxed
    )]
    pub fn analyze_fvar(m: &mut AnalyzeM<'_>) -> R<()> {
        at_analyze_m(m, |m, cx, st| super::analyze_fvar(m, cx, st))
    }
    /// `analyze.analyzeLam`.
    #[lean_obj::lean_export(
        "_private.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.0.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.analyze.analyzeLam",
        boxed
    )]
    pub fn analyze_lam(m: &mut AnalyzeM<'_>) -> R<()> {
        at_analyze_m(m, |m, cx, st| super::analyze_lam(m, cx, st))
    }
    /// `analyze.analyzeLet`.
    #[lean_obj::lean_export(
        "_private.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.0.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.analyze.analyzeLet",
        boxed
    )]
    pub fn analyze_let(m: &mut AnalyzeM<'_>) -> R<()> {
        at_analyze_m(m, |m, cx, st| super::analyze_let(m, cx, st))
    }
    /// `analyze.analyzeMData`.
    #[lean_obj::lean_export(
        "_private.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.0.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.analyze.analyzeMData",
        boxed
    )]
    pub fn analyze_mdata(m: &mut AnalyzeM<'_>) -> R<()> {
        at_analyze_m(m, |m, cx, st| super::analyze_mdata(m, cx, st))
    }
    /// `analyze.analyzePi`.
    #[lean_obj::lean_export(
        "_private.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.0.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.analyze.analyzePi",
        boxed
    )]
    pub fn analyze_pi(m: &mut AnalyzeM<'_>) -> R<()> {
        at_analyze_m(m, |m, cx, st| super::analyze_pi(m, cx, st))
    }
    /// `analyze.analyzeProj`.
    #[lean_obj::lean_export(
        "_private.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.0.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.analyze.analyzeProj",
        boxed
    )]
    pub fn analyze_proj(m: &mut AnalyzeM<'_>) -> R<()> {
        at_analyze_m(m, |m, cx, st| super::analyze_proj(m, cx, st))
    }
    /// `analyze.analyzeSort`.
    #[lean_obj::lean_export(
        "_private.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.0.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.analyze.analyzeSort",
        boxed,
        red_arg(void),
        red_arg_boxed
    )]
    pub fn analyze_sort(_m: &mut AnalyzeM<'_>) -> R<()> {
        // (the context isn't read: `_redArg` has none)
        Ok(())
    }
    /// `analyze.maybeAddBlockImplicit`.
    #[lean_obj::lean_export(
        "_private.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.0.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.analyze.maybeAddBlockImplicit",
        boxed
    )]
    pub fn maybe_add_block_implicit(m: &mut AnalyzeM<'_>) -> R<()> {
        at_analyze_m(m, |m, cx, st| super::maybe_add_block_implicit(m, cx, st))
    }
}

/// `instance (priority := low) : MonadReaderOf SubExpr AnalyzeM`'s `read` (`_lam_0`):
/// `Context.subExpr <$> read`.
#[lean_obj::lean_export(
    "Lean.PrettyPrinter.Delaborator.TopDownAnalyze.instMonadReaderOfSubExprAnalyzeM._lam_0",
    world,
    boxed
)]
pub fn inst_monad_reader_of_sub_expr_analyze_m_read(
    ctx: &lean_obj::Obj,
    _sref: &lean_obj::Obj,
    _mctx: &lean_obj::Obj,
    _msref: &lean_obj::Obj,
    _cctx: &lean_obj::Obj,
    _csref: &lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_obj::Value as _;
    use lean_types::lean::pretty_printer::delaborator::top_down_analyze::TopDownAnalyzeContextApi as _;
    let ctx = lean_types::lean::pretty_printer::delaborator::top_down_analyze::TopDownAnalyzeContext::cast_ref(ctx);
    lean_obj::closure::est_out(Ok(ctx.sub_expr().clone().into_obj()))
}

/// `instance (priority := low) : MonadWithReaderOf SubExpr AnalyzeM`'s `withReader f x`
/// (`_lam_0`): `fun ctx => x { ctx with subExpr := f ctx.subExpr }`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.TopDownAnalyze.instMonadWithReaderOfSubExprAnalyzeM._lam_0", erased = [0], world, boxed)]
pub fn inst_monad_with_reader_of_sub_expr_analyze_m_with_reader(
    f: lean_obj::Obj,
    x: lean_obj::Obj,
    ctx: lean_obj::Obj,
    sref: &lean_obj::Obj,
    mctx: &lean_obj::Obj,
    msref: &lean_obj::Obj,
    cctx: &lean_obj::Obj,
    csref: &lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_obj::Value as _;
    use lean_types::lean::pretty_printer::delaborator::top_down_analyze::{
        TopDownAnalyzeContext, TopDownAnalyzeContextApi as _,
    };
    let ctx = TopDownAnalyzeContext::from_obj(ctx);
    let sub_expr =
        lean_obj::closure::Closure::from_obj(f).into_apply1(ctx.sub_expr().clone().into_obj());
    let ctx = ctx.with_sub_expr(lean_types::lean::sub_expr::SubExpr::from_obj(sub_expr));
    lean_obj::closure::Closure::from_obj(x).into_apply(vec![
        ctx.into_obj(),
        sref.clone(),
        mctx.clone(),
        msref.clone(),
        cctx.clone(),
        csref.clone(),
        lean_obj::Obj::boxed(0),
    ])
}
