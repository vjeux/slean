//! `Lean.Elab.Tactic.RCases` (`Lean/Elab/Tactic/RCases.lean`): the `rcases`, `obtain` and
//! `rintro` tactics. Patterns are parsed into Lean's `RCasesPatt` objects and matched against
//! hypotheses with `cases`, `subst` and `Quot.ind`.
//!
//! Not ported (the compiled originals run): the case-tree pattern builders (`tuple₁`, `alts₁`,
//! ...) and the `ToMessageData` instance, which nothing here uses.

use crate::core::rt::views::ExprExt;
use crate::m;
use crate::meta::basic::{MetaOps, TransparencyMode};
use crate::meta::imports::MetaResult;
use crate::meta::term::TermOps;
use crate::tactic::calls;
use crate::tactic::elab::tactic::basic::{get_main_goal, replace_main_goal};
use crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax;
use crate::tactic::elab::tactic::induction::{mk_elim_app, set_motive_arg};
use crate::tactic::meta::tactic::cases::cases;
use crate::tactic::meta::tactic::clear::try_clear_many;
use crate::tactic::meta::tactic::elim_info::get_elim_info;
use crate::tactic::meta::tactic::fvar_subst;
use crate::tactic::meta::tactic::generalize::generalize;
use crate::tactic::meta::tactic::intro::{intro, intro_np, intro1};
use crate::tactic::meta::tactic::replace::replace_local_decl_def_eq;
use crate::tactic::meta::tactic::revert::revert;
use crate::tactic::meta::tactic::subst::subst_eq;
use crate::tactic::meta::tactic::util::{get_tag, throw_error};
use crate::tactic::names;
use crate::tactic::runtime::{TacticOps, TacticResult};
use crate::tactic::syntax;
use lean_obj::{LArray, LeanStatic};
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax, TSyntax};
use lean_types::lean::data::kv_map::{KVMap, KVMapApi};
use lean_types::lean::declaration::{ConstantInfoView, InductiveValApi, QuotValApi};
use lean_types::lean::elab::tactic::induction::{AltApi, ElimTargetViewApi, ResultApi};
use lean_types::lean::elab::tactic::r_cases::{RCasesPatt, RCasesPattApi, RCasesPattView};
use lean_types::lean::expr::{Expr, ExprApi, ExprView, FVarId, MVarId};
use lean_types::lean::meta::basic::{FunInfoApi, ParamInfoApi};
use lean_types::lean::meta::tactic::cases::CasesSubgoalApi;
use lean_types::lean::meta::tactic::f_var_subst::FVarSubst;
use lean_types::lean::meta::tactic::generalize::{GeneralizeArg, GeneralizeArgApi};
use lean_types::lean::meta::tactic::induction::{AltVarNames, AltVarNamesApi, InductionSubgoalApi};
use lean_types::monad::{MetaM, TacticM, TermM};
use lean_types::prelude::*;
use slean_rt::containers::TreeSetExt;

static NAME_UNDERSCORE: LeanStatic<Name> = LeanStatic::new();
static NAME_RFL: LeanStatic<Name> = LeanStatic::new();
static NAME_THIS: LeanStatic<Name> = LeanStatic::new();
static NAME_QUOT_IND: LeanStatic<Name> = LeanStatic::new();
static KIND_PAT_MED: LeanStatic<Name> = LeanStatic::new();
static KIND_PAT_LO: LeanStatic<Name> = LeanStatic::new();
static KIND_PAT_ONE: LeanStatic<Name> = LeanStatic::new();
static KIND_PAT_IGNORE: LeanStatic<Name> = LeanStatic::new();
static KIND_PAT_CLEAR: LeanStatic<Name> = LeanStatic::new();
static KIND_PAT_EXPLICIT: LeanStatic<Name> = LeanStatic::new();
static KIND_PAT_TUPLE: LeanStatic<Name> = LeanStatic::new();
static KIND_PAT_PAREN: LeanStatic<Name> = LeanStatic::new();
static KIND_RINTRO_ONE: LeanStatic<Name> = LeanStatic::new();
static KIND_RINTRO_BINDER: LeanStatic<Name> = LeanStatic::new();
static KIND_RCASES: LeanStatic<Name> = LeanStatic::new();
static KIND_OBTAIN: LeanStatic<Name> = LeanStatic::new();
static KIND_RINTRO: LeanStatic<Name> = LeanStatic::new();

fn dotted(parts: &[&str]) -> Name {
    parts.iter().fold(names::anonymous(), |n, s| {
        lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
    })
}

fn tactic_kind(parts: &[&str]) -> Name {
    let mut all = vec!["Lean", "Parser", "Tactic"];
    all.extend_from_slice(parts);
    dotted(&all)
}

/// The module's closed terms, built once at initialization.
pub fn init() {
    NAME_UNDERSCORE.set(names::simple("_"));
    NAME_RFL.set(names::simple("rfl"));
    NAME_THIS.set(names::simple("this"));
    NAME_QUOT_IND.set(dotted(&["Quot", "ind"]));
    KIND_PAT_MED.set(tactic_kind(&["rcasesPatMed"]));
    KIND_PAT_LO.set(tactic_kind(&["rcasesPatLo"]));
    KIND_PAT_ONE.set(tactic_kind(&["rcasesPat", "one"]));
    KIND_PAT_IGNORE.set(tactic_kind(&["rcasesPat", "ignore"]));
    KIND_PAT_CLEAR.set(tactic_kind(&["rcasesPat", "clear"]));
    KIND_PAT_EXPLICIT.set(tactic_kind(&["rcasesPat", "explicit"]));
    KIND_PAT_TUPLE.set(tactic_kind(&["rcasesPat", "tuple"]));
    KIND_PAT_PAREN.set(tactic_kind(&["rcasesPat", "paren"]));
    KIND_RINTRO_ONE.set(tactic_kind(&["rintroPat", "one"]));
    KIND_RINTRO_BINDER.set(tactic_kind(&["rintroPat", "binder"]));
    KIND_RCASES.set(tactic_kind(&["rcases"]));
    KIND_OBTAIN.set(tactic_kind(&["obtain"]));
    KIND_RINTRO.set(tactic_kind(&["rintro"]));
}

// ---------------------------------------------------------------------------------------------
// Monad plumbing at `TermElabM`.

/// `withRef ref x` at `TermElabM`.
fn with_ref_term<R>(t: &mut TermM<'_>, r: &Syntax, f: impl FnOnce(&mut TermM<'_>) -> R) -> R {
    use lean_types::lean::core_m::ContextApi as CoreContextApi;
    let core = t.inner().inner().ctx();
    let r = syntax::replace_ref(r, core.r#ref());
    let ctx = core.clone().with_ref(r);
    t.with_inner(|meta| meta.map_inner(|core| core.rebind(&ctx)), f)
}

/// `mvarId.withContext x` at `TermElabM`.
fn with_mvar_context_term<R>(
    t: &mut TermM<'_>,
    g: &MVarId,
    f: impl FnOnce(&mut TermM<'_>) -> MetaResult<R>,
) -> MetaResult<R> {
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    use lean_types::lean::metavar_context::MetavarDeclApi;
    let meta = t.inner_mut();
    let d = meta.get_mvar_decl(g)?;
    let ctx = meta
        .ctx()
        .clone()
        .with_lctx(d.lctx().clone())
        .with_local_instances(d.local_instances().clone());
    t.with_meta_ctx(&ctx, f)
}

/// `Term.withSynthesize k` (`postpone := .no`) at `TermElabM`.
fn with_synthesize_term<R>(
    t: &mut TermM<'_>,
    k: impl FnOnce(&mut TermM<'_>) -> MetaResult<R>,
) -> MetaResult<R> {
    let saved = t.pending_mvars();
    t.set_pending_mvars(List::nil());
    let r = k(t).and_then(|a| {
        crate::elab::synthetic_m_vars::synthesize_synthetic_mvars(
            t,
            lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::from_repr(1),
            false,
        )?;
        Ok(a)
    });
    let mut all: Vec<MVarId> = t.pending_mvars().iter().cloned().collect();
    all.extend(saved.iter().cloned());
    t.set_pending_mvars(List::from_vec(all));
    r
}

/// `Term.addTermInfo' stx (.mdata {} e)`.
fn add_term_info_mdata(t: &mut TermM<'_>, stx: &Syntax, e: &Expr) -> MetaResult<()> {
    let e = Expr::mdata(KVMap::mk(List::nil()), e.clone());
    crate::elab::term::term_elab_m::add_term_info_prime(
        t,
        stx.clone(),
        e,
        lean_types::Option::none(),
        lean_types::Option::none(),
        names::anonymous(),
        false,
        false,
    )
    .map(drop)
}

fn synthesize_no_postponing(t: &mut TermM<'_>) -> MetaResult<()> {
    crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_no_postponing(t, false).map(drop)
}

fn fvar_of(e: &Expr) -> Option<FVarId> {
    match e.view() {
        ExprView::Fvar { fvar_id } => Some(fvar_id.clone()),
        _ => None,
    }
}

// ---------------------------------------------------------------------------------------------
// `RCasesPatt` helpers.

/// `default : RCasesPatt` (`RCasesPatt.one Syntax.missing `_`).
fn default_patt() -> RCasesPatt {
    RCasesPatt::one(syntax::missing(), NAME_UNDERSCORE.get().clone())
}

/// `pat.name?`.
pub fn patt_name_q(p: &RCasesPatt) -> Option<Name> {
    match p.view() {
        RCasesPattView::One { a1, .. } => {
            if calls::name_beq(a1, NAME_UNDERSCORE.get()) || calls::name_beq(a1, NAME_RFL.get()) {
                None
            } else {
                Some(a1.clone())
            }
        }
        RCasesPattView::Paren { a1, .. } | RCasesPattView::Typed { a1, .. } => patt_name_q(a1),
        RCasesPattView::Alts { a1, .. } if a1.len() == 1 => {
            patt_name_q(a1.iter().next().expect("one alternative"))
        }
        _ => None,
    }
}

/// `pat.ref`.
pub fn patt_ref(p: &RCasesPatt) -> Syntax {
    match p.view() {
        RCasesPattView::Paren { r#ref, .. }
        | RCasesPattView::One { r#ref, .. }
        | RCasesPattView::Clear { r#ref }
        | RCasesPattView::Explicit { r#ref, .. }
        | RCasesPattView::Typed { r#ref, .. }
        | RCasesPattView::Tuple { r#ref, .. }
        | RCasesPattView::Alts { r#ref, .. } => r#ref.clone(),
        _ => unreachable!(),
    }
}

/// `pat.asTuple`.
fn as_tuple(p: &RCasesPatt) -> (bool, Vec<RCasesPatt>) {
    match p.view() {
        RCasesPattView::Paren { a1, .. } => as_tuple(a1),
        RCasesPattView::Explicit { a1, .. } => (true, as_tuple(a1).1),
        RCasesPattView::Tuple { a1, .. } => (false, a1.iter().cloned().collect()),
        _ => (false, vec![p.clone()]),
    }
}

/// `pat.asAlts`.
fn as_alts(p: &RCasesPatt) -> Vec<RCasesPatt> {
    match p.view() {
        RCasesPattView::Paren { a1, .. } => as_alts(a1),
        RCasesPattView::Alts { a1, .. } => a1.iter().cloned().collect(),
        _ => vec![p.clone()],
    }
}

/// `pat.typed? ref ty?`.
fn typed_q(r: &Syntax, p: RCasesPatt, ty: Option<TSyntax>) -> RCasesPatt {
    match ty {
        None => p,
        Some(ty) => RCasesPatt::typed(r.clone(), p, ty),
    }
}

/// `RCasesPatt.alts' ref ps`.
fn alts_prime(r: &Syntax, mut ps: Vec<RCasesPatt>) -> RCasesPatt {
    if ps.len() == 1 {
        ps.pop().expect("one pattern")
    } else {
        RCasesPatt::alts(r.clone(), List::from_vec(ps))
    }
}

/// `processConstructor ref info explicit idx ps`: one name and one pattern per field of a
/// constructor (`info[i]` tells whether the field's binder is the default one).
fn process_constructor(
    r: &Syntax,
    info: &[bool],
    explicit: bool,
    idx: usize,
    ps: Vec<RCasesPatt>,
) -> (Vec<Name>, Vec<RCasesPatt>) {
    if idx >= info.len() {
        return (Vec::new(), Vec::new());
    }
    if !explicit && !info[idx] {
        let (mut ns, mut tl) = process_constructor(r, info, explicit, idx + 1, ps);
        ns.insert(0, NAME_UNDERSCORE.get().clone());
        tl.insert(0, default_patt());
        (ns, tl)
    } else if idx + 1 < info.len() {
        let mut it = ps.into_iter();
        let p = it.next().unwrap_or_else(default_patt);
        let (mut ns, mut tl) = process_constructor(r, info, explicit, idx + 1, it.collect());
        ns.insert(
            0,
            patt_name_q(&p).unwrap_or_else(|| NAME_UNDERSCORE.get().clone()),
        );
        tl.insert(0, p);
        (ns, tl)
    } else {
        match ps.len() {
            0 => (vec![NAME_UNDERSCORE.get().clone()], vec![default_patt()]),
            1 => {
                let p = ps.into_iter().next().expect("one pattern");
                (
                    vec![patt_name_q(&p).unwrap_or_else(|| NAME_UNDERSCORE.get().clone())],
                    vec![p],
                )
            }
            _ => {
                let tuple = RCasesPatt::tuple(r.clone(), List::from_vec(ps));
                let p = if explicit {
                    RCasesPatt::explicit(r.clone(), tuple)
                } else {
                    tuple
                };
                (vec![NAME_UNDERSCORE.get().clone()], vec![p])
            }
        }
    }
}

use crate::tactic::meta::tactic::util::mk_const_with_level_params;

/// `processConstructors ref params altVarNames cs ps`: the names `cases` gets, and each
/// constructor's field patterns.
fn process_constructors(
    m: &mut MetaM<'_>,
    r: &Syntax,
    params: usize,
    mut alt_var_names: Vec<AltVarNames>,
    cs: &[Name],
    ps: Vec<RCasesPatt>,
) -> MetaResult<(Vec<AltVarNames>, Vec<(Name, Vec<RCasesPatt>)>)> {
    let Some((c, cs)) = cs.split_first() else {
        return Ok((alt_var_names, Vec::new()));
    };
    let f = mk_const_with_level_params(m, c)?;
    let fun_info =
        crate::meta::fun_info::exports::get_fun_info_ported(m, f, lean_types::Option::none())?;
    let info: Vec<bool> = fun_info
        .param_info()
        .iter()
        .map(|p| p.binder_info() == lean_types::lean::expr::BinderInfo::Default)
        .collect();
    let mut it = ps.clone().into_iter();
    let p = it.next().unwrap_or_else(default_patt);
    let t: Vec<RCasesPatt> = it.collect();
    let ((explicit, h), t) = if cs.is_empty() && !t.is_empty() {
        (
            (false, vec![RCasesPatt::alts(r.clone(), List::from_vec(ps))]),
            Vec::new(),
        )
    } else {
        (as_tuple(&p), t)
    };
    let (ns, fps) = process_constructor(&patt_ref(&p), &info, explicit, params, h);
    alt_var_names.push(AltVarNames::mk(true, List::from_vec(ns)));
    let (alt_var_names, mut rest) = process_constructors(m, r, params, alt_var_names, cs, t)?;
    rest.insert(0, (c.clone(), fps));
    Ok((alt_var_names, rest))
}

// ---------------------------------------------------------------------------------------------
// Matching.

/// The variable substitutions of the `cases` and `subst` steps of an `rcases` run, in order
/// (upstream's open lean4#15481 `SubstHistory`). An expression obtained when there were `since`
/// steps is translated into the current goal by the steps from `since` on. v4.36.0 composes the
/// steps into one `FVarSubst` with `FVarSubst.append`, whose every `insert` maps all the earlier
/// values through the new binding, so a tuple pattern with n names took Θ(n⁴) time. Applying the
/// steps in order gives the same expressions: an expression obtained after a step mentions none of
/// the variables that step eliminated (fresh variables are never reused), and `substCore`/`cases`
/// only `insert` into the substitution they are given, so each step can start from `{}`.
#[derive(Clone, Default)]
struct SubstHistory {
    steps: Vec<FVarSubst>,
}

impl SubstHistory {
    fn size(&self) -> usize {
        self.steps.len()
    }

    fn push(mut self, s: FVarSubst) -> Self {
        self.steps.push(s);
        self
    }

    /// `e`, obtained when the history had `since` steps, in the current goal: each later step
    /// applied in order (`FVarSubst.get` on a free variable, which is what `FVarSubst.apply` gives
    /// it, else `FVarSubst.apply`).
    fn apply(&self, since: usize, e: Expr) -> Expr {
        let mut e = e;
        for s in self.steps.iter().skip(since) {
            e = match fvar_of(&e) {
                Some(x) => fvar_subst::get(s, &x),
                None => fvar_subst::apply(s, &e),
            };
        }
        e
    }
}

/// A variable that `RCases.finish` clears, with the history size when it was recorded.
type PendingClear = (FVarId, usize);

/// The continuation of `rcasesCore` (`α := Array MVarId`).
type Cont<'c> = dyn FnMut(
        &mut TermM<'_>,
        MVarId,
        SubstHistory,
        Vec<PendingClear>,
        Vec<MVarId>,
    ) -> MetaResult<Vec<MVarId>>
    + 'c;

/// One subgoal of the case split (`CasesSubgoal`'s fields).
struct Subgoal {
    mvar_id: MVarId,
    fields: Vec<Expr>,
    subst: FVarSubst,
    ctor_name: Option<Name>,
}

fn not_fvar(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<FVarId> {
    match fvar_of(e) {
        Some(f) => Ok(f),
        None => {
            let msg = m!(
                "Tactic `rcases` failed: `",
                e.clone(),
                "` is not a free variable"
            );
            throw_error(m, msg)
        }
    }
}

/// `rcasesCore g fs clears e a pat cont`, with the substitutions kept per step: `e` was obtained
/// when `hist` had `since` steps.
#[allow(clippy::too_many_arguments)]
fn rcases_core(
    t: &mut TermM<'_>,
    g: MVarId,
    hist: SubstHistory,
    clears: Vec<PendingClear>,
    e: Expr,
    since: usize,
    a: Vec<MVarId>,
    pat: &RCasesPatt,
    cont: &mut Cont<'_>,
) -> MetaResult<Vec<MVarId>> {
    let e = hist.apply(since, e);
    let r = patt_ref(pat);
    with_ref_term(t, &r, |t| {
        let g2 = g.clone();
        with_mvar_context_term(t, &g2, |t| {
            rcases_core_body(t, g, hist, clears, e, a, pat, cont)
        })
    })
}

#[allow(clippy::too_many_arguments)]
fn rcases_core_body(
    t: &mut TermM<'_>,
    g: MVarId,
    hist: SubstHistory,
    mut clears: Vec<PendingClear>,
    e: Expr,
    a: Vec<MVarId>,
    pat: &RCasesPatt,
    cont: &mut Cont<'_>,
) -> MetaResult<Vec<MVarId>> {
    match pat.view() {
        RCasesPattView::One { r#ref, a1 } if calls::name_beq(a1, NAME_RFL.get()) => {
            synthesize_no_postponing(t)?;
            add_term_info_mdata(t, r#ref, &e)?;
            let h = not_fvar(t.inner_mut(), &e)?;
            let (s, g) = subst_eq(t.inner_mut(), &g, &h, fvar_subst::empty())?;
            cont(t, g, hist.push(s), clears, a)
        }
        RCasesPattView::One { r#ref, .. } => {
            if fvar_of(&e).is_some() {
                calls::add_local_var_info(t, r#ref.clone(), e.clone())?;
            }
            cont(t, g, hist, clears, a)
        }
        RCasesPattView::Clear { r#ref } => {
            add_term_info_mdata(t, r#ref, &e)?;
            if let Some(f) = fvar_of(&e) {
                clears.push((f, hist.size()));
            }
            cont(t, g, hist, clears, a)
        }
        RCasesPattView::Typed { r#ref, a1, a2 } => {
            add_term_info_mdata(t, r#ref, &e)?;
            let expected = crate::elab::term::term_elab_m::elab_type(
                t,
                Syntax::from_obj(a2.clone().into_obj()),
            )?;
            let etype = t.inner_mut().infer_type(e.clone())?;
            if !t.inner_mut().is_def_eq(etype.clone(), expected.clone())? {
                let header = lean_types::Option::some(calls::string_to_message_data(
                    "Tactic `rcases` failed: scrutinee",
                ));
                let r = crate::elab::term::term_elab_m::throw_type_mismatch_error(
                    t.inner_mut(),
                    &header,
                    expected,
                    etype,
                    e,
                    lean_types::Option::none(),
                    &lean_types::Option::none(),
                );
                return Err(r.err().expect("throwTypeMismatchError throws"));
            }
            let g = match fvar_of(&e) {
                Some(f) => replace_local_decl_def_eq(t.inner_mut(), &g, &f, expected)?,
                None => g,
            };
            let since = hist.size();
            rcases_core(t, g, hist, clears, e, since, a, a1, cont)
        }
        RCasesPattView::Paren { r#ref, a1 } => {
            add_term_info_mdata(t, r#ref, &e)?;
            let since = hist.size();
            rcases_core(t, g, hist, clears, e, since, a, a1, cont)
        }
        RCasesPattView::Alts { r#ref, a1 } if a1.len() == 1 => {
            add_term_info_mdata(t, r#ref, &e)?;
            let p = a1.iter().next().expect("one alternative").clone();
            let since = hist.size();
            rcases_core(t, g, hist, clears, e, since, a, &p, cont)
        }
        _ => rcases_split(t, g, hist, clears, e, a, pat, cont),
    }
}

/// `rcasesCore`'s last case: a case split on an inductive type or a quotient.
#[allow(clippy::too_many_arguments)]
fn rcases_split(
    t: &mut TermM<'_>,
    g: MVarId,
    hist: SubstHistory,
    clears: Vec<PendingClear>,
    e: Expr,
    a: Vec<MVarId>,
    pat: &RCasesPatt,
    cont: &mut Cont<'_>,
) -> MetaResult<Vec<MVarId>> {
    add_term_info_mdata(t, &patt_ref(pat), &e)?;
    not_fvar(t.inner_mut(), &e)?;
    synthesize_no_postponing(t)?;
    let ty = t.inner_mut().infer_type(e.clone())?;
    let ty = t
        .inner_mut()
        .with_transparency(TransparencyMode::Default, |m| m.whnf(ty))?;
    let fail_k = |m: &mut MetaM<'_>| -> MetaResult<()> {
        let msg = m!(
            "Tactic `rcases` failed: `",
            e.clone(),
            " : ",
            ty.clone(),
            "` is not an inductive datatype"
        );
        throw_error(m, msg)
    };
    // `matchConst type.getAppFn failK k` (`env.find?`).
    let head = ty.get_app_fn();
    let info = match head.view() {
        ExprView::Const { decl_name, .. } => {
            crate::env::environment::find_q(t.inner().env(), decl_name.clone(), false)
                .get()
                .cloned()
        }
        _ => None,
    };
    let Some(info) = info else {
        fail_k(t.inner_mut())?;
        unreachable!()
    };
    let (r, subgoals): (Vec<(Name, Vec<RCasesPatt>)>, Vec<Subgoal>) = match info.view() {
        ConstantInfoView::QuotInfo { val } => {
            if val.kind() != lean_types::lean::declaration::QuotKind::Type {
                fail_k(t.inner_mut())?;
            }
            let pat = as_alts(pat).into_iter().next().unwrap_or_else(default_patt);
            let (explicit, pat1) = as_tuple(&pat);
            let (xs, ps) = process_constructor(&patt_ref(&pat), &[true], explicit, 0, pat1);
            let x = xs.into_iter().next().expect("one name");
            let fvar = fvar_of(&e).expect("a free variable");
            let to_generalize = crate::meta::generalize_vars::exports::get_fvars_to_generalize(
                t.inner_mut(),
                &LArray::from_vec(vec![e.clone()]),
                lean_types::lean_std::data::tree_set::basic::TreeSet::empty(),
                false,
            )?;
            let to_generalize: Vec<FVarId> = to_generalize.iter().cloned().collect();
            let (vars, g) = revert(t.inner_mut(), &g, &to_generalize, false, false)?;
            let g2 = g.clone();
            let sub = with_mvar_context_term(t, &g2, |t| {
                let elim_info = get_elim_info(t.inner_mut(), NAME_QUOT_IND.get(), None)?;
                let tag = get_tag(t.inner_mut(), &g)?;
                let res = mk_elim_app(t, &elim_info, &[e.clone()], &tag)?;
                let elim_args = res.elim_app().get_app_args();
                use lean_types::lean::meta::tactic::elim_info::ElimInfoApi;
                let motive_pos = calls::nat_to_usize(elim_info.motive_pos());
                let motive = elim_args
                    .get(motive_pos)
                    .cloned()
                    .unwrap_or_else(calls::default_expr)
                    .mvar_id()
                    .clone();
                set_motive_arg(t.inner_mut(), &g, &motive, &[fvar.clone()], &[])?;
                calls::assign(t.inner_mut(), &g, res.elim_app().clone());
                let alt = res.alts().iter().next().cloned().expect("one alternative");
                let n = alt.name().clone();
                let (v, g) = intro(t.inner_mut(), alt.mvar_id(), x)?;
                let (vars_out, g) = intro_np(t.inner_mut(), &g, vars.len())?;
                let fs2 = vars
                    .iter()
                    .zip(vars_out.iter())
                    .fold(fvar_subst::empty(), |s, (v, w)| {
                        fvar_subst::insert(s, v.clone(), Expr::fvar(w.clone()))
                    });
                Ok((
                    vec![(n.clone(), ps)],
                    vec![Subgoal {
                        mvar_id: g,
                        fields: vec![Expr::fvar(v)],
                        subst: fs2,
                        ctor_name: Some(n),
                    }],
                ))
            })?;
            sub
        }
        ConstantInfoView::InductInfo { val } => {
            let ctors: Vec<Name> = val.ctors().iter().cloned().collect();
            let num_params = calls::nat_to_usize(val.num_params());
            let (alt_var_names, r) = process_constructors(
                t.inner_mut(),
                &patt_ref(pat),
                num_params,
                Vec::new(),
                &ctors,
                as_alts(pat),
            )?;
            let fvar = fvar_of(&e).expect("a free variable");
            let subgoals = cases(t.inner_mut(), &g, &fvar, &alt_var_names, true, None)?;
            let subgoals = subgoals
                .iter()
                .map(|s| {
                    let ind = s.to_induction_subgoal();
                    Subgoal {
                        mvar_id: ind.mvar_id().clone(),
                        fields: ind.fields().iter().cloned().collect(),
                        subst: ind.subst().clone(),
                        ctor_name: s.ctor_name().get().cloned(),
                    }
                })
                .collect();
            (r, subgoals)
        }
        _ => {
            fail_k(t.inner_mut())?;
            unreachable!()
        }
    };
    // Each subgoal continues with the first remaining pattern list of its constructor.
    let mut r = r;
    let mut a = a;
    for sg in subgoals {
        let mut rest = r.into_iter();
        let mut matched = None;
        for (tgt, ps) in rest.by_ref() {
            if sg
                .ctor_name
                .as_ref()
                .is_some_and(|c| calls::name_beq(c, &tgt))
            {
                matched = Some(ps);
                break;
            }
        }
        match matched {
            Some(ps) => {
                let hist2 = hist.clone().push(sg.subst);
                let since = hist2.size();
                let pats: Vec<(RCasesPatt, Expr, usize)> = ps
                    .into_iter()
                    .zip(sg.fields.iter().cloned())
                    .map(|(p, e)| (p, e, since))
                    .collect();
                a = rcases_continue(t, sg.mvar_id, hist2, clears.clone(), a, &pats, cont)?;
                r = rest.collect();
            }
            None => r = Vec::new(),
        }
    }
    Ok(a)
}

/// `rcasesContinue g fs clears a pats cont`: each pattern with its hypothesis and the history
/// size when the hypothesis was obtained.
fn rcases_continue(
    t: &mut TermM<'_>,
    g: MVarId,
    hist: SubstHistory,
    clears: Vec<PendingClear>,
    a: Vec<MVarId>,
    pats: &[(RCasesPatt, Expr, usize)],
    cont: &mut Cont<'_>,
) -> MetaResult<Vec<MVarId>> {
    match pats.split_first() {
        None => cont(t, g, hist, clears, a),
        Some(((pat, e, since), ps)) => {
            let mut k = |t: &mut TermM<'_>,
                         g: MVarId,
                         hist: SubstHistory,
                         clears: Vec<PendingClear>,
                         a: Vec<MVarId>| {
                rcases_continue(t, g, hist, clears, a, ps, &mut *cont)
            };
            rcases_core(t, g, hist, clears, e.clone(), *since, a, pat, &mut k)
        }
    }
}

/// `tryClearMany' goal fvarIds`: also clears the hypotheses depending on them, when possible.
fn try_clear_many_dependents(
    m: &mut MetaM<'_>,
    goal: &MVarId,
    fvar_ids: &[FVarId],
) -> MetaResult<MVarId> {
    use lean_types::lean::metavar_context::MetavarDeclApi;
    let mut to_erase: Vec<FVarId> = fvar_ids.to_vec();
    let lctx = m.get_mvar_decl(goal)?.lctx().clone();
    for d in calls::lctx_decls(&lctx) {
        if calls::find_local_decl_depends_on_any(m, &d, &to_erase)? {
            to_erase.push(calls::local_decl_fvar_id(&d));
        }
    }
    try_clear_many(m, goal, &to_erase)
}

/// `finish toTag g fs clears gs`: the deferred clears, the hover information of the named
/// targets, and the goal added to the result.
fn finish(
    to_tag: &[(Syntax, FVarId)],
    t: &mut TermM<'_>,
    g: MVarId,
    hist: SubstHistory,
    clears: Vec<PendingClear>,
    mut gs: Vec<MVarId>,
) -> MetaResult<Vec<MVarId>> {
    let cs: Vec<FVarId> = clears
        .iter()
        .filter_map(|(c, since)| fvar_of(&hist.apply(*since, Expr::fvar(c.clone()))))
        .collect();
    let g = try_clear_many_dependents(t.inner_mut(), &g, &cs)?;
    with_mvar_context_term(t, &g, |t| {
        for (stx, fvar) in to_tag {
            calls::add_local_var_info(t, stx.clone(), hist.apply(0, Expr::fvar(fvar.clone())))?;
        }
        Ok(())
    })?;
    gs.push(g);
    Ok(gs)
}

/// `RCasesPatt.parse stx`.
pub fn parse(m: &mut MetaM<'_>, stx: &Syntax) -> MetaResult<RCasesPatt> {
    let k = syntax::kind(stx);
    let is = |kind: &LeanStatic<Name>| calls::name_beq(&k, kind.get());
    if is(&KIND_PAT_MED) && syntax::num_args(stx) == 1 {
        let ps = syntax::sep_args(&syntax::arg(stx, 0))
            .iter()
            .map(|p| parse(m, p))
            .collect::<MetaResult<Vec<_>>>()?;
        return Ok(alts_prime(stx, ps));
    }
    if is(&KIND_PAT_LO) && syntax::num_args(stx) == 2 {
        let opt = syntax::arg(stx, 1);
        let pat = parse(m, &syntax::arg(stx, 0))?;
        if syntax::num_args(&opt) == 2 {
            let ty = TSyntax::from_obj(syntax::arg(&opt, 1).into_obj());
            return Ok(RCasesPatt::typed(stx.clone(), pat, ty));
        }
        return Ok(pat);
    }
    if is(&KIND_PAT_IGNORE) {
        return Ok(RCasesPatt::one(stx.clone(), NAME_UNDERSCORE.get().clone()));
    }
    if is(&KIND_PAT_ONE) {
        let h = syntax::arg(stx, 0);
        let n = syntax::get_id(&h);
        return Ok(RCasesPatt::one(h, n));
    }
    if is(&KIND_PAT_CLEAR) {
        return Ok(RCasesPatt::clear(stx.clone()));
    }
    if is(&KIND_PAT_EXPLICIT) {
        let p = parse(m, &syntax::arg(stx, 1))?;
        return Ok(RCasesPatt::explicit(stx.clone(), p));
    }
    if is(&KIND_PAT_TUPLE) {
        let ps = syntax::sep_args(&syntax::arg(stx, 1))
            .iter()
            .map(|p| parse(m, p))
            .collect::<MetaResult<Vec<_>>>()?;
        return Ok(RCasesPatt::tuple(stx.clone(), List::from_vec(ps)));
    }
    if is(&KIND_PAT_PAREN) {
        let p = parse(m, &syntax::arg(stx, 1))?;
        return Ok(RCasesPatt::paren(stx.clone(), p));
    }
    throw_unsupported_syntax()
}

/// `generalizeExceptFVar goal args`: the targets that are not plain variables generalized.
fn generalize_except_fvar(
    m: &mut MetaM<'_>,
    goal: &MVarId,
    args: &[GeneralizeArg],
) -> MetaResult<(Vec<Expr>, Vec<FVarId>, MVarId)> {
    let keep = |a: &GeneralizeArg| fvar_of(a.expr()).is_some() && a.h_name_q().get().is_none();
    let to_generalize: Vec<GeneralizeArg> = args.iter().filter(|a| !keep(a)).cloned().collect();
    let (fvar_ids_new, goal) = generalize(m, goal, &to_generalize, TransparencyMode::Instances)?;
    let mut result = Vec::new();
    let mut j = 0;
    for arg in args {
        if keep(arg) {
            result.push(arg.expr().clone());
        } else {
            let f = fvar_ids_new
                .get(j)
                .cloned()
                .unwrap_or_else(calls::default_fvar_id);
            result.push(Expr::fvar(f));
            j += 1;
        }
    }
    let rest = fvar_ids_new
        .get(j..)
        .map(<[FVarId]>::to_vec)
        .unwrap_or_default();
    Ok((result, rest, goal))
}

/// `rcases tgts pat g`: match the targets (`e` or `h : e`) against the pattern.
pub fn rcases(
    t: &mut TermM<'_>,
    tgts: &[(Option<Syntax>, Syntax)],
    pat: RCasesPatt,
    g: MVarId,
) -> MetaResult<Vec<MVarId>> {
    with_synthesize_term(t, |t| {
        let pats: Vec<RCasesPatt> = match tgts.len() {
            0 => return Ok(vec![g]),
            1 => vec![pat.clone()],
            n => {
                let info = vec![true; n];
                process_constructor(&patt_ref(&pat), &info, false, 0, as_tuple(&pat).1).1
            }
        };
        let mut pats2 = Vec::new();
        let mut args = Vec::new();
        for ((h_name, tgt), pat) in tgts.iter().zip(pats) {
            let (pat, ty) = match pat.view() {
                RCasesPattView::Typed { r#ref, a1, a2 } => {
                    let (r#ref, a1, a2) = (r#ref.clone(), a1.clone(), a2.clone());
                    with_ref_term(t, &r#ref, |t| -> MetaResult<_> {
                        let ty = crate::elab::term::term_elab_m::elab_type(
                            t,
                            Syntax::from_obj(a2.into_obj()),
                        )?;
                        let stx = crate::elab::term::term_elab_m::expr_to_syntax(t, ty.clone())
                            .map(lean_obj::retype::<_, lean_types::init::prelude::TSyntax>)?;
                        Ok((RCasesPatt::typed(r#ref.clone(), a1, stx), Some(ty)))
                    })?
                }
                _ => (pat, None),
            };
            let ty_opt = match &ty {
                Some(ty) => lean_types::Option::some(ty.clone()),
                None => lean_types::Option::none(),
            };
            let e = crate::elab::term::term_elab_m::elab_term(
                t,
                tgt.clone(),
                ty_opt.clone(),
                true,
                true,
            )?;
            let expr = crate::elab::term::term_elab_m::ensure_has_type(
                t,
                ty_opt,
                e,
                lean_types::Option::none(),
                lean_types::Option::none(),
            )?;
            let x_name = match patt_name_q(&pat) {
                Some(n) => lean_types::Option::some(n),
                None => lean_types::Option::none(),
            };
            let h_name = match h_name {
                Some(h) => lean_types::Option::some(syntax::get_id(h)),
                None => lean_types::Option::none(),
            };
            pats2.push(pat);
            args.push(GeneralizeArg::mk(expr, x_name, h_name));
        }
        let (vs, hs, g) = generalize_except_fvar(t.inner_mut(), &g, &args)?;
        let to_tag: Vec<(Syntax, FVarId)> =
            tgts.iter().filter_map(|(h, _)| h.clone()).zip(hs).collect();
        let pats: Vec<(RCasesPatt, Expr, usize)> =
            pats2.into_iter().zip(vs).map(|(p, e)| (p, e, 0)).collect();
        let mut k =
            |t: &mut TermM<'_>,
             g: MVarId,
             hist: SubstHistory,
             clears: Vec<PendingClear>,
             gs: Vec<MVarId>| { finish(&to_tag, t, g, hist, clears, gs) };
        rcases_continue(
            t,
            g,
            SubstHistory::default(),
            Vec::new(),
            Vec::new(),
            &pats,
            &mut k,
        )
    })
}

/// `obtainNone pat ty g`: `obtain pat : ty` without a value; the new goal `⊢ ty` comes first.
fn obtain_none(
    t: &mut TermM<'_>,
    pat: RCasesPatt,
    ty: &Syntax,
    g: MVarId,
) -> MetaResult<Vec<MVarId>> {
    with_synthesize_term(t, |t| {
        let ty = crate::elab::term::term_elab_m::elab_type(t, ty.clone())?;
        let g1 = calls::mk_fresh_expr_mvar(
            t.inner_mut(),
            ty.clone(),
            lean_types::lean::metavar_context::MetavarKind::Natural,
            names::anonymous(),
        )?;
        let name = patt_name_q(&pat).unwrap_or_else(names::anonymous);
        let g =
            crate::tactic::meta::tactic::assert::assert(t.inner_mut(), &g, name, ty, g1.clone())?;
        let (v, g2) = intro1(t.inner_mut(), &g)?;
        let mut k = |t: &mut TermM<'_>,
                     g: MVarId,
                     hist: SubstHistory,
                     clears: Vec<PendingClear>,
                     gs: Vec<MVarId>| { finish(&[], t, g, hist, clears, gs) };
        let gs = rcases_core(
            t,
            g2,
            SubstHistory::default(),
            Vec::new(),
            Expr::fvar(v),
            0,
            Vec::new(),
            &pat,
            &mut k,
        )?;
        let mut out = vec![g1.mvar_id().clone()];
        out.extend(gs);
        Ok(out)
    })
}

/// `rintroCore g fs clears a ref pat ty? cont`.
#[allow(clippy::too_many_arguments)]
fn rintro_core(
    t: &mut TermM<'_>,
    g: MVarId,
    hist: SubstHistory,
    clears: Vec<PendingClear>,
    a: Vec<MVarId>,
    r: &Syntax,
    pat: &Syntax,
    ty: Option<&TSyntax>,
    cont: &mut Cont<'_>,
) -> MetaResult<Vec<MVarId>> {
    let k = syntax::kind(pat);
    if calls::name_beq(&k, KIND_RINTRO_ONE.get()) && syntax::num_args(pat) == 1 {
        let p = parse(t.inner_mut(), &syntax::arg(pat, 0))?;
        let p = typed_q(r, p, ty.cloned());
        let name = patt_name_q(&p).unwrap_or_else(|| NAME_UNDERSCORE.get().clone());
        let (v, g) = with_ref_term(t, &patt_ref(&p), |t| intro(t.inner_mut(), &g, name))?;
        let since = hist.size();
        return rcases_core(t, g, hist, clears, Expr::fvar(v), since, a, &p, cont);
    }
    if calls::name_beq(&k, KIND_RINTRO_BINDER.get()) && syntax::num_args(pat) == 4 {
        let pats: Vec<Syntax> = syntax::args(&syntax::arg(pat, 1)).iter().cloned().collect();
        let opt = syntax::arg(pat, 2);
        let ty2 = if syntax::num_args(&opt) == 2 {
            Some(TSyntax::from_obj(syntax::arg(&opt, 1).into_obj()))
        } else {
            ty.cloned()
        };
        let r2 = if pats.len() == 1 {
            pat.clone()
        } else {
            syntax::missing()
        };
        return rintro_continue(t, g, hist, clears, &r2, &pats, ty2.as_ref(), a, cont);
    }
    throw_unsupported_syntax()
}

/// `rintroContinue g fs clears ref pats ty? a cont`.
#[allow(clippy::too_many_arguments)]
fn rintro_continue(
    t: &mut TermM<'_>,
    g: MVarId,
    hist: SubstHistory,
    clears: Vec<PendingClear>,
    r: &Syntax,
    pats: &[Syntax],
    ty: Option<&TSyntax>,
    a: Vec<MVarId>,
    cont: &mut Cont<'_>,
) -> MetaResult<Vec<MVarId>> {
    let g2 = g.clone();
    with_mvar_context_term(t, &g2, |t| {
        rintro_loop(t, 0, g, hist, clears, a, r, pats, ty, cont)
    })
}

/// `rintroContinue.loop i g fs clears a`.
#[allow(clippy::too_many_arguments)]
fn rintro_loop(
    t: &mut TermM<'_>,
    i: usize,
    g: MVarId,
    hist: SubstHistory,
    clears: Vec<PendingClear>,
    a: Vec<MVarId>,
    r: &Syntax,
    pats: &[Syntax],
    ty: Option<&TSyntax>,
    cont: &mut Cont<'_>,
) -> MetaResult<Vec<MVarId>> {
    if i < pats.len() {
        let mut k = |t: &mut TermM<'_>,
                     g: MVarId,
                     hist: SubstHistory,
                     clears: Vec<PendingClear>,
                     a: Vec<MVarId>| {
            rintro_loop(t, i + 1, g, hist, clears, a, r, pats, ty, &mut *cont)
        };
        rintro_core(t, g, hist, clears, a, r, &pats[i], ty, &mut k)
    } else {
        cont(t, g, hist, clears, a)
    }
}

/// `rintro pats ty? g`.
pub fn rintro(
    t: &mut TermM<'_>,
    pats: &[Syntax],
    ty: Option<&TSyntax>,
    g: MVarId,
) -> MetaResult<Vec<MVarId>> {
    with_synthesize_term(t, |t| {
        let mut k = |t: &mut TermM<'_>,
                     g: MVarId,
                     hist: SubstHistory,
                     clears: Vec<PendingClear>,
                     gs: Vec<MVarId>| { finish(&[], t, g, hist, clears, gs) };
        rintro_continue(
            t,
            g,
            SubstHistory::default(),
            Vec::new(),
            &syntax::missing(),
            pats,
            ty,
            Vec::new(),
            &mut k,
        )
    })
}

// ---------------------------------------------------------------------------------------------
// Tactics.

/// `evalRCases`: `rcases tgts,* (with pat)?`.
pub fn eval_rcases(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !syntax::is_node_of(stx, KIND_RCASES.get(), 3) {
        return throw_unsupported_syntax();
    }
    let tk = syntax::arg(stx, 0);
    let with = syntax::arg(stx, 2);
    let pat = if syntax::num_args(&with) == 2 {
        parse(t.inner_mut().inner_mut(), &syntax::arg(&with, 1))?
    } else {
        RCasesPatt::tuple(tk, List::nil())
    };
    let mut tgts = Vec::new();
    for tgt in syntax::sep_args(&syntax::arg(stx, 1)) {
        let view = crate::tactic::elab::tactic::induction::exports::mk_target_view(t, tgt)?;
        let h = view
            .h_ident_q()
            .get()
            .map(|h| Syntax::from_obj(h.clone().into_obj()));
        tgts.push((h, view.term().clone()));
    }
    let g = get_main_goal(t)?;
    t.with_mvar_context_tactic(&g, |t| {
        let gs = rcases(t.inner_mut(), &tgts, pat, g.clone())?;
        replace_main_goal(t, &List::from_vec(gs))
    })
}

/// `evalObtain`: `obtain pat? (: ty)? (:= val,+)?`.
pub fn eval_obtain(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !syntax::is_node_of(stx, KIND_OBTAIN.get(), 4) {
        return throw_unsupported_syntax();
    }
    let tk = syntax::arg(stx, 0);
    let pat = match syntax::get_optional(&syntax::arg(stx, 1)) {
        Some(p) => Some(parse(t.inner_mut().inner_mut(), &p)?),
        None => None,
    };
    let ty_opt = syntax::arg(stx, 2);
    let ty = (syntax::num_args(&ty_opt) == 2).then(|| syntax::arg(&ty_opt, 1));
    let val_opt = syntax::arg(stx, 3);
    if syntax::num_args(&val_opt) == 2 {
        let pat = pat.unwrap_or_else(|| RCasesPatt::one(tk.clone(), NAME_UNDERSCORE.get().clone()));
        let pat = typed_q(&tk, pat, ty.map(|s| TSyntax::from_obj(s.into_obj())));
        let tgts: Vec<(Option<Syntax>, Syntax)> = syntax::sep_args(&syntax::arg(&val_opt, 1))
            .into_iter()
            .map(|v| (None, v))
            .collect();
        let g = get_main_goal(t)?;
        t.with_mvar_context_tactic(&g, |t| {
            let gs = rcases(t.inner_mut(), &tgts, pat, g.clone())?;
            replace_main_goal(t, &List::from_vec(gs))
        })
    } else if let Some(ty) = ty {
        let pat = pat.unwrap_or_else(|| RCasesPatt::one(tk.clone(), NAME_THIS.get().clone()));
        let g = get_main_goal(t)?;
        t.with_mvar_context_tactic(&g, |t| {
            let gs = obtain_none(t.inner_mut(), pat, &ty, g.clone())?;
            replace_main_goal(t, &List::from_vec(gs))
        })
    } else {
        let msg = calls::string_to_message_data(
            "`obtain` requires either an expected type or a value.\nusage: `obtain ⟨patt⟩? : type (:= val)?` or `obtain ⟨patt⟩? (: type)? := val`",
        );
        throw_error(t.inner_mut().inner_mut(), msg)
    }
}

/// `evalRIntro`: `rintro pats* (: ty)?`.
pub fn eval_rintro(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !syntax::is_node_of(stx, KIND_RINTRO.get(), 3) {
        return throw_unsupported_syntax();
    }
    let pats: Vec<Syntax> = syntax::args(&syntax::arg(stx, 1)).iter().cloned().collect();
    let ty_opt = syntax::arg(stx, 2);
    let ty = (syntax::num_args(&ty_opt) == 2)
        .then(|| TSyntax::from_obj(syntax::arg(&ty_opt, 1).into_obj()));
    let g = get_main_goal(t)?;
    t.with_mvar_context_tactic(&g, |t| {
        let gs = rintro(t.inner_mut(), &pats, ty.as_ref(), g.clone())?;
        replace_main_goal(t, &List::from_vec(gs))
    })
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
/// `expandRIntroPat pat acc ty?`: a `rintroPat` as `rcasesPat`s (`(p : ty)` with a type), pushed
/// onto `acc`.
pub fn expand_rintro_pat(pat: &Syntax, acc: &mut Vec<Syntax>, ty: Option<&Syntax>) {
    use lean_types::init::prelude::{SourceInfo, SyntaxApi};
    if syntax::is_node_of(pat, KIND_RINTRO_ONE.get(), 1) {
        let p = syntax::arg(pat, 0);
        match ty {
            Some(ty) => {
                // `Unhygienic.run <| withRef p `(rcasesPat| ($p:rcasesPat : $ty))`
                let info: SourceInfo =
                    slean_init::core_data::init::prelude::source_info_from_ref(&p, false);
                let node = |k: &Name, args: Vec<Syntax>| {
                    Syntax::node(info.clone(), k.clone(), LArray::from_vec(args))
                };
                let atom = |s: &str| Syntax::atom(info.clone(), lean_obj::LString::new(s));
                let med = node(KIND_PAT_MED.get(), vec![node(syntax::null_kind(), vec![p])]);
                let lo = node(
                    KIND_PAT_LO.get(),
                    vec![med, node(syntax::null_kind(), vec![atom(":"), ty.clone()])],
                );
                acc.push(node(KIND_PAT_PAREN.get(), vec![atom("("), lo, atom(")")]));
            }
            None => acc.push(p),
        }
    } else if syntax::is_node_of(pat, KIND_RINTRO_BINDER.get(), 4) {
        let pats: Vec<Syntax> = syntax::args(&syntax::arg(pat, 1)).iter().cloned().collect();
        let opt = syntax::arg(pat, 2);
        let ty2 = (syntax::num_args(&opt) == 2).then(|| syntax::arg(&opt, 1));
        expand_rintro_pats(&pats, acc, ty2.as_ref().or(ty));
    }
}

/// `expandRIntroPats pats acc ty?`.
pub fn expand_rintro_pats(pats: &[Syntax], acc: &mut Vec<Syntax>, ty: Option<&Syntax>) {
    for p in pats {
        expand_rintro_pat(p, acc, ty);
    }
}

pub mod exports {
    use super::*;

    fn to_stx(s: &lean_types::init::prelude::TSyntax) -> Syntax {
        Syntax::from_obj(s.clone().into_obj())
    }

    fn to_tstx(s: Syntax) -> lean_types::init::prelude::TSyntax {
        lean_types::init::prelude::TSyntax::from_obj(s.into_obj())
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.RCases.0.Lean.Elab.Tactic.RCases.expandRIntroPat"
    )]
    pub fn expand_rintro_pat(
        pat: lean_types::init::prelude::TSyntax,
        acc: LArray<lean_types::init::prelude::TSyntax>,
        ty: lean_types::Option<lean_types::init::prelude::TSyntax>,
    ) -> LArray<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        let mut v: Vec<Syntax> = acc.iter().map(to_stx).collect();
        let ty = ty.get().map(to_stx);
        super::expand_rintro_pat(&to_stx(&pat), &mut v, ty.as_ref());
        LArray::from_vec(v.into_iter().map(to_tstx).collect())
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.RCases.expandRIntroPats", boxed)]
    pub fn expand_rintro_pats(
        pats: &LArray<lean_types::init::prelude::TSyntax>,
        acc: LArray<lean_types::init::prelude::TSyntax>,
        ty: lean_types::Option<lean_types::init::prelude::TSyntax>,
    ) -> LArray<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        let ps: Vec<Syntax> = pats.iter().map(to_stx).collect();
        let mut v: Vec<Syntax> = acc.iter().map(to_stx).collect();
        let ty = ty.get().map(to_stx);
        super::expand_rintro_pats(&ps, &mut v, ty.as_ref());
        LArray::from_vec(v.into_iter().map(to_tstx).collect())
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.rcases",
        decl = "_private.Lean.Elab.Tactic.RCases.0.Lean.Elab.Tactic.RCases.evalRCases",
        lean_src = "Lean/Elab/Tactic/RCases.lean:521"
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.RCases.0.Lean.Elab.Tactic.RCases.evalRCases",
        boxed
    )]
    pub fn eval_rcases(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_rcases(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.obtain",
        decl = "_private.Lean.Elab.Tactic.RCases.0.Lean.Elab.Tactic.RCases.evalObtain",
        lean_src = "Lean/Elab/Tactic/RCases.lean:534"
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.RCases.0.Lean.Elab.Tactic.RCases.evalObtain",
        boxed
    )]
    pub fn eval_obtain(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_obtain(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.rintro",
        decl = "_private.Lean.Elab.Tactic.RCases.0.Lean.Elab.Tactic.RCases.evalRIntro",
        lean_src = "Lean/Elab/Tactic/RCases.lean:554"
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.RCases.0.Lean.Elab.Tactic.RCases.evalRIntro",
        boxed
    )]
    pub fn eval_rintro(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_rintro(t, &stx)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.RCases.rcases", boxed)]
    pub fn rcases(
        t: &mut TermM<'_>,
        tgts: LArray<lean_types::Prod<lean_types::Option<TSyntax>, Syntax>>,
        pat: RCasesPatt,
        g: MVarId,
    ) -> MetaResult<List<MVarId>> {
        crate::tactic::init_ports();
        let tgts: Vec<(Option<Syntax>, Syntax)> = tgts
            .iter()
            .map(|p| {
                let h = p
                    .fst()
                    .get()
                    .map(|h| Syntax::from_obj(h.clone().into_obj()));
                (h, p.snd().clone())
            })
            .collect();
        super::rcases(t, &tgts, pat, g).map(List::from_vec)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.RCases.rintro", boxed)]
    pub fn rintro(
        t: &mut TermM<'_>,
        pats: lean_obj::Obj,
        ty: lean_types::Option<TSyntax>,
        g: MVarId,
    ) -> MetaResult<List<MVarId>> {
        crate::tactic::init_ports();
        use lean_obj::Value;
        let pats = LArray::<TSyntax>::from_obj(pats);
        let pats: Vec<Syntax> = pats
            .iter()
            .map(|p| Syntax::from_obj(p.clone().into_obj()))
            .collect();
        super::rintro(t, &pats, ty.get(), g).map(List::from_vec)
    }
}

/// `Coe (TSyntax `rcasesPat) (TSyntax `rintroPat)`: `(rintroPat| $p:rcasesPat)`.
pub fn rcases_pat_to_rintro_pat(p: &Syntax) -> Syntax {
    use lean_types::init::prelude::{SourceInfo, SourceInfoApi, SyntaxApi};
    Syntax::node(
        SourceInfo::none(),
        KIND_RINTRO_ONE.get().clone(),
        LArray::from_vec(vec![p.clone()]),
    )
}

/// `withRef ref x` at `TermElabM` (for other modules).
pub fn with_ref_term_pub<R>(
    t: &mut TermM<'_>,
    r: &Syntax,
    f: impl FnOnce(&mut TermM<'_>) -> R,
) -> R {
    with_ref_term(t, r, f)
}

fn node1(kind: &LeanStatic<Name>, args: Vec<Syntax>) -> Syntax {
    use lean_types::init::prelude::{SourceInfo, SourceInfoApi, SyntaxApi};
    Syntax::node(
        SourceInfo::none(),
        kind.get().clone(),
        LArray::from_vec(args),
    )
}

fn null_node(args: Vec<Syntax>) -> Syntax {
    use lean_types::init::prelude::{SourceInfo, SourceInfoApi, SyntaxApi};
    Syntax::node(
        SourceInfo::none(),
        crate::tactic::syntax::null_kind().clone(),
        LArray::from_vec(args),
    )
}

/// `Coe Ident (TSyntax `rcasesPat)`: `Unhygienic.run `(rcasesPat| $stx:ident)`.
pub fn ident_to_rcases_pat(stx: &Syntax) -> Syntax {
    node1(&KIND_PAT_ONE, vec![stx.clone()])
}

/// `Coe (TSyntax `rcasesPat) (TSyntax ``rcasesPatMed)`: `(rcasesPatMed| $stx:rcasesPat)`.
pub fn rcases_pat_to_med(stx: &Syntax) -> Syntax {
    node1(&KIND_PAT_MED, vec![null_node(vec![stx.clone()])])
}

/// `Coe (TSyntax ``rcasesPatMed) (TSyntax ``rcasesPatLo)`: `(rcasesPatLo| $stx:rcasesPatMed)`.
pub fn rcases_pat_med_to_lo(stx: &Syntax) -> Syntax {
    node1(&KIND_PAT_LO, vec![stx.clone(), null_node(vec![])])
}

lean_obj::import! {
    // The `coe` lambdas of the four `Coe` instances (ported in `coe_exports`).
    pub pap fn coe_ident_pap() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_RCases_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0" / 1;
    pub pap fn coe_med_pap() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1NilMkStr4__lean___lam__0" / 1;
    pub pap fn coe_lo_pap() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil__lean___lam__0" / 1;
    pub pap fn coe_rintro_pap() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_RCases_instCoeTSyntaxConsSyntaxNodeKindMkStr1Nil__lean___lam__0" / 1;
}

/// The four `Coe` instances (each its `coe` lambda; `Coe` has one field).
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.RCases.instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil_lean",
    module = "Lean.Elab.Tactic.RCases"
)]
pub fn inst_coe_ident() -> lean_obj::Obj {
    use lean_obj::Value;
    coe_ident_pap().into_obj()
}
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.RCases.instCoeTSyntaxConsSyntaxNodeKindMkStr1NilMkStr4_lean",
    module = "Lean.Elab.Tactic.RCases"
)]
pub fn inst_coe_med() -> lean_obj::Obj {
    use lean_obj::Value;
    coe_med_pap().into_obj()
}
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.RCases.instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil_lean",
    module = "Lean.Elab.Tactic.RCases"
)]
pub fn inst_coe_lo() -> lean_obj::Obj {
    use lean_obj::Value;
    coe_lo_pap().into_obj()
}
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.RCases.instCoeTSyntaxConsSyntaxNodeKindMkStr1Nil_lean",
    module = "Lean.Elab.Tactic.RCases"
)]
pub fn inst_coe_rintro() -> lean_obj::Obj {
    use lean_obj::Value;
    coe_rintro_pap().into_obj()
}

/// The `coe` lambdas' entry points.
pub mod coe_exports {
    use super::*;

    fn conv(stx: lean_obj::Obj, f: fn(&Syntax) -> Syntax) -> lean_obj::Obj {
        crate::tactic::init_ports();
        f(&Syntax::from_obj(stx)).into_obj()
    }

    #[lean_obj::lean_export(
        "Lean.Elab.Tactic.RCases.instCoeIdentTSyntaxConsSyntaxNodeKindMkStr1Nil_lean._lam_0"
    )]
    pub fn coe_ident(stx: lean_obj::Obj) -> lean_obj::Obj {
        conv(stx, ident_to_rcases_pat)
    }
    #[lean_obj::lean_export(
        "Lean.Elab.Tactic.RCases.instCoeTSyntaxConsSyntaxNodeKindMkStr1NilMkStr4_lean._lam_0"
    )]
    pub fn coe_med(stx: lean_obj::Obj) -> lean_obj::Obj {
        conv(stx, rcases_pat_to_med)
    }
    #[lean_obj::lean_export(
        "Lean.Elab.Tactic.RCases.instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil_lean._lam_0"
    )]
    pub fn coe_lo(stx: lean_obj::Obj) -> lean_obj::Obj {
        conv(stx, rcases_pat_med_to_lo)
    }
    #[lean_obj::lean_export(
        "Lean.Elab.Tactic.RCases.instCoeTSyntaxConsSyntaxNodeKindMkStr1Nil_lean._lam_0"
    )]
    pub fn coe_rintro(stx: lean_obj::Obj) -> lean_obj::Obj {
        conv(stx, rcases_pat_to_rintro_pat)
    }
}
