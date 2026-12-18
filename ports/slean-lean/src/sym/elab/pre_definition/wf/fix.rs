//! Port of the `MetaM`-level parts of Lean v4.37.0's `src/Lean/Elab/PreDefinition/WF/Fix.lean`
//! (Copyright (c) 2021 Microsoft Corporation, Apache 2.0): the rewriting of recursive calls into
//! applications of the `WellFounded.fix` functional with fresh decreasing-proof goals
//! (`replaceRecApps`), the merging of subsumed goals (`assignSubsumed`), their grouping by
//! function (`groupGoalsByFunction`) and `isNatLtWF`. `mkFix`, the `casesOn` refinements and
//! the decreasing tactics (`TermElabM`/`TacticM` drivers over quotations) stay Lean's.

use crate::core::rt::message::{indent_expr, of_expr, of_str};
use crate::core::rt::trace::trace;
use crate::meta::basic::MetaOps;
use crate::sym::elab::pre_definition::structural::b_rec_on::{
    get_app, lambda_bounded_telescope, mk_app_n, mk_forall_fvars, mk_lambda_fvars, with_ref,
};
use crate::sym::elab::pre_definition::util::{NatExt, Res, c, get_bang, throw};
use crate::sym::expr_match::safe::{app_of, spine};
use lean_obj::{LArray, Nat, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView, FVarId, MVarId};
use lean_types::lean::meta::r#match::matcher_app::basic::MatcherAppApi;
use lean_types::monad::{MetaM, TermM};
use lean_types::prelude::*;
use std::collections::HashMap;

crate::name! {
    ELAB_DEFINITION_WF = "Elab.definition.wf",
    INV_IMAGE = "invImage",
    NAT = "Nat",
    NAT_LT_WF_REL = "Nat.lt_wfRel",
    DEBUG_REPLACE_REC_APPS = "debug.definition.wf.replaceRecApps",
}

fn cls() -> &'static Name {
    ELAB_DEFINITION_WF.get()
}

fn eqv(a: &Expr, b: &Expr) -> bool {
    slean_leanobj::expr_eq::expr_eqv(a, b)
}

fn name_eq(a: &Name, b: &Name) -> bool {
    lean_types::externs::init::prelude::name_beq(a, b)
}

/// `mkDecreasingProof decreasingProp`: a synthetic opaque goal for the recursive call, its type
/// annotated with the current reference (`mkRecAppWithSyntax`), its context cleaned up.
fn mk_decreasing_proof(m: &mut MetaM<'_>, decreasing_prop: Expr) -> Res<Expr> {
    use lean_types::lean::core_m::ContextApi;
    let r = m.inner().ctx().r#ref().clone();
    let ty = crate::elab::rec_app_syntax::mk_rec_app_with_syntax(decreasing_prop, r);
    let mvar = crate::meta::imports::mk_fresh_expr_mvar(
        m,
        Some(ty),
        lean_types::lean::metavar_context::MetavarKind::SyntheticOpaque,
        Name::anonymous(),
    )?;
    let id = crate::data::vocab::expr::mvar_id_bang(&mvar);
    crate::tactic::meta::tactic::cleanup::exports::cleanup(
        m,
        id,
        LArray::from_vec(Vec::new()),
        true,
    )?;
    Ok(mvar)
}

/// `getLCtxId`: the last declaration of the local context.
pub fn get_lctx_id(m: &mut MetaM<'_>) -> Res<FVarId> {
    let lctx = m.lctx().clone();
    if crate::data::vocab::local_context::is_empty(&lctx) {
        return throw(m, of_str("unexpected empty local context"));
    }
    let size = crate::data::vocab::local_context::lctx_size(&lctx);
    let i = size.sub(&Nat::small(1));
    match crate::data::vocab::local_context::get_at_q(&lctx, &i).get() {
        Some(d) => Ok(crate::data::vocab::local_context::fvar_id(d)),
        None => {
            crate::sym::sym_m::lean_panic(
                "PANIC at Option.get! Init.Data.Option.BasicAux:22:14: value is none",
            );
            Ok(crate::data::vocab::local_context::fvar_id(
                crate::lean_globals::lean::local_context::INST_INHABITED_LOCAL_DECL
                    .get()
                    .default(),
            ))
        }
    }
}

/// The `ExprMap` key: structural equality and `Expr.hash`.
struct Key(Expr);

impl PartialEq for Key {
    fn eq(&self, o: &Self) -> bool {
        eqv(&self.0, &o.0)
    }
}
impl Eq for Key {}
impl std::hash::Hash for Key {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        h.write_u64(crate::data::vocab::expr::hash(&self.0));
    }
}

struct Rec<'n> {
    rec_fn_name: &'n Name,
    fixed_prefix_size: usize,
    has_const: HashMap<usize, (Expr, bool)>,
    cache: HashMap<Key, (Expr, FVarId)>,
    debug: bool,
}

impl Rec<'_> {
    /// `containsRecFn e` (`HasConstCache #[recFnName]`).
    fn contains(&mut self, e: &Expr) -> bool {
        let key = e.as_obj().addr();
        if let Some((_, r)) = self.has_const.get(&key) {
            return *r;
        }
        let r = match e.view() {
            ExprView::Const { decl_name, .. } => return name_eq(decl_name, self.rec_fn_name),
            ExprView::App { r#fn, arg } => {
                let (f, a) = (r#fn.clone(), arg.clone());
                self.contains(&f) || self.contains(&a)
            }
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => {
                let (t, b) = (binder_type.clone(), body.clone());
                self.contains(&t) || self.contains(&b)
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                let (t, v, b) = (r#type.clone(), value.clone(), body.clone());
                self.contains(&t) || self.contains(&v) || self.contains(&b)
            }
            ExprView::Mdata { expr, .. } => {
                let x = expr.clone();
                return self.contains(&x);
            }
            ExprView::Proj { r#struct, .. } => {
                let x = r#struct.clone();
                return self.contains(&x);
            }
            _ => return false,
        };
        self.has_const.insert(key, (e.clone(), r));
        r
    }

    /// `replaceRecApps.processRec F e`.
    fn process_rec(&mut self, m: &mut MetaM<'_>, f: &Expr, e: &Expr) -> Res<Expr> {
        let (_, args) = get_app(e);
        if args.len() < self.fixed_prefix_size + 1 {
            trace(m, cls(), || {
                c(of_str("replaceRecApp: eta-expanding"), indent_expr(e))
            })?;
            let e2 = crate::meta::basic_misc::exports::eta_expand(m, e.clone())?;
            return self.r#loop(m, f, &e2);
        }
        let a = self.r#loop(m, f, &get_bang(&args, self.fixed_prefix_size))?;
        let r = Expr::app(f.clone(), a);
        let t = m.infer_type(r.clone())?;
        let w = m.whnf(t)?;
        let decreasing_prop = crate::data::vocab::expr::binding_domain_bang(&w);
        let r = Expr::app(r, mk_decreasing_proof(m, decreasing_prop)?);
        let mut rest = Vec::with_capacity(args.len() - self.fixed_prefix_size - 1);
        for a in &args[self.fixed_prefix_size + 1..] {
            rest.push(self.r#loop(m, f, a)?);
        }
        Ok(mk_app_n(r, &rest))
    }

    /// `replaceRecApps.processApp F e`.
    fn process_app(&mut self, m: &mut MetaM<'_>, f: &Expr, e: &Expr) -> Res<Expr> {
        let (head, args) = get_app(e);
        if matches!(head.view(), ExprView::Const { decl_name, .. } if name_eq(decl_name, self.rec_fn_name))
        {
            return self.process_rec(m, f, e);
        }
        let h = self.r#loop(m, f, &head)?;
        let mut out = Vec::with_capacity(args.len());
        for a in &args {
            out.push(self.r#loop(m, f, a)?);
        }
        Ok(mk_app_n(h, &out))
    }

    /// `replaceRecApps.loop F e`.
    fn r#loop(&mut self, m: &mut MetaM<'_>, f: &Expr, e: &Expr) -> Res<Expr> {
        if !self.contains(e) {
            return Ok(e.clone());
        }
        if let Some((new_e, lctx_id)) = self.cache.get(&Key(e.clone())) {
            // Only valid in the context it was made in or a sub-context.
            if crate::data::vocab::local_context::contains(m.lctx(), lctx_id) {
                return Ok(new_e.clone());
            }
        }
        let e2 = self.loop_go(m, f, e)?;
        let lctx_id = get_lctx_id(m)?;
        self.cache.insert(Key(e.clone()), (e2.clone(), lctx_id));
        if self.debug {
            let (e0, e1) = (e.clone(), e2.clone());
            m.with_transparency(lean_types::init::meta_types::TransparencyMode::All, |m| {
                m.with_new_mctx_depth(false, |m| -> Res<()> {
                    if !crate::meta::check::exports::is_type_correct(m, e1.clone())? {
                        return throw(
                            m,
                            c(
                                c(
                                    c(
                                        of_str("Type error introduced when transforming"),
                                        indent_expr(&e0),
                                    ),
                                    of_str("\nto"),
                                ),
                                indent_expr(&e1),
                            ),
                        );
                    }
                    let t1 = m.infer_type(e0.clone())?;
                    let t2 = m.infer_type(e1.clone())?;
                    if !m.is_def_eq(t1.clone(), t2.clone())? {
                        let p =
                            crate::meta::check::exports::add_pp_explicit_to_expose_diff(m, t1, t2)?;
                        let (t1, t2) = (p.fst().clone(), p.snd().clone());
                        let msg = c(
                            c(
                                c(
                                    c(
                                        c(
                                            c(
                                                c(
                                                    of_str("Type not preserved transforming"),
                                                    indent_expr(&e0),
                                                ),
                                                of_str("\nto"),
                                            ),
                                            indent_expr(&e1),
                                        ),
                                        of_str("\nType was"),
                                    ),
                                    indent_expr(&t1),
                                ),
                                of_str("\nand now is"),
                            ),
                            indent_expr(&t2),
                        );
                        return throw(m, msg);
                    }
                    Ok(())
                })
            })?;
        }
        Ok(e2)
    }

    /// `replaceRecApps.loopGo F e`.
    fn loop_go(&mut self, m: &mut MetaM<'_>, f: &Expr, e: &Expr) -> Res<Expr> {
        match e.view() {
            ExprView::Lam {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let d = self.r#loop(m, f, binder_type)?;
                let (n, b) = (binder_name.clone(), body.clone());
                m.with_local_decl(n, binder_info, d, |m, x| {
                    let b2 =
                        self.r#loop(m, f, &slean_leanobj::instantiate::instantiate1(&b, &x))?;
                    mk_lambda_fvars(m, &[x], b2)
                })
            }
            ExprView::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let d = self.r#loop(m, f, binder_type)?;
                let (n, b) = (binder_name.clone(), body.clone());
                m.with_local_decl(n, binder_info, d, |m, x| {
                    let b2 =
                        self.r#loop(m, f, &slean_leanobj::instantiate::instantiate1(&b, &x))?;
                    mk_forall_fvars(m, &[x], b2)
                })
            }
            ExprView::LetE {
                decl_name,
                r#type,
                value,
                body,
                nondep,
            } => {
                let t = self.r#loop(m, f, r#type)?;
                let v = self.r#loop(m, f, value)?;
                let (n, b) = (decl_name.clone(), body.clone());
                m.with_let_decl(n, t, v, nondep, 0, |m, x| {
                    let b2 =
                        self.r#loop(m, f, &slean_leanobj::instantiate::instantiate1(&b, &x))?;
                    crate::meta::binding::exports::mk_let_fvars(
                        m,
                        &LArray::from_vec(vec![x]),
                        b2,
                        false,
                        false,
                        BinderInfo::Implicit,
                    )
                })
            }
            ExprView::Mdata { data_0: data, expr } => {
                if let Some(stx) = crate::elab::rec_app_syntax::get_rec_app_syntax_entry(e).get() {
                    let (b, stx) = (expr.clone(), stx.clone());
                    with_ref(m, &stx, |m| self.r#loop(m, f, &b))
                } else {
                    let (d, b) = (data.clone(), expr.clone());
                    let b2 = self.r#loop(m, f, &b)?;
                    Ok(Expr::mdata(d, b2))
                }
            }
            ExprView::Proj {
                type_name,
                idx,
                r#struct,
            } => {
                let (n, i, s) = (type_name.clone(), idx.clone(), r#struct.clone());
                let s2 = self.r#loop(m, f, &s)?;
                Ok(Expr::proj(n, i, s2))
            }
            ExprView::Const { decl_name, .. } => {
                if name_eq(decl_name, self.rec_fn_name) {
                    self.process_rec(m, f, e)
                } else {
                    Ok(e.clone())
                }
            }
            ExprView::App { .. } => {
                let e = e.clone();
                let Some(ma) =
                    crate::meta_match::match_::matcher_app::basic::match_matcher_app_q_opt(
                        m,
                        e.clone(),
                        true,
                    )?
                    .get()
                    .cloned()
                else {
                    return self.process_app(m, f, &e);
                };
                let Some(ma) =
                    crate::meta_match::match_::matcher_app::transform::exports::add_arg_q(
                        m,
                        ma,
                        f.clone(),
                    )?
                    .get()
                    .cloned()
                else {
                    return self.process_app(m, f, &e);
                };
                let alts: Vec<Expr> = ma.alts().iter().cloned().collect();
                let nums: Vec<Nat> =
                    crate::meta_match::match_::matcher_app::basic::exports::alt_num_params(
                        ma.clone(),
                    )
                    .iter()
                    .cloned()
                    .collect();
                let mut alts_new = Vec::with_capacity(alts.len());
                for (alt, num_params) in alts.iter().zip(nums.iter()) {
                    let np = num_params.to_usize().unwrap_or(usize::MAX);
                    let (alt2, e2) = (alt.clone(), e.clone());
                    let a = lambda_bounded_telescope(
                        m,
                        alt.clone(),
                        np.saturating_add(1),
                        |m, xs, alt_body| {
                            if xs.len() != np.saturating_add(1) {
                                return throw(
                                    m,
                                    c(
                                        c(
                                            c(
                                                of_str(
                                                    "unexpected matcher application alternative",
                                                ),
                                                indent_expr(&alt2),
                                            ),
                                            of_str("\nat application"),
                                        ),
                                        indent_expr(&e2),
                                    ),
                                );
                            }
                            let f_alt = get_bang(xs, np);
                            let body = self.r#loop(m, &f_alt, &alt_body)?;
                            mk_lambda_fvars(m, xs, body)
                        },
                    )?;
                    alts_new.push(a);
                }
                let discrs: Vec<Expr> = ma.discrs().iter().cloned().collect();
                let mut discrs_new = Vec::with_capacity(discrs.len());
                for d in &discrs {
                    discrs_new.push(self.r#loop(m, f, d)?);
                }
                let ma2 = ma
                    .with_alts(LArray::from_vec(alts_new))
                    .with_discrs(LArray::from_vec(discrs_new));
                Ok(crate::meta_match::match_::matcher_app::basic::exports::to_expr(ma2))
            }
            _ => {
                crate::elab::pre_definition::basic::ensure_no_rec_fn(
                    m,
                    LArray::from_vec(vec![self.rec_fn_name.clone()]),
                    e.clone(),
                )?;
                Ok(e.clone())
            }
        }
    }
}

/// `replaceRecApps recFnName fixedPrefixSize F e`: each recursive call `f xs a ys` becomes
/// `F a h ys`, with `h` a fresh goal for its decrease.
pub fn replace_rec_apps(
    m: &mut MetaM<'_>,
    rec_fn_name: &Name,
    fixed_prefix_size: usize,
    f: &Expr,
    e: &Expr,
) -> Res<Expr> {
    trace(m, cls(), || c(of_str("replaceRecApps:"), indent_expr(e)))?;
    // `(← inferType F)` is hoisted out of the trace message: it runs either way.
    let ft = m.infer_type(f.clone())?;
    trace(m, cls(), || {
        c(
            c(c(of_str("type of functorial "), of_expr(f)), of_str(" is")),
            indent_expr(&ft),
        )
    })?;
    let debug =
        crate::core::rt::options::get_bool(m.options(), DEBUG_REPLACE_REC_APPS.get(), false);
    let mut st = Rec {
        rec_fn_name,
        fixed_prefix_size,
        has_const: HashMap::new(),
        cache: HashMap::new(),
        debug,
    };
    st.r#loop(m, f, e)
}

/// `assignSubsumed mvars`: of two goals with the same type, the one in the smaller context is
/// assigned to the other's (`filterPairsM`).
pub fn assign_subsumed(m: &mut MetaM<'_>, mvars: &[MVarId]) -> Res<Vec<MVarId>> {
    let n = mvars.len();
    let mut removed = vec![false; n];
    for i in 0..n {
        for j in i + 1..n {
            if removed[i] || removed[j] {
                continue;
            }
            let (mv1, mv2) = (&mvars[i], &mvars[j]);
            let d1 = crate::meta::imports::mvar_id_get_decl(m, mv1.clone())?;
            let d2 = crate::meta::imports::mvar_id_get_decl(m, mv2.clone())?;
            use lean_types::lean::metavar_context::MetavarDeclApi;
            let (keepi, keepj) = if eqv(d1.r#type(), d2.r#type()) {
                let empty = LArray::from_vec(Vec::new());
                if crate::data::vocab::local_context::odb_entries::is_sub_prefix_of(
                    d1.lctx(),
                    d2.lctx(),
                    &empty,
                ) {
                    crate::meta::imports::mvar_id_assign(m, mv2.clone(), Expr::mvar(mv1.clone()))?;
                    (true, false)
                } else if crate::data::vocab::local_context::odb_entries::is_sub_prefix_of(
                    d2.lctx(),
                    d1.lctx(),
                    &empty,
                ) {
                    crate::meta::imports::mvar_id_assign(m, mv1.clone(), Expr::mvar(mv2.clone()))?;
                    (false, true)
                } else {
                    (true, true)
                }
            } else {
                (true, true)
            };
            if !keepi {
                removed[i] = true;
            }
            if !keepj {
                removed[j] = true;
            }
        }
    }
    Ok(mvars
        .iter()
        .zip(removed)
        .filter(|(_, r)| !r)
        .map(|(v, _)| v.clone())
        .collect())
}

/// `groupGoalsByFunction argsPacker numFuncs goals`: the goals of each function, read from the
/// packed parameter in the goal's `[data _recApp: rel arg param]` type.
pub fn group_goals_by_function(
    m: &mut MetaM<'_>,
    args_packer: &lean_types::lean::meta::args_packer::basic::ArgsPacker,
    num_funcs: usize,
    goals: &[MVarId],
) -> Res<Vec<Vec<MVarId>>> {
    let mut r: Vec<Vec<MVarId>> = vec![Vec::new(); num_funcs];
    for goal in goals {
        let ty = {
            use lean_types::lean::metavar_context::MetavarDeclApi;
            crate::meta::imports::mvar_id_get_decl(m, goal.clone())?
                .r#type()
                .clone()
        };
        let param = match ty.view() {
            ExprView::Mdata { expr, .. } => match expr.view() {
                ExprView::App { arg, .. } => Some(arg.clone()),
                _ => None,
            },
            _ => None,
        };
        let Some(param) = param else {
            return throw(
                m,
                c(
                    of_str("MVar does not look like a recursive call:"),
                    indent_expr(&ty),
                ),
            );
        };
        let Some(p) = crate::meta::args_packer::exports::unpack(args_packer, param.clone())
            .get()
            .cloned()
        else {
            return throw(
                m,
                c(
                    of_str("Cannot unpack param, unexpected expression:"),
                    indent_expr(&param),
                ),
            );
        };
        if let Some(v) = p.fst().to_usize().and_then(|i| r.get_mut(i)) {
            v.push(goal.clone());
        }
    }
    Ok(r)
}

/// `isNatLtWF wfRel`: the measure `f` of `invImage f Nat.lt_wfRel`.
pub fn is_nat_lt_wf(m: &mut MetaM<'_>, wf_rel: &Expr) -> Res<Option<Expr>> {
    let w = if matches!(
        crate::data::vocab::expr::get_app_fn(wf_rel).view(),
        ExprView::Mvar { .. }
    ) {
        m.instantiate_mvars(wf_rel.clone())
    } else {
        wf_rel.clone()
    };
    let (h, args) = spine(&w);
    let Some(a) = app_of(&h, &args, INV_IMAGE.get(), 4) else {
        return Ok(None);
    };
    let (beta, f, wf_rel_beta) = (a[1].clone(), a[2].clone(), a[3].clone());
    if !m.is_def_eq(
        beta,
        Expr::r#const(NAT.get().clone(), lean_types::List::nil()),
    )? {
        return Ok(None);
    }
    if !m.is_def_eq(
        wf_rel_beta,
        Expr::r#const(NAT_LT_WF_REL.get().clone(), lean_types::List::nil()),
    )? {
        return Ok(None);
    }
    Ok(Some(f))
}

// ----- C entries (the compiled signatures' argument forms)

/// `replaceRecApps recFnName fixedPrefixSize F e` (in `TermElabM`; only its `MetaM` is used).
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.WF.Fix.0.Lean.Elab.WF.replaceRecApps",
    boxed
)]
pub fn entry_replace_rec_apps(
    m: &mut TermM<'_>,
    rec_fn_name: Name,
    fixed_prefix_size: Nat,
    f: Expr,
    e: Expr,
) -> Res<Expr> {
    let n = fixed_prefix_size.to_usize().unwrap_or(usize::MAX);
    replace_rec_apps(m.inner_mut(), &rec_fn_name, n, &f, &e)
}

/// `assignSubsumed mvars`.
#[lean_obj::lean_export("Lean.Elab.WF.assignSubsumed", boxed)]
pub fn entry_assign_subsumed(m: &mut MetaM<'_>, mvars: &LArray<MVarId>) -> Res<LArray<MVarId>> {
    let v: Vec<MVarId> = mvars.iter().cloned().collect();
    Ok(LArray::from_vec(assign_subsumed(m, &v)?))
}

/// `groupGoalsByFunction argsPacker numFuncs goals`.
#[lean_obj::lean_export("Lean.Elab.WF.groupGoalsByFunction", boxed)]
pub fn entry_group_goals_by_function(
    m: &mut MetaM<'_>,
    args_packer: &lean_types::lean::meta::args_packer::basic::ArgsPacker,
    num_funcs: Nat,
    goals: &LArray<MVarId>,
) -> Res<LArray<LArray<MVarId>>> {
    let v: Vec<MVarId> = goals.iter().cloned().collect();
    let n = num_funcs.to_usize().unwrap_or(0);
    let r = group_goals_by_function(m, args_packer, n, &v)?;
    Ok(LArray::from_vec(
        r.into_iter().map(LArray::from_vec).collect(),
    ))
}

/// `isNatLtWF wfRel`.
#[lean_obj::lean_export("Lean.Elab.WF.isNatLtWF", boxed)]
pub fn entry_is_nat_lt_wf(m: &mut MetaM<'_>, wf_rel: Expr) -> Res<lean_types::Option<Expr>> {
    Ok(match is_nat_lt_wf(m, &wf_rel)? {
        Some(f) => lean_types::Option::some(f),
        None => lean_types::Option::none(),
    })
}

#[allow(dead_code)]
fn _uses(_: Obj) {}
use lean_obj::Obj;

/// `LCtxId.isValid lctxid`: whether the declaration is still in the local context.
pub fn lctx_id_is_valid(m: &mut MetaM<'_>, id: &FVarId) -> bool {
    let lctx = m.lctx().clone();
    crate::data::vocab::local_context::contains(&lctx, id)
}

/// `getLCtxId`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.WF.Fix.0.Lean.Elab.WF.getLCtxId",
    boxed
)]
pub fn entry_get_lctx_id(m: &mut MetaM<'_>) -> Res<FVarId> {
    get_lctx_id(m)
}

/// `LCtxId.isValid lctxid`.
#[lean_obj::lean_export("_private.Lean.Elab.PreDefinition.WF.Fix.0.Lean.Elab.WF.LCtxId.isValid", boxed, red_arg(x0 borrowed, x1 borrowed, void), red_arg_boxed)]
pub fn entry_lctx_id_is_valid(m: &mut MetaM<'_>, id: &FVarId) -> Res<bool> {
    Ok(lctx_id_is_valid(m, id))
}

// ------------------------------------------------------------------ mkFix

crate::name! {
    PSUM_CASES_ON = "PSum.casesOn",
    PSUM_INL = "PSum.inl",
    PSUM_INR = "PSum.inr",
    PSIGMA_CASES_ON = "PSigma.casesOn",
    PSIGMA_MK = "PSigma.mk",
    WF_NAT_FIX = "WellFounded.Nat.fix",
    WF_FIX = "WellFounded.fix",
    WF_RELATION = "WellFoundedRelation",
    WF_RELATION_REL = "WellFoundedRelation.rel",
    ID = "id",
    OPAQUE_ID = "Lean.opaqueId",
}

lean_obj::import! {
    /// `solveDecreasingGoals funNames argsPacker decrTactics value` through its symbol (the port below
    /// when switched on).
    fn solve_decreasing_goals_sym(m: &mut MetaM<'_>, fun_names: LArray<Name>, args_packer: lean_types::lean::meta::args_packer::basic::ArgsPacker, decr_tactics: LArray<lean_types::Option<lean_types::lean::elab::pre_definition::termination_hint::DecreasingBy>>, value: Expr) -> Res<Expr> = "l_Lean_Elab_WF_solveDecreasingGoals"(fun_names, args_packer, decr_tactics, value, m..4);
}

fn is_lambda(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Lam { .. })
}

/// `motive`'s refinement: `fun xs => (FType[x := xs[0]] → type)` and the universe of the arrow.
fn refine_motive(
    m: &mut MetaM<'_>,
    motive: Expr,
    f_type: &Expr,
    x: &Expr,
) -> Res<(Expr, lean_types::lean::level::Level)> {
    crate::sym::elab::pre_definition::structural::b_rec_on::lambda_telescope(
        m,
        motive,
        |m, xs, ty| {
            let d = crate::data::vocab::expr2::replace_fvar(f_type, x.clone(), &get_bang(xs, 0));
            let ty = crate::env::core_m_ops::mk_arrow(m.inner_mut(), d, ty)?;
            let lam = mk_lambda_fvars(m, xs, ty.clone())?;
            let lvl = crate::meta::infer_type::exports::get_level(m, ty)?;
            Ok((lam, lvl))
        },
    )
}

/// `processSumCasesOn x F val k`: `F` refined over a `PSum.casesOn` on `x` (each branch with
/// its own `F`), `k` at the leaves.
pub fn process_sum_cases_on(
    m: &mut MetaM<'_>,
    x: Expr,
    f: Expr,
    val: Expr,
    k: &mut dyn FnMut(&mut MetaM<'_>, Expr, Expr, Expr) -> Res<Expr>,
) -> Res<Expr> {
    let (_, args) = get_app(&val);
    let matches_cases_on = matches!(x.view(), ExprView::Fvar { .. })
        && crate::data::vocab::expr::is_app_of_arity(&val, PSUM_CASES_ON.get(), Nat::small(6))
        && eqv(&args[3], &x)
        && is_lambda(&args[4])
        && is_lambda(&args[5]);
    if !matches_cases_on {
        return k(m, x, f, val);
    }

    let alpha = get_bang(&args, 0);
    let beta = get_bang(&args, 1);
    let f_decl = crate::sym::elab::pre_definition::util::get_fvar_local_decl(m, &f)?;
    let f_type = crate::data::vocab::local_context::ty(&f_decl);
    let f_user_name = crate::data::vocab::local_context::user_name(&f_decl);
    let (motive_new, u) = refine_motive(m, get_bang(&args, 2), &f_type, &x)?;
    let mut mk_minor_new = |m: &mut MetaM<'_>, ctor_name: &Name, minor: Expr| -> Res<Expr> {
        lambda_bounded_telescope(m, minor, 1, |m, xs, body| {
            let x_new = get_bang(xs, 0);
            let app = crate::meta::app_builder::exports::mk_app_opt_m(
                m,
                ctor_name.clone(),
                LArray::from_vec(vec![
                    lean_types::Option::some(alpha.clone()),
                    lean_types::Option::some(beta.clone()),
                    lean_types::Option::some(x_new.clone()),
                ]),
            )?;
            let f_type_new = crate::data::vocab::expr2::replace_fvar(&f_type, x.clone(), &app);
            m.with_local_decl(
                f_user_name.clone(),
                BinderInfo::Default,
                f_type_new,
                |m, f_new| {
                    let inner =
                        process_sum_cases_on(m, x_new.clone(), f_new.clone(), body, &mut *k)?;
                    mk_lambda_fvars(m, &[x_new.clone(), f_new], inner)
                },
            )
        })
    };
    let minor_left = mk_minor_new(m, PSUM_INL.get(), get_bang(&args, 4))?;
    let minor_right = mk_minor_new(m, PSUM_INR.get(), get_bang(&args, 5))?;
    let lu = crate::meta::infer_type::exports::get_level(m, alpha.clone())?;
    let lv = crate::meta::infer_type::exports::get_level(m, beta.clone())?;
    let c = Expr::r#const(
        PSUM_CASES_ON.get().clone(),
        lean_types::List::from_vec(vec![u, lu, lv]),
    );
    Ok(mk_app_n(
        c,
        &[alpha, beta, motive_new, x, minor_left, minor_right, f],
    ))
}

/// `processPSigmaCasesOn x F val k`: `F` refined over a `PSigma.casesOn` on `x`, `k` at the
/// leaves.
pub fn process_psigma_cases_on(
    m: &mut MetaM<'_>,
    x: Expr,
    f: Expr,
    val: Expr,
    k: &mut dyn FnMut(&mut MetaM<'_>, Expr, Expr) -> Res<Expr>,
) -> Res<Expr> {
    let (fun, args) = get_app(&val);
    let matches_cases_on = matches!(x.view(), ExprView::Fvar { .. })
        && crate::data::vocab::expr::is_app_of_arity(&val, PSIGMA_CASES_ON.get(), Nat::small(5))
        && eqv(&args[3], &x)
        && is_lambda(&args[4])
        && is_lambda(&crate::data::vocab::expr::binding_body_bang(&args[4]));
    if !matches_cases_on {
        return k(m, f, val);
    }
    use lean_types::ListApi;

    let levels: Vec<lean_types::lean::level::Level> =
        crate::data::vocab::expr::const_levels_bang(&fun)
            .iter()
            .cloned()
            .collect();
    let [_, u, v] = levels.as_slice() else {
        crate::sym::sym_m::lean_panic(
            "PANIC at _private.Lean.Elab.PreDefinition.WF.Fix.0.Lean.Elab.WF.processPSigmaCasesOn Lean.Elab.PreDefinition.WF.Fix:186:49: unreachable code has been reached",
        );
        return Err(
            crate::lean_globals::lean::exception::INST_INHABITED_EXCEPTION
                .get()
                .default()
                .clone(),
        );
    };
    let (u, v) = (u.clone(), v.clone());
    let alpha = get_bang(&args, 0);
    let beta = get_bang(&args, 1);
    let f_decl = crate::sym::elab::pre_definition::util::get_fvar_local_decl(m, &f)?;
    let f_type = crate::data::vocab::local_context::ty(&f_decl);
    let f_user_name = crate::data::vocab::local_context::user_name(&f_decl);
    let (motive_new, w) = refine_motive(m, get_bang(&args, 2), &f_type, &x)?;
    let minor = crate::sym::elab::pre_definition::structural::b_rec_on::lambda_telescope(
        m,
        get_bang(&args, 4),
        |m, xs, body| {
            let a = get_bang(xs, 0);
            let x_new = get_bang(xs, 1);
            let rest: Vec<Expr> = xs.iter().skip(2).cloned().collect();
            let val_new = mk_lambda_fvars(m, &rest, body)?;
            let app = crate::meta::app_builder::exports::mk_app_opt_m(
                m,
                PSIGMA_MK.get().clone(),
                LArray::from_vec(vec![
                    lean_types::Option::some(alpha.clone()),
                    lean_types::Option::some(beta.clone()),
                    lean_types::Option::some(a.clone()),
                    lean_types::Option::some(x_new.clone()),
                ]),
            )?;
            let f_type_new = crate::data::vocab::expr2::replace_fvar(&f_type, x.clone(), &app);
            m.with_local_decl(
                f_user_name.clone(),
                BinderInfo::Default,
                f_type_new,
                |m, f_new| {
                    let inner =
                        process_psigma_cases_on(m, x_new.clone(), f_new.clone(), val_new, &mut *k)?;
                    mk_lambda_fvars(m, &[a.clone(), x_new.clone(), f_new], inner)
                },
            )
        },
    )?;
    let c = Expr::r#const(
        PSIGMA_CASES_ON.get().clone(),
        lean_types::List::from_vec(vec![w, u, v]),
    );
    Ok(mk_app_n(c, &[alpha, beta, motive_new, x, minor, f]))
}

/// `mkFix preDef prefixArgs argsPacker wfRel funNames decrTactics`: the unary function's value as
/// `WellFounded.fix` (or `WellFounded.Nat.fix`) over the relation, its recursive calls replaced
/// by the functional with decreasing goals, which the decreasing tactics then solve.
#[lean_obj::lean_export("Lean.Elab.WF.mkFix", boxed)]
pub fn mk_fix(
    m: &mut TermM<'_>,
    pre_def: lean_types::lean::elab::pre_definition::basic::PreDefinition,
    prefix_args: LArray<Expr>,
    args_packer: lean_types::lean::meta::args_packer::basic::ArgsPacker,
    wf_rel: Expr,
    fun_names: LArray<Name>,
    decr_tactics: LArray<
        lean_types::Option<lean_types::lean::elab::pre_definition::termination_hint::DecreasingBy>,
    >,
) -> Res<Expr> {
    use lean_types::lean::elab::pre_definition::basic::PreDefinitionApi;

    let m = m.inner_mut();
    let ty = crate::meta::basic_misc::exports::instantiate_forall(
        m,
        pre_def.r#type().clone(),
        &prefix_args,
    )?;
    let (wf_fix, var_name) = m.forall_telescope_reducing_aux(
        ty,
        Some(1),
        false,
        false,
        |m, xs, ty| -> Res<(Expr, Name)> {
            let x = get_bang(xs, 0);
            // the variable's name, kept in the decreasing goals below
            let var_name = crate::data::vocab::local_context::user_name(
                &crate::sym::elab::pre_definition::util::get_fvar_local_decl(m, &x)?,
            );
            let alpha = m.infer_type(x.clone())?;
            let u = crate::meta::infer_type::exports::get_level(m, alpha.clone())?;
            let v = crate::meta::infer_type::exports::get_level(m, ty.clone())?;
            let motive = mk_lambda_fvars(m, &[x], ty)?;
            let levels = lean_types::List::from_vec(vec![u.clone(), v]);
            if let Some(measure) = is_nat_lt_wf(m, &wf_rel)? {
                let c = Expr::r#const(WF_NAT_FIX.get().clone(), levels);
                return Ok((mk_app_n(c, &[alpha, motive, measure]), var_name));
            }
            let rel = mk_app_n(
                Expr::r#const(
                    WF_RELATION_REL.get().clone(),
                    lean_types::List::from_vec(vec![u]),
                ),
                &[alpha.clone(), wf_rel.clone()],
            );
            let wf = Expr::proj(WF_RELATION.get().clone(), Nat::small(1), wf_rel.clone());
            let wf = crate::meta::app_builder::exports::mk_app_m(
                m,
                OPAQUE_ID.get().clone(),
                LArray::from_vec(vec![wf]),
            )?;
            let c = Expr::r#const(WF_FIX.get().clone(), levels);
            Ok((mk_app_n(c, &[alpha, motive, rel, wf]), var_name))
        },
    )?;
    let fix_ty = m.infer_type(wf_fix.clone())?;
    let fix_ty = m.whnf(fix_ty)?;
    let domain = crate::data::vocab::expr::binding_domain_bang(&fix_ty);
    m.forall_telescope_reducing_aux(domain, Some(2), false, false, |m, xs, _| -> Res<Expr> {
        let x = get_bang(xs, 0);
        // `x` renamed, so the decreasing goals keep the variable's name when the function has
        // one varying argument (the `process*` functions rename it otherwise)
        let lctx = crate::data::vocab::local_context::lctx_set_user_name(
            m.lctx().clone(),
            crate::data::vocab::expr::fvar_id_bang(&x),
            var_name.clone(),
        );
        m.with_lctx(lctx, |m| {
            let f = get_bang(xs, 1);
            let mut args: Vec<Expr> = prefix_args.iter().cloned().collect();
            args.push(x.clone());
            let val =
                crate::data::vocab::expr2::beta(pre_def.value().clone(), LArray::from_vec(args));
            let rec_fn_name = pre_def.decl_name().clone();
            let fixed_prefix_size = prefix_args.len();
            let val = process_sum_cases_on(m, x.clone(), f.clone(), val, &mut |m, x, f, val| {
                process_psigma_cases_on(m, x, f, val, &mut |m, f, val| {
                    replace_rec_apps(m, &rec_fn_name, fixed_prefix_size, &f, &val)
                })
            })?;
            let val = solve_decreasing_goals_sym(
                m,
                fun_names.clone(),
                args_packer.clone(),
                decr_tactics.clone(),
                val,
            )?;
            let inner = mk_lambda_fvars(m, &[x.clone(), f], val)?;
            let prefix: Vec<Expr> = prefix_args.iter().cloned().collect();
            mk_lambda_fvars(m, &prefix, Expr::app(wf_fix.clone(), inner))
        })
    })
}

// ------------------------------------------------------------------ the default `decreasing_by`

crate::name! {
    TACTIC_DECREASING_TACTIC = "tacticDecreasing_tactic",
}

/// `applyDefaultDecrTactic`'s `do applyCleanWfTactic; evalTactic (← `(tactic| decreasing_tactic))`.
fn apply_default_decr_tactic_lam_0(m: &mut lean_types::monad::TacticM<'_>) -> Res<()> {
    use lean_types::init::prelude::{Syntax, SyntaxApi};
    use lean_types::lean::core_m::ContextApi;
    crate::sym::elab::pre_definition::wf::basic::apply_clean_wf_tactic(m)?;
    let r = m.inner().inner().inner().ctx().r#ref().clone();
    let info = slean_init::core_data::init::prelude::source_info_from_ref(&r, false);
    let stx = slean_init::core_data::init::prelude::syntax_node1(
        info.clone(),
        TACTIC_DECREASING_TACTIC.get().clone(),
        Syntax::atom(info, lean_obj::LString::new("decreasing_tactic")),
    );
    crate::tactic::elab::tactic::basic::exports::eval_tactic_export(m, stx)?;
    Ok(())
}

/// `applyDefaultDecrTactic mvarId`: `clean_wf` then `decreasing_tactic` on the goal, its
/// remaining goals reported as unsolved.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.WF.Fix.0.Lean.Elab.WF.applyDefaultDecrTactic",
    boxed
)]
pub fn apply_default_decr_tactic(m: &mut TermM<'_>, mvar_id: MVarId) -> Res<()> {
    // the tactic block captures nothing (spec 003 FR13)
    let tac = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::TacticFamily>(
        Vec::new(),
        0,
        |m, _, _| {
            apply_default_decr_tactic_lam_0(m)
                .map(|()| lean_obj::Obj::boxed(0))
                .map_err(|e| e.into_obj())
        },
    );
    let remaining =
        crate::tactic::elab::tactic::basic::exports::tactic_run(m, mvar_id, tac.into_obj())?;
    if remaining.iter().next().is_some() {
        crate::tactic::elab::tactic::basic::exports::report_unsolved_goals(
            m.inner_mut(),
            remaining,
        )?;
    }
    Ok(())
}

// ------------------------------------------------------------------ `solveDecreasingGoals`

/// `Term.Context`'s `{}`, as the compiled code builds it (`autoBoundImplicitForbidden := fun _ =>
/// false`; the other fields their declared defaults, Lean/Elab/Term/TermElabM.lean).
fn term_context_default() -> lean_types::lean::elab::term::term_elab_m::Context {
    let forbidden = lean_obj::closure::Closure::from_fn(1, |_args| Obj::boxed(0));
    lean_types::lean::elab::term::term_elab_m::Context::mk(
        lean_types::Option::none(),
        lean_types::List::nil(),
        true,
        true,
        lean_types::Option::none(),
        forbidden.into_obj(),
        Obj::boxed(1),
        Obj::boxed(1),
        true,
        true,
        false,
        false,
        false,
        false,
        lean_types::Option::none(),
        true,
        false,
        LArray::new(),
    )
}

/// `Term.State`'s `{}`.
fn term_state_default() -> lean_types::lean::elab::term::term_elab_m::TermState {
    use lean_types::lean::elab::term::term_elab_m::{TermState, TermStateApi as _};

    // v4.37's `Term.State` gains `stuckTCMVars` (an empty set).
    TermState::mk(
        lean_types::List::nil(),
        Obj::boxed(1),
        lean_types::List::nil(),
        lean_types::List::nil(),
        lean_types::List::nil(),
        Obj::boxed(1),
        lean_types::List::nil(),
        Obj::boxed(1),
    )
}

/// `TermElabM.run' x` with the `{}` context and state.
pub(crate) fn term_elab_run_default<R>(
    m: &mut MetaM<'_>,
    x: impl FnOnce(&mut TermM<'_>) -> Res<R>,
) -> Res<R> {
    use lean_obj::monad::MonadHandle as _;
    let ctx = term_context_default();
    let st = term_state_default();
    let (r, _) = lean_obj::monad::Layer::run(&ctx, st, m.reborrow(), |t| {
        let mut t2 = t.reborrow();
        x(&mut t2)
    });
    r
}

/// `pushInfoTree t` in `TermElabM` (`Core.State.infoState`, when enabled).
fn push_info_tree_t(m: &mut TermM<'_>, t: lean_types::lean::elab::info_tree::types::InfoTree) {
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::elab::info_tree::types::InfoStateApi as _;
    use slean_rt::containers::PersistentArrayExt as _;
    m.inner_mut().inner_mut().state().update(|s| {
        let i = s.info_state().clone();
        if !i.enabled() {
            return s;
        }
        let trees = i.trees().clone().push(t);
        s.with_info_state(i.with_trees(trees))
    })
}

/// `withRef stx x` in `TermElabM`.
fn with_ref_t<R>(
    m: &mut TermM<'_>,
    stx: &lean_types::init::prelude::Syntax,
    x: impl FnOnce(&mut TermM<'_>) -> R,
) -> R {
    use lean_types::lean::core_m::ContextApi;
    let core = m.inner().inner().ctx();
    let r = slean_init::core_data::init::prelude::replace_ref(stx, core.r#ref());
    let ctx = core.clone().with_ref(r);
    m.with_inner(|meta| meta.map_inner(|core| core.rebind(&ctx)), x)
}

/// `goal.setType (← goal.getType).mdataExpr!`.
fn strip_goal_mdata(m: &mut MetaM<'_>, goal: &MVarId) -> Res<Expr> {
    use lean_types::lean::metavar_context::MetavarDeclApi;
    let ty = crate::meta::imports::mvar_id_get_decl(m, goal.clone())?
        .r#type()
        .clone();
    crate::meta::meta_basic::exports::mvar_id_set_type(
        m,
        goal.clone(),
        crate::data::vocab::expr::mdata_expr_bang(&ty),
    )?;
    Ok(ty)
}

/// `withGoalCopies goals k`: `k` on fresh copies of `goals` (their types and tags), each goal then
/// assigned its copy's proof without a top-level type hint (`id _ p`): `clean_wf` only changes a
/// goal definitionally, leaving such a hint with the original goal's type, which mentions the
/// whole block's measure, where the auxiliary lemmas the proofs are abstracted into should get the
/// cleaned-up type.
fn with_goal_copies(
    m: &mut TermM<'_>,
    goals: &[MVarId],
    k: impl FnOnce(&mut TermM<'_>, &[MVarId]) -> Res<()>,
) -> Res<()> {
    use lean_types::lean::metavar_context::MetavarDeclApi;
    let mut copies = Vec::with_capacity(goals.len());
    for goal in goals {
        let copy = m.inner_mut().with_mvar_context(goal, |m| {
            let ty = crate::meta::imports::mvar_id_get_decl(m, goal.clone())?
                .r#type()
                .clone();
            let tag = crate::meta::tactic_util::get_tag(m, goal)?;
            let e = crate::meta::tactic_util::mk_fresh_expr_synthetic_opaque_mvar(m, ty, tag)?;
            Ok(crate::data::vocab::expr::mvar_id_bang(&e))
        })?;
        copies.push(copy);
    }
    k(m, &copies)?;
    for (goal, copy) in goals.iter().zip(copies.iter()) {
        let proof = m.inner_mut().instantiate_mvars(Expr::mvar(copy.clone()));
        let proof = if crate::data::vocab::expr::is_app_of_arity(&proof, ID.get(), Nat::small(2)) {
            crate::data::vocab::expr::app_arg_bang(&proof)
        } else {
            proof
        };
        crate::meta::imports::mvar_id_assign(m.inner_mut(), goal.clone(), proof)?;
    }
    Ok(())
}

/// `solveDecreasingGoals`'s `Term.withDeclName funName do …` for one function's goals.
fn solve_decreasing_goals_fn(
    m: &mut TermM<'_>,
    goals: &[MVarId],
    decr_tactic_q: &lean_types::Option<
        lean_types::lean::elab::pre_definition::termination_hint::DecreasingBy,
    >,
) -> Res<()> {
    use lean_types::lean::elab::pre_definition::termination_hint::DecreasingByApi;
    match decr_tactic_q.get() {
        None => {
            for goal in goals {
                use lean_types::lean::metavar_context::MetavarDeclApi;
                let ty = crate::meta::imports::mvar_id_get_decl(m.inner_mut(), goal.clone())?
                    .r#type()
                    .clone();
                let Some(r) = crate::elab::rec_app_syntax::get_rec_app_syntax_entry(&ty)
                    .get()
                    .cloned()
                else {
                    let t2 = ty.clone();
                    return throw(
                        m.inner_mut(),
                        c(
                            of_str("MVar not annotated as a recursive call:"),
                            indent_expr(&t2),
                        ),
                    );
                };
                crate::meta::meta_basic::exports::mvar_id_set_type(
                    m.inner_mut(),
                    goal.clone(),
                    crate::data::vocab::expr::mdata_expr_bang(&ty),
                )?;
                with_goal_copies(m, std::slice::from_ref(goal), |m, copies| {
                    with_ref_t(m, &r, |m| apply_default_decr_tactic(m, copies[0].clone()))
                })?;
            }
            Ok(())
        }
        Some(decr_tactic) => {
            let tac_ref = decr_tactic.r#ref().clone();
            let tactic = decr_tactic.tactic().clone();
            with_ref_t(m, &tac_ref.clone(), |m| {
                for goal in goals {
                    strip_goal_mdata(m.inner_mut(), goal)?;
                }
                if goals.is_empty() {
                    return Ok(());
                }
                with_goal_copies(m, goals, |m, goals| {
                    for goal in goals {
                        push_info_tree_t(
                            m,
                            lean_types::lean::elab::info_tree::types::InfoTree::hole(goal.clone()),
                        );
                    }
                    // the tactic block's Lean values are its captures (spec 003 FR13)
                    let caps = vec![
                        LArray::from_vec(goals.to_vec()).into_obj(),
                        tac_ref.clone().into_obj(),
                        tactic.into_obj(),
                    ];
                    let tac = lean_obj::closure::Closure::from_monadic_fn_with::<
                        lean_types::monad::TacticFamily,
                    >(caps, 0, |m, caps, _| {
                        let goals = LArray::<MVarId>::cast_ref(&caps[0]);
                        let tac_ref = lean_types::init::prelude::Syntax::cast_ref(&caps[1]).clone();
                        let tactic = lean_types::init::prelude::Syntax::cast_ref(&caps[2]).clone();
                        (|| -> Res<()> {
                            crate::tactic::elab::tactic::basic::exports::set_goals(
                                m,
                                lean_types::List::from_vec(goals.iter().cloned().collect()),
                            )?;
                            crate::sym::elab::pre_definition::wf::basic::apply_clean_wf_tactic(m)?;
                            let inner = lean_obj::closure::Closure::from_monadic_fn_with::<
                                lean_types::monad::TacticFamily,
                            >(
                                vec![tactic.into_obj()],
                                0,
                                |m, caps, _| {
                                    let tactic =
                                        lean_types::init::prelude::Syntax::cast_ref(&caps[0])
                                            .clone();
                                    crate::tactic::elab::tactic::basic::exports::eval_tactic_export(
                                        m, tactic,
                                    )
                                    .map(|_| Obj::boxed(0))
                                    .map_err(|e| e.into_obj())
                                },
                            );
                            crate::tactic::elab::tactic::basic::exports::with_tactic_info_context(
                                m,
                                tac_ref,
                                inner.into_obj(),
                            )?;
                            Ok(())
                        })()
                        .map(|()| Obj::boxed(0))
                        .map_err(|e| e.into_obj())
                    });
                    let remaining = crate::tactic::elab::tactic::basic::exports::tactic_run(
                        m,
                        goals[0].clone(),
                        tac.into_obj(),
                    )?;
                    if remaining.iter().next().is_some() {
                        crate::tactic::elab::tactic::basic::exports::report_unsolved_goals(
                            m.inner_mut(),
                            remaining,
                        )?;
                    }
                    Ok(())
                })
            })
        }
    }
}

/// `solveDecreasingGoals funNames argsPacker decrTactics value`: the proof obligations of the
/// recursive calls in `value` (its unassigned metavariables, the subsumed ones assigned), solved
/// per function by its `decreasing_by` or the default `decreasing_tactic`, under
/// `withoutExporting`.
pub fn solve_decreasing_goals(
    m: &mut MetaM<'_>,
    fun_names: LArray<Name>,
    args_packer: lean_types::lean::meta::args_packer::basic::ArgsPacker,
    decr_tactics: LArray<
        lean_types::Option<lean_types::lean::elab::pre_definition::termination_hint::DecreasingBy>,
    >,
    value: Expr,
) -> Res<Expr> {
    super::unfold::without_exporting_meta(m, |m| {
        let goals: Vec<MVarId> =
            crate::meta::collect_mvars::exports::get_mvars_no_delayed(m, value.clone())?
                .iter()
                .cloned()
                .collect();
        let goals = assign_subsumed(m, &goals)?;
        let goalss = group_goals_by_function(m, &args_packer, decr_tactics.len(), &goals)?;
        for ((fun_name, goals), decr_tactic_q) in
            fun_names.iter().zip(goalss.iter()).zip(decr_tactics.iter())
        {
            term_elab_run_default(m, |t| {
                // `Term.withDeclName funName do …`: its Lean values are the closure's captures
                let caps = vec![
                    LArray::from_vec(goals.clone()).into_obj(),
                    decr_tactic_q.clone().into_obj(),
                ];
                let body = lean_obj::closure::Closure::from_monadic_fn_with::<
                    lean_types::monad::TermFamily,
                >(caps, 0, |t, caps, _| {
                    let goals: Vec<MVarId> = LArray::<MVarId>::cast_ref(&caps[0])
                        .iter()
                        .cloned()
                        .collect();
                    let d = lean_types::Option::<
                        lean_types::lean::elab::pre_definition::termination_hint::DecreasingBy,
                    >::cast_ref(&caps[1])
                    .clone();
                    solve_decreasing_goals_fn(t, &goals, &d)
                        .map(|()| Obj::boxed(0))
                        .map_err(|e| e.into_obj())
                });
                crate::elab::term::term_elab_m::with_decl_name(
                    t,
                    fun_name.clone(),
                    body.into_obj(),
                )?;
                Ok(())
            })?;
        }
        Ok(m.instantiate_mvars(value.clone()))
    })
}

/// `solveDecreasingGoals`'s entry.
#[lean_obj::lean_export("Lean.Elab.WF.solveDecreasingGoals", boxed)]
pub fn entry_solve_decreasing_goals(
    m: &mut MetaM<'_>,
    fun_names: LArray<Name>,
    args_packer: lean_types::lean::meta::args_packer::basic::ArgsPacker,
    decr_tactics: LArray<
        lean_types::Option<lean_types::lean::elab::pre_definition::termination_hint::DecreasingBy>,
    >,
    value: Expr,
) -> Res<Expr> {
    solve_decreasing_goals(m, fun_names, args_packer, decr_tactics, value)
}
