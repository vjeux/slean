//! `Lean.Elab.Term.ElabAppArgs` (Lean/Elab/App.lean, Lean v4.36.0; Copyright (c) 2019 Microsoft
//! Corporation, Apache 2.0) over the arena: an application's arguments elaborated against its
//! function's type (spec 027 FR28).
//!
//! As Lean's, the function type keeps its loose bound variables, instantiated with the arguments
//! where it is read, and its metavariables are instantiated only where Lean instantiates them.
//! Unifying two types as they stand has effects their instantiated forms would not have, being
//! then the same term: it synthesizes the instances still pending in them (`isDefEqArgs`'
//! `trySynthPending`).
//!
//! Declined, for Lean's elaborator: arguments that need a `fun` around the application (eta
//! arguments), a tactic block (`autoParam`), a coercion or default instances, and every error.
//! The lowering leaves `..`, and the eliminators `elabAsElim?` takes, to Lean.

use slean_kernel::R;
use slean_term::{BinderInfo, ExprId, ExprView, NameId, Terms as _, TermsMut as _};

use crate::elab::{
    ElabErrInfo, ElabNames, ElabState, ElabTerm, InstOutcome, consume_type_annotations,
    elab_term_go, ensure_has_type, is_mvar_app, is_param_annotation, is_prop_sort,
    synthesize_inst_core, synthesize_pending_insts, whnf_forall,
};
use crate::infer::{infer_type, instantiate_beta_rev_range};
use crate::{ArenaCtx, Checker, MVarKind, decline, defeq, inst};

/// `Arg`: an argument, elaborated already (`.expr`) or not (`.stx`).
#[derive(Clone, Copy)]
pub(crate) enum Arg<'a> {
    Expr(ExprId),
    Stx(&'a ElabTerm),
}

/// `NamedArg`: `(name := val)`.
#[derive(Clone, Copy)]
pub(crate) struct NamedArg<'a> {
    pub name: NameId,
    pub val: Arg<'a>,
    /// `numImplicitParams`: how many of the function's first parameters are taken as implicit (the
    /// parameters of the structure whose projection is applied to `self`).
    pub num_implicit_params: u32,
}

/// The application `elabAppArgs` elaborates.
pub(crate) struct App<'a> {
    pub f: ExprId,
    pub named_args: Vec<NamedArg<'a>>,
    pub args: &'a [Arg<'a>],
    /// `explicit`: `@f`.
    pub explicit: bool,
    /// `resultIsOutParamSupport`.
    pub result_is_out_param_support: bool,
    /// The syntax slot of `getRef`: the reference of the metavariables' error contexts.
    pub ref_slot: u32,
}

impl App<'_> {
    /// `f` alone.
    pub(crate) fn atom(f: ExprId, ref_slot: u32) -> Self {
        App {
            f,
            named_args: Vec::new(),
            args: &[],
            explicit: false,
            result_is_out_param_support: true,
            ref_slot,
        }
    }
}

/// `ElabAppArgs.State`, and `ElabAppArgs.Context`'s fields in `app`, whose `f`, `named_args` and
/// `args` are the state's: the application so far, and the arguments not taken yet.
struct AppElab<'a> {
    app: App<'a>,
    /// `numImplicitParams`.
    num_implicit_params: usize,
    /// `fType`: the type of `f`, its loose bound variables standing for `f_args`.
    f_type: ExprId,
    /// `fArgs`.
    f_args: Vec<ExprId>,
    /// `expectedType?`.
    expected_ty: Option<ExprId>,
    /// `toSetErrorCtx`.
    to_set_error_ctx: Vec<ExprId>,
    /// `instMVars`.
    inst_mvars: Vec<ExprId>,
    /// `propagateExpected`.
    propagate_expected: bool,
    /// `resultTypeOutParam?`.
    result_type_out_param: Option<ExprId>,
}

/// The parameter being worked on, as `fTypeIsForall` leaves it.
#[derive(Clone, Copy)]
struct Param {
    /// `getParamName`.
    name: NameId,
    /// `getParamType`.
    ty: ExprId,
    /// `fType.bindingBody!`.
    body: ExprId,
    /// `getParamInfo`.
    info: BinderInfo,
}

/// `elabAppArgs f namedArgs args expectedType? explicit (ellipsis := false)
/// resultIsOutParamSupport`.
pub(crate) fn elab_app_args<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    mut app: App<'_>,
    expected_ty: Option<ExprId>,
) -> R<ExprId> {
    let f_type = infer_type(chk, app.f)?;
    let f_type = inst(chk, f_type);
    // `tryPostponeIfMVar fType`.
    if !(app.named_args.is_empty() && app.args.is_empty()) && is_mvar_app(chk, f_type)? {
        return decline("elabAppArgs: the function's type is not known");
    }
    app.result_is_out_param_support = app.result_is_out_param_support
        && !app.explicit
        && chk.find_or_load_const(es.names().coe_m).is_some();
    let num_implicit_params = app.named_args.iter().map(|a| a.num_implicit_params);
    AppElab {
        num_implicit_params: num_implicit_params.max().unwrap_or(0) as usize,
        app,
        f_type,
        f_args: Vec::new(),
        expected_ty,
        to_set_error_ctx: Vec::new(),
        inst_mvars: Vec::new(),
        propagate_expected: true,
        result_type_out_param: None,
    }
    .main(chk, es)
}

impl<'a> AppElab<'a> {
    /// `main`.
    fn main<C: ArenaCtx>(mut self, chk: &mut Checker<'_, C>, es: &mut ElabState) -> R<ExprId> {
        loop {
            let Some(p) = self.f_type_is_forall(chk)? else {
                if !self.has_args_to_process() {
                    return self.finalize(chk, es);
                }
                // `synthesizePendingAndNormalizeFunType`.
                if chk.ctx.other_pending_mvars() {
                    return decline("elabAppArgs: synthesizeSyntheticMVars, others pending");
                }
                self.try_synthesize_app_inst_mvars(chk)?;
                synthesize_pending_insts(chk, es, es.scope_from(), false)?;
                if self.f_type_is_forall(chk)?.is_none() {
                    return decline("elabAppArgs: a coercion to a function, or an error");
                }
                continue;
            };
            // `findNamedArg?`. (A deprecated name, `findDeprecatedBinderName?`'s, is found by none:
            // its argument is left over, an error here.)
            let named = self.app.named_args.iter().find(|a| a.name == p.name);
            if let Some(arg) = named.map(|a| a.val) {
                self.propagate_expected_type(chk, es, arg)?;
                self.app.named_args.retain(|a| a.name != p.name);
                self.elab_and_add_new_arg(chk, es, arg)?;
                continue;
            }
            let more = match p.info {
                // `processImplicitArg`.
                BinderInfo::Implicit if !self.app.explicit => self.add_implicit_arg(chk, es, p)?,
                // `processStrictImplicitArg`.
                BinderInfo::StrictImplicit if !self.app.explicit => {
                    self.has_args_to_process() && self.add_implicit_arg(chk, es, p)?
                }
                // `processInstImplicitArg`.
                BinderInfo::InstImplicit if !self.app.explicit => {
                    self.mk_inst_mvar(chk, es, p);
                    true
                }
                BinderInfo::InstImplicit
                    if let [Arg::Stx(ElabTerm::Hole { info_idx }), rest @ ..] = self.app.args =>
                {
                    // `nextArgHole?`: `_` for an instance argument of `@f` is synthesized too.
                    let (m, ty) = self.mk_inst_mvar(chk, es, p);
                    // `addTermInfo' stx arg ty`: no elaborator, nor its macro scope.
                    es.skip_hole(*info_idx, m, ty);
                    self.app.args = rest;
                    true
                }
                _ => self.process_explicit_arg(chk, es, p)?,
            };
            if !more {
                return self.finalize(chk, es);
            }
        }
    }

    /// `fTypeIsForall`: the next parameter, when the function's type is one, possibly after `whnf`.
    fn f_type_is_forall<C: ArenaCtx>(&mut self, chk: &mut Checker<'_, C>) -> R<Option<Param>> {
        if !matches!(chk.st.expr_view(self.f_type), ExprView::Pi(..)) {
            let f_type = self.get_f_type(chk, self.f_type);
            self.f_type = whnf_forall(chk, f_type)?;
        }
        let ExprView::Pi(name, ty, body, info) = chk.st.expr_view(self.f_type) else {
            return Ok(None);
        };
        let ty = self.get_f_type(chk, ty);
        Ok(Some(Param {
            name,
            ty,
            body,
            info,
        }))
    }

    /// `State.getFType`, for `fType` or its domain: `t` with its loose bound variables instantiated.
    fn get_f_type<C: ArenaCtx>(&self, chk: &mut Checker<'_, C>, t: ExprId) -> ExprId {
        instantiate_beta_rev_range(chk, t, 0, self.f_args.len(), &self.f_args)
    }

    /// `hasArgsToProcess`.
    fn has_args_to_process(&self) -> bool {
        !self.app.args.is_empty() || !self.app.named_args.is_empty()
    }

    /// `addNewArg`.
    fn add_new_arg<C: ArenaCtx>(
        &mut self,
        chk: &mut Checker<'_, C>,
        es: &mut ElabState,
        p: Param,
        arg: ExprId,
    ) {
        self.app.f = chk.st.mk_app(self.app.f, arg);
        self.f_args.push(arg);
        self.f_type = p.body;
        if matches!(chk.st.expr_view(arg), ExprView::MVar(_)) {
            es.push_err(ElabErrInfo::ArgName {
                mvar: arg,
                name: p.name,
            });
        }
    }

    /// `elabAndAddNewArg`: the argument's expected type is the parameter's as it stands.
    fn elab_and_add_new_arg<C: ArenaCtx>(
        &mut self,
        chk: &mut Checker<'_, C>,
        es: &mut ElabState,
        arg: Arg<'_>,
    ) -> R<()> {
        // Read again: `propagateExpectedType` instantiates `fType` (`getFType'`).
        let p = self.f_type_is_forall(chk)?.expect("the parameter's type");
        // `getArgExpectedType`.
        let expected_ty = consume_type_annotations(chk, &es.names(), p.ty);
        let val = match arg {
            Arg::Expr(val) => val,
            Arg::Stx(stx) => elab_term_go(chk, es, stx, Some(expected_ty))?,
        };
        // `ensureArgType`.
        ensure_has_type(chk, val, Some(expected_ty))?;
        self.add_new_arg(chk, es, p, val);
        Ok(())
    }

    /// `addImplicitArg`. (Always an argument more: `true`.)
    fn add_implicit_arg<C: ArenaCtx>(
        &mut self,
        chk: &mut Checker<'_, C>,
        es: &mut ElabState,
        p: Param,
    ) -> R<bool> {
        let ty = consume_type_annotations(chk, &es.names(), p.ty);
        let arg = mk_fresh_expr_mvar(chk, ty, MVarKind::Natural);
        // `isNextOutParamOfLocalInstanceAndResult`: the result type is this argument, an output
        // parameter of a later instance argument (`γ` of `HShiftLeft.hShiftLeft`). The expected
        // type is not propagated: it would assign the output parameter before its instance.
        if self.app.result_is_out_param_support
            && self.result_type_out_param.is_none()
            && is_out_param_of_local_instance_and_result(chk, &es.names(), p.body)?
        {
            self.result_type_out_param = Some(arg);
            self.propagate_expected = false;
        }
        self.to_set_error_ctx.push(arg);
        self.add_new_arg(chk, es, p, arg);
        Ok(true)
    }

    /// `processInstImplicitArg.mkInstMVar`: the instance metavariable and its type.
    fn mk_inst_mvar<C: ArenaCtx>(
        &mut self,
        chk: &mut Checker<'_, C>,
        es: &mut ElabState,
        p: Param,
    ) -> (ExprId, ExprId) {
        let ty = consume_type_annotations(chk, &es.names(), p.ty);
        let arg = mk_fresh_expr_mvar(chk, ty, MVarKind::Synthetic);
        self.inst_mvars.push(arg);
        self.add_new_arg(chk, es, p, arg);
        (arg, ty)
    }

    /// `processExplicitArg`: whether an argument was added (`false`: `finalize`).
    fn process_explicit_arg<C: ArenaCtx>(
        &mut self,
        chk: &mut Checker<'_, C>,
        es: &mut ElabState,
        p: Param,
    ) -> R<bool> {
        if self.f_args.len() < self.num_implicit_params {
            return self.add_implicit_arg(chk, es, p);
        }
        if let [arg, rest @ ..] = self.app.args {
            self.propagate_expected_type(chk, es, *arg)?;
            self.app.args = rest;
            self.elab_and_add_new_arg(chk, es, *arg)?;
            return Ok(true);
        }
        let names = es.names();
        if !self.app.explicit {
            if is_param_annotation(chk, p.ty, names.opt_param) {
                let ExprView::App(_, default) = chk.st.expr_view(p.ty) else {
                    unreachable!("`optParam α default`");
                };
                self.add_new_arg(chk, es, p, default);
                return Ok(true);
            }
            if is_param_annotation(chk, p.ty, names.auto_param) {
                return decline("elabAppArgs: an autoParam");
            }
        }
        if !self.app.named_args.is_empty() {
            return decline("elabAppArgs: an argument a named one depends on, or an eta argument");
        }
        let f_type = self.get_f_type(chk, self.f_type);
        if !self.app.explicit && has_opt_auto_params(chk, &names, f_type)? {
            return decline("elabAppArgs: an eta argument before an optParam or autoParam");
        }
        Ok(false)
    }

    /// `propagateExpectedType`, before the argument `arg` is elaborated.
    fn propagate_expected_type<C: ArenaCtx>(
        &mut self,
        chk: &mut Checker<'_, C>,
        es: &ElabState,
        arg: Arg<'_>,
    ) -> R<()> {
        // `shouldPropagateExpectedTypeFor`.
        let propagates = match arg {
            Arg::Expr(_) => false,
            Arg::Stx(stx) => !matches!(stx, ElabTerm::Hole { .. } | ElabTerm::SyntheticHole { .. }),
        };
        let Some(expected_ty) = self.expected_ty else {
            return Ok(());
        };
        if !propagates || !self.propagate_expected {
            return Ok(());
        }
        let expected_ty = inst(chk, expected_ty);
        if is_prop_sort(chk, expected_ty) {
            self.propagate_expected = false;
        } else if let Some(f_type_body) = self.get_resulting_type(chk, es)? {
            self.try_synthesize_app_inst_mvars(chk)?;
            if defeq::is_def_eq(chk, expected_ty, f_type_body)? {
                self.propagate_expected = false;
            }
        }
        Ok(())
    }

    /// `getResultingType?` (`getResultingTypeCore?`): the application's type, when it does not
    /// depend on the arguments still to elaborate. What `main` declines past the last argument is
    /// declined here, before the arguments are elaborated.
    fn get_resulting_type<C: ArenaCtx>(
        &mut self,
        chk: &mut Checker<'_, C>,
        es: &ElabState,
    ) -> R<Option<ExprId>> {
        let names = es.names();
        let explicit = self.app.explicit;
        // `getFType'`.
        let f_type = self.get_f_type(chk, self.f_type);
        self.f_type = inst(chk, f_type);
        let mut f_type = self.f_type;
        let mut param_idx = self.f_args.len();
        let mut num_args = self.app.args.len();
        let mut named_args: Vec<NameId> = self.app.named_args.iter().map(|a| a.name).collect();
        loop {
            let loose = chk.st.expr(f_type).loose_bvar_range() > 0;
            let is_forall = matches!(chk.st.expr_view(f_type), ExprView::Pi(..));
            // The type returned is not the reduced one.
            let reduced = if is_forall || loose {
                f_type
            } else {
                whnf_forall(chk, f_type)?
            };
            let ExprView::Pi(name, ty, body, info) = chk.st.expr_view(reduced) else {
                if num_args > 0 || !named_args.is_empty() {
                    return Ok(None);
                }
                break;
            };
            if named_args.contains(&name) {
                named_args.retain(|&n| n != name);
            } else if !explicit
                && info == BinderInfo::StrictImplicit
                && num_args == 0
                && named_args.is_empty()
            {
                break;
            } else if !explicit && info != BinderInfo::Default
                || param_idx < self.num_implicit_params
            {
                // `processImplicit'`.
            } else if num_args > 0 {
                num_args -= 1;
            } else if !explicit && is_param_annotation(chk, ty, names.opt_param) {
                // `processImplicit'`.
            } else if !explicit && is_param_annotation(chk, ty, names.auto_param) {
                return decline("elabAppArgs: an autoParam");
            } else if loose {
                return Ok(None);
            } else if !named_args.is_empty() {
                return decline(
                    "elabAppArgs: an argument a named one depends on, or an eta argument",
                );
            } else if !explicit && has_opt_auto_params(chk, &names, reduced)? {
                return decline("elabAppArgs: an eta argument before an optParam or autoParam");
            } else {
                break;
            }
            f_type = body;
            param_idx += 1;
        }
        Ok((chk.st.expr(f_type).loose_bvar_range() == 0).then_some(f_type))
    }

    /// `trySynthesizeAppInstMVars`: each instance argument tried, those left staying its own. An
    /// error is `synthesizeAppInstMVars`' to throw.
    fn try_synthesize_app_inst_mvars<C: ArenaCtx>(&mut self, chk: &mut Checker<'_, C>) -> R<()> {
        for m in std::mem::take(&mut self.inst_mvars) {
            let ty = infer_type(chk, m)?;
            let ty = inst(chk, ty);
            if matches!(chk.st.expr_view(ty), ExprView::MVar(_))
                || synthesize_inst_core(chk, m)? != InstOutcome::Resolved
            {
                self.inst_mvars.push(m);
            }
        }
        Ok(())
    }

    /// `synthesizeAppInstMVars` (`Term.synthesizeAppInstMVars`): each instance argument tried once
    /// more, one whose search is stuck registered for the next `synthesizeSyntheticMVars`.
    fn synthesize_app_inst_mvars<C: ArenaCtx>(
        &mut self,
        chk: &mut Checker<'_, C>,
        es: &mut ElabState,
    ) -> R<()> {
        for mvar in std::mem::take(&mut self.inst_mvars) {
            match synthesize_inst_core(chk, mvar)? {
                InstOutcome::Resolved => {}
                InstOutcome::Stuck => {
                    es.register_pending_inst(mvar, self.app.ref_slot, None);
                    es.push_err(ElabErrInfo::ImplicitArg {
                        mvar,
                        slot: self.app.ref_slot,
                        app: self.app.f,
                    });
                }
                InstOutcome::Failed => {
                    return decline("synthesizeAppInstMVars: failed to synthesize an instance");
                }
            }
        }
        Ok(())
    }

    /// `finalize`.
    fn finalize<C: ArenaCtx>(mut self, chk: &mut Checker<'_, C>, es: &mut ElabState) -> R<ExprId> {
        let e = self.app.f;
        for mvar in std::mem::take(&mut self.to_set_error_ctx) {
            es.push_err(ElabErrInfo::ImplicitArg {
                mvar,
                slot: self.app.ref_slot,
                app: e,
            });
        }
        let e_type = infer_type(chk, e)?;
        if let Some(out_param) = self.result_type_out_param {
            self.synthesize_app_inst_mvars(chk, es)?;
            if e_type == out_param && chk.ctx.mctx().value(out_param).is_none() {
                return decline("elabAppArgs: default instances (synthesizeUsingDefault)");
            }
            return Ok(e);
        }
        if let Some(expected_ty) = self.expected_ty {
            self.try_synthesize_app_inst_mvars(chk)?;
            // Where they do not unify, the caller inserts a coercion, or throws.
            if !defeq::is_def_eq(chk, expected_ty, e_type)? {
                return decline("elabAppArgs: a coercion of the result, or an error");
            }
        }
        self.synthesize_app_inst_mvars(chk, es)?;
        Ok(e)
    }
}

/// `mkFreshExprMVar ty kind`.
fn mk_fresh_expr_mvar<C: ArenaCtx>(chk: &mut Checker<'_, C>, ty: ExprId, kind: MVarKind) -> ExprId {
    let lctx = chk.ctx.mctx().current_lctx();
    chk.ctx
        .mctx_mut()
        .mk_fresh_expr_mvar_in(&mut chk.st, ty, kind, lctx, 0)
}

/// `hasOptAutoParams`: whether a parameter of the function type `ty` is an `optParam` or an
/// `autoParam`.
fn has_opt_auto_params<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    names: &ElabNames,
    ty: ExprId,
) -> R<bool> {
    crate::synth::telescope_reducing(chk, ty, false, |chk, xs, _| {
        for &x in xs {
            let ty = infer_type(chk, x)?;
            if is_param_annotation(chk, ty, names.opt_param)
                || is_param_annotation(chk, ty, names.auto_param)
            {
                return Ok(true);
            }
        }
        Ok(false)
    })
}

/// `isNextOutParamOfLocalInstanceAndResult` on `body`, the function type under the implicit binder
/// being taken (bound variable 0 there): it ends in that binder (`isResultType`), and a later
/// instance binder's class takes it as an output parameter (`isOutParamOfLocalInstance`).
fn is_out_param_of_local_instance_and_result<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    names: &ElabNames,
    body: ExprId,
) -> R<bool> {
    // The instance binders' types, with the implicit binder's bound variable in each.
    let mut insts = Vec::new();
    let mut t = body;
    let mut depth = 0u32;
    while let ExprView::Pi(_, dom, b, bi) = chk.st.expr_view(t) {
        if bi == BinderInfo::InstImplicit {
            insts.push((dom, depth));
        }
        t = b;
        depth += 1;
    }
    if !matches!(chk.st.expr_view(t), ExprView::BVar(i) if i == depth) {
        return Ok(false);
    }
    for (inst_ty, depth) in insts {
        if is_out_param_of(chk, names, inst_ty, depth)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// `isOutParamOf x 0 args cType` for an instance binder's type `C args`: bound variable `x` is an
/// argument at one of `C`'s output parameters.
fn is_out_param_of<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    names: &ElabNames,
    inst_ty: ExprId,
    x: u32,
) -> R<bool> {
    let (head, args) = crate::app_spine_small(&chk.st, inst_ty);
    let ExprView::Const(..) = chk.st.expr_view(head) else {
        return Ok(false);
    };
    let mut c_ty = infer_type(chk, head)?;
    for &a in args.iter() {
        c_ty = chk.whnf(c_ty)?;
        let ExprView::Pi(_, d, b, _) = chk.st.expr_view(c_ty) else {
            return Ok(false);
        };
        // `d.isOutParam`.
        let is_out_param = matches!(chk.st.expr_view(d), ExprView::App(f, _)
            if matches!(chk.st.expr_view(f), ExprView::Const(c, _) if c == names.out_param));
        if is_out_param && matches!(chk.st.expr_view(a), ExprView::BVar(i) if i == x) {
            return Ok(true);
        }
        c_ty = b;
    }
    Ok(false)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::elab::tests::with_test_checker;
    use slean_term::LevelsId;

    /// spec 027 FR28: an application whose `optParam` is omitted takes its default value
    /// (`processExplicitArg`), as an argument of its own; one whose `autoParam` is omitted is
    /// declined before its other arguments are elaborated, whose elaboration without the expected
    /// type can be expensive.
    #[test]
    fn an_omitted_opt_param_is_its_default_and_an_auto_param_declines_first() {
        with_test_checker(|chk| {
            let names = ElabNames::intern(&mut chk.st);
            let (t_nm, c_nm) = (
                chk.st.mk_name_from_dotted("T"),
                chk.st.mk_name_from_dotted("t"),
            );
            let t_ty = chk.st.mk_const(t_nm, LevelsId::EMPTY);
            let t = chk.st.mk_const(c_nm, LevelsId::EMPTY);
            let x_nm = chk.st.mk_name_from_dotted("x");
            let hole = ElabTerm::Hole {
                info_idx: crate::elab::NO_INFO,
            };
            let arg = ElabTerm::Const {
                name: c_nm,
                levels: None,
                info_idx: 0,
            };
            for (annotation, value) in [(names.opt_param, t), (names.auto_param, t_ty)] {
                // `f : (x : T) → (y : T := t) → T`, `f : (x : T) → (y : T := by ..) → T`.
                let c = chk.st.mk_const(annotation, LevelsId::EMPTY);
                let dom = chk.st.mk_apps(c, &[t_ty, value]);
                let inner = chk.st.mk_pi(x_nm, dom, t_ty, BinderInfo::Default);
                let f_type = chk.st.mk_pi(x_nm, t_ty, inner, BinderInfo::Default);
                let f = chk.mk_local_decl(NameId::ANONYMOUS, f_type, BinderInfo::Default);
                for stx in [&arg, &hole] {
                    let mut es = ElabState::new(&mut chk.st, true);
                    let app = App {
                        args: &[Arg::Stx(stx)],
                        ..App::atom(f, crate::elab::NO_INFO)
                    };
                    let r = elab_app_args(chk, &mut es, app, Some(t_ty));
                    if annotation == names.opt_param {
                        let e = r.expect("the default value taken");
                        let ExprView::App(g, y) = chk.st.expr_view(e) else {
                            panic!("an application");
                        };
                        assert!(matches!(chk.st.expr_view(g), ExprView::App(h, _) if h == f));
                        assert_eq!(y, t);
                    } else {
                        r.expect_err("an autoParam is declined");
                        // (A hole does not propagate the expected type: it is elaborated first.)
                        if std::ptr::eq(stx, &arg) {
                            assert_eq!(es.info_count(), 0, "no argument elaborated");
                        }
                    }
                }
            }
        });
    }
}
