//! Port of Lean v4.37.0's `src/Lean/Linter/Extra/UnusedDecidableInType.lean` (Copyright Lean FRO,
//! Apache 2.0) on lean-obj's safe API: the off-by-default `linter.extra.unusedDecidableInType`,
//! which flags theorems taking `Decidable*` instances their statement does not use. The pure
//! binder analyses, the theorem collection, the messages, the telescope-based usage analysis
//! (`onUnusedInstancesWhere`, `collectUnnecessaryInstanceBinderIdxsWhere`) and the linter body.

#![forbid(unsafe_code)]

use crate::core::rt::names::name;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::declaration::{ConstantVal, ConstantValApi as _};
use lean_types::lean::elab::info_tree::types::InfoTree;
use lean_types::lean::environment::{AsyncConstantInfoApi as _, ConstantKind, LeanEnvironment};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView};
use lean_types::lean::linter::init::LinterOptions;
use lean_types::lean::message::MessageData;
use lean_types::monad::{CommandM, TermM};
use lean_types::prelude::*;
use slean_rt::containers::persistent_array::PersistentArrayExt;

type R<T> = Result<T, Exception>;

lean_obj::import! {
    /// `liftTermElabM x` at `CommandElabM`.
    fn lift_term_elab_m(m: &mut CommandM<'_>, x: Obj) -> Result<Obj, Exception> =
        "l_Lean_Elab_Command_liftTermElabM___redArg"(x, m..2);
    /// `getDeclsByBody t`.
    fn get_decls_by_body(t: InfoTree) -> lean_types::List<Name> = "l_Lean_Linter_getDeclsByBody";
}

/// A generic action (built over the monad's instances) run on the handle.
fn run_action<H: lean_obj::monad::MonadHandle, T: Value>(m: &mut H, act: Obj) -> R<T> {
    Closure::from_obj(act)
        .into_call(m, Vec::new())
        .map(Value::from_obj)
        .map_err(Value::from_obj)
}

/// `getLinterOptions` at `CommandElabM`.
fn get_linter_options(m: &mut CommandM<'_>) -> R<LinterOptions> {
    let act = crate::elab::linter::init::generic_entries::get_linter_options(
        crate::lean_globals::lean::elab::command::INST_MONAD_COMMAND_ELAB_M
            .get()
            .clone(),
        crate::lean_globals::lean::elab::command::INST_MONAD_OPTIONS_COMMAND_ELAB_M
            .get()
            .clone(),
        crate::lean_globals::lean::elab::command::INST_MONAD_ENV_COMMAND_ELAB_M
            .get()
            .clone(),
    );
    run_action(m, act)
}

/// `getInfoTrees` at `CommandElabM`.
fn get_info_trees(m: &mut CommandM<'_>) -> R<PersistentArray<InfoTree>> {
    let act = crate::elab::info_tree::main::get_info_trees_entry(
        crate::lean_globals::lean::elab::command::INST_MONAD_INFO_TREE_COMMAND_ELAB_M
            .get()
            .clone(),
        crate::lean_globals::lean::elab::command::INST_MONAD_COMMAND_ELAB_M
            .get()
            .clone(),
    );
    run_action(m, act)
}

/// `logLintIf linterOption stx msg` at `TermElabM` (slean-core's).
fn log_lint_if(m: &mut TermM<'_>, opt: Obj, stx: Syntax, msg: MessageData) -> R<Obj> {
    let opt = lean_types::lean::data::options::Option::<lean_types::Boxed<bool>>::from_obj(opt);
    crate::core::rt::log::log_lint_if(m, &opt, &stx, msg)?;
    Ok(Obj::boxed(0))
}

lean_obj::global! {
    /// `linter.extra.unusedDecidableInType : Lean.Option Bool`.
    pub static LINTER_UNUSED_DECIDABLE_IN_TYPE: Obj = "l_Lean_Linter_Extra_linter_extra_unusedDecidableInType";
}

fn cleanup(e: &Expr) -> Expr {
    crate::data::vocab::expr2::cleanup_annotations(e.clone())
}

/// `isAppOrForallOfConstP p type`: `type` (or the result of its foralls) applies a constant
/// satisfying `p`, annotations cleaned up and metadata ignored.
pub fn is_app_or_forall_of_const_p(p: &dyn Fn(&Name) -> bool, ty: &Expr) -> bool {
    let head = crate::data::vocab::expr::get_app_fn_prime(&cleanup(ty));
    match head.view() {
        ExprView::Const { decl_name, .. } => p(decl_name),
        ExprView::ForallE { body, .. } => is_app_or_forall_of_const_p(p, body),
        _ => false,
    }
}

/// `hasInstanceBinderOf p e`: a forall instance binder of `e` (through `let`s) has a type
/// satisfying `p`.
pub fn has_instance_binder_of(p: &dyn Fn(&Expr) -> bool, e: &Expr) -> bool {
    match cleanup(e).view() {
        ExprView::ForallE {
            binder_type,
            body,
            binder_info,
            ..
        } => {
            (binder_info == BinderInfo::InstImplicit && p(binder_type))
                || has_instance_binder_of(p, body)
        }
        ExprView::LetE { body, .. } => has_instance_binder_of(p, body),
        _ => false,
    }
}

/// `getUnusedForallInstanceBinderIdxsWhere.go p body current acc`.
pub fn get_unused_forall_instance_binder_idxs_where_go(
    p: &dyn Fn(&Expr) -> bool,
    body: &Expr,
    current: Nat,
    mut acc: Vec<Nat>,
) -> Vec<Nat> {
    match cleanup(body).view() {
        ExprView::ForallE {
            binder_type,
            body,
            binder_info,
            ..
        } => {
            if binder_info == BinderInfo::InstImplicit
                && p(binder_type)
                && !slean_leanobj::loose_bvars::has_loose_bvar_at(body, &Nat::small(0))
            {
                acc.push(current.clone());
            }
            get_unused_forall_instance_binder_idxs_where_go(
                p,
                body,
                current.add(&Nat::small(1)),
                acc,
            )
        }
        ExprView::LetE { body, .. } => {
            get_unused_forall_instance_binder_idxs_where_go(p, body, current, acc)
        }
        _ => acc,
    }
}

/// `findConstValOfKind? env p decl skipRealize`.
pub fn find_const_val_of_kind_q(
    env: &LeanEnvironment,
    p: &dyn Fn(ConstantKind) -> bool,
    decl: Name,
    skip_realize: bool,
) -> Option<ConstantVal> {
    let found = crate::env::environment::find_async_q(env.clone(), decl, skip_realize);
    let info = found.get()?;
    if p(info.kind()) {
        Some(info.sig().get().clone())
    } else {
        None
    }
}

/// `findTheoremConstVal? env decl skipRealize`.
pub fn find_theorem_const_val_q(
    env: &LeanEnvironment,
    decl: Name,
    skip_realize: bool,
) -> Option<ConstantVal> {
    find_const_val_of_kind_q(env, &|k| k == ConstantKind::Thm, decl, skip_realize)
}

/// `getTheorems t env` (private): the theorems whose bodies the info tree elaborated.
pub fn get_theorems(t: InfoTree, env: &LeanEnvironment) -> Vec<ConstantVal> {
    get_decls_by_body(t)
        .iter()
        .filter_map(|n| find_theorem_const_val_q(env, n.clone(), false))
        .collect()
}

/// `isDecidableVariant type` (private).
pub fn is_decidable_variant(ty: &Expr) -> bool {
    is_app_or_forall_of_const_p(
        &|n| {
            [
                "Decidable",
                "DecidablePred",
                "DecidableRel",
                "DecidableEq",
                "DecidableLE",
                "DecidableLT",
            ]
            .iter()
            .any(|c| *n == name(&[c]))
        },
        ty,
    )
}

fn s(t: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(t))
}

fn nat_msg(n: Nat) -> MessageData {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    crate::data::vocab::message::message_of_format(Format::text(
        slean_init::core_data::init::data::repr::nat_repr_fast(n),
    ))
}

/// `toMessageData` of a `Parameter` (private structure: `fvar?`, `type?`, `idx`,
/// `appearsInTypeProof`).
pub fn parameter_to_message_data(param: &Obj) -> MessageData {
    let c = param.ctor().expect("Parameter");
    let ty = lean_types::Option::<Expr>::from_obj(c.field(1).clone());
    let idx = Nat::from_obj(c.field(2).clone()).add(&Nat::small(1));
    let appears = c.u8(0) != 0;
    let msg = match ty.get() {
        Some(t) => {
            let m0 = MessageData::compose(
                s("["),
                crate::data::vocab::message_format::of_expr_port(t.clone()),
            );
            let m0 = MessageData::compose(m0, s("] (#"));
            let m0 = MessageData::compose(m0, nat_msg(idx));
            MessageData::compose(m0, s(")"))
        }
        None => MessageData::compose(s("parameter #"), nat_msg(idx)),
    };
    if appears {
        MessageData::compose(msg, s(" (used in type, but only in a proof)"))
    } else {
        msg
    }
}

/// `unusedInstancesMsg declName unusedInstanceBinders` (private).
pub fn unused_instances_msg(decl_name: Name, params: &[Obj]) -> MessageData {
    let any_in_proof = params
        .iter()
        .any(|p| p.ctor().expect("Parameter").u8(0) != 0);
    let items: Vec<MessageData> = params.iter().map(parameter_to_message_data).collect();
    let m0 = MessageData::compose(
        s("`"),
        crate::data::vocab::message_format::of_const_name_port(decl_name, false),
    );
    let m0 = MessageData::compose(m0, s("` does not use the following "));
    let m0 = MessageData::compose(
        m0,
        s(if items.len() == 1 {
            "hypothesis"
        } else {
            "hypotheses"
        }),
    );
    let m0 = MessageData::compose(m0, s(" in its type"));
    let m0 = MessageData::compose(
        m0,
        s(if any_in_proof {
            " outside of proofs"
        } else {
            ""
        }),
    );
    let m0 = MessageData::compose(m0, s(":"));
    let list = items.into_iter().fold(
        crate::lean_globals::lean::message::NIL.get().clone(),
        |acc, x| MessageData::compose(acc, MessageData::compose(s("\n  • "), x)),
    );
    MessageData::compose(m0, list)
}

/// `collectFVarsOutsideOfProofs e` (private, `StateRefT FVarIdSet MetaM`): the free variables
/// of `e` outside proofs, into `set` (`Meta.forEachExpr'`; a subterm without free variables, a
/// `sorry` or a proof is not entered, and a free variable is recorded, not entered).
fn collect_fvars_outside_of_proofs(
    m: &mut crate::meta::basic::MetaM<'_>,
    e: &Expr,
    set: &mut Vec<Name>,
) -> R<()> {
    crate::meta::for_each_expr::for_each_expr_prime(m, e, &mut |m, sub| {
        use lean_types::expr_data::ExprDataApi as _;
        if !(sub.has_fvar() && !crate::data::util::sorry::is_sorry(sub)) {
            return Ok(false);
        }
        if crate::meta::infer_type::is_proof(m, sub)? {
            return Ok(false);
        }
        if let ExprView::Fvar { fvar_id } = sub.view() {
            let n = fvar_id.name().clone();
            if !set.contains(&n) {
                set.push(n);
            }
            return Ok(false);
        }
        Ok(true)
    })
}

/// `InstanceOfConcern`: an instance binder's free variable and its index.
struct InstanceOfConcern {
    fvar_id: Name,
    idx: usize,
}

/// `collectUnnecessaryInstanceBinderIdxsWhere.go e currentBinderIdx currentFVars`: instance
/// binders satisfying `p` enter a telescope (their free variables tracked), the other binders and
/// `let`s are instantiated with `sorry`, and every domain, `let` type and the final body record
/// the free variables they use outside proofs.
fn collect_go(
    m: &mut crate::meta::basic::MetaM<'_>,
    p: &dyn Fn(&Expr) -> bool,
    e: Expr,
    idx: usize,
    mut fvars: Vec<InstanceOfConcern>,
    set: &mut Vec<Name>,
) -> R<Vec<InstanceOfConcern>> {
    use crate::meta::basic::MetaOps as _;
    let e = cleanup(&e);
    match e.view() {
        ExprView::ForallE {
            binder_type,
            body,
            binder_info,
            ..
        } => {
            collect_fvars_outside_of_proofs(m, binder_type, set)?;
            if binder_info == BinderInfo::InstImplicit && p(binder_type) {
                m.forall_telescope_reducing_aux(e.clone(), Some(1), false, false, |m, xs, b| {
                    let fvar_id = match xs.first().map(|x| x.view()) {
                        Some(ExprView::Fvar { fvar_id }) => fvar_id.name().clone(),
                        _ => unreachable!("forallBoundedTelescope enters the one binder"),
                    };
                    fvars.push(InstanceOfConcern { fvar_id, idx });
                    collect_go(m, p, b, idx + 1, fvars, set)
                })
            } else {
                let sorry = crate::meta::sorry::mk_sorry(m, binder_type.clone(), false)?;
                let e = slean_leanobj::instantiate::instantiate1(body, &sorry);
                collect_go(m, p, e, idx + 1, fvars, set)
            }
        }
        ExprView::LetE { r#type, body, .. } => {
            collect_fvars_outside_of_proofs(m, r#type, set)?;
            let sorry = crate::meta::sorry::mk_sorry(m, r#type.clone(), false)?;
            let e = slean_leanobj::instantiate::instantiate1(body, &sorry);
            collect_go(m, p, e, idx, fvars, set)
        }
        _ => {
            collect_fvars_outside_of_proofs(m, &e, set)?;
            Ok(fvars)
        }
    }
}

/// `collectUnnecessaryInstanceBinderIdxsWhere p e` (private): the indices, ascending, of the
/// instance binders satisfying `p` that the rest of the type uses only inside proofs.
pub fn collect_unnecessary_instance_binder_idxs_where(
    m: &mut crate::meta::basic::MetaM<'_>,
    p: &dyn Fn(&Expr) -> bool,
    e: &Expr,
) -> R<Vec<usize>> {
    let mut set = Vec::new();
    let instances = collect_go(m, p, e.clone(), 0, Vec::new(), &mut set)?;
    Ok(instances
        .into_iter()
        .filter(|i| !set.contains(&i.fvar_id))
        .map(|i| i.idx)
        .collect())
}

/// `onUnusedInstancesWhere decl p logOnUnused` (private, `TermElabM`): the unnecessary instance
/// binders of `decl`'s type satisfying `p`; when there are some and the type has no `sorry`,
/// `logOnUnused` of their parameters (free variable and type in the telescope over the binders
/// up to the last one, annotations cleaned up; `appearsInTypeProof` when the type mentions the
/// binder at all).
pub fn on_unused_instances_where(
    tm: &mut TermM<'_>,
    decl: &ConstantVal,
    p: &dyn Fn(&Expr) -> bool,
    log_on_unused: Obj,
) -> R<()> {
    use crate::meta::basic::MetaOps as _;
    use lean_types::lean::linter::extra::unused_decidable_in_type::{Parameter, ParameterApi as _};
    let ty = decl.r#type().clone();
    let unused = collect_unnecessary_instance_binder_idxs_where(tm.inner_mut(), p, &ty)?;
    let Some(&max_idx) = unused.last() else {
        return Ok(());
    };
    if crate::data::util::sorry::has_sorry(&ty) {
        return Ok(());
    }
    // `forallBoundedTelescope decl.type (some (maxIdx + 1)) (cleanupAnnotations := true)`: the
    // continuation runs in TermElabM under the telescope's Meta context.
    let (tctx, xs) = tm.inner_mut().forall_telescope_reducing_aux(
        ty.clone(),
        Some(max_idx + 1),
        false,
        true,
        |mm, xs, _| Ok((mm.ctx().clone(), xs.to_vec())),
    )?;
    tm.with_inner(
        |meta| meta.rebind(&tctx),
        |tm| {
            let everywhere =
                get_unused_forall_instance_binder_idxs_where_go(p, &ty, Nat::small(0), Vec::new());
            let mut params = Vec::with_capacity(unused.len());
            for &idx in &unused {
                let fvar = xs.get(idx).cloned();
                let ty_q = match &fvar {
                    Some(f) => Some(tm.inner_mut().infer_type(f.clone())?),
                    None => None,
                };
                let nidx = Nat::small(idx);
                let appears = !everywhere.contains(&nidx);
                params.push(Parameter::mk(
                    lean_types::Option::from_option(fvar),
                    lean_types::Option::from_option(ty_q),
                    nidx,
                    appears,
                ));
            }
            Closure::from_obj(log_on_unused)
                .into_call(tm, vec![LArray::from_vec(params).into_obj()])
                .map(drop)
                .map_err(Value::from_obj)
        },
    )
}

/// `unusedDecidableInTypeLinter.run`'s body (`unusedDecidableInTypeLinter._lam_0`).
pub fn run(m: &mut CommandM<'_>) -> R<()> {
    use lean_types::lean::elab::command::StateApi as _;
    use lean_types::lean::elab::info_tree::types::InfoStateApi as _;
    let lo = get_linter_options(m)?;
    let enabled = m.with_state(|st| st.info_state().enabled());
    if !(crate::elab::linter::init::get_linter_value(crate::lean_globals::lean::linter::extra::unused_decidable_in_type::LINTER_EXTRA_UNUSED_DECIDABLE_IN_TYPE.get(), &lo) && enabled)
    {
        return Ok(());
    }
    if m.with_state(|st| crate::data::vocab::message::has_errors(st.messages())) {
        return Ok(());
    }
    let env = m.with_state(|st| st.env().clone());
    let trees = get_info_trees(m)?;
    let ts: Vec<InfoTree> = trees.foldl(Vec::new(), |mut v, t| {
        v.push(t.clone());
        v
    });
    let decidable = name(&["Decidable"]);
    for t in ts {
        let thms: Vec<ConstantVal> = get_theorems(t, &env)
            .into_iter()
            .filter(|thm| {
                !crate::data::data::name::is_prefix_of(
                    &decidable,
                    &crate::core::private_name::private_to_user_name(thm.name().clone()),
                ) && has_instance_binder_of(&is_decidable_variant, thm.r#type())
            })
            .collect();
        if thms.is_empty() {
            continue;
        }
        let thms = LArray::from_vec(thms).into_obj();
        let action = Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
            vec![thms],
            0,
            |tm, c, _| {
                for thm in LArray::<ConstantVal>::cast_ref(&c[0]).iter() {
                    let thm_name = thm.name().clone();
                    let log = Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
                        vec![thm_name.into_obj()],
                        1,
                        |tm, c, mut a| {
                            let thm_name = Name::from_obj(c[0].take());
                            let params: Vec<Obj> = LArray::<Obj>::from_obj(a[0].take())
                                .iter()
                                .cloned()
                                .collect();
                            let n = params.len();
                            let msg = MessageData::compose(
                                unused_instances_msg(thm_name, &params),
                                s("\n\nConsider removing "),
                            );
                            let msg = MessageData::compose(
                                msg,
                                s(if n == 1 {
                                    "this hypothesis"
                                } else {
                                    "these hypotheses"
                                }),
                            );
                            let msg = MessageData::compose(
                                msg,
                                s(
                                    " and using `classical` in the proof instead. For terms, consider using `open scoped Classical in` at the term level (not the command level).",
                                ),
                            );
                            use lean_types::lean::core_m::ContextApi as _;
                            let r = tm.inner().inner().ctx().r#ref().clone();
                            log_lint_if(tm, LINTER_UNUSED_DECIDABLE_IN_TYPE.get().clone(), r, msg)
                                .map_err(|e| e.into_obj())
                        },
                    );
                    on_unused_instances_where(tm, thm, &is_decidable_variant, log.into_obj())
                        .map_err(|e| e.into_obj())?;
                }
                Ok(Obj::boxed(0))
            },
        );
        lift_term_elab_m(m, action.into_obj())?;
    }
    Ok(())
}

/// Port entries of the unused-`Decidable` linter.
pub mod entries {
    use super::*;

    /// `onUnusedInstancesWhere decl p logOnUnused` (private, `TermElabM`).
    #[lean_obj::lean_export(
        "_private.Lean.Linter.Extra.UnusedDecidableInType.0.Lean.Linter.Extra.UnusedDecidableInType.onUnusedInstancesWhere",
        boxed
    )]
    pub fn on_unused_instances_where(
        m: &mut TermM<'_>,
        decl: ConstantVal,
        p: Obj,
        log_on_unused: Obj,
    ) -> R<()> {
        super::on_unused_instances_where(m, &decl, &pred_expr(&p), log_on_unused)
    }

    /// `collectUnnecessaryInstanceBinderIdxsWhere p e` (private, `MetaM`).
    #[lean_obj::lean_export(
        "_private.Lean.Linter.Extra.UnusedDecidableInType.0.Lean.Linter.Extra.UnusedDecidableInType.collectUnnecessaryInstanceBinderIdxsWhere",
        boxed
    )]
    pub fn collect_unnecessary_instance_binder_idxs_where(
        m: &mut crate::meta::basic::MetaM<'_>,
        p: Obj,
        e: Expr,
    ) -> R<LArray<Nat>> {
        Ok(LArray::from_vec(
            super::collect_unnecessary_instance_binder_idxs_where(m, &pred_expr(&p), &e)?
                .into_iter()
                .map(Nat::small)
                .collect(),
        ))
    }

    fn pred_name(p: &Obj) -> impl Fn(&Name) -> bool + '_ {
        move |n: &Name| {
            Closure::from_obj(p.clone())
                .into_apply1(n.clone().into_obj())
                .unbox()
                == Some(1)
        }
    }
    fn pred_expr(p: &Obj) -> impl Fn(&Expr) -> bool + '_ {
        move |e: &Expr| {
            Closure::from_obj(p.clone())
                .into_apply1(e.clone().into_obj())
                .unbox()
                == Some(1)
        }
    }

    /// `Expr.isAppOrForallOfConstP` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Linter.Extra.UnusedDecidableInType.0.Lean.Expr.isAppOrForallOfConstP",
        boxed
    )]
    pub fn is_app_or_forall_of_const_p(p: Obj, ty: Expr) -> bool {
        super::is_app_or_forall_of_const_p(&pred_name(&p), &ty)
    }
    /// `Expr.hasInstanceBinderOf` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Linter.Extra.UnusedDecidableInType.0.Lean.Expr.hasInstanceBinderOf",
        boxed
    )]
    pub fn has_instance_binder_of(p: Obj, e: Expr) -> bool {
        super::has_instance_binder_of(&pred_expr(&p), &e)
    }
    /// `Expr.getUnusedForallInstanceBinderIdxsWhere.go` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Linter.Extra.UnusedDecidableInType.0.Lean.Expr.getUnusedForallInstanceBinderIdxsWhere.go"
    )]
    pub fn get_unused_forall_instance_binder_idxs_where_go(
        p: Obj,
        body: Expr,
        current: Nat,
        acc: LArray<Nat>,
    ) -> LArray<Nat> {
        let acc: Vec<Nat> = acc.iter().cloned().collect();
        LArray::from_vec(super::get_unused_forall_instance_binder_idxs_where_go(
            &pred_expr(&p),
            &body,
            current,
            acc,
        ))
    }
    /// `Expr.getUnusedForallInstanceBinderIdxsWhere` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Linter.Extra.UnusedDecidableInType.0.Lean.Expr.getUnusedForallInstanceBinderIdxsWhere"
    )]
    pub fn get_unused_forall_instance_binder_idxs_where(p: Obj, e: Expr) -> LArray<Nat> {
        LArray::from_vec(super::get_unused_forall_instance_binder_idxs_where_go(
            &pred_expr(&p),
            &e,
            Nat::small(0),
            Vec::new(),
        ))
    }
    /// `Environment.findTheoremConstVal?` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Linter.Extra.UnusedDecidableInType.0.Lean.Environment.findTheoremConstVal?",
        boxed
    )]
    pub fn find_theorem_const_val_q(
        env: LeanEnvironment,
        decl: Name,
        skip_realize: bool,
    ) -> lean_types::Option<ConstantVal> {
        match super::find_theorem_const_val_q(&env, decl, skip_realize) {
            Some(v) => lean_types::Option::some(v),
            None => lean_types::Option::none(),
        }
    }
    /// `findConstValOfKind? env p decl skipRealize` (private), `p` a Lean `ConstantKind → Bool`
    /// (inlined user code of `findTheoremConstVal?` calls it by name).
    #[lean_obj::lean_export(
        "_private.Lean.Linter.Extra.UnusedDecidableInType.0.Lean.Environment.findConstValOfKind?",
        boxed
    )]
    pub fn find_const_val_of_kind_q(
        env: LeanEnvironment,
        p: Obj,
        decl: Name,
        skip_realize: bool,
    ) -> lean_types::Option<ConstantVal> {
        let p = Closure::from_obj(p);
        let holds = |k: ConstantKind| p.apply1(Obj::boxed(k as usize)).unbox() == Some(1);
        match super::find_const_val_of_kind_q(&env, &holds, decl, skip_realize) {
            Some(v) => lean_types::Option::some(v),
            None => lean_types::Option::none(),
        }
    }
    /// `getTheorems` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Linter.Extra.UnusedDecidableInType.0.Lean.Linter.Extra.UnusedDecidableInType.getTheorems"
    )]
    pub fn get_theorems(t: InfoTree, env: LeanEnvironment) -> lean_types::List<ConstantVal> {
        lean_types::List::from_vec(super::get_theorems(t, &env))
    }
    /// `isDecidableVariant` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Linter.Extra.UnusedDecidableInType.0.Lean.Linter.Extra.UnusedDecidableInType.isDecidableVariant",
        boxed
    )]
    pub fn is_decidable_variant(ty: Expr) -> bool {
        super::is_decidable_variant(&ty)
    }
    /// `unusedInstancesMsg` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Linter.Extra.UnusedDecidableInType.0.Lean.Linter.Extra.UnusedDecidableInType.unusedInstancesMsg"
    )]
    pub fn unused_instances_msg(
        decl_name: Name,
        params: LArray<lean_types::lean::linter::extra::unused_decidable_in_type::Parameter>,
    ) -> MessageData {
        super::unused_instances_msg(
            decl_name,
            &params
                .iter()
                .map(|p| p.clone().into_obj())
                .collect::<Vec<_>>(),
        )
    }
    /// `unusedDecidableInTypeLinter._lam_0` (the linter body under `withSetOptionIn`).
    #[lean_obj::lean_export(
        "Lean.Linter.Extra.UnusedDecidableInType.unusedDecidableInTypeLinter._lam_0",
        via = "Lean.Elab.Command.CommandElabM",
        boxed
    )]
    pub fn lam_0(m: &mut CommandM<'_>, _x: &Obj) -> R<Obj> {
        super::run(m).map(|()| Obj::boxed(0))
    }
    /// `instToMessageDataParameter._lam_0` (private): `toMessageData param`.
    #[lean_obj::lean_export(
        "_private.Lean.Linter.Extra.UnusedDecidableInType.0.Lean.Linter.Extra.UnusedDecidableInType.instToMessageDataParameter._lam_0"
    )]
    pub fn inst_to_message_data_parameter_lam_0(
        param: lean_types::lean::linter::extra::unused_decidable_in_type::Parameter,
    ) -> MessageData {
        super::parameter_to_message_data(&param.into_obj())
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first use,
/// and kept persistent.
pub mod lean_consts {
    lean_obj::import! {
        pap fn to_message_data_parameter_pap() -> lean_obj::closure::Closure =
            "l___private_Lean_Linter_Extra_UnusedDecidableInType_0__Lean_Linter_Extra_UnusedDecidableInType_instToMessageDataParameter___lam__0" / 1;
    }
    // `private instance : ToMessageData Parameter`: a one-field class, so the instance is its
    // function.
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Linter.Extra.UnusedDecidableInType.0.Lean.Linter.Extra.UnusedDecidableInType.instToMessageDataParameter", module = "Lean.Linter.Extra.UnusedDecidableInType")] pub c_l_lean_linter_extra_unuseddecidableintype_insttomessagedataparameter "_private.Lean.Linter.Extra.UnusedDecidableInType.0.Lean.Linter.Extra.UnusedDecidableInType.instToMessageDataParameter" = {
        lean_obj::cst::obj(to_message_data_parameter_pap())
    } }
}
