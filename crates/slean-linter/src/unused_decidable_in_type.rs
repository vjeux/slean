//! Port of Lean v4.36.0's `src/Lean/Linter/Extra/UnusedDecidableInType.lean` (Copyright Lean FRO,
//! Apache 2.0) on lean-obj's safe API: the off-by-default `linter.extra.unusedDecidableInType`,
//! which flags theorems taking `Decidable*` instances their statement does not use. The pure
//! binder analyses, the theorem collection, the messages and the linter body are ported; the
//! telescope-based usage analysis (`onUnusedInstancesWhere`) stays compiled.

#![forbid(unsafe_code)]

use lean_containers::persistent_array::PersistentArrayExt;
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

type R<T> = Result<T, Exception>;

fn name(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}

lean_obj::import! {
    /// `getLinterOptions` at `CommandElabM`, as compiled `unusedDecidableInTypeLinter` specializes it.
    fn get_linter_options(m: &mut CommandM<'_>) -> Result<LinterOptions, Exception> =
        "l_Lean_Linter_getLinterOptions___at___00Lean_Linter_Extra_UnusedDecidableInType_unusedDecidableInTypeLinter_spec__0"(m..2);
    /// `getInfoTrees` at `CommandElabM`, as compiled `unusedDecidableInTypeLinter` specializes it.
    fn get_info_trees(m: &mut CommandM<'_>) -> Result<PersistentArray<InfoTree>, Exception> =
        "l_Lean_Elab_getInfoTrees___at___00Lean_Linter_Extra_UnusedDecidableInType_unusedDecidableInTypeLinter_spec__1"(m..2);
    /// `liftTermElabM x` at `CommandElabM`.
    fn lift_term_elab_m(m: &mut CommandM<'_>, x: Obj) -> Result<Obj, Exception> =
        "l_Lean_Elab_Command_liftTermElabM___redArg"(x, m..2);
    /// `onUnusedInstancesWhere decl p logOnUnused` (private, `TermElabM`).
    fn on_unused_instances_where(m: &mut TermM<'_>, decl: ConstantVal, p: Obj, log_on_unused: Obj) -> Result<Obj, Exception> =
        "l___private_Lean_Linter_Extra_UnusedDecidableInType_0__Lean_Linter_Extra_UnusedDecidableInType_onUnusedInstancesWhere"(decl, p, log_on_unused, m..6);
    /// `logLintIf` at `TermElabM`, as compiled `unusedDecidableInTypeLinter` specializes it.
    fn log_lint_if(m: &mut TermM<'_>, opt: Obj, stx: Syntax, msg: MessageData) -> Result<Obj, Exception> =
        "l_Lean_Linter_logLintIf___at___00Lean_Linter_Extra_UnusedDecidableInType_unusedDecidableInTypeLinter_spec__2"(opt, stx, msg, m..6);
    /// `getDeclsByBody t`.
    fn get_decls_by_body(t: InfoTree) -> lean_types::List<Name> = "l_Lean_Linter_getDeclsByBody";
    /// `isDecidableVariant` as a predicate closure.
    pap fn is_decidable_variant_pap() -> Closure =
        "l___private_Lean_Linter_Extra_UnusedDecidableInType_0__Lean_Linter_Extra_UnusedDecidableInType_isDecidableVariant___boxed" / 1;
}

lean_obj::global! {
    /// `linter.extra.unusedDecidableInType : Lean.Option Bool`.
    pub static LINTER_UNUSED_DECIDABLE_IN_TYPE: Obj = "l_Lean_Linter_Extra_linter_extra_unusedDecidableInType";
}

fn cleanup(e: &Expr) -> Expr {
    lean_calls::lean::expr::cleanup_annotations(e.clone())
}

/// `isAppOrForallOfConstP p type`: `type` (or the result of its foralls) applies a constant
/// satisfying `p`, annotations cleaned up and metadata ignored.
pub fn is_app_or_forall_of_const_p(p: &dyn Fn(&Name) -> bool, ty: &Expr) -> bool {
    let head = lean_calls::lean::expr::get_app_fn_prime(&cleanup(ty));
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
                && !lean_calls::lean::expr::has_loose_b_var(body, &Nat::small(0))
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
    let found = lean_calls::lean::environment::find_async_q(env.clone(), decl, skip_realize);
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
    lean_calls::lean::message::string_to_message_data(LString::new(t))
}

fn nat_msg(n: Nat) -> MessageData {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    lean_calls::lean::message::of_format(Format::text(lean_calls::init::data::repr::repr_fast(n)))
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
            let m0 = MessageData::compose(s("["), lean_calls::lean::message::of_expr(t.clone()));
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
        lean_calls::lean::message::of_const_name(decl_name, false),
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
    let list = items
        .into_iter()
        .fold(lean_calls::lean::message::NIL.get().clone(), |acc, x| {
            MessageData::compose(acc, MessageData::compose(s("\n  • "), x))
        });
    MessageData::compose(m0, list)
}

/// `unusedDecidableInTypeLinter.run`'s body (`unusedDecidableInTypeLinter._lam_0`).
pub fn run(m: &mut CommandM<'_>) -> R<()> {
    use lean_types::lean::elab::command::StateApi as _;
    use lean_types::lean::elab::info_tree::types::InfoStateApi as _;
    let lo = get_linter_options(m)?;
    let enabled = m.with_state(|st| st.info_state().enabled());
    if !(crate::init::get_linter_value(
        &name(&["linter", "extra", "unusedDecidableInType"]),
        false,
        &lo,
    ) && enabled)
    {
        return Ok(());
    }
    if m.with_state(|st| lean_calls::lean::message::has_errors(st.messages())) {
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
                !lean_calls::lean::data::name::is_prefix_of(
                    &decidable,
                    &lean_calls::lean::private_name::private_to_user_name(thm.name().clone()),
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
                        |tm, c, a| {
                            let thm_name = Name::from_obj(c[0].clone());
                            let params: Vec<Obj> = LArray::<Obj>::from_obj(a[0].clone())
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
                    on_unused_instances_where(
                        tm,
                        thm.clone(),
                        is_decidable_variant_pap().into_obj(),
                        log.into_obj(),
                    )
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

    fn pred_name(p: &Obj) -> impl Fn(&Name) -> bool + '_ {
        move |n: &Name| {
            Closure::from_obj(p.clone())
                .apply1(n.clone().into_obj())
                .unbox()
                == Some(1)
        }
    }
    fn pred_expr(p: &Obj) -> impl Fn(&Expr) -> bool + '_ {
        move |e: &Expr| {
            Closure::from_obj(p.clone())
                .apply1(e.clone().into_obj())
                .unbox()
                == Some(1)
        }
    }

    /// `Expr.isAppOrForallOfConstP` (private).
    pub fn is_app_or_forall_of_const_p(p: Obj, ty: Expr) -> bool {
        super::is_app_or_forall_of_const_p(&pred_name(&p), &ty)
    }
    /// `Expr.hasInstanceBinderOf` (private).
    pub fn has_instance_binder_of(p: Obj, e: Expr) -> bool {
        super::has_instance_binder_of(&pred_expr(&p), &e)
    }
    /// `Expr.getUnusedForallInstanceBinderIdxsWhere.go` (private).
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
    pub fn get_unused_forall_instance_binder_idxs_where(p: Obj, e: Expr) -> LArray<Nat> {
        LArray::from_vec(super::get_unused_forall_instance_binder_idxs_where_go(
            &pred_expr(&p),
            &e,
            Nat::small(0),
            Vec::new(),
        ))
    }
    /// `Environment.findTheoremConstVal?` (private).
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
    /// `getTheorems` (private).
    pub fn get_theorems(t: InfoTree, env: LeanEnvironment) -> lean_types::List<ConstantVal> {
        lean_types::List::from_vec(super::get_theorems(t, &env))
    }
    /// `isDecidableVariant` (private).
    pub fn is_decidable_variant(ty: Expr) -> bool {
        super::is_decidable_variant(&ty)
    }
    /// `unusedInstancesMsg` (private).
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
    pub fn lam_0(m: &mut CommandM<'_>, _x: &Obj) -> R<Obj> {
        super::run(m).map(|()| Obj::boxed(0))
    }
}
