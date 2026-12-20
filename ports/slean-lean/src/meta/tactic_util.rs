//! `Lean.Meta.Tactic.Util` (`Lean/Meta/Tactic/Util.lean`): goal tags and types, tactic
//! exceptions, `admit`, hypothesis queries, `saturate`, `exactlyOne`, `inferInstance`,
//! `isSubsingleton`. Safe code over lean-types and `MetaOps`. In the Meta crate, where Lean's
//! module sits (it was slean-tactic's, which re-exports it): every crate above calls its ports
//! directly (spec 016). The module's options (`debug.terminalTacticsAsSorry`,
//! `tactic.skipAssignedInstances`) and its trace class are registered by its initializer.

use std::collections::HashSet;

use crate::m;
use crate::meta::basic::{LocalDeclExt, MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_obj::LeanLazy;
use lean_types::List;
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprApi, ExprView, FVarId, MVarId};
use lean_types::lean::local_context::{LocalDecl, LocalDeclView};
use lean_types::lean::message::{MessageData, MessageDataApi, MessageDataView};
use lean_types::prelude::*;

// The module's closed terms, built on first use.
static NAME_ADMIT: LeanLazy<Name> = LeanLazy::new(|| simple_name("admit"));
static NAME_INFER_INSTANCE: LeanLazy<Name> = LeanLazy::new(|| simple_name("infer_instance"));
static NAME_NESTED: LeanLazy<Name> = LeanLazy::new(|| simple_name("nested"));
static NAME_SUBSINGLETON: LeanLazy<Name> = LeanLazy::new(|| simple_name("Subsingleton"));
static MSG_ALREADY_ASSIGNED: LeanLazy<MessageData> = LeanLazy::new(|| {
    MessageData::compose(
        m!("The metavariable below has already been assigned"),
        calls::message_data_note(m!(
            "This likely indicates an internal error in this tactic or a prior one"
        )),
    )
});
static MSG_INFER_INSTANCE_FAILED: LeanLazy<MessageData> =
    LeanLazy::new(|| m!("`infer_instance` tactic failed to assign instance"));
static MSG_UNEXPECTED_GOALS: LeanLazy<MessageData> =
    LeanLazy::new(|| m!("unexpected number of goals"));

/// `` `s ``: `Name.str .anonymous s`.
fn simple_name(s: &str) -> Name {
    Name::str(Name::anonymous(), lean_obj::LString::new(s))
}

/// `throwError msg` in `MetaM`: the message with its context, at the current reference (the Meta
/// core's shared one).
pub use crate::meta::imports::throw_error_meta as throw_error;

/// `mvarId.getTag`.
pub fn get_tag(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<Name> {
    Ok(m.get_mvar_decl(mvar_id)?.user_name().clone())
}

/// `mvarId.setTag tag`.
pub fn set_tag(m: &mut MetaM<'_>, mvar_id: &MVarId, tag: Name) {
    m.modify_mctx(|mctx| calls::set_mvar_user_name(mctx, mvar_id, tag));
}

/// `appendTag tag suffix`.
pub fn append_tag(tag: &Name, suffix: &Name) -> Name {
    let suffix = calls::erase_macro_scopes(suffix);
    calls::modify_base(tag, move |base| calls::name_append(base, &suffix))
}

/// `appendTagSuffix mvarId suffix`.
pub fn append_tag_suffix(m: &mut MetaM<'_>, mvar_id: &MVarId, suffix: &Name) -> MetaResult<()> {
    let tag = get_tag(m, mvar_id)?;
    set_tag(m, mvar_id, append_tag(&tag, suffix));
    Ok(())
}

/// `mkFreshExprSyntheticOpaqueMVar type tag`.
pub fn mk_fresh_expr_synthetic_opaque_mvar(
    m: &mut MetaM<'_>,
    ty: Expr,
    tag: Name,
) -> MetaResult<Expr> {
    calls::mk_fresh_expr_synthetic_opaque_mvar(m, ty, tag)
}

/// `mkTacticExMsg tacticName mvarId msg`.
pub fn mk_tactic_ex_msg(tactic_name: &Name, mvar_id: &MVarId, msg: &MessageData) -> MessageData {
    m!(
        "Tactic `",
        tactic_name,
        "` failed: ",
        msg,
        "\n\n",
        MessageData::of_goal(mvar_id.clone())
    )
}

/// `throwTacticEx tacticName mvarId msg?`.
pub fn throw_tactic_ex<T>(
    m: &mut MetaM<'_>,
    tactic_name: &Name,
    mvar_id: &MVarId,
    msg: Option<&MessageData>,
) -> MetaResult<T> {
    let msg = match msg {
        None => m!(
            "Tactic `",
            tactic_name,
            "` failed\n\n",
            MessageData::of_goal(mvar_id.clone())
        ),
        Some(msg) => mk_tactic_ex_msg(tactic_name, mvar_id, msg),
    };
    throw_error(m, msg)
}

/// `MessageData.kind`: the tag of the outermost `tagged` under contexts, or anonymous.
fn message_kind(msg: &MessageData) -> Name {
    match msg.view() {
        MessageDataView::WithContext { a1, .. } | MessageDataView::WithNamingContext { a1, .. } => {
            message_kind(a1)
        }
        MessageDataView::Tagged { a0, .. } => a0.clone(),
        _ => Name::anonymous(),
    }
}

fn is_anonymous(n: &Name) -> bool {
    matches!(n.view(), NameView::Anonymous)
}
/// `throwNestedTacticEx tacticName ex`: the error rethrown as nested under `tacticName`, keeping
/// its tag (prefixed with `nested`).
pub fn throw_nested_tactic_ex<T>(
    m: &mut MetaM<'_>,
    tactic_name: &Name,
    ex: &Exception,
) -> MetaResult<T> {
    let nested = calls::exception_to_message_data(ex);
    let msg = m!(
        "Tactic `",
        tactic_name,
        "` failed with a nested error:\n",
        calls::exception_to_message_data(ex)
    );
    let kind = message_kind(&nested);
    let msg = if !is_anonymous(&kind) {
        MessageData::tagged(calls::name_append(NAME_NESTED.get(), &kind), msg)
    } else {
        msg
    };
    throw_error(m, msg)
}

/// `mvarId.isAssigned`.
pub fn is_assigned(m: &mut MetaM<'_>, mvar_id: &MVarId) -> bool {
    m.get_expr_mvar_assignment(mvar_id).is_some()
}

/// `mvarId.checkNotAssigned tacticName`.
pub fn check_not_assigned(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    tactic_name: &Name,
) -> MetaResult<()> {
    if is_assigned(m, mvar_id) {
        return throw_tactic_ex(m, tactic_name, mvar_id, Some(MSG_ALREADY_ASSIGNED.get()));
    }
    Ok(())
}

/// `mvarId.getType`.
pub fn get_type(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<Expr> {
    Ok(m.get_mvar_decl(mvar_id)?.r#type().clone())
}

/// `mvarId.getType'`: the type in weak head normal form, metavariables instantiated (after the
/// `whnf`, which can unfold local definitions that introduce metavariables).
pub fn get_type_prime(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<Expr> {
    let t = get_type(m, mvar_id)?;
    let t = m.whnf(t)?;
    Ok(m.instantiate_mvars(t))
}

/// `mvarId.admit synthetic`: assigns `sorryAx` (a labeled, unique sorry).
pub fn admit(m: &mut MetaM<'_>, mvar_id: &MVarId, synthetic: bool) -> MetaResult<()> {
    m.with_mvar_context(mvar_id, |m| {
        check_not_assigned(m, mvar_id, NAME_ADMIT.get())?;
        let ty = get_type(m, mvar_id)?;
        let val = calls::mk_labeled_sorry(m, ty, synthetic, true)?;
        calls::assign(m, mvar_id, val);
        Ok(())
    })
}

/// `mvarId.headBetaType`.
pub fn head_beta_type(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<()> {
    let t = calls::head_beta(get_type(m, mvar_id)?);
    calls::set_type(m, mvar_id, t);
    Ok(())
}

/// Removes the free variables of `e` (metavariables instantiated) from `candidates`.
fn remove_deps(m: &mut MetaM<'_>, e: Expr, candidates: &mut HashSet<FVarId>) {
    let e = m.instantiate_mvars(e);
    if e.has_fvar() {
        // `e.forEachWhere Expr.isFVar (modify ·.erase e.fvarId!)`: the order of erasures does not
        // matter.
        for_each_fvar(&e, &mut |id| {
            candidates.remove(id);
        });
    }
}

/// Visits the free variables of `e` (each shared subterm once).
fn for_each_fvar(e: &Expr, f: &mut impl FnMut(&FVarId)) {
    fn go(e: &Expr, f: &mut impl FnMut(&FVarId), seen: &mut lean_obj::PtrMap<Expr, ()>) {
        if !e.has_fvar() || seen.insert(e.clone(), ()).is_some() {
            return;
        }
        match e.view() {
            ExprView::Fvar { fvar_id } => f(fvar_id),
            ExprView::ForallE {
                binder_type, body, ..
            }
            | ExprView::Lam {
                binder_type, body, ..
            } => {
                go(binder_type, f, seen);
                go(body, f, seen);
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                go(r#type, f, seen);
                go(value, f, seen);
                go(body, f, seen);
            }
            ExprView::App { r#fn, arg } => {
                go(r#fn, f, seen);
                go(arg, f, seen);
            }
            ExprView::Mdata { expr, .. } => go(expr, f, seen),
            ExprView::Proj { r#struct, .. } => go(r#struct, f, seen),
            _ => {}
        }
    }
    go(e, f, &mut lean_obj::PtrMap::new())
}

/// `localDecl.value?` (`allowNondep := false`: a nondependent `ldecl` has no visible value).
fn decl_value(d: &LocalDecl) -> Option<Expr> {
    match d.view() {
        LocalDeclView::Ldecl {
            value,
            nondep: false,
            ..
        } => Some(value.clone()),
        _ => None,
    }
}

/// `mvarId.getNondepPropHyps`: the propositions of the local context nothing else depends on.
pub fn get_nondep_prop_hyps(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<Vec<FVarId>> {
    m.with_mvar_context(mvar_id, |m| {
        let mut candidates: HashSet<FVarId> = HashSet::new();
        for decl in calls::lctx_decls(m.lctx()) {
            if decl.is_implementation_detail() {
                continue;
            }
            remove_deps(m, decl.type_().clone(), &mut candidates);
            let value = decl_value(&decl);
            if let Some(v) = &value {
                remove_deps(m, v.clone(), &mut candidates);
            }
            if calls::is_prop(m, decl.type_().clone())? && value.is_none() {
                candidates.insert(decl.fvar_id().clone());
            }
        }
        let ty = get_type(m, mvar_id)?;
        remove_deps(m, ty, &mut candidates);
        if candidates.is_empty() {
            return Ok(Vec::new());
        }
        Ok(calls::lctx_decls(m.lctx())
            .iter()
            .filter(|d| candidates.contains(d.fvar_id()))
            .map(|d| d.fvar_id().clone())
            .collect())
    })
}

/// `saturate mvarId x`: applies `x` to `mvarId` and, recursively, to the goals it returns; the
/// goals it declined (`none`), in order.
pub fn saturate(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    x: &mut impl FnMut(&mut MetaM<'_>, &MVarId) -> MetaResult<Option<List<MVarId>>>,
) -> MetaResult<List<MVarId>> {
    fn go(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        x: &mut impl FnMut(&mut MetaM<'_>, &MVarId) -> MetaResult<Option<List<MVarId>>>,
        out: &mut Vec<MVarId>,
    ) -> MetaResult<()> {
        m.with_inc_rec_depth(|m| match x(m, &mvar_id)? {
            None => {
                out.push(mvar_id);
                Ok(())
            }
            Some(ids) => ids.iter().try_for_each(|id| go(m, id.clone(), x, out)),
        })
    }
    let mut out = Vec::new();
    go(m, mvar_id, x, &mut out)?;
    Ok(List::from_vec(out))
}

/// `exactlyOne mvarIds msg`.
pub fn exactly_one(
    m: &mut MetaM<'_>,
    mvar_ids: &List<MVarId>,
    msg: Option<&MessageData>,
) -> MetaResult<MVarId> {
    let mut it = mvar_ids.iter();
    match (it.next(), it.next()) {
        (Some(id), None) => Ok(id.clone()),
        _ => throw_error(m, msg.unwrap_or(MSG_UNEXPECTED_GOALS.get()).clone()),
    }
}

/// `ensureAtMostOne mvarIds msg`.
pub fn ensure_at_most_one(
    m: &mut MetaM<'_>,
    mvar_ids: &List<MVarId>,
    msg: Option<&MessageData>,
) -> MetaResult<Option<MVarId>> {
    let mut it = mvar_ids.iter();
    match (it.next(), it.next()) {
        (None, _) => Ok(None),
        (Some(id), None) => Ok(Some(id.clone())),
        _ => throw_error(m, msg.unwrap_or(MSG_UNEXPECTED_GOALS.get()).clone()),
    }
}

/// `getPropHyps`: the propositions of the local context.
pub fn get_prop_hyps(m: &mut MetaM<'_>) -> MetaResult<Vec<FVarId>> {
    let mut out = Vec::new();
    for decl in calls::lctx_decls(m.lctx()) {
        if !decl.is_implementation_detail() && calls::is_prop(m, decl.type_().clone())? {
            out.push(decl.fvar_id().clone());
        }
    }
    Ok(out)
}

/// `mvarId.inferInstance`.
pub fn infer_instance(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<()> {
    m.with_mvar_context(mvar_id, |m| {
        check_not_assigned(m, mvar_id, NAME_INFER_INSTANCE.get())?;
        let ty = get_type(m, mvar_id)?;
        let val = calls::synth_instance(m, ty)?;
        if !m.is_def_eq(Expr::mvar(mvar_id.clone()), val)? {
            return throw_tactic_ex(
                m,
                NAME_INFER_INSTANCE.get(),
                mvar_id,
                Some(MSG_INFER_INSTANCE_FAILED.get()),
            );
        }
        Ok(())
    })
}

/// `g.isSubsingleton`: whether `Subsingleton (← g.getType)` has an instance (any failure is
/// `false`, as Lean's `try … catch _`, which lets interrupts and runtime errors through).
pub fn is_subsingleton(m: &mut MetaM<'_>, g: &MVarId) -> MetaResult<bool> {
    lean_obj::except::try_catch(
        m,
        |m| {
            let ty = get_type(m, g)?;
            let app = calls::mk_app_m(m, NAME_SUBSINGLETON.get(), &[ty])?;
            calls::synth_instance(m, app)?;
            Ok(true)
        },
        |_, _| Ok(false),
    )
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).

pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.saturate", boxed)]
    pub fn saturate(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        x: lean_obj::Obj,
    ) -> MetaResult<List<MVarId>> {
        use lean_obj::Value;
        let x = lean_obj::closure::Closure::from_obj(x);
        super::saturate(m, mvar_id, &mut |m, g: &MVarId| {
            x.call(m, vec![g.clone().into_obj()])
                .map(|o| {
                    lean_types::Option::<List<MVarId>>::from_obj(o)
                        .get()
                        .cloned()
                })
                .map_err(lean_types::lean::exception::Exception::from_obj)
        })
    }
    use lean_obj::LArray;
    #[allow(unused_imports)]
    use lean_types::prelude::*;

    #[lean_obj::lean_export("Lean.Meta.throwNestedTacticEx", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn throw_nested_tactic_ex(
        m: &mut MetaM<'_>,
        tactic_name: Name,
        ex: &lean_types::lean::exception::Exception,
    ) -> MetaResult<lean_obj::Obj> {
        let ex = ex.clone();
        super::throw_nested_tactic_ex(m, &tactic_name, &ex)
    }

    pub fn throw_tactic_ex(
        m: &mut MetaM<'_>,
        tactic_name: Name,
        mvar_id: MVarId,
        msg: lean_types::Option<MessageData>,
    ) -> MetaResult<lean_obj::Obj> {
        super::throw_tactic_ex(m, &tactic_name, &mvar_id, msg.get())
    }

    #[lean_obj::lean_export("Lean.Meta.throwTacticEx", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn throw_tactic_ex_export(
        m: &mut MetaM<'_>,
        tactic_name: Name,
        mvar_id: MVarId,
        msg: &lean_types::Option<MessageData>,
    ) -> MetaResult<lean_obj::Obj> {
        super::throw_tactic_ex(m, &tactic_name, &mvar_id, msg.get())
    }

    #[lean_obj::lean_export("Lean.MVarId.getTag", boxed)]
    pub fn get_tag(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<Name> {
        super::get_tag(m, &mvar_id)
    }

    #[lean_obj::lean_export("Lean.MVarId.setTag", boxed, red_arg(x0, x1, x3 borrowed, void), red_arg_boxed)]
    pub fn set_tag(m: &mut MetaM<'_>, mvar_id: MVarId, tag: Name) -> MetaResult<()> {
        super::set_tag(m, &mvar_id, tag);
        Ok(())
    }

    #[lean_obj::lean_export("Lean.Meta.appendTag", boxed)]
    pub fn append_tag(tag: Name, suffix: &Name) -> Name {
        super::append_tag(&tag, suffix)
    }

    #[lean_obj::lean_export("Lean.Meta.appendTagSuffix", boxed)]
    pub fn append_tag_suffix(m: &mut MetaM<'_>, mvar_id: MVarId, suffix: &Name) -> MetaResult<()> {
        super::append_tag_suffix(m, &mvar_id, suffix)
    }

    #[lean_obj::lean_export("Lean.Meta.mkFreshExprSyntheticOpaqueMVar", boxed)]
    pub fn mk_fresh_expr_synthetic_opaque_mvar(
        m: &mut MetaM<'_>,
        ty: Expr,
        tag: Name,
    ) -> MetaResult<Expr> {
        super::mk_fresh_expr_synthetic_opaque_mvar(m, ty, tag)
    }

    #[lean_obj::lean_export("Lean.Meta.mkTacticExMsg", boxed)]
    pub fn mk_tactic_ex_msg(
        tactic_name: Name,
        mvar_id: MVarId,
        msg: &lean_types::Option<MessageData>,
    ) -> MessageData {
        match msg.get() {
            Some(md) => super::mk_tactic_ex_msg(&tactic_name, &mvar_id, md),
            None => m!(
                "Tactic `",
                &tactic_name,
                "` failed\n\n",
                MessageData::of_goal(mvar_id)
            ),
        }
    }

    #[lean_obj::lean_export("Lean.MVarId.checkNotAssigned", boxed)]
    pub fn check_not_assigned(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        tactic_name: Name,
    ) -> MetaResult<()> {
        super::check_not_assigned(m, &mvar_id, &tactic_name)
    }

    #[lean_obj::lean_export("Lean.MVarId.getType", boxed)]
    pub fn get_type(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<Expr> {
        super::get_type(m, &mvar_id)
    }

    #[lean_obj::lean_export("Lean.MVarId.getType'", boxed)]
    pub fn get_type_prime(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<Expr> {
        super::get_type_prime(m, &mvar_id)
    }

    #[lean_obj::lean_export("Lean.MVarId.admit", boxed)]
    pub fn admit(m: &mut MetaM<'_>, mvar_id: MVarId, synthetic: bool) -> MetaResult<()> {
        super::admit(m, &mvar_id, synthetic)
    }

    #[lean_obj::lean_export("Lean.MVarId.headBetaType", boxed)]
    pub fn head_beta_type(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<()> {
        super::head_beta_type(m, &mvar_id)
    }

    #[lean_obj::lean_export("Lean.MVarId.getNondepPropHyps", boxed)]
    pub fn get_nondep_prop_hyps(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<LArray<FVarId>> {
        Ok(LArray::from_vec(super::get_nondep_prop_hyps(m, &mvar_id)?))
    }

    #[lean_obj::lean_export("Lean.Meta.exactlyOne", boxed)]
    pub fn exactly_one(
        m: &mut MetaM<'_>,
        mvar_ids: &List<MVarId>,
        msg: MessageData,
    ) -> MetaResult<MVarId> {
        super::exactly_one(m, mvar_ids, Some(&msg))
    }

    #[lean_obj::lean_export("Lean.Meta.ensureAtMostOne", boxed)]
    pub fn ensure_at_most_one(
        m: &mut MetaM<'_>,
        mvar_ids: &List<MVarId>,
        msg: MessageData,
    ) -> MetaResult<lean_types::Option<MVarId>> {
        Ok(match super::ensure_at_most_one(m, mvar_ids, Some(&msg))? {
            Some(g) => lean_types::Option::some(g),
            None => lean_types::Option::none(),
        })
    }

    #[lean_obj::lean_export("Lean.Meta.getPropHyps", boxed)]
    pub fn get_prop_hyps(m: &mut MetaM<'_>) -> MetaResult<LArray<FVarId>> {
        Ok(LArray::from_vec(super::get_prop_hyps(m)?))
    }

    #[lean_obj::lean_export("Lean.MVarId.inferInstance", boxed)]
    pub fn infer_instance(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<()> {
        super::infer_instance(m, &mvar_id)
    }

    #[lean_obj::lean_export("Lean.MVarId.isSubsingleton", boxed)]
    pub fn is_subsingleton(m: &mut MetaM<'_>, g: MVarId) -> MetaResult<bool> {
        super::is_subsingleton(m, &g)
    }
}

/// `mkConstWithLevelParams c` at `MetaM`: `c` at its own universe parameters.
pub fn mk_const_with_level_params(m: &mut MetaM<'_>, c: &Name) -> MetaResult<Expr> {
    use lean_types::lean::declaration::ConstantValApi;
    let info = crate::core::rt::monad_env::get_const_info(m, c.clone())?;
    let cv = calls::constant_info_val(&info);
    let lvls: Vec<_> = cv
        .level_params()
        .iter()
        .map(|n| lean_types::lean::level::Level::param(n.clone()))
        .collect();
    Ok(Expr::r#const(c.clone(), List::from_vec(lvls)))
}

/// The calls of this module into the rest of Lean (they were slean-tactic's `calls`), each the
/// port of its declaration, called directly.
mod calls {
    use crate::meta::basic::{MetaM, MetaOps};
    use crate::meta::imports::MetaResult;
    use lean_obj::{LArray, Value};
    use lean_types::init::prelude::Name;
    use lean_types::lean::data::persistent_array::{PersistentArrayNode, PersistentArrayNodeView};
    use lean_types::lean::expr::{Expr, MVarId};
    use lean_types::lean::local_context::{LocalContext, LocalContextApi, LocalDecl};
    use lean_types::lean::message::MessageData;
    use lean_types::lean::metavar_context::{MetavarContext, MetavarKind};
    use lean_types::prelude::*;

    fn larray<T: Value + Clone>(xs: &[T]) -> LArray<T> {
        LArray::from_vec(xs.to_vec())
    }

    /// The local context's declarations, in order (`lctx.decls`' `some` entries).
    pub fn lctx_decls(lctx: &LocalContext) -> Vec<LocalDecl> {
        fn node(n: &PersistentArrayNode<lean_types::Option<LocalDecl>>, out: &mut Vec<LocalDecl>) {
            match n.view() {
                PersistentArrayNodeView::Node { cs } => cs.iter().for_each(|c| node(c, out)),
                PersistentArrayNodeView::Leaf { vs } => leaves(vs, out),
                _ => unreachable!(),
            }
        }
        fn leaves(vs: &LArray<lean_types::Option<LocalDecl>>, out: &mut Vec<LocalDecl>) {
            out.extend(vs.iter().filter_map(|d| d.get().cloned()));
        }
        let decls = lctx.decls();
        let mut out = Vec::new();
        node(decls.root(), &mut out);
        leaves(decls.tail(), &mut out);
        out
    }

    /// `isProp e`.
    pub fn is_prop(m: &mut MetaM<'_>, e: Expr) -> MetaResult<bool> {
        crate::meta::infer_type::exports::is_prop(m, e)
    }

    /// `mkFreshExprSyntheticOpaqueMVar type tag`.
    pub fn mk_fresh_expr_synthetic_opaque_mvar(
        m: &mut MetaM<'_>,
        ty: Expr,
        tag: Name,
    ) -> MetaResult<Expr> {
        crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
            m,
            lean_types::Option::some(ty),
            MetavarKind::SyntheticOpaque,
            tag,
        )
    }

    /// `mvarId.assign val`.
    pub fn assign(m: &mut MetaM<'_>, id: &MVarId, val: Expr) {
        m.modify_mctx(|mctx| {
            crate::data::vocab::metavar_context::assign_exp(mctx, id.clone(), val)
        });
    }

    /// `mctx.setMVarUserName mvarId userName`.
    pub fn set_mvar_user_name(
        mctx: MetavarContext,
        id: &MVarId,
        user_name: Name,
    ) -> MetavarContext {
        crate::data::vocab::metavar_context::set_mvar_user_name(mctx, id.clone(), user_name)
    }

    /// `mvarId.setType type`.
    pub fn set_type(m: &mut MetaM<'_>, id: &MVarId, ty: Expr) {
        // `setType` only updates the metavariable context.
        m.modify_mctx(|mctx| {
            crate::data::vocab::metavar_context::set_mvar_type(mctx, id.clone(), ty)
        });
    }

    /// `n.eraseMacroScopes`.
    pub fn erase_macro_scopes(n: &Name) -> Name {
        slean_init::core_data::init::prelude::name_erase_macro_scopes(n)
    }

    /// `n.modifyBase f` (Init/Meta/Defs.lean): `f` on the name under its macro scopes.
    pub fn modify_base(n: &Name, f: impl Fn(&Name) -> Name) -> Name {
        use lean_types::init::prelude::MacroScopesViewApi;
        if slean_init::core_data::init::prelude::name_has_macro_scopes(n) {
            let view = slean_init::core_data::init::prelude::extract_macro_scopes(n.clone());
            let base = f(view.name());
            slean_init::core_data::init::prelude::macro_scopes_view_review(view.with_name(base))
        } else {
            f(n)
        }
    }

    /// `a ++ b` for names (`Name.append`, macro scopes included).
    pub fn name_append(a: &Name, b: &Name) -> Name {
        slean_init::core_data::init::prelude::name_append(a.clone(), b.clone())
    }

    /// `MessageData.note msg`.
    pub fn message_data_note(msg: MessageData) -> MessageData {
        crate::data::vocab::message::message_note(msg)
    }

    /// `ex.toMessageData`.
    pub fn exception_to_message_data(ex: &lean_types::lean::exception::Exception) -> MessageData {
        crate::env::exception::to_message_data(ex.clone())
    }

    /// `mkLabeledSorry type synthetic unique`.
    pub fn mk_labeled_sorry(
        m: &mut MetaM<'_>,
        ty: Expr,
        synthetic: bool,
        unique: bool,
    ) -> MetaResult<Expr> {
        crate::meta::sorry::exports::mk_labeled_sorry(m, ty, synthetic, unique)
    }

    /// `e.headBeta`.
    pub fn head_beta(e: Expr) -> Expr {
        crate::data::vocab::expr2::head_beta(e)
    }

    /// `synthInstance type`.
    pub fn synth_instance(m: &mut MetaM<'_>, ty: Expr) -> MetaResult<Expr> {
        crate::meta::synth_instance::exports::synth_instance(m, ty, lean_types::Option::none())
    }

    /// `mkAppM constName args`.
    pub fn mk_app_m(m: &mut MetaM<'_>, c: &Name, args: &[Expr]) -> MetaResult<Expr> {
        crate::meta::app_builder::exports::mk_app_m(m, c.clone(), larray(args))
    }

    /// `info.toConstantVal`.
    pub fn constant_info_val(
        info: &lean_types::lean::declaration::ConstantInfo,
    ) -> lean_types::lean::declaration::ConstantVal {
        use lean_types::lean::declaration::ConstantInfoView;
        match info.view() {
            ConstantInfoView::AxiomInfo { val } => val.view().to_constant_val.clone(),
            ConstantInfoView::DefnInfo { val } => val.view().to_constant_val.clone(),
            ConstantInfoView::ThmInfo { val } => val.view().to_constant_val.clone(),
            ConstantInfoView::OpaqueInfo { val } => val.view().to_constant_val.clone(),
            ConstantInfoView::QuotInfo { val } => val.view().to_constant_val.clone(),
            ConstantInfoView::InductInfo { val } => val.view().to_constant_val.clone(),
            ConstantInfoView::CtorInfo { val } => val.view().to_constant_val.clone(),
            ConstantInfoView::RecInfo { val } => val.view().to_constant_val.clone(),
            _ => unreachable!(),
        }
    }
}
