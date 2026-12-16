//! Port of `tryURefl` and `getConstUnfoldEqnFor?` from Lean v4.36.0's
//! `src/Lean/Elab/PreDefinition/EqUnfold.lean` (Copyright Lean FRO, Apache 2.0).

use crate::core::rt::CoreOps;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::MVarId;
use lean_types::monad::MetaM;
use lean_types::prelude::*;

/// `tryURefl mvarId`: whether `rfl`, with smart unfolding off, closes the goal.
pub fn try_u_refl(m: &mut MetaM<'_>, mvar_id: MVarId) -> Result<bool, Exception> {
    let f = |o: lean_types::lean::data::options::Options| {
        crate::data::data::options::set_bool(
            o,
            crate::elab::options::name_of(&["smartUnfolding"]),
            false,
        )
    };
    let ctx = m
        .inner_mut()
        .with_options_unrestricted(f, |core| core.ctx().clone());
    m.with_inner(
        |core| core.rebind(&ctx),
        |m| match crate::meta::meta_tactic::refl::exports::refl(m, mvar_id, true) {
            Ok(_) => Ok(true),
            Err(ex) if !crate::core::rt::trace::is_uncatchable(&ex) => Ok(false),
            Err(ex) => Err(ex),
        },
    )
}

slean_version::if_lt_4_37! {
/// `Unexpected unfold theorem type {type}`.
fn unexpected_unfold_type<T>(
    m: &mut MetaM<'_>,
    ty: &lean_types::lean::expr::Expr,
) -> Result<T, Exception> {
    use lean_types::lean::message::{MessageData, MessageDataApi};
    let msg = MessageData::compose(
        crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(
            "Unexpected unfold theorem type ",
        )),
        crate::data::vocab::message_format::of_expr_port(ty.clone()),
    );
    crate::elab::port_util::throw_error(m, msg)
}
}

slean_version::if_ge_4_37! {
    lean_obj::import! {
        /// `getConstUnfoldEqnFor? declName`: v4.37's compiled original (its port is held there).
        fn get_const_unfold_eqn_for_q_v437(m: &mut MetaM<'_>, decl_name0: lean_types::init::prelude::Name) -> core::result::Result<lean_types::Option<lean_types::init::prelude::Name>, lean_types::lean::exception::Exception> = "l_Lean_Meta_getConstUnfoldEqnFor_x3f"(decl_name0, m..4);
    }
}

/// `getConstUnfoldEqnFor? declName`: the `f.eq_unfold` theorem `f = fun xs => rhs` built (by
/// `realizeConst`, with the definition's equation options) on the unfolding theorem
/// `f.eq_def : ∀ xs, f xs = rhs`, by `rfl` when it holds without smart unfolding, else by
/// `funext` over the unfolding theorem; none without an unfolding theorem.
pub fn get_const_unfold_eqn_for_q(
    m: &mut MetaM<'_>,
    decl_name: lean_types::init::prelude::Name,
) -> Result<lean_types::Option<lean_types::init::prelude::Name>, Exception> {
    // Held on v4.37 (its rfl proof unfolds the declaration once there, `Elab.Eqns.tryURefl`): Rust
    // callers (the reserved-name action) reach the compiled original.
    slean_version::if_else_ge_4_37!({
        get_const_unfold_eqn_for_q_v437(m, decl_name)
    } else {{
    use lean_obj::Value;
    let unfold = crate::meta::eqns::exports::get_unfold_eqn_for_q(m, decl_name.clone(), true)?;
    if unfold.get().is_none() {
        let d = decl_name.clone();
        crate::core::rt::trace::trace(m, &crate::elab::options::name_of(&["ReservedNameAction"]), || {
            use lean_types::lean::message::{MessageData, MessageDataApi};
            MessageData::compose(
                MessageData::compose(
                    crate::data::vocab::message_format::string_to_message_data_port(
                        lean_obj::LString::new("getConstUnfoldEqnFor? "),
                    ),
                    crate::data::vocab::message::message_of_name(d),
                ),
                crate::data::vocab::message_format::string_to_message_data_port(
                    lean_obj::LString::new(" failed, no unfold theorem available"),
                ),
            )
        })?;
        return Ok(lean_types::Option::none());
    }
    let name = crate::meta::eqns::exports::mk_eq_like_name_for(
        m.inner().env().clone(),
        decl_name.clone(),
        crate::lean_globals::lean::meta::eqns::EQ_UNFOLD_THM_SUFFIX
            .get()
            .clone(),
    );
    // run by realizeConst, maybe elsewhere: its Lean values are captures (spec 003 FR13)
    let caps = vec![decl_name.clone().into_obj(), name.clone().into_obj()];
    let act = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
        caps,
        0,
        |m, caps, _| {
            let decl_name = lean_types::init::prelude::Name::cast_ref(&caps[0]).clone();
            let name = lean_types::init::prelude::Name::cast_ref(&caps[1]).clone();
            let body =
                lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
                    vec![decl_name.clone().into_obj(), name.into_obj()],
                    0,
                    |m, caps, _| {
                        let decl_name = lean_types::init::prelude::Name::cast_ref(&caps[0]).clone();
                        let name = lean_types::init::prelude::Name::cast_ref(&caps[1]).clone();
                        const_unfold_act(m, decl_name, name)
                            .map(|()| lean_obj::Obj::boxed(0))
                            .map_err(|e| e.into_obj())
                    },
                );
            crate::meta::eqns::exports::with_eqn_options_e(m, decl_name, body.into_obj())
                .map_err(|e| e.into_obj())
        },
    );
    crate::meta::realize::exports::realize_const(m, decl_name, name.clone(), act.into_obj())?;
    Ok(lean_types::Option::some(name))
    }})
}

slean_version::if_lt_4_37! {
/// `getConstUnfoldEqnFor?`'s realization.
fn const_unfold_act(
    m: &mut MetaM<'_>,
    decl_name: lean_types::init::prelude::Name,
    name: lean_types::init::prelude::Name,
) -> Result<(), Exception> {
    use lean_types::init::prelude::Name;
    use lean_types::lean::declaration::{
        ConstantVal, ConstantValApi, Declaration, DeclarationApi, TheoremVal, TheoremValApi,
    };
    use crate::meta::basic::MetaOps;
    // we have to call `getUnfoldEqnFor?` again to make `unfoldEqnName` available in this context
    let Some(unfold) = crate::meta::eqns::exports::get_unfold_eqn_for_q(m, decl_name.clone(), true)?
        .get()
        .cloned()
    else {
        let msg = lean_calls::init::util::mk_panic_message_with_decl(
            &lean_obj::LString::new("Lean.Elab.PreDefinition.EqUnfold"),
            &lean_obj::LString::new("Lean.Meta.getConstUnfoldEqnFor?"),
            lean_obj::Nat::from_u64(33),
            lean_obj::Nat::from_u64(74),
            &lean_obj::LString::new("unreachable code has been reached"),
        );
        use lean_types::init::prelude::InhabitedApi;
        let _: lean_obj::Obj = lean_calls::init::prelude::panic_core(
            &lean_types::init::prelude::Inhabited::mk(lean_obj::Obj::boxed(0)),
            msg,
        );
        return Err(
            crate::lean_globals::lean::exception::INST_INHABITED_EXCEPTION
                .get()
                .default()
                .clone(),
        );
    };
    let info = {
        use crate::core::rt::CoreOps;
        match crate::meta::imports::environment_find_q(&m.inner().env(), &unfold) {
            Some(c) => c,
            None => {
                return crate::core::rt::monad_env::throw_unknown_constant::<_, lean_obj::Obj>(
                    m,
                    unfold.clone(),
                )
                .map(|_| ());
            }
        }
    };
    let info_ty = crate::data::vocab::declaration::ci_type(&info);
    let ty = m.forall_telescope(info_ty.clone(), false, |m, xs, eq| {
        let Some((_, lhs, rhs)) =
            crate::data::util::recognizers::eq_q(&eq)
                .get()
                .cloned()
                .map(|t| {
                    use lean_types::ProdApi;
                    let (a, rest) = (t.fst().clone(), t.snd().clone());
                    (a, rest.fst().clone(), rest.snd().clone())
                })
        else {
            return unexpected_unfold_type(m, &info_ty);
        };
        let head = crate::data::vocab::expr::get_app_fn(&lhs);
        if !crate::data::vocab::expr::is_const_of(&head, &decl_name) {
            return unexpected_unfold_type(m, &info_ty);
        }
        let args = crate::data::vocab::expr::get_app_args(lhs.clone());
        let same = args.len() == xs.len()
            && args
                .iter()
                .zip(xs.iter())
                .all(|(a, x)| slean_leanobj::expr_eq::expr_eqv(a, x));
        if !same {
            return unexpected_unfold_type(m, &info_ty);
        }
        let xs_arr = lean_obj::LArray::from_vec(xs.to_vec());
        let lam = crate::meta::imports::mk_lambda_fvars(
            m,
            &xs_arr,
            rhs,
            false,
            true,
            false,
            true,
            lean_types::lean::expr::BinderInfo::Implicit,
        )?;
        crate::meta::app_builder::mk_eq(m, head, lam)
    })?;
    let value = m.with_new_mctx_depth(false, |m| {
        let main =
            crate::meta::meta_basic::mk_fresh_expr_mvar(m, Some(ty.clone()), 2, Name::anonymous());
        let main_id = crate::data::vocab::expr::mvar_id_bang(&main);
        if try_u_refl(m, main_id)? {
            Ok(m.instantiate_mvars(main))
        } else {
            m.forall_telescope(info_ty.clone(), false, |m, xs, _| {
                let mut proof =
                    crate::elab::info_tree::main::mk_const_with_level_params(m.inner_mut(), &unfold)?;
                proof = crate::data::vocab::expr::mk_app_n(
                    proof,
                    &lean_obj::LArray::from_vec(xs.to_vec()),
                );
                for x in xs.iter().rev() {
                    proof = crate::meta::imports::mk_lambda_fvars(
                        m,
                        &lean_obj::LArray::from_vec(vec![x.clone()]),
                        proof,
                        false,
                        true,
                        false,
                        true,
                        lean_types::lean::expr::BinderInfo::Implicit,
                    )?;
                    proof = crate::meta::app_builder::mk_app_m(
                        m,
                        &crate::elab::options::name_of(&["funext"]),
                        &[proof],
                    )?;
                }
                Ok(proof)
            })
        }
    })?;
    let cval = ConstantVal::mk(
        name.clone(),
        crate::data::vocab::declaration::level_params(&info),
        ty,
    );
    let tval = TheoremVal::mk(cval, value, lean_types::List::from_vec(vec![name.clone()]));
    crate::env::add_decl::add_decl(m.inner_mut(), Declaration::thm_decl(tval), false)?;
    crate::meta::def_eq_attrib::infer_def_eq_attr(m, name)?;
    Ok(())
}
}
