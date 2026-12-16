//! `Lean.Meta.Tactic.Constructor` (`Lean/Meta/Tactic/Constructor.lean`): `constructor` (apply the
//! first constructor of the target's inductive type that applies) and `exists` (`existsIntro`).

use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::expr_util::{app_fn_args, mk_app_n};
use crate::tactic::meta::tactic::apply::{apply, default_config, match_const_induct};
use crate::tactic::meta::tactic::util::{check_not_assigned, get_type_prime, throw_tactic_ex};
use crate::tactic::names;
use lean_obj::LeanStatic;
use lean_types::List;
use lean_types::init::meta::defs::ApplyConfig;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprApi, MVarId};
use lean_types::lean::message::MessageData;
use lean_types::prelude::*;

static NAME_CONSTRUCTOR: LeanStatic<Name> = LeanStatic::new();
static NAME_EXISTS: LeanStatic<Name> = LeanStatic::new();
static MSG_NOT_INDUCTIVE: LeanStatic<MessageData> = LeanStatic::new();
static MSG_NO_CTOR: LeanStatic<MessageData> = LeanStatic::new();
static MSG_NOT_STRUCTURE: LeanStatic<MessageData> = LeanStatic::new();
static MSG_TWO_FIELDS: LeanStatic<MessageData> = LeanStatic::new();
static MSG_SUBGOALS: LeanStatic<MessageData> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    NAME_CONSTRUCTOR.set(names::simple("constructor"));
    NAME_EXISTS.set(names::simple("exists"));
    MSG_NOT_INDUCTIVE.set(calls::string_to_message_data(
        "target is not an inductive datatype",
    ));
    MSG_NO_CTOR.set(calls::string_to_message_data(
        "no applicable constructor found",
    ));
    MSG_NOT_STRUCTURE.set(calls::string_to_message_data(
        "target is not an inductive datatype with one constructor",
    ));
    MSG_TWO_FIELDS.set(calls::string_to_message_data(
        "constructor must have at least two fields",
    ));
    MSG_SUBGOALS.set(calls::string_to_message_data(
        "unexpected number of subgoals",
    ));
}

/// `mvarId.constructorCore cfg findAll`: `apply` with the first constructor that applies; the
/// new goals and the constructors that apply, in declaration order (only the first unless
/// `findAll`).
pub fn constructor_core(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    cfg: &ApplyConfig,
    find_all: bool,
) -> MetaResult<(List<MVarId>, Vec<Name>)> {
    m.with_mvar_context(mvar_id, |m| {
        check_not_assigned(m, mvar_id, NAME_CONSTRUCTOR.get())?;
        let target = get_type_prime(m, mvar_id)?;
        let Some((ctors, us)) = match_const_induct(m, &app_fn_args(&target).0) else {
            return throw_tactic_ex(
                m,
                NAME_CONSTRUCTOR.get(),
                mvar_id,
                Some(MSG_NOT_INDUCTIVE.get()),
            );
        };
        let mut matching = Vec::new();
        for ctor in ctors {
            // `withoutModifyingState do return (← observing? (mvarId.apply ...)).isSome`
            let s = m.save_state()?;
            let c = Expr::r#const(ctor.clone(), us.clone());
            let applies = lean_obj::except::try_catch(
                m,
                |m| apply(m, mvar_id, c, cfg, None).map(|_| true),
                |_, _| Ok(false),
            );
            m.restore(&s)?;
            if applies? {
                matching.push(ctor);
                if !find_all {
                    break;
                }
            }
        }
        let Some(ctor) = matching.first().cloned() else {
            return throw_tactic_ex(m, NAME_CONSTRUCTOR.get(), mvar_id, Some(MSG_NO_CTOR.get()));
        };
        let gs = apply(m, mvar_id, Expr::r#const(ctor, us), cfg, None)?;
        Ok((gs, matching))
    })
}

slean_version::if_lt_4_35! {
    lean_obj::import! {
        /// `Lean.MVarId.constructor mvarId cfg`: v4.33/v4.34's compiled original (the first constructor
        /// `apply` succeeds with, kept as is; there is no `constructorCore`), spec 036.
        fn constructor_v433(m: &mut MetaM<'_>, mvar_id0: lean_types::lean::expr::MVarId, cfg1: lean_types::init::meta::defs::ApplyConfig) -> core::result::Result<lean_types::List<lean_types::lean::expr::MVarId>, lean_types::lean::exception::Exception> = "l_Lean_MVarId_constructor"(mvar_id0, cfg1, m..4);
    }
}

/// `mvarId.constructor cfg`.
#[allow(unreachable_code)]
pub fn constructor(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    cfg: &ApplyConfig,
) -> MetaResult<List<MVarId>> {
    // spec 036 FR4: held on <= v4.34 (it differs there): Rust callers reach the compiled original.
    slean_version::if_lt_4_35! {
        return constructor_v433(m, mvar_id.clone(), cfg.clone());
    }
    Ok(constructor_core(m, mvar_id, cfg, false)?.0)
}

/// `mvarId.existsIntro w`: the constructor of the target's one-constructor type (with at least
/// two fields) applied with `w` as its second-to-last field.
pub fn exists_intro(m: &mut MetaM<'_>, mvar_id: &MVarId, w: Expr) -> MetaResult<MVarId> {
    m.with_mvar_context(mvar_id, |m| {
        check_not_assigned(m, mvar_id, NAME_EXISTS.get())?;
        let target = get_type_prime(m, mvar_id)?;
        let (f, args) = app_fn_args(&target);
        let Some((ctor, us, num_params, num_fields)) = calls::match_const_structure(m, &f) else {
            return throw_tactic_ex(m, NAME_EXISTS.get(), mvar_id, Some(MSG_NOT_STRUCTURE.get()));
        };
        if num_fields < 2 {
            return throw_tactic_ex(m, NAME_EXISTS.get(), mvar_id, Some(MSG_TWO_FIELDS.get()));
        }
        let params: Vec<Expr> = args.into_iter().take(num_params).collect();
        let ctor = mk_app_n(Expr::r#const(ctor, us), params);
        let ctor_type = m.infer_type(ctor.clone())?;
        let (mvars, _, _) =
            calls::forall_meta_telescope_reducing(m, ctor_type, Some(num_fields - 2))?;
        let f = mk_app_n(ctor, mvars);
        calls::check_app(m, f.clone(), w.clone())?;
        let gs = apply(m, mvar_id, Expr::app(f, w), &default_config(), None)?;
        let mut it = gs.iter();
        match (it.next(), it.next()) {
            (Some(g), None) => Ok(g.clone()),
            _ => throw_tactic_ex(m, NAME_EXISTS.get(), mvar_id, Some(MSG_SUBGOALS.get())),
        }
    })
}

/// The generated entries' signatures (ports.txt, src/gen/exports.rs).
pub mod exports {
    use super::*;
    use lean_obj::LArray;
    use lean_types::Prod;

    pub fn constructor_core(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        cfg: ApplyConfig,
        find_all: bool,
    ) -> MetaResult<Prod<List<MVarId>, LArray<Name>>> {
        crate::tactic::init_ports();
        let (gs, ctors) = super::constructor_core(m, &mvar_id, &cfg, find_all)?;
        Ok(Prod::new(gs, LArray::from_vec(ctors)))
    }

    pub fn constructor(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        cfg: ApplyConfig,
    ) -> MetaResult<List<MVarId>> {
        crate::tactic::init_ports();
        super::constructor(m, &mvar_id, &cfg)
    }

    pub fn exists_intro(m: &mut MetaM<'_>, mvar_id: MVarId, w: Expr) -> MetaResult<MVarId> {
        crate::tactic::init_ports();
        super::exists_intro(m, &mvar_id, w)
    }
}
