//! `Lean.Meta.Tactic.Constructor` (`Lean/Meta/Tactic/Constructor.lean`): `constructor`, which applies
//! the first constructor of the target's inductive type that applies.

use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::expr_util::app_fn_args;
use crate::tactic::meta::tactic::apply::{apply, match_const_induct};
use crate::tactic::meta::tactic::util::{check_not_assigned, get_type_prime, throw_tactic_ex};
use crate::tactic::names;
use lean_obj::LeanStatic;
use lean_types::List;
use lean_types::init::meta::defs::ApplyConfig;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprApi, MVarId};
use lean_types::lean::message::MessageData;

static NAME_CONSTRUCTOR: LeanStatic<Name> = LeanStatic::new();
static MSG_NOT_INDUCTIVE: LeanStatic<MessageData> = LeanStatic::new();
static MSG_NO_CTOR: LeanStatic<MessageData> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    NAME_CONSTRUCTOR.set(names::simple("constructor"));
    MSG_NOT_INDUCTIVE.set(calls::string_to_message_data(
        "target is not an inductive datatype",
    ));
    MSG_NO_CTOR.set(calls::string_to_message_data(
        "no applicable constructor found",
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

/// `mvarId.constructor cfg`.
#[allow(unreachable_code)]
pub fn constructor(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    cfg: &ApplyConfig,
) -> MetaResult<List<MVarId>> {
    // spec 036 FR4: held on <= v4.34 (it differs there): Rust callers reach the compiled original.

    Ok(constructor_core(m, mvar_id, cfg, false)?.0)
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.MVarId.constructor", boxed)]
    pub fn constructor(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        cfg: ApplyConfig,
    ) -> MetaResult<List<MVarId>> {
        crate::tactic::init_ports();
        super::constructor(m, &mvar_id, &cfg)
    }
}
