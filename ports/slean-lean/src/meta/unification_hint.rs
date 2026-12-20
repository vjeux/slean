//! Port of Lean v4.36.0's `src/Lean/Meta/UnificationHint.lean` (Copyright Microsoft
//! Corporation, Apache 2.0) on SAFETY.md's safe API: `tryUnificationHints` (every failed
//! `isDefEq` step tries it both ways) and `decodeUnificationHint`. The `unification_hint`
//! attribute (`addUnificationHint`) stays compiled.

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::m;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_obj::{LArray, Nat};

crate::static_name! {
    N_EQ = "Eq";
    C_HINT = "Meta.isDefEq.hint";
}

/// `UnificationConstraint`.
struct Constraint {
    lhs: Expr,
    rhs: Expr,
}

/// `UnificationHint`.
struct Hint {
    pattern: Constraint,
    constraints: Vec<Constraint>,
}

/// `decodeConstraint e`: `e.eq?`.
fn decode_constraint(e: &Expr) -> Option<Constraint> {
    if !crate::data::vocab::expr::is_app_of_arity(e, N_EQ.get(), Nat::small(3)) {
        return None;
    }
    let args = e.get_app_args();
    Some(Constraint {
        lhs: args[1].clone(),
        rhs: args[2].clone(),
    })
}

/// `decodeUnificationHint e` (its error messages only reach the attribute, which stays compiled).
fn decode_unification_hint(e: &Expr) -> Option<Hint> {
    let mut cs = Vec::new();
    let mut e = e.clone();
    loop {
        match e.view() {
            ExprView::ForallE {
                binder_type, body, ..
            } => {
                let c = decode_constraint(binder_type)?;
                use lean_types::expr_data::ExprDataApi as _;
                if body.loose_bvar_range() > 0 {
                    return None;
                }
                cs.push(c);
                let b = body.clone();
                e = b;
            }
            _ => {
                let p = decode_constraint(&e)?;
                return Some(Hint {
                    pattern: p,
                    constraints: cs,
                });
            }
        }
    }
}

fn trace_hint(
    m: &mut MetaM<'_>,
    msg: impl FnOnce() -> crate::core::rt::message::MessageData,
) -> MetaResult<()> {
    if crate::core::rt::trace::is_tracing_enabled_for(m.inner(), C_HINT.get()) {
        let msg = msg();
        crate::core::rt::trace::add_trace(m, C_HINT.get(), msg)?;
    }
    Ok(())
}

/// `isDefEqPattern p e`: `withReducible <| Meta.isExprDefEqAux p e`.
fn is_def_eq_pattern(m: &mut MetaM<'_>, p: &Expr, e: &Expr) -> MetaResult<bool> {
    m.with_reducible(|m| crate::meta::expr_def_eq::is_expr_def_eq_aux_impl(m, p.clone(), e.clone()))
}

/// `tryUnificationHints.tryCandidate candidate`.
fn try_candidate(m: &mut MetaM<'_>, t: &Expr, s: &Expr, candidate: &Name) -> MetaResult<bool> {
    let cls = C_HINT.get().clone();
    let (c2, t2, s2) = (candidate.clone(), t.clone(), s.clone());
    crate::core::rt::trace::with_trace_node(
        m,
        &cls,
        crate::core::rt::trace::bool_trace_result,
        move |_, _| {
            Ok(m!(
                "hint ",
                c2.clone(),
                " at ",
                t2.clone(),
                " =?= ",
                s2.clone()
            ))
        },
        |m| {
            crate::meta::meta_basic::checkpoint_def_eq(m, true, |m| {
                let Some(cinfo) = crate::meta::imports::environment_find_q(&m.env(), candidate)
                else {
                    return crate::meta::imports::throw_unknown_constant::<lean_obj::Obj>(
                        m,
                        candidate.clone(),
                    )
                    .map(|_| unreachable!("a throw returned"));
                };
                let n = crate::data::vocab::declaration::level_params(&cinfo).len();
                let mut us = Vec::with_capacity(n);
                for _ in 0..n {
                    us.push(crate::meta::meta_basic::mk_fresh_level_mvar(m));
                }
                let val = crate::env::core_m_ops::instantiate_value_level_params(
                    m.inner_mut(),
                    &cinfo,
                    List::from_vec(us),
                    false,
                )?;
                let r = crate::meta::meta_telescope::exports::lambda_meta_telescope(
                    m,
                    &val,
                    &lean_types::Option::none(),
                )?;
                let xs: Vec<Expr> = r.fst().iter().cloned().collect();
                let bis: Vec<lean_types::lean::expr::BinderInfo> =
                    r.snd().fst().iter().map(|b| b.get()).collect();
                let body = r.snd().snd().clone();
                let cfg = m.config().with_unification_hints(false);
                let hint = crate::meta::imports::with_config(m, cfg, |m| {
                    let Some(hint) = decode_unification_hint(&body) else {
                        return Ok(None);
                    };
                    if is_def_eq_pattern(m, &hint.pattern.lhs, t)?
                        && is_def_eq_pattern(m, &hint.pattern.rhs, s)?
                    {
                        Ok(Some(hint))
                    } else {
                        Ok(None)
                    }
                })?;
                let Some(hint) = hint else {
                    return Ok(false);
                };
                trace_hint(m, || {
                    m!(candidate.clone(), " succeeded, applying constraints")
                })?;
                for c in &hint.constraints {
                    if !crate::meta::expr_def_eq::is_expr_def_eq_aux_impl(
                        m,
                        c.lhs.clone(),
                        c.rhs.clone(),
                    )? {
                        return Ok(false);
                    }
                }
                for (x, bi) in xs.iter().zip(bis.iter()) {
                    if *bi == lean_types::lean::expr::BinderInfo::InstImplicit {
                        let ty = m.infer_type(x.clone())?;
                        match crate::meta::synth_instance::try_synth_instance(m, ty, None)? {
                            crate::meta::basic::LOption::Some(val) => {
                                if !m.is_def_eq(x.clone(), val)? {
                                    return Ok(false);
                                }
                            }
                            _ => return Ok(false),
                        }
                    }
                }
                Ok(true)
            })
        },
        true,
        "",
    )
}

thread_local! {
    /// Per thread, for a term without metavariables or free variables: the options under which
    /// the hints' `getMatch` found no candidate for it, with the heartbeats the match counted, by
    /// the identities of the environment and the term (see [`try_unification_hints`]).
    static NO_HINT_MATCH: std::cell::RefCell<
        slean_rt::containers::id_memo::IdMemo<
            std::rc::Rc<std::cell::RefCell<Option<(lean_obj::Obj, u64)>>>,
        >,
    > = const { std::cell::RefCell::new(slean_rt::containers::id_memo::IdMemo::new()) };
}

/// `tryUnificationHints t s`.
///
/// `isDefEq` tries the hints on every failure, and simp's rewriting fails millions of times: on
/// core/simp's LocalHyps section, 980K calls (a tenth of its time) reduce the same terms to their
/// discrimination tree keys and find no candidate (core has one hint, `Not p =?= p → False`).
/// For a term without metavariables or free variables, `getMatch` under the hints' fixed
/// configuration depends only on the term, the environment (the tree, the definitions and their
/// reducibility) and the options. An empty result is recorded by the identities of the
/// environment and the term (lean_containers' IdMemo, which holds both, spec 010 FR24 and spec 003
/// FR17) with the options it was found under. The same term again under the same environment and
/// options has no candidate, so it fails without the match. A custom `canUnfold?` predicate
/// disables the record. Heartbeats count allocations (spec 001 FR5): a hit charges the heartbeats
/// the recorded match counted, as running it again would.
pub fn try_unification_hints(m: &mut MetaM<'_>, t: &Expr, s: &Expr) -> MetaResult<bool> {
    trace_hint(m, || m!(t.clone(), " =?= ", s.clone()))?;
    if !m.config_ref().unification_hints() {
        return Ok(false);
    }
    if t.is_mvar() {
        return Ok(false);
    }
    let hints = get_recorded_hints(m.inner_mut())?;
    use lean_types::lean::meta::unification_hint::UnificationHintsApi as _;
    let tree = hints.discr_tree().clone();
    let no_match = {
        use crate::core::rt::core_m::CoreOps as _;
        use lean_types::lean::meta::basic::ContextApi as _;
        let recordable = !t.has_mvar()
            && !t.has_fvar()
            && m.context().custom_can_unfold_predicate_q().get().is_none();
        recordable.then(|| {
            let env = m.inner().env();
            slean_rt::containers::id_memo::id_memoized(&NO_HINT_MATCH, env.obj(), t.obj(), || {
                std::rc::Rc::new(std::cell::RefCell::new(None))
            })
        })
    };
    let options = m.options().obj().clone();
    if let Some(rec) = &no_match
        && let Some((o, cost)) = rec.borrow().as_ref()
        && o.ptr_eq(&options)
    {
        slean_leanobj::abi::add_heartbeats(*cost);
        return Ok(false);
    }
    let h0 = slean_leanobj::abi::heartbeats();
    let candidates: LArray<Name> = {
        use lean_types::lean::meta::basic::ContextApi as _;
        crate::meta::derived_ctx::with_derived_ctx(
            m,
            crate::meta::derived_ctx::Site::UnificationHints,
            |ctx| {
                let cfg = crate::lean_globals::lean::meta::unification_hint::CONFIG
                    .get()
                    .clone();
                crate::core::rt::core_m::copy_of(ctx).with_keyed_config(cfg)
            },
            |m| crate::meta::discr_tree::main::get_match(m, &tree, t.clone()),
        )?
    };
    if candidates.is_empty()
        && let Some(rec) = no_match
    {
        let cost = slean_leanobj::abi::heartbeats().saturating_sub(h0);
        *rec.borrow_mut() = Some((options, cost));
    }
    for c in candidates.iter() {
        if try_candidate(m, t, s, c)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// `UnificationHints.add hints e`: `e.val` inserted under `e.keys`
/// (`DiscrTree.insertKeyValue`, values compared with `Name`'s `BEq`).
pub fn unification_hints_add(
    hints: lean_types::lean::meta::unification_hint::UnificationHints,
    e: &lean_types::lean::meta::unification_hint::UnificationHintEntry,
) -> lean_types::lean::meta::unification_hint::UnificationHints {
    use lean_types::lean::meta::unification_hint::{
        UnificationHintEntryApi as _, UnificationHintsApi as _,
    };
    // A one-field structure is its field (unboxed): the tree moves out of `hints` instead of being
    // cloned, so an exclusive tree is updated in place.
    let tree: lean_types::lean::meta::discr_tree::types::DiscrTree<Obj> =
        lean_types::lean::meta::discr_tree::types::DiscrTree::from_obj(hints.into_obj());
    let tree = lean_obj::retype(crate::meta::discr_tree::basic::exports::insert_key_value(
        lean_obj::retype(
            slean_init::lean_globals::init::prelude::INST_B_EQ
                .get()
                .clone(),
        ),
        tree,
        e.keys().clone(),
        lean_obj::Value::into_obj(e.val().clone()),
    ));
    lean_types::lean::meta::unification_hint::UnificationHints::mk(tree)
}

/// `addUnificationHint declName kind`: in a new metavariable depth, the definition's body after
/// its lambda telescope (as metavariables) decoded into a hint (Lean's decoding errors thrown),
/// its pattern's left side indexed under the module's configuration, the hint validated, and the
/// entry added at the attribute kind.
pub fn add_unification_hint(m: &mut MetaM<'_>, decl_name: &Name, kind: u8) -> MetaResult<()> {
    m.with_new_mctx_depth(false, |m| {
        let Some(info) = crate::meta::imports::environment_find_q(&m.env(), decl_name) else {
            return crate::meta::imports::throw_unknown_constant::<lean_obj::Obj>(
                m,
                decl_name.clone(),
            )
            .map(drop);
        };
        let Some(val) = crate::data::vocab::declaration::value_q(info, false)
            .get()
            .cloned()
        else {
            return crate::meta::imports::throw_error_meta(
                m,
                m!("invalid unification hint, it must be a definition"),
            );
        };
        let (_, _, body) = crate::meta::meta_telescope::lambda_meta_telescope(m, &val, None)?;
        let hint = match decode_unification_hint_msg(&body) {
            Err(msg) => return crate::meta::imports::throw_error_meta(m, msg),
            Ok(h) => h,
        };
        use lean_types::lean::meta::unification_hint::UnificationConstraintApi as _;
        use lean_types::lean::meta::unification_hint::{
            UnificationHintApi as _, UnificationHintEntryApi as _,
        };
        let lhs = hint.pattern().lhs().clone();
        let ctx = crate::core::rt::core_m::copy_of(m.context()).with_keyed_config(
            crate::lean_globals::lean::meta::unification_hint::CONFIG
                .get()
                .clone(),
        );
        let keys = m.with_meta_ctx(&ctx, |m| {
            crate::meta::discr_tree::main::mk_path(m, lhs, false)
        })?;
        validate_hint(m, &hint)?;
        let entry = lean_types::lean::meta::unification_hint::UnificationHintEntry::mk(
            keys,
            decl_name.clone(),
        );
        use lean_types::lean::scoped_env_extension::ScopedEnvExtension;
        let ext: ScopedEnvExtension<
            lean_obj::Obj,
            lean_types::lean::meta::unification_hint::UnificationHintEntry,
            lean_obj::Obj,
        > = lean_obj::Value::from_obj(
            crate::lean_globals::lean::meta::unification_hint::UNIFICATION_HINT_EXTENSION
                .get()
                .clone(),
        );
        match kind {
            0 => crate::meta::imports::meta_modify_env(m, |env| {
                crate::env::scoped_env_extension::add_entry(ext, env, entry)
            }),
            1 => crate::meta::imports::meta_modify_env(m, |env| {
                crate::env::scoped_env_extension::add_local_entry(ext, env, entry)
            }),
            _ => {
                use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
                let ns = m.inner().ctx().to_cold().curr_namespace().clone();
                crate::meta::imports::meta_modify_env(m, |env| {
                    crate::env::scoped_env_extension::add_scoped_entry(ext, env, ns, entry)
                })
            }
        }
        Ok(())
    })
}

/// The compiled entries.
pub mod exports {

    /// `addUnificationHint declName kind`.
    #[lean_obj::lean_export("Lean.Meta.addUnificationHint", boxed, repr(x1 = u8))]
    pub fn add_unification_hint(
        m: &mut MetaM<'_>,
        decl_name: Name,
        kind: lean_types::lean::attributes::AttributeKind,
    ) -> MetaResult<()> {
        super::add_unification_hint(m, &decl_name, kind as u8)
    }

    #[lean_obj::lean_export("Lean.Meta.UnificationHints.add")]
    pub fn unification_hints_add(
        hints: lean_types::lean::meta::unification_hint::UnificationHints,
        e: lean_types::lean::meta::unification_hint::UnificationHintEntry,
    ) -> lean_types::lean::meta::unification_hint::UnificationHints {
        super::unification_hints_add(hints, &e)
    }
    use super::*;

    /// `Lean.Meta.tryUnificationHints`.
    #[lean_obj::lean_export("Lean.Meta.tryUnificationHints", boxed)]
    pub fn try_unification_hints(m: &mut MetaM<'_>, t: Expr, s: Expr) -> MetaResult<bool> {
        super::try_unification_hints(m, &t, &s)
    }
}

/// `instInhabitedUnificationHints`, built once: compiled code reads it as a closed term, and
/// building the default (an empty `PersistentHashMap`, 32 entries) on every `getRecordedHints`
/// was 2% of lean-bench core/simp (`tryUnificationHints` runs on most `isDefEq` failures).
static INST_INHABITED_UNIFICATION_HINTS: lean_obj::LeanLazy<
    lean_types::init::prelude::Inhabited<
        lean_types::lean::meta::unification_hint::UnificationHints,
    >,
> = lean_obj::LeanLazy::new(
    ::lean_types::lean::meta::unification_hint::lean_meta_inst_inhabited_unification_hints::<
        crate::data::derive_rt::Rt,
    >,
);

/// `getRecordedHints` (private, UnificationHint.lean:104): the extension's generation recorded
/// (`recordExtGenAccess`, inside a recording computation), then its state read with
/// `genRecorded := true`.
/// [`get_recorded_hints`] for simp's candidate rejector (spec 023, tactics): a hint keyed by
/// a head it compares may equate what the heads tell apart.
pub fn recorded_hints(
    m: &mut crate::core::rt::core_m::CoreM<'_>,
) -> MetaResult<lean_types::lean::meta::unification_hint::UnificationHints> {
    get_recorded_hints(m)
}

/// The unification hints' tree in `env` (`unificationHintExtension`'s state), read without
/// recording the access (the shadow's question has read it already).
pub(crate) fn recorded_hints_tree(
    env: &lean_types::lean::environment::LeanEnvironment,
) -> lean_types::lean::meta::discr_tree::types::DiscrTree<lean_types::init::prelude::Name> {
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    use lean_types::lean::meta::unification_hint::UnificationHintsApi as _;
    use lean_types::lean::scoped_env_extension::{ScopedEnvExtension, ScopedEnvExtensionApi as _};
    let ext: ScopedEnvExtension<
        lean_obj::Obj,
        lean_types::lean::meta::unification_hint::UnificationHintEntry,
        lean_types::lean::meta::unification_hint::UnificationHints,
    > = lean_obj::Value::from_obj(
        crate::lean_globals::lean::meta::unification_hint::UNIFICATION_HINT_EXTENSION
            .get()
            .clone(),
    );
    let env_ext = ext.ext().to_env_extension().clone();
    use lean_obj::Value as _;
    let st = crate::env::scoped_env_extension::get_state(
        lean_types::init::prelude::Inhabited::<lean_obj::Obj>::cast_ref(
            INST_INHABITED_UNIFICATION_HINTS.get().as_obj(),
        ),
        ScopedEnvExtension::<lean_obj::Obj, lean_obj::Obj, lean_obj::Obj>::cast_ref(ext.as_obj()),
        env.clone(),
        env_ext.async_mode(),
        true,
    );
    let hints: lean_types::lean::meta::unification_hint::UnificationHints =
        lean_obj::Value::from_obj(st);
    hints.discr_tree().clone()
}

/// `recordExtGenAccess unificationHintExtension.ext.toEnvExtension`: the hints' generation, as
/// `getRecordedHints` records it (for a search that read the hints without it: the native
/// resolution, spec 023 FR83).
pub(crate) fn record_hints_access(m: &mut crate::core::rt::core_m::CoreM<'_>) -> MetaResult<()> {
    crate::meta::imports::record_ext_gen_access(m, hints_env_extension())
}

/// `unificationHintExtension.ext.toEnvExtension`.
pub(crate) fn hints_env_extension() -> lean_types::lean::environment::EnvExtension<lean_obj::Obj> {
    use lean_types::lean::environment::PersistentEnvExtensionApi as _;
    use lean_types::lean::scoped_env_extension::{ScopedEnvExtension, ScopedEnvExtensionApi as _};
    let ext: ScopedEnvExtension<
        lean_obj::Obj,
        lean_types::lean::meta::unification_hint::UnificationHintEntry,
        lean_types::lean::meta::unification_hint::UnificationHints,
    > = lean_obj::Value::from_obj(
        crate::lean_globals::lean::meta::unification_hint::UNIFICATION_HINT_EXTENSION
            .get()
            .clone(),
    );
    let env_ext = ext.ext().to_env_extension().clone();
    lean_types::lean::environment::EnvExtension::from_obj(lean_obj::Value::into_obj(env_ext))
}

fn get_recorded_hints(
    m: &mut crate::core::rt::core_m::CoreM<'_>,
) -> MetaResult<lean_types::lean::meta::unification_hint::UnificationHints> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    use lean_types::lean::scoped_env_extension::{ScopedEnvExtension, ScopedEnvExtensionApi as _};
    let ext: ScopedEnvExtension<
        lean_obj::Obj,
        lean_types::lean::meta::unification_hint::UnificationHintEntry,
        lean_types::lean::meta::unification_hint::UnificationHints,
    > = lean_obj::Value::from_obj(
        crate::lean_globals::lean::meta::unification_hint::UNIFICATION_HINT_EXTENSION
            .get()
            .clone(),
    );
    let env_ext = ext.ext().to_env_extension().clone();
    crate::meta::imports::record_ext_gen_access(
        m,
        lean_types::lean::environment::EnvExtension::from_obj(lean_obj::Value::into_obj(
            env_ext.clone(),
        )),
    )?;
    let env = m.env().clone();
    // slean-env's `ScopedEnvExtension.getState` port, called directly (not through the C entry)
    use lean_obj::Value as _;
    let s = crate::env::scoped_env_extension::get_state(
        lean_types::init::prelude::Inhabited::<lean_obj::Obj>::cast_ref(
            INST_INHABITED_UNIFICATION_HINTS.get().as_obj(),
        ),
        ScopedEnvExtension::<lean_obj::Obj, lean_obj::Obj, lean_obj::Obj>::cast_ref(ext.as_obj()),
        env,
        env_ext.async_mode(),
        true,
    );
    Ok(lean_obj::Value::from_obj(s))
}

/// `decodeUnificationHint e` (private, UnificationHint.lean:52) with Lean's error messages:
/// constraints are `Eq` premises (`e.eq?`) that the rest of the statement does not depend on, and
/// the conclusion is the pattern.
fn decode_unification_hint_msg(
    e: &Expr,
) -> Result<
    lean_types::lean::meta::unification_hint::UnificationHint,
    crate::core::rt::message::MessageData,
> {
    use crate::core::rt::message::indent_expr;
    use lean_types::expr_data::ExprDataApi as _;
    use lean_types::lean::meta::unification_hint::{
        UnificationConstraint, UnificationConstraintApi as _, UnificationHint,
        UnificationHintApi as _,
    };
    let decode_constraint = |e: &Expr| match decode_constraint(e) {
        Some(c) => Ok(UnificationConstraint::mk(c.lhs, c.rhs)),
        None => Err(m!(
            "invalid unification hint constraint, unexpected term",
            indent_expr(e)
        )),
    };
    let mut cs = Vec::new();
    let mut e = e.clone();
    loop {
        let next = match e.view() {
            ExprView::ForallE {
                binder_type, body, ..
            } => {
                let c = decode_constraint(binder_type)?;
                if body.loose_bvar_range() > 0 {
                    return Err(m!(
                        "invalid unification hint constraint, unexpected dependency",
                        indent_expr(&e)
                    ));
                }
                cs.push(c);
                body.clone()
            }
            _ => {
                let p = decode_constraint(&e)?;
                return Ok(UnificationHint::mk(p, lean_types::List::from_vec(cs)));
            }
        };
        e = next;
    }
}

/// `validateHint hint` (private, UnificationHint.lean:70): every constraint's sides, then the
/// pattern's, must unify, else Lean's error.
fn validate_hint(
    m: &mut MetaM<'_>,
    hint: &lean_types::lean::meta::unification_hint::UnificationHint,
) -> MetaResult<()> {
    use crate::core::rt::message::indent_expr;
    use lean_types::lean::meta::unification_hint::{
        UnificationConstraintApi as _, UnificationHintApi as _,
    };
    for c in hint.constraints().iter() {
        if !m.is_def_eq(c.lhs().clone(), c.rhs().clone())? {
            return crate::meta::imports::throw_error_meta(
                m,
                m!(
                    "invalid unification hint, failed to unify constraint left-hand-side",
                    indent_expr(c.lhs()),
                    "\nwith right-hand-side",
                    indent_expr(c.rhs())
                ),
            );
        }
    }
    let p = hint.pattern();
    if !m.is_def_eq(p.lhs().clone(), p.rhs().clone())? {
        return crate::meta::imports::throw_error_meta(
            m,
            m!(
                "invalid unification hint, failed to unify pattern left-hand-side",
                indent_expr(p.lhs()),
                "\nwith right-hand-side",
                indent_expr(p.rhs())
            ),
        );
    }
    Ok(())
}
