//! `Lean.Meta.Tactic.Rfl` (`Lean/Meta/Tactic/Rfl.lean`): `MVarId.applyRfl`, the `rfl` tactic at
//! `MetaM` (`Eq.refl`, `HEq.refl`, or a `@[refl]` lemma for the relation).
//!
//! Not ported (the compiled originals run): the `@[refl]` attribute and its extension.

use crate::core::rt::message::indent_expr;
use crate::m;
use crate::meta::basic::{MetaOps, TransparencyMode};
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::expr_util::app_fn_args;
use crate::tactic::meta::tactic::apply::{apply, apply_const, default_config};
use crate::tactic::meta::tactic::util::{get_type, throw_tactic_ex};
use crate::tactic::names;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LeanStatic, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprApi, ExprView, MVarId};
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::basic::ConfigApi as MetaConfigApi;
use lean_types::monad::{MetaFamily, MetaM};
use lean_types::prelude::*;

static NAME_RFL: LeanStatic<Name> = LeanStatic::new();
static NAME_HEQ: LeanStatic<Name> = LeanStatic::new();
static NAME_HEQ_REFL: LeanStatic<Name> = LeanStatic::new();
static NAME_EQ: LeanStatic<Name> = LeanStatic::new();
static NAME_EQ_REFL: LeanStatic<Name> = LeanStatic::new();
static NAME_UNSOLVED_GOALS: LeanStatic<Name> = LeanStatic::new();

fn dotted(parts: &[&str]) -> Name {
    parts.iter().fold(names::anonymous(), |n, s| {
        lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
    })
}

/// The module's closed terms, built once at initialization.
pub fn init() {
    NAME_RFL.set(names::simple("rfl"));
    NAME_HEQ.set(names::simple("HEq"));
    NAME_HEQ_REFL.set(dotted(&["HEq", "refl"]));
    NAME_EQ.set(names::simple("Eq"));
    NAME_EQ_REFL.set(dotted(&["Eq", "refl"]));
    NAME_UNSOLVED_GOALS.set(dotted(&["Tactic", "unsolvedGoals"]));
}

fn is_app_of_arity(e: &Expr, n: &Name, arity: usize) -> bool {
    let (f, args) = app_fn_args(e);
    args.len() == arity
        && matches!(f.view(), ExprView::Const { decl_name, .. } if calls::name_beq(decl_name, n))
}

/// `approxDefEq x`: `x` with first-order, context and quasi-pattern approximations.
fn approx_def_eq<R>(m: &mut MetaM<'_>, x: impl FnOnce(&mut MetaM<'_>) -> R) -> R {
    let cfg = calls::meta_config(m)
        .with_fo_approx(true)
        .with_ctx_approx(true)
        .with_quasi_pattern_approx(true);
    calls::with_meta_config(m, &cfg, x)
}

fn unsolved_goals_msg(gs: lean_types::List<MVarId>) -> MessageData {
    let msg = m!(
        "unsolved goals\n",
        crate::tactic::elab::tactic::basic::exports::goals_to_message_data(gs)
    );
    use lean_types::lean::message::MessageDataApi;
    MessageData::tagged(NAME_UNSOLVED_GOALS.get().clone(), msg)
}

/// `(reflExt.getState (← getEnv)).getMatch rel`: the `@[refl]` lemmas for the relation.
fn refl_lemmas(m: &mut MetaM<'_>, rel: &Expr) -> MetaResult<Vec<Name>> {
    use lean_types::lean::environment::{EnvExtensionApi, PersistentEnvExtensionApi};
    use lean_types::lean::scoped_env_extension::{ScopedEnvExtension, ScopedEnvExtensionApi};
    type Tree = lean_types::lean::meta::discr_tree::types::DiscrTree<Name>;
    let ext: ScopedEnvExtension<lean_obj::Obj, lean_obj::Obj, Tree> = ScopedEnvExtension::from_obj(
        crate::lean_globals::lean::meta::tactic::rfl::REFL_EXT
            .get()
            .clone(),
    );
    let inh = ::lean_obj::retype(crate::meta::discr_tree::basic::exports::inst_inhabited());
    let async_mode = ext.ext().to_env_extension().async_mode();
    let tree: Tree =
        crate::core::rt::compat::scoped_ext_get_state(&inh, &ext, m.env(), async_mode, false);
    let r = crate::meta::discr_tree::main::get_match(m, &tree, rel.clone())?;
    Ok(r.iter().cloned().collect())
}

/// `goal.applyRfl`.
pub fn apply_rfl(m: &mut MetaM<'_>, goal: &MVarId) -> MetaResult<()> {
    m.with_mvar_context(goal, |m| {
        let ty = get_type(m, goal)?;
        let ty = m.instantiate_mvars(ty);
        let t = m.with_transparency(TransparencyMode::Reducible, |m| m.whnf(ty))?;
        let (_, targs) = app_fn_args(&t);
        if targs.len() < 2 {
            let hint = crate::data::vocab::message::message_hint_prime(m!(
                "Reflexivity tactics can only be used on goals of the form `x ~ x` or `R x x`"
            ));
            let msg = calls::message_append(m!("Expected the goal to be a binary relation"), hint);
            return throw_tactic_ex(m, NAME_RFL.get(), goal, Some(&msg));
        }
        // `HEq` has a different argument order.
        if is_app_of_arity(&t, NAME_HEQ.get(), 4) {
            let gs = apply_const(m, goal, NAME_HEQ_REFL.get(), &default_config())?;
            if gs.iter().next().is_some() {
                let msg = unsolved_goals_msg(gs);
                return throw_tactic_ex(m, NAME_RFL.get(), goal, Some(&msg));
            }
            return Ok(());
        }
        let ExprView::App {
            r#fn: tfn,
            arg: rhs,
        } = t.view()
        else {
            unreachable!("two arguments");
        };
        let (tfn, rhs) = (tfn.clone(), rhs.clone());
        let ExprView::App {
            r#fn: rel,
            arg: lhs,
        } = tfn.view()
        else {
            unreachable!("two arguments");
        };
        let (rel, lhs) = (rel.clone(), lhs.clone());
        let success = approx_def_eq(m, |m| calls::is_def_eq_guarded(m, lhs.clone(), rhs.clone()))?;
        if !success {
            let config = approx_def_eq(m, |m| calls::meta_config(m));
            let caps = vec![
                config.into_obj(),
                lhs.clone().into_obj(),
                rhs.clone().into_obj(),
            ];
            let lazy = Closure::from_monadic_fn_with::<MetaFamily>(caps, 0, |m, caps, _| {
                let config = lean_types::lean::meta::basic::Config::cast_ref(&caps[0]);
                let (l2, r2) = (Expr::cast_ref(&caps[1]), Expr::cast_ref(&caps[2]));
                let r: MetaResult<MessageData> = calls::with_meta_config(m, config, |m| {
                    let pair = crate::meta::check::exports::add_pp_explicit_to_expose_diff(
                        m,
                        l2.clone(),
                        r2.clone(),
                    )?;
                    Ok(m!(
                        "The left-hand side",
                        indent_expr(pair.fst()),
                        "\nis not definitionally equal to the right-hand side",
                        indent_expr(pair.snd())
                    ))
                });
                r.map(|msg| msg.into_obj())
                    .map_err(|e: Exception| e.into_obj())
            });
            let explanation = crate::meta::basic_misc::exports::message_data_of_lazy_m(
                lazy.into_obj(),
                LArray::from_vec(vec![lhs.clone(), rhs.clone()]),
            );
            return throw_tactic_ex(m, NAME_RFL.get(), goal, Some(&explanation));
        }
        if is_app_of_arity(&rel, NAME_EQ.get(), 1) {
            // `Eq.refl`.
            let ExprView::App {
                r#fn: eq,
                arg: alpha,
            } = rel.view()
            else {
                unreachable!("one argument");
            };
            let us = match eq.view() {
                ExprView::Const { us, .. } => us.clone(),
                _ => lean_types::List::nil(),
            };
            let refl = Expr::r#const(NAME_EQ_REFL.get().clone(), us);
            calls::assign(
                m,
                goal,
                crate::tactic::expr_util::mk_app_n(refl, vec![alpha.clone(), lhs]),
            );
            return Ok(());
        }
        // A `@[refl]` lemma for the relation; the goal becomes `lhs ~ lhs` first.
        calls::set_type(m, goal, Expr::app(tfn.clone(), lhs.clone()));
        let s = m.save_state()?;
        let mut ex: Option<(crate::meta::imports::MetaSavedState, Exception)> = None;
        for lem in refl_lemmas(m, &rel)? {
            let r = lean_obj::except::try_catch(
                m,
                |m| {
                    let c = calls::mk_const_with_fresh_mvar_levels(m, lem.clone())?;
                    let term = m!("'", calls::message_data_of_const_name(&lem), "'");
                    let gs = apply(m, goal, c, &default_config(), Some(term))?;
                    if gs.iter().next().is_none() {
                        return Ok(true);
                    }
                    crate::tactic::meta::tactic::util::throw_error(m, unsolved_goals_msg(gs))
                },
                |m, e| {
                    if ex.is_none() {
                        ex = Some((m.save_state()?, e));
                    }
                    Ok(false)
                },
            )?;
            if r {
                return Ok(());
            }
            m.restore(&s)?;
        }
        if let Some((s_err, e)) = ex {
            m.restore(&s_err)?;
            return Err(e);
        }
        let hint = crate::data::vocab::message::message_hint_prime(m!(
            "Add the `[refl]` attribute to reflexivity lemmas for",
            crate::data::vocab::message_inline::inline_expr(rel.clone(), lean_obj::Nat::small(30)),
            "to use this tactic"
        ));
        let msg = calls::message_append(
            m!(
                "No `[refl]` lemma registered for relation",
                indent_expr(&rel)
            ),
            hint,
        );
        throw_tactic_ex(m, NAME_RFL.get(), goal, Some(&msg))
    })
}

/// `mvarId.liftReflToEq` (deprecated in Lean and unused in core; ported with its module): a goal
/// `R a b` reduced to `a = b` through `rel_of_eq_and_refl` and an `@[refl]` lemma for `R`.
pub fn lift_refl_to_eq(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<MVarId> {
    crate::tactic::meta::tactic::util::check_not_assigned(
        m,
        mvar_id,
        &names::simple("liftReflToEq"),
    )?;
    let ty = m.with_transparency(TransparencyMode::Reducible, |m| {
        crate::tactic::meta::tactic::util::get_type_prime(m, mvar_id)
    })?;
    let rel = match ty.view() {
        ExprView::App { r#fn: f1, .. } => match f1.view() {
            ExprView::App { r#fn: rel, .. } => rel.clone(),
            _ => return Ok(mvar_id.clone()),
        },
        _ => return Ok(mvar_id.clone()),
    };
    if crate::data::vocab::expr::is_app_of(&rel, &names::simple("Eq")) {
        return Ok(mvar_id.clone());
    }
    for lem in refl_lemmas(m, &rel)? {
        // `observing?`: the state restored when the attempt fails.
        let saved = m.save_state()?;
        let r = lean_obj::except::try_catch(
            m,
            |m| -> MetaResult<Option<MVarId>> {
                let c = crate::meta::meta_basic::exports::mk_const_with_fresh_mvar_levels(
                    m,
                    names::simple("rel_of_eq_and_refl"),
                )?;
                let gs: Vec<MVarId> = apply(m, mvar_id, c, &default_config(), None)?
                    .iter()
                    .cloned()
                    .collect();
                let [g_eq, g_r] = gs.as_slice() else {
                    return calls::failure(m);
                };
                let c = crate::meta::meta_basic::exports::mk_const_with_fresh_mvar_levels(
                    m,
                    lem.clone(),
                )?;
                if apply(m, g_r, c, &default_config(), None)?
                    .iter()
                    .next()
                    .is_some()
                {
                    return calls::failure(m);
                }
                Ok(Some(g_eq.clone()))
            },
            |m, _| {
                m.restore(&saved)?;
                Ok(None)
            },
        )?;
        if let Some(g) = r {
            return Ok(g);
        }
    }
    Ok(mvar_id.clone())
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.MVarId.applyRfl", boxed)]
    pub fn apply_rfl(m: &mut MetaM<'_>, goal: MVarId) -> MetaResult<()> {
        crate::tactic::init_ports();
        super::apply_rfl(m, &goal)
    }

    /// `mvarId.liftReflToEq`.
    #[lean_obj::lean_export("Lean.MVarId.liftReflToEq", boxed)]
    pub fn lift_refl_to_eq(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<MVarId> {
        crate::tactic::init_ports();
        super::lift_refl_to_eq(m, &mvar_id)
    }
}

/// Startup code of `Lean.Meta.Tactic.Rfl`.
pub mod startup {
    use lean_obj::closure::Closure;
    use lean_obj::{LArray, Obj, Value};
    use lean_types::prelude::*;

    /// `initialize reflExt : SimpleScopedEnvExtension (Name × Array DiscrTree.Key) (DiscrTree Name)
    /// ← registerSimpleScopedEnvExtension { addEntry := fun dt (n, ks) => dt.insertKeyValue ks n,
    /// initial := {} }` (the other fields their defaults): its `initFn`, every function a Rust
    /// closure.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Rfl.0.Lean.Meta.Rfl.initFn._@.Lean.Meta.Tactic.Rfl.1712517898._hygCtx._hyg.2",
        io,
        boxed
    )]
    pub fn init_fn_refl_ext() -> Result<Obj, lean_types::init::system::io_error::Error> {
        use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
        use lean_types::lean::meta::discr_tree::types::Key;
        use lean_types::lean::scoped_env_extension::SimpleScopedEnvExtensionDescrApi as _;
        let add_entry = Closure::from_fn(2, |mut args| {
            let e =
                lean_types::Prod::<Obj, LArray<Key>>::from_obj(args.pop().expect("two arguments"));
            let dt = lean_types::lean::meta::discr_tree::types::DiscrTree::<Obj>::from_obj(
                args.pop().expect("two arguments"),
            );
            crate::meta::discr_tree::basic::insert_key_value(
                slean_init::lean_globals::init::prelude::INST_B_EQ
                    .get()
                    .clone()
                    .into_obj(),
                dt,
                e.snd(),
                e.fst().clone(),
            )
            .into_obj()
        });
        // `finalizeImport := id`
        let finalize_import = Closure::from_fn(1, |mut args| args.pop().expect("one argument"));
        // `exportEntry? := fun _ a => .uniform (some a)`
        let export_entry = Closure::from_fn(2, |mut args| {
            let a = lean_types::Option::<Obj>::some(args.pop().expect("two arguments")).into_obj();
            OLeanEntries::<Obj>::mk(a.clone(), a.clone(), a).into_obj()
        });
        let name = ["Lean", "Meta", "Rfl", "reflExt"]
            .iter()
            .fold(lean_types::init::prelude::Name::anonymous(), |p, s| {
                lean_types::init::prelude::Name::str(p, lean_obj::LString::new(s))
            });
        let descr = lean_types::compat::simple_scoped_env_ext_descr_mk::<Obj, Obj>(
            name,
            add_entry.into_obj(),
            crate::meta::discr_tree::basic::exports::empty().into_obj(),
            finalize_import.into_obj(),
            export_entry.into_obj(),
            false,
            false,
            lean_types::Option::none(),
        );
        crate::env::scoped_env_extension::register_simple_scoped_env_extension(descr)
    }
}

/// The `refl` attribute (`builtin_initialize registerBuiltinAttribute { name := `refl, … }`).
pub mod refl_attr {
    use crate::meta::basic::{MetaOps as _, TransparencyMode};
    use lean_obj::{LString, Obj};
    use lean_types::init::prelude::Name;
    use lean_types::lean::attributes::AttributeKind;
    use lean_types::lean::exception::Exception;
    use lean_types::lean::expr::ExprView;
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    use lean_types::monad::{CoreM, MetaM};
    use lean_types::prelude::*;

    fn str_msg(s: &str) -> MessageData {
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(s))
    }

    use crate::core::rt::names::name;

    /// `MetaM.run' x` (the default context and state).
    fn run_meta<T>(
        core: &mut CoreM<'_>,
        f: impl FnOnce(&mut MetaM<'_>) -> Result<T, Exception>,
    ) -> Result<T, Exception> {
        use lean_obj::monad::MonadHandle as _;
        let ctx = crate::lean_globals::lean::meta::basic::INST_INHABITED_CONTEXT_DEFAULT
            .get()
            .clone();
        let st = crate::lean_globals::lean::meta::basic::INST_INHABITED_STATE_DEFAULT
            .get()
            .clone();
        let (r, _) = lean_obj::monad::Layer::run(&ctx, st, core.reborrow(), |m2| {
            let mut m3 = m2.reborrow();
            f(&mut m3)
        });
        r
    }

    /// `ConstantInfo.type`.
    fn ci_type(info: &lean_types::lean::declaration::ConstantInfo) -> lean_types::lean::expr::Expr {
        use lean_types::lean::declaration::ConstantInfoView as V;
        let cv = match info.view() {
            V::AxiomInfo { val } => val.view().to_constant_val.clone(),
            V::DefnInfo { val } => val.view().to_constant_val.clone(),
            V::ThmInfo { val } => val.view().to_constant_val.clone(),
            V::OpaqueInfo { val } => val.view().to_constant_val.clone(),
            V::QuotInfo { val } => val.view().to_constant_val.clone(),
            V::InductInfo { val } => val.view().to_constant_val.clone(),
            V::CtorInfo { val } => val.view().to_constant_val.clone(),
            V::RecInfo { val } => val.view().to_constant_val.clone(),
        };
        cv.view().r#type.clone()
    }

    /// The attribute's `add decl _ kind`.
    fn add(c: &mut CoreM<'_>, decl: Name, kind: AttributeKind) -> Result<(), Exception> {
        run_meta(c, |m| {
            let decl_ty = ci_type(&crate::core::rt::monad_env::get_const_info(
                m,
                decl.clone(),
            )?);
            let (_, _, target_ty) = m.with_transparency(TransparencyMode::Reducible, |m| {
                crate::meta::meta_telescope::forall_meta_telescope_reducing_aux(
                    m,
                    decl_ty.clone(),
                    true,
                    None,
                    lean_types::lean::metavar_context::MetavarKind::Natural,
                )
            })?;
            let fail = |m: &mut MetaM<'_>| -> Result<(), Exception> {
                crate::tactic::meta::tactic::util::throw_error(
                    m,
                    MessageData::compose(
                        str_msg(
                            "`[refl]` attribute only applies to lemmas of the form `x ∼ x`, but this declaration is not:",
                        ),
                        crate::data::vocab::message_inline::inline_expr_trailing(
                            decl_ty.clone(),
                            lean_obj::Nat::small(30),
                        ),
                    ),
                )
            };
            let ExprView::App { r#fn: f1, arg: rhs } = target_ty.view() else {
                return fail(m);
            };
            let ExprView::App {
                r#fn: rel,
                arg: lhs,
            } = f1.view()
            else {
                return fail(m);
            };
            let (rel, lhs, rhs) = (rel.clone(), lhs.clone(), rhs.clone());
            if let ExprView::App { r#fn: h, .. } = rel.view() {
                if let ExprView::Const { decl_name, us } = h.view() {
                    if *decl_name == name(&["Eq"]) && us.iter().count() == 1 {
                        return crate::tactic::meta::tactic::util::throw_error(
                            m,
                            str_msg("`[refl]` attribute may not be used on `Eq.refl`"),
                        );
                    }
                }
            }
            if !m.with_new_mctx_depth(false, |m| m.is_def_eq(lhs.clone(), rhs.clone()))? {
                return fail(m);
            }
            let key = crate::meta::discr_tree::main::mk_path(m, rel, false)?;
            // `reflExt.add (decl, key) kind`: `modifyEnv (ext.addCore · b kind (← getCurrNamespace))`
            let ns = {
                use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
                m.inner().ctx().to_cold().curr_namespace().clone()
            };
            let ext = lean_types::lean::scoped_env_extension::ScopedEnvExtension::<Obj, Obj, Obj>::from_obj(
                crate::lean_globals::lean::meta::tactic::rfl::REFL_EXT.get().clone(),
            );
            let entry = lean_types::Prod::<
                Name,
                lean_obj::LArray<lean_types::lean::meta::discr_tree::types::Key>,
            >::new(decl.clone(), key)
            .into_obj();
            crate::meta::imports::meta_modify_env(m, |env| {
                crate::env::scoped_env_extension::add_core(env, ext, entry, kind, ns)
            });
            Ok(())
        })
    }

    /// The attribute's `add` (`_lam_3`; three hoisted values first: 0, the empty `NameMap`,
    /// the anonymous name).
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Rfl.0.Lean.Meta.Rfl.initFn._lam_3._@.Lean.Meta.Tactic.Rfl.914023288._hygCtx._hyg.2",
        via = "Lean.Core.CoreM",
        boxed
    )]
    pub fn refl_attr_add(
        c: &mut CoreM<'_>,
        _x0: Obj,
        _x1: Obj,
        _x2: Obj,
        decl: Obj,
        _stx: &Obj,
        kind: u8,
    ) -> Result<Obj, Exception> {
        add(c, Name::from_obj(decl), AttributeKind::from_repr(kind)).map(|()| Obj::boxed(0))
    }

    /// The attribute's `erase` (`_lam_4`; the attribute's name captured): its default,
    /// ``throwError "Attribute `[{name}]` cannot be erased"``.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Rfl.0.Lean.Meta.Rfl.initFn._lam_4._@.Lean.Meta.Tactic.Rfl.914023288._hygCtx._hyg.2",
        via = "Lean.Core.CoreM",
        boxed
    )]
    pub fn refl_attr_erase(c: &mut CoreM<'_>, attr: Obj, _decl: &Obj) -> Result<Obj, Exception> {
        crate::meta::startup::attr_cannot_be_erased(c, &attr)
    }

    /// The attribute's `initFn`: its `add`/`erase` are paps of the initFn lambdas' exported
    /// entries with the compiled closed term's values (spec 002 FR26: the environment keeps the
    /// attribute implementation, so no Rust closure).
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Rfl.0.Lean.Meta.Rfl.initFn._@.Lean.Meta.Tactic.Rfl.914023288._hygCtx._hyg.2",
        io,
        boxed,
        types(ret = "()")
    )]
    pub fn init_fn_refl_attr() -> Result<Obj, lean_types::init::system::io_error::Error> {
        let attr_name = name(&["refl"]);
        let r#ref = crate::core::rt::names::hygienic_private_name(
            &["Lean", "Meta", "Tactic", "Rfl"],
            &["Lean", "Meta", "Rfl", "initFn"],
            914023288,
            2,
        );
        crate::meta::startup::register_builtin_attribute(
            r#ref,
            attr_name.clone(),
            "reflexivity relation",
            lean_types::lean::attributes::AttributeApplicationTime::AfterTypeChecking,
            refl_attr_add_pap(Obj::boxed(0), Obj::boxed(1), Obj::boxed(0)),
            refl_attr_erase_pap(lean_obj::Shared::new(attr_name).into_inner().into_obj()),
        )
    }

    lean_obj::import! {
        pap fn refl_attr_add_pap(x0: lean_obj::Obj, x1: lean_obj::Obj, x2: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_Rfl_0__Lean_Meta_Rfl_initFn___lam__3_00___x40_Lean_Meta_Tactic_Rfl_914023288____hygCtx___hyg_2____boxed" / 9;
        pap fn refl_attr_erase_pap(attr: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_Rfl_0__Lean_Meta_Rfl_initFn___lam__4_00___x40_Lean_Meta_Tactic_Rfl_914023288____hygCtx___hyg_2____boxed" / 5;
    }
}
