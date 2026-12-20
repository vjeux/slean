//! Port of Lean v4.37.0's `src/Lean/Meta/Native.lean` (Copyright Lean FRO, Apache 2.0) on
//! SAFETY.md's safe API: `nativeEqTrue`, which `native_decide` uses to evaluate a closed `Bool`
//! with the compiler and, when it is `true`, to add the axiom `e = true`. Its monad-generic
//! calls (`mkAuxDeclName`, `evalConst`, `addDeclarationRangesFromSyntax`) are the compiled
//! `MetaM` specializations at `nativeEqTrue`, imported in calls-aux.txt.

#![forbid(unsafe_code)]

use crate::core::rt::message::MessageData;
use crate::core::rt::views::*;
use crate::m;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_obj::Obj;
use lean_types::lean::declaration::{
    AxiomVal, ConstantVal, Declaration, DefinitionSafety, DefinitionVal, ReducibilityHints,
};
use lean_types::lean::meta::native::NativeEqTrueResult;

type R<T> = MetaResult<T>;

crate::static_name! {
    N_NATIVE = "_native";
    N_DECL = "decl";
    N_AX = "ax";
    N_BOOL = "Bool";
    N_BOOL_TRUE = "Bool.true";
    N_EQ = "Eq";
    O_ELAB_ASYNC = "Elab.async";
    O_POSTPONE_COMPILE = "compiler.postponeCompile";
    O_RELAXED_META_CHECK = "compiler.relaxedMetaCheck";
}

fn throw<T>(m: &mut MetaM<'_>, msg: MessageData) -> R<T> {
    crate::meta::imports::throw_error_meta(m, msg)
}

/// `withOptions (·.setBool name v) k` in `MetaM` (CoreM's `MonadWithOptions`: the options stay
/// unchanged, after `reportViolation`'s panic, inside a computation recording its dependencies).
fn with_bool_option<T>(
    m: &mut MetaM<'_>,
    name: &Name,
    v: bool,
    k: &dyn Fn(&mut MetaM<'_>) -> R<T>,
) -> R<T> {
    let recording = lean_types::lean::core_m::ContextApi::is_recording_deps(m.inner().ctx());
    let name = name.clone();
    crate::meta::synth_instance::with_options_unrestricted_meta(
        m,
        move |o| {
            if recording {
                crate::env::globals::core_report_violation(o)
            } else {
                crate::data::data::options::set_bool(o, name, v)
            }
        },
        k,
    )
}

/// `{}` for `collectLevelParams`.
pub(crate) fn empty_collect_state() -> lean_types::lean::util::collect_level_params::State {
    use lean_types::lean::util::collect_level_params::{State, StateApi as _};
    use slean_rt::containers::HashSetExt;
    State::mk(
        HashSetExt::empty(),
        HashSetExt::empty(),
        lean_obj::LArray::new(),
    )
}

/// `` `_native ++ tacticName ++ suffix ``.
fn native_kind(tactic_name: &Name, suffix: &Name) -> Name {
    let n = slean_init::core_data::init::prelude::name_append(
        N_NATIVE.get().clone(),
        tactic_name.clone(),
    );
    slean_init::core_data::init::prelude::name_append(n, suffix.clone())
}

/// `nativeEqTrue tacticName e axiomDeclRange?`.
pub fn native_eq_true(
    m: &mut MetaM<'_>,
    tactic_name: &Name,
    e: &Expr,
    axiom_decl_range: Option<Syntax>,
    require_trust_eval_as_axioms: bool,
) -> R<NativeEqTrueResult> {
    let e = m.instantiate_mvars(e.clone());
    if e.has_fvar() {
        let msg = m!(
            "Tactic `",
            crate::core::rt::message::of_name(tactic_name),
            "` failed: Cannot native decide proposition with free variables:",
            crate::core::rt::message::indent_expr(&e)
        );
        return throw(m, msg);
    }
    if e.has_mvar() {
        let msg = m!(
            "Tactic `",
            crate::core::rt::message::of_name(tactic_name),
            "` failed: Cannot native decide proposition with metavariables:",
            crate::core::rt::message::indent_expr(&e)
        );
        return throw(m, msg);
    }
    let params = crate::data::util::collect_level_params::collect_level_params(
        empty_collect_state(),
        e.clone(),
    );
    let levels: Vec<Name> = {
        use lean_types::lean::util::collect_level_params::StateApi as _;
        params.params().iter().cloned().collect()
    };
    // `withoutModifyingEnv do …`.
    let env0 = m.env();
    let r = (|| -> R<bool> {
        let kind = native_kind(tactic_name, N_DECL.get());
        let aux_decl_name = crate::meta::imports::mk_aux_decl_name(m, kind)?;
        let decl = Declaration::defn_decl(DefinitionVal::mk(
            ConstantVal::mk(
                aux_decl_name.clone(),
                List::from_vec(levels.clone()),
                Expr::r#const(N_BOOL.get().clone(), List::nil()),
            ),
            e.clone(),
            ReducibilityHints::abbrev(),
            DefinitionSafety::Safe,
            List::cons(aux_decl_name.clone(), List::nil()),
        ));
        let n = aux_decl_name.clone();
        crate::meta::imports::meta_modify_env(m, |env| {
            crate::compiler_ir::compiler::meta_attr::mark_meta(env, n)
        });
        let added = with_bool_option(m, O_ELAB_ASYNC.get(), false, &|m| {
            with_bool_option(m, O_POSTPONE_COMPILE.get(), false, &|m| {
                with_bool_option(m, O_RELAXED_META_CHECK.get(), true, &|m| {
                    crate::env::add_decl::add_and_compile(m.core_mut(), decl.clone(), true, false)?;
                    Ok(())
                })
            })
        });
        if let Err(ex) = added {
            if !crate::meta::meta_basic::caught(&ex) {
                return Err(ex);
            }
            let msg = m!(
                "Tactic `",
                crate::core::rt::message::of_name(tactic_name),
                "` failed. Error: ",
                crate::env::exception::to_message_data(ex)
            );
            return throw(m, msg);
        }
        match crate::meta::imports::eval_const_meta(m, aux_decl_name, true) {
            Ok(b) => Ok(b.unbox() == Some(1)),
            Err(ex) => {
                if !crate::meta::meta_basic::caught(&ex) {
                    return Err(ex);
                }
                let msg = m!(
                    "Tactic `",
                    crate::core::rt::message::of_name(tactic_name),
                    "` failed: Could not evaluate decidable instance. Error: ",
                    crate::env::exception::to_message_data(ex)
                );
                throw(m, msg)
            }
        }
    })();
    crate::meta::imports::meta_modify_env(m, |_| env0);
    if !r? {
        return Ok(NativeEqTrueResult::not_true());
    }
    let kind = native_kind(tactic_name, N_AX.get());
    let aux_axiom_name = crate::meta::imports::mk_aux_decl_name(m, kind)?;
    let ty = Expr::app(
        Expr::app(
            Expr::app(
                Expr::r#const(
                    N_EQ.get().clone(),
                    List::cons(Level::succ(Level::zero()), List::nil()),
                ),
                Expr::r#const(N_BOOL.get().clone(), List::nil()),
            ),
            e.clone(),
        ),
        Expr::r#const(N_BOOL_TRUE.get().clone(), List::nil()),
    );
    let ax = Declaration::axiom_decl(AxiomVal::mk(
        ConstantVal::mk(aux_axiom_name.clone(), List::from_vec(levels.clone()), ty),
        false,
    ));
    crate::env::add_decl::add_decl(m.core_mut(), ax, false)?;
    if let Some(r) = axiom_decl_range.clone() {
        crate::meta::declaration_range::add_declaration_ranges_from_syntax_meta(
            m,
            aux_axiom_name.clone(),
            &r,
            Syntax::missing(),
        )?;
    }
    if require_trust_eval_as_axioms {
        let r = axiom_decl_range.unwrap_or_else(|| {
            use crate::core::rt::core_m::CoreOps as _;
            m.inner().ref_()
        });
        let ax_n = aux_axiom_name.clone();
        crate::meta::imports::meta_modify_env(m, move |env| {
            crate::env::add_decl::add_native_computation_ref(env, ax_n, r)
        });
    }
    let us = List::from_vec(levels.into_iter().map(Level::param).collect());
    Ok(NativeEqTrueResult::success(Expr::r#const(
        aux_axiom_name,
        us,
    )))
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.nativeEqTrue", boxed)]
    pub fn native_eq_true(
        m: &mut MetaM<'_>,
        tactic_name: Name,
        e: Expr,
        axiom_decl_range: lean_types::Option<Syntax>,
        require_trust_eval_as_axioms: bool,
    ) -> R<NativeEqTrueResult> {
        super::native_eq_true(
            m,
            &tactic_name,
            &e,
            axiom_decl_range.get().cloned(),
            require_trust_eval_as_axioms,
        )
    }
}

#[allow(dead_code)]
fn _unused(_: Obj) {}
