//! Startup code of `Lean.Elab.Tactic.Monotonicity`'s `partial_fixpoint_monotone` attribute
//! (`src/Lean/Elab/Tactic/Monotonicity.lean`, spec 002 FR24). Ported by compiler-ir (the
//! coordinator's startup assignment of Dec 11; handed over by tactics).

use lean_obj::Obj;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::exception::Exception;

/// `builtin_initialize registerBuiltinAttribute { name := `partial_fixpoint_monotone, descr :=
/// "monotonicity theorem", add := fun decl _ kind => MetaM.run' do … }`: its `initFn` (`ref` the
/// initFn's own name; `add` the pap of the exported `_lam_3` over the closed terms' `0`, `{}`, the
/// error thunk `_lam_0` and `"Lean"`; `erase` the default `_lam_4`), FR26.
pub fn init_fn_partial_fixpoint_monotone_attr() -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    let s = |n: lean_types::init::prelude::Name| lean_obj::Shared::new(n).into_inner();
    let r = slean_core::rt::names::hygienic_private_name(
        &["Lean", "Elab", "Tactic", "Monotonicity"],
        &["Lean", "Meta", "Monotonicity", "initFn"],
        1250514167,
        2,
    );
    let attr = s(slean_core::rt::names::name(&["partial_fixpoint_monotone"]));
    let lean = || lean_obj::LString::new("Lean").into_obj();
    slean_meta::startup::register_builtin_attribute(
        s(r),
        attr.clone(),
        "monotonicity theorem",
        lean_types::lean::attributes::AttributeApplicationTime::AfterTypeChecking,
        pfm_add(
            Obj::boxed(0),
            Obj::boxed(1),
            pfm_not_monotone(lean()).into_obj(),
            lean(),
        ),
        pfm_erase(attr.into_obj()),
    )
}

/// `partial_fixpoint_monotone`'s error thunk (`initFn._lam_0`, over `"Lean"`): ``throwError
/// "`[partial_fixpoint_monotone]` attribute only applies to lemmas proving {.ofConstName
/// ``monotone}"``.
pub fn partial_fixpoint_monotone_not_monotone(
    m: &mut lean_types::monad::MetaM<'_>,
    lean: Obj,
    _unit: Obj,
) -> Result<Obj, Exception> {
    use lean_types::init::prelude::{Name, NameApi as _};
    let n = Name::str(Name::anonymous(), lean_obj::Value::from_obj(lean));
    let n = Name::str(n, lean_obj::LString::new("Order"));
    let n = Name::str(n, lean_obj::LString::new("monotone"));
    use lean_types::lean::message::MessageDataApi as _;
    let msg = lean_types::lean::message::MessageData::compose(
        slean_core::rt::message::of_str(
            "`[partial_fixpoint_monotone]` attribute only applies to lemmas proving ",
        ),
        slean_data::vocab::message_format::of_const_name_port(n, false),
    );
    slean_core::rt::monad_env::throw_error(m, msg)
}

/// `partial_fixpoint_monotone`'s `add` (`initFn._lam_3`): under `MetaM.run'`, the theorem's
/// conclusion (after `forallMetaTelescopeReducing` at reducible transparency) must be `monotone α
/// inst_α β inst_β f`; `f` (beta-reduced, eta-expanded unless a lambda, `headBetaUnderLambda`)
/// under one binder gives the discrimination-tree key, and `monotoneExt.add (decl, key) kind`.
#[allow(clippy::too_many_arguments)]
pub fn partial_fixpoint_monotone_add(
    m: &mut lean_types::monad::CoreM<'_>,
    _zero: Obj,
    _empty: Obj,
    _not_monotone: Obj,
    lean: Obj,
    decl: Obj,
    _stx: &Obj,
    kind: u8,
) -> Result<Obj, Exception> {
    use lean_types::OptionApi as _;
    use lean_types::ProdApi as _;
    use lean_types::lean::expr::ExprView;
    use slean_meta::basic::MetaOps as _;
    let decl = lean_types::init::prelude::Name::from_obj(decl);
    slean_meta::startup::run_meta(m, |mm| {
        let info = slean_core::rt::monad_env::get_const_info(mm, decl.clone())?;
        let ty = slean_data::vocab::declaration::ci_type(&info);
        let r = mm.with_reducible(|mm| {
            slean_meta::meta_telescope::exports::forall_meta_telescope_reducing(
                mm,
                ty,
                lean_types::Option::none(),
                lean_types::lean::metavar_context::MetavarKind::from_repr(0),
            )
        })?;
        let target = r.snd().snd().clone();
        // `let_expr monotone _ _ _ _ f := targetTy | throwError …`
        let monotone = {
            use lean_types::init::prelude::{Name, NameApi as _};
            let n = Name::str(Name::anonymous(), lean_obj::Value::from_obj(lean.clone()));
            Name::str(
                Name::str(n, lean_obj::LString::new("Order")),
                lean_obj::LString::new("monotone"),
            )
        };
        let mut e = slean_data::vocab::expr2::cleanup_annotations(target);
        let mut f = None;
        let mut ok = true;
        for i in 0..5 {
            let ExprView::App { arg, .. } = e.view() else {
                ok = false;
                break;
            };
            if i == 0 {
                f = Some(arg.clone());
            }
            e = slean_data::vocab::expr::app_fn_cleanup(e);
        }
        if !ok || !slean_data::vocab::expr::is_const_of(&e, &monotone) {
            return partial_fixpoint_monotone_not_monotone(mm, lean.clone(), Obj::boxed(0))
                .map(|_| ());
        }
        let f = slean_data::vocab::expr2::head_beta(f.expect("five arguments"));
        let f = if matches!(f.view(), ExprView::Lam { .. }) {
            f
        } else {
            slean_meta::basic_misc::exports::eta_expand(mm, f)?
        };
        let f = crate::elab::tactic::monotonicity::exports::head_beta_under_lambda(f);
        slean_meta::imports::lambda_telescope_imp(
            mm,
            f,
            true,
            false,
            true,
            false,
            Some(1),
            false,
            |mm, _xs, e| {
                use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
                let key = mm.with_reducible(|mm| {
                    slean_meta::discr_tree::main::exports::mk_path(mm, e, false)
                })?;
                let ext: lean_types::lean::scoped_env_extension::ScopedEnvExtension<Obj, Obj, Obj> =
                    lean_obj::Value::from_obj(
                        crate::lean_globals::lean::elab::tactic::monotonicity::MONOTONE_EXT
                            .get()
                            .clone(),
                    );
                let entry = lean_obj::Value::into_obj(lean_types::Prod::new(decl.clone(), key));
                let core = mm.inner_mut();
                let ns = core.ctx().to_cold().curr_namespace().clone();
                slean_core::rt::core_m::CoreOps::modify_env(core, |env| {
                    slean_env::scoped_env_extension::add_core(
                        env,
                        ext,
                        entry,
                        lean_types::lean::attributes::AttributeKind::from_repr(kind),
                        ns,
                    )
                });
                Ok(())
            },
        )
    })?;
    Ok(Obj::boxed(0))
}

/// `partial_fixpoint_monotone`'s default `erase` (`initFn._lam_4`): the attribute cannot be
/// erased.
pub fn partial_fixpoint_monotone_erase(
    m: &mut lean_types::monad::CoreM<'_>,
    attr: Obj,
    _decl: &Obj,
) -> Result<Obj, Exception> {
    slean_meta::startup::attr_cannot_be_erased(m, &attr)
}

lean_obj::import! {
    pap fn pfm_add(zero: Obj, empty: Obj, not_monotone: Obj, lean: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Monotonicity_0__Lean_Meta_Monotonicity_initFn___lam__3_00___x40_Lean_Elab_Tactic_Monotonicity_1250514167____hygCtx___hyg_2____boxed" / 10;
    pap fn pfm_not_monotone(lean: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Monotonicity_0__Lean_Meta_Monotonicity_initFn___lam__0_00___x40_Lean_Elab_Tactic_Monotonicity_1250514167____hygCtx___hyg_2____boxed" / 7;
    pap fn pfm_erase(attr: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Monotonicity_0__Lean_Meta_Monotonicity_initFn___lam__4_00___x40_Lean_Elab_Tactic_Monotonicity_1250514167____hygCtx___hyg_2____boxed" / 5;
}
