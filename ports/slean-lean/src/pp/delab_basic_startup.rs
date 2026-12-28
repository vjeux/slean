//! Startup code of `Lean.PrettyPrinter.Delaborator.Basic` (Lean v4.37.0's
//! `src/Lean/PrettyPrinter/Delaborator/Basic.lean`, Copyright Microsoft Corporation and Lean FRO,
//! Apache 2.0): `delabFailureId`, the `delab` and `app_unexpander` attributes
//! (`KeyedDeclsAttribute.init`, their `evalKey`s and the shared default `onAdded`) and the
//! `PrettyPrinter.delab` trace classes, as their `initFn`s and lambdas. The attributes' closures
//! are paps of the lambdas' exported symbols (no Rust closure reaches the attribute tables).

use crate::core::rt::names::hygienic_private_name;
#[allow(unused_imports)]
use lean_obj::closure::Closure;
#[allow(unused_imports)]
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::init::prelude::{Name, NameView, Syntax};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::exception::Exception;
#[allow(unused_imports)]
use lean_types::lean::keyed_decls_attribute::{DefApi, KeyedDeclsAttribute};
use lean_types::monad::CoreM;
use lean_types::prelude::*;

type CoreResult<T> = Result<T, Exception>;

fn name(parts: &[&str]) -> Name {
    lean_obj::Shared::new(crate::core::rt::names::name(parts)).into_inner()
}

// The attributes' `onAdded` and `evalKey`s: the lambdas of the attributes' `initFn`s, named after
// their macro scopes' hashes (v4.37's: 1967354858 for `delab`, 3808493988 for `app_unexpander`,
// whose `onAdded` is `delab`'s).
lean_obj::import! {
    pap fn delab_on_added_pap() -> Closure =
        "l___private_Lean_PrettyPrinter_Delaborator_Basic_0__Lean_PrettyPrinter_Delaborator_initFn___lam__0_00___x40_Lean_PrettyPrinter_Delaborator_Basic_1967354858____hygCtx___hyg_2____boxed" / 6;
    pap fn delab_eval_key_pap() -> Closure =
        "l___private_Lean_PrettyPrinter_Delaborator_Basic_0__Lean_PrettyPrinter_Delaborator_initFn___lam__1_00___x40_Lean_PrettyPrinter_Delaborator_Basic_1967354858____hygCtx___hyg_2____boxed" / 5;
    pap fn app_unexpander_eval_key_pap() -> Closure =
        "l___private_Lean_PrettyPrinter_Delaborator_Basic_0__Lean_PrettyPrinter_Delaborator_initFn___lam__1_00___x40_Lean_PrettyPrinter_Delaborator_Basic_3808493988____hygCtx___hyg_2____boxed" / 5;
}

/// `builtin_initialize delabFailureId : InternalExceptionId ← registerInternalExceptionId
/// `delabFailure` (Basic.lean:67): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.PrettyPrinter.Delaborator.Basic.0.Lean.PrettyPrinter.Delaborator.initFn._@.Lean.PrettyPrinter.Delaborator.Basic.2007592451._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_delab_failure_id() -> Result<Obj, IoError> {
    crate::env::internal_exception_id::register_internal_exception_id(name(&["delabFailure"]))
        .map(Value::into_obj)
}

/// `KeyedDeclsAttribute.init { builtinName, name, descr, valueTypeName, evalKey, onAdded }
/// attrDeclName`.
fn keyed_attr(
    builtin_name: Name,
    attr: &str,
    descr: &str,
    value_type_name: &[&str],
    eval_key: Closure,
    on_added: Closure,
    attr_decl_name: &[&str],
) -> Result<KeyedDeclsAttribute<Obj>, IoError> {
    use lean_types::lean::keyed_decls_attribute::{Def, DefApi as _};
    let def = Def::<Obj>::mk(
        builtin_name,
        name(&[attr]),
        lean_obj::Shared::new(LString::new(descr)).into_inner(),
        name(value_type_name),
        eval_key.into_obj(),
        on_added.into_obj(),
    );
    crate::env::keyed_decls_attribute::init(
        lean_obj::Shared::new(def).into_inner(),
        name(attr_decl_name),
    )
}

/// Registers a delaborator.
///
/// `@[delab k]` registers a declaration of type `Lean.PrettyPrinter.Delaborator.Delab` for the
/// `Lean.Expr` constructor `k`. Multiple delaborators for a single constructor are tried in turn until
/// the first success. If the term to be delaborated is an application of a constant `c`, elaborators
/// for `app.c` are tried first; this is also done for `Expr.const`s ("nullary applications") to reduce
/// special casing. If the term is an `Expr.mdata` with a single key `k`, `mdata.k` is tried first.
#[lean_obj::builtin_doc(
    decl = "Lean.PrettyPrinter.Delaborator.delabAttribute",
    lean_src = "Lean/PrettyPrinter/Delaborator/Basic.lean:102",
    doc,
    range = "102:0-133:3",
    selection = "112:26-112:40"
)]
#[lean_obj::lean_export(
    "_private.Lean.PrettyPrinter.Delaborator.Basic.0.Lean.PrettyPrinter.Delaborator.initFn._@.Lean.PrettyPrinter.Delaborator.Basic.1967354858._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_delab_attribute() -> Result<KeyedDeclsAttribute<Obj>, IoError> {
    keyed_attr(
        name(&["builtin_delab"]),
        "delab",
        "Register a delaborator",
        &["Lean", "PrettyPrinter", "Delaborator", "Delab"],
        delab_eval_key_pap(),
        delab_on_added_pap(),
        &["Lean", "PrettyPrinter", "Delaborator", "delabAttribute"],
    )
}

/// Registers an unexpander for applications of a given constant.
///
/// `@[app_unexpander c]` registers a `Lean.PrettyPrinter.Unexpander` for applications of the constant
/// `c`. The unexpander is passed the result of pre-pretty printing the application *without*
/// implicitly passed arguments. If `pp.explicit` is set to true or `pp.notation` is set to false,
/// it will not be called at all.
///
/// Unexpanders work as an alternative for delaborators (`@[app_delab]`) that can be used without
/// special imports. This however also makes them much less capable since they can only transform
/// syntax and don't have access to the expression tree.
#[lean_obj::builtin_doc(
    decl = "Lean.PrettyPrinter.Delaborator.appUnexpanderAttribute",
    lean_src = "Lean/PrettyPrinter/Delaborator/Basic.lean:475",
    doc,
    range = "475:0-499:3",
    selection = "488:26-488:48"
)]
#[lean_obj::lean_export(
    "_private.Lean.PrettyPrinter.Delaborator.Basic.0.Lean.PrettyPrinter.Delaborator.initFn._@.Lean.PrettyPrinter.Delaborator.Basic.3808493988._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_app_unexpander_attribute() -> Result<KeyedDeclsAttribute<Obj>, IoError> {
    keyed_attr(
        Name::anonymous(),
        "app_unexpander",
        "Register an unexpander for applications of a given constant.",
        &["Lean", "PrettyPrinter", "Unexpander"],
        app_unexpander_eval_key_pap(),
        delab_on_added_pap(),
        &[
            "Lean",
            "PrettyPrinter",
            "Delaborator",
            "appUnexpanderAttribute",
        ],
    )
}

/// The attributes' `onAdded`, the `Def` default (`_lam_0`): `pure ()`.
#[lean_obj::lean_export(
    "_private.Lean.PrettyPrinter.Delaborator.Basic.0.Lean.PrettyPrinter.Delaborator.initFn._lam_0._@.Lean.PrettyPrinter.Delaborator.Basic.1967354858._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn delab_on_added_l(
    _m: &mut CoreM<'_>,
    _builtin: u8,
    _decl: &Obj,
    _key: &Obj,
) -> CoreResult<Obj> {
    Ok(Obj::boxed(0))
}

/// `Name.isAtomic n`.
fn is_atomic(n: &Name) -> bool {
    match n.view() {
        NameView::Anonymous => true,
        NameView::Str { pre, .. } | NameView::Num { pre, .. } => {
            matches!(pre.view(), NameView::Anonymous)
        }
    }
}

/// `Name.getRoot n`.
fn get_root(n: &Name) -> Name {
    let mut c = n.clone();
    loop {
        let next = match c.view() {
            NameView::Anonymous => return c,
            NameView::Str { pre, .. } | NameView::Num { pre, .. } => {
                if matches!(pre.view(), NameView::Anonymous) {
                    return c;
                }
                pre.clone()
            }
        };
        c = next;
    }
}

/// `delabAttribute`'s `evalKey _ stx` (`_lam_1`, Basic.lean:118): the identifier's name. For an
/// `app.c` key: with info trees enabled, a completion info for `c` (the identifier without its
/// `app` component) and, when `c` exists, its extra module use and a constant info; then, when `c`
/// exists, `c` reported at that identifier if it is deprecated.
#[lean_obj::lean_export(
    "_private.Lean.PrettyPrinter.Delaborator.Basic.0.Lean.PrettyPrinter.Delaborator.initFn._lam_1._@.Lean.PrettyPrinter.Delaborator.Basic.1967354858._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn delab_eval_key_l(m: &mut CoreM<'_>, _builtin: u8, stx: Obj) -> CoreResult<Obj> {
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::elab::info_tree::types::{
        CompletionInfo, CompletionInfoApi as _, Info, InfoApi as _, InfoStateApi as _,
    };
    let stx = crate::env::attributes::get_ident(m, Syntax::from_obj(stx))?;
    let kind = slean_init::core_data::init::prelude::syntax_get_id(&stx);
    let app = name(&["app"]);
    if !is_atomic(&kind) && get_root(&kind) == app {
        let c = slean_init::core_data::init::meta::defs::name_replace_prefix(
            kind.clone(),
            &app,
            &Name::anonymous(),
        );
        // `mkIdentFrom (mkNullNode (Syntax.identComponents stx).tail.toArray) c (canonical := true)`
        let comps =
            crate::data::vocab::syntax::ident_components(stx.clone(), &lean_types::Option::none());
        let tail: Vec<Syntax> = comps.iter().skip(1).cloned().collect();
        let null = slean_init::core_data::init::prelude::mk_null_node(LArray::from_vec(tail));
        let stx2: Syntax =
            slean_init::core_data::init::meta::defs::mk_ident_from(&null, c.clone(), true)
                .raw()
                .clone();
        if m.with_state(|s| s.info_state().enabled()) {
            let info = CompletionInfo::id(
                stx2.clone(),
                c.clone(),
                false,
                crate::lean_globals::lean::local_context::EMPTY
                    .get()
                    .clone(),
                lean_types::Option::none(),
            );
            crate::meta::info_core::push_info_leaf_core(m, Info::of_completion_info(info));
            let env = m.with_state(|s| s.env().clone());
            if crate::env::environment::contains(env, c.clone(), true) {
                crate::env::extra_mod_uses::record_extra_mod_use_from_decl(m, &c, false)?;
                crate::meta::info_core::add_const_info_core(m, &stx2, &c, None)?;
            }
        }
        let env = m.with_state(|s| s.env().clone());
        if crate::env::environment::contains(env, c.clone(), true) {
            crate::env::core_m_ops::check_deprecated_at(m, &stx2, &c)?;
        }
    }
    Ok(kind.into_obj())
}

/// `appUnexpanderAttribute`'s `evalKey _ stx` (`_lam_1`, Basic.lean:493): the constant the
/// identifier resolves to (`realizeGlobalConstNoOverloadWithInfo`), reported at the identifier if it
/// is deprecated, its extra module use recorded.
#[lean_obj::lean_export(
    "_private.Lean.PrettyPrinter.Delaborator.Basic.0.Lean.PrettyPrinter.Delaborator.initFn._lam_1._@.Lean.PrettyPrinter.Delaborator.Basic.3808493988._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn app_unexpander_eval_key_l(m: &mut CoreM<'_>, _builtin: u8, stx: Obj) -> CoreResult<Obj> {
    let id_stx = crate::env::attributes::get_ident(m, Syntax::from_obj(stx))?;
    let id = crate::elab::info_tree::main::realize_global_const_no_overload_with_info_entry(
        m,
        id_stx.clone(),
        lean_types::Option::none(),
    )?;
    crate::env::core_m_ops::check_deprecated_at(m, &id_stx, &id)?;
    crate::env::extra_mod_uses::record_extra_mod_use_from_decl(m, &id, false)?;
    Ok(id.into_obj())
}

/// Basic.lean:549, `builtin_initialize registerTraceClass `PrettyPrinter.delab` (and `.input`):
/// its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.PrettyPrinter.Delaborator.Basic.0.Lean.PrettyPrinter.initFn._@.Lean.PrettyPrinter.Delaborator.Basic.407216755._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_delab_407216755() -> Result<Obj, IoError> {
    crate::core::rt::trace::register_trace_classes(
        &[
            (name!("PrettyPrinter.delab"), false),
            (name!("PrettyPrinter.delab.input"), false),
        ],
        hygienic_private_name(
            &["Lean", "PrettyPrinter", "Delaborator", "Basic"],
            &["Lean", "PrettyPrinter", "initFn"],
            407216755,
            2,
        ),
    )
}
