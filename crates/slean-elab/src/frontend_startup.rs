//! frontend's remaining startup code (spec 002 FR24): `initFn`s of `builtin_initialize`s in
//! `src/Lean/Elab/Term.lean` (`builtin_incremental`), `src/Lean/Elab/App.lean` (`elab_as_elim`)
//! and `src/Lean/Elab/DeprecatedArg.lean` (`linter.deprecated.arg`), with the lambdas their
//! attributes run. An attribute's closures are paps of the lambdas' exported symbols (their ports
//! here): the environment's attribute map holds them, and snapshots compact it.

use lean_obj::{LString, Obj};
use lean_types::containers::ListApi as _;
use lean_types::init::prelude::{Name, NameApi as _, Syntax};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::attributes::AttributeApplicationTime;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::ExprApi as _;
use lean_types::monad::CoreM;

type CoreResult<T> = Result<T, Exception>;

fn name(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |n, p| Name::str(n, LString::new(p)))
}

// ---------------------------------------------------------------------------------------------
// src/Lean/Elab/Term.lean: `@[inherit_doc incrementalAttr, builtin_doc] builtin_initialize
// registerBuiltinAttribute { name := `builtin_incremental, … }`

/// The `initFn`'s own name (the attribute's `ref`, the builtin docstring's declaration).
fn builtin_incremental_init_fn_name() -> Name {
    slean_core::rt::names::hygienic_private_name(
        &["Lean", "Elab", "Term"],
        &["Lean", "Elab", "initFn"],
        2114473129,
        2,
    )
}

lean_obj::import! {
    pap fn builtin_incremental_add_pap(c0: lean_obj::Obj, c1: lean_obj::Obj, c2: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Elab_Term_0__Lean_Elab_initFn___lam__0_00___x40_Lean_Elab_Term_2114473129____hygCtx___hyg_2____boxed" / 9;
    pap fn builtin_incremental_erase_pap(attr: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Elab_Term_0__Lean_Elab_initFn___lam__1_00___x40_Lean_Elab_Term_2114473129____hygCtx___hyg_2____boxed" / 5;
}

/// `registerBuiltinAttribute { name := `builtin_incremental, descr := s!"(builtin)
/// {incrementalAttr.attr.descr}", applicationTime := .afterCompilation, add }`: its `initFn`.
pub fn init_fn_builtin_incremental() -> Result<Obj, IoError> {
    use lean_types::lean::attributes::{
        AttributeImplApi as _, AttributeImplCoreApi as _, TagAttributeApi as _,
    };
    let incremental = lean_calls::lean::elab::term::INCREMENTAL_ATTR.get();
    let descr = format!(
        "(builtin) {}",
        incremental.attr().to_attribute_impl_core().descr().as_str()
    );
    let attr = name(&["builtin_incremental"]);
    // The compiled closure's captures (its closed terms); the port reads none of them.
    let add = builtin_incremental_add_pap(Obj::boxed(0), Obj::boxed(0), Obj::boxed(0));
    let erase = builtin_incremental_erase_pap(attr.clone().into_obj());
    slean_meta::startup::register_builtin_attribute(
        builtin_incremental_init_fn_name(),
        attr,
        &descr,
        AttributeApplicationTime::AfterCompilation,
        add,
        erase,
    )
}

/// `builtin_incremental`'s `add decl stx kind` (the `initFn`'s `_lam_0`; its three leading
/// arguments are the compiled closure's closed terms): no arguments, a global attribute, and
/// `addBuiltinIncrementalElab decl` declared to run at initialization.
pub fn builtin_incremental_add(
    m: &mut CoreM<'_>,
    _c0: Obj,
    _c1: Obj,
    _c2: Obj,
    decl: Obj,
    stx: Obj,
    kind: u8,
) -> CoreResult<Obj> {
    let decl = Name::from_obj(decl);
    lean_calls::lean::attributes::ensure_no_args(m, Syntax::from_obj(stx))?;
    if kind != 0 {
        return slean_env::attributes::throw_attr_must_be_global(
            m,
            &name(&["builtin_incremental"]),
            kind,
        );
    }
    let f = lean_types::lean::expr::Expr::app(
        slean_data::vocab::expr::mk_const(
            name(&["Lean", "Elab", "addBuiltinIncrementalElab"]),
            lean_types::List::nil(),
        ),
        slean_data::vocab::to_expr::name_to_expr_aux(decl.clone()),
    );
    lean_calls::lean::compiler::init_attr::declare_builtin(m, decl, f)
}

/// `builtin_incremental`'s default `erase` (the `initFn`'s `_lam_1`).
pub fn builtin_incremental_erase(m: &mut CoreM<'_>, attr: Obj, _decl: &Obj) -> CoreResult<Obj> {
    slean_meta::startup::attr_cannot_be_erased(m, &attr)
}

/// `@[builtin_doc]`'s registration of the `initFn`'s docstring (`incrementalAttr`'s, inherited).
pub fn init_fn_builtin_incremental_doc_string() -> Result<Obj, IoError> {
    lean_calls::lean::doc_string::extension::add_builtin_doc_string(
        builtin_incremental_init_fn_name(),
        LString::new(
            "Marks an elaborator (tactic or command, currently) as supporting incremental elaboration.\n\nFor unmarked elaborators, the corresponding snapshot bundle field in the elaboration context is\nunset so as to prevent accidental, incorrect reuse.",
        ),
    )
}

// ---------------------------------------------------------------------------------------------
// src/Lean/Elab/DeprecatedArg.lean

slean_data::builtin_options! {
    namespace "Lean.Elab";
    init_fn_linter_deprecated_arg = "linter.deprecated.arg": Bool = true,
        "if true, generate deprecation warnings and errors for deprecated parameters";
}

// ---------------------------------------------------------------------------------------------
// src/Lean/Elab/App.lean: `@[builtin_doc] builtin_initialize elabAsElim : TagAttribute ←
// registerTagAttribute `elab_as_elim "…" (applicationTime := .afterCompilation) validate`

lean_obj::import! {
    pap fn elab_as_elim_validate_pap(c0: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Elab_App_0__Lean_Elab_Term_initFn___lam__1_00___x40_Lean_Elab_App_3092713055____hygCtx___hyg_2____boxed" / 5;
}

/// `elabAsElim`'s `initFn`: the tag attribute `elab_as_elim`, applied after compilation (the
/// structural and well-founded recursion modules' auxiliary declarations do not get it).
pub fn init_fn_elab_as_elim() -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    let shared = |o: Obj| lean_obj::Shared::new(o).into_inner();
    // The compiled closure's capture (a closed term); the port reads none of it.
    let validate = elab_as_elim_validate_pap(Obj::boxed(0));
    lean_calls::lean::attributes::register_tag_attribute(
        lean_obj::Shared::new(name(&["elab_as_elim"])).into_inner(),
        lean_obj::Shared::new(LString::new(
            "instructs elaborator that the arguments of the function application should be elaborated as were an eliminator",
        ))
        .into_inner(),
        shared(validate.into_obj()),
        lean_obj::Shared::new(name(&["Lean", "Elab", "Term", "elabAsElim"])).into_inner(),
        1,
        AsyncMode::main_only(),
        false,
    )
    .map(lean_obj::Value::into_obj)
}

/// `elab_as_elim`'s `validate declName` (the `initFn`'s `_lam_1`, its leading argument a closed
/// term): in `MetaM` from the default context and state, no optional or auto parameters, and an
/// eliminator `getElabElimInfo` accepts.
pub fn elab_as_elim_validate(m: &mut CoreM<'_>, _c0: Obj, decl: Obj) -> CoreResult<Obj> {
    let decl = Name::from_obj(decl);
    slean_meta::startup::run_meta(m, |meta| {
        let info = slean_core::rt::monad_env::get_const_info(meta, decl.clone())?;
        let ty = lean_calls::lean::declaration::r_type(&info);
        if crate::app::has_opt_auto_params(meta, ty)? {
            return slean_core::rt::monad_env::throw_error(
                meta,
                lean_calls::lean::message::string_to_message_data(LString::new(
                    "`[elab_as_elim]` attribute cannot be used in declarations containing optional and auto parameters",
                )),
            );
        }
        crate::app::get_elab_elim_info(meta, decl)?;
        Ok(Obj::boxed(0))
    })
}
