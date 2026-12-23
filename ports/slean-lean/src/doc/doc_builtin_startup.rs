//! Startup code of `Lean.Elab.DocString.Builtin` and `Lean.Elab.DocString.Builtin.Postponed`
//! (`src/Lean/Elab/DocString/Builtin.lean`, `…/Builtin/Postponed.lean`): `leanOutputExt`, the
//! deferred-check `handlerExt` and the `deferred_doc_check`/`builtin_deferred_doc_check`
//! attributes, the `initFn`s and their exported lambdas (spec 002 FR24/FR26). Ported by
//! compiler-ir (runtime's finish-line init steps).

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value as _};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::env_extension::SimplePersistentEnvExtensionDescrApi as _;
use lean_types::lean::environment::WriteLogApi as _;
use lean_types::lean::exception::Exception;
use lean_types::monad::CoreM;

fn sh<T: lean_obj::Value>(v: T) -> T {
    lean_obj::Shared::new(v).into_inner()
}

/// `private builtin_initialize leanOutputExt : EnvExtension (NameMap (Array (MessageSeverity ×
/// String))) ← registerEnvExtension (asyncMode := .local) (pure {})` (Builtin.lean:715): its
/// `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.0.Lean.Doc.initFn._@.Lean.Elab.DocString.Builtin.765136268._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_lean_output_ext() -> Result<Obj, IoError> {
    use lean_types::OptionApi as _;
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    crate::env::typed::register_env_extension::<Obj>(
        sh(lean_output_ext_mk_initial(Obj::boxed(1)).into_obj()),
        lean_types::Option::none(),
        AsyncMode::local(),
        sh(crate::data::data::options::private_name(
            name!("Lean.Elab.DocString.Builtin"),
            name!("Lean.Doc.leanOutputExt"),
        )),
        false,
        false,
    )
    .map(lean_obj::Value::into_obj)
}

/// `leanOutputExt`'s `mkInitial := pure {}` (`initFn._lam_0`, over the hoisted `{}`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.0.Lean.Doc.initFn._lam_0._@.Lean.Elab.DocString.Builtin.765136268._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn lean_output_ext_lam_0(v: Obj) -> Obj {
    lean_obj::closure::est_out(Ok(v))
}

type HandlerMap = lean_types::lean_std::data::tree_map::basic::TreeMap<Name, Name>;

fn name_cmp(a: &Name, b: &Name) -> std::cmp::Ordering {
    slean_rt::containers::name::quick_cmp(a, b)
}

/// `builtin_initialize handlerExt : SimplePersistentEnvExtension (Name × Name) (NameMap Name) ←
/// registerSimplePersistentEnvExtension { addEntryFn := fun m (key, declName) => m.insert key
/// declName, addImportedFn := … }` (Postponed.lean:63): its `initFn` (`toArrayFn` the default,
/// `asyncMode := .mainOnly`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Postponed.0.Lean.Doc.DeferredCheck.initFn._@.Lean.Elab.DocString.Builtin.Postponed.3792406048._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_handler_ext() -> Result<Obj, IoError> {
    use lean_types::OptionApi as _;

    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    let descr = lean_types::lean::env_extension::SimplePersistentEnvExtensionDescr::<Obj, Obj>::mk(
        sh(crate::core::rt::names::name(&[
            "Lean",
            "Doc",
            "DeferredCheck",
            "handlerExt",
        ])),
        sh(handler_ext_add_entry().into_obj()),
        sh(handler_ext_add_imported().into_obj()),
        sh(handler_ext_to_array().into_obj()),
        lean_types::Option::none(),
        AsyncMode::main_only(),
        lean_types::Option::none(),
        false,
    );
    let inhabited = lean_types::init::prelude::Inhabited::<Obj>::from_obj(Obj::boxed(1));
    crate::env::env_extension::register_simple_persistent_env_extension(&inhabited, sh(descr))
        .map(lean_obj::Value::into_obj)
}

/// `handlerExt`'s `addEntryFn` (`initFn._lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Postponed.0.Lean.Doc.DeferredCheck.initFn._lam_0._@.Lean.Elab.DocString.Builtin.Postponed.3792406048._hygCtx._hyg.2"
)]
pub fn handler_ext_lam_0(m: Obj, e: Obj) -> Obj {
    use lean_types::{Prod, ProdApi as _};
    use slean_rt::containers::TreeMapExt as _;
    let e = Prod::<Name, Name>::from_obj(e);
    HandlerMap::from_obj(m)
        .insert(name_cmp, e.fst().clone(), e.snd().clone())
        .into_obj()
}

/// `handlerExt`'s `addImportedFn := fun nss => nss.foldl (init := {}) fun m ns => ns.foldl (init
/// := m) fun m (key, declName) => m.insert key declName` (`initFn._lam_1`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Postponed.0.Lean.Doc.DeferredCheck.initFn._lam_1._@.Lean.Elab.DocString.Builtin.Postponed.3792406048._hygCtx._hyg.2",
    boxed
)]
pub fn handler_ext_lam_1(nss: &Obj) -> Obj {
    use lean_types::{Prod, ProdApi as _};
    use slean_rt::containers::TreeMapExt as _;
    let mut m = HandlerMap::from_obj(Obj::boxed(1));
    for ns in lean_obj::LArray::<lean_obj::LArray<Obj>>::cast_ref(nss).iter() {
        for e in ns.iter() {
            let e = Prod::<Name, Name>::cast_ref(e);
            m = m.insert(name_cmp, e.fst().clone(), e.snd().clone());
        }
    }
    m.into_obj()
}

/// `handlerExt`'s `toArrayFn := fun es => es.toArray` (`initFn._lam_2`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Postponed.0.Lean.Doc.DeferredCheck.initFn._lam_2._@.Lean.Elab.DocString.Builtin.Postponed.3792406048._hygCtx._hyg.2"
)]
pub fn handler_ext_lam_2(es: Obj) -> Obj {
    use lean_types::containers::ListApi as _;
    lean_obj::LArray::from_iter(lean_types::List::<Obj>::from_obj(es).iter().cloned()).into_obj()
}

fn throw_str<T>(m: &mut CoreM<'_>, s: &str) -> Result<T, Exception> {
    crate::core::rt::monad_env::throw_error(
        m,
        crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(s)),
    )
}

/// The deferred-check attributes' common prefix of `add`: ``unless kind == .global do throwError
/// "invalid attribute `<attr>`, must be global"``, then ``if let `(attr|<attr> $x) := stx then
/// realizeGlobalConstNoOverload x else throwError "invalid `<attr>` syntax"``.
fn attr_key(
    m: &mut CoreM<'_>,
    lean: &Obj,
    zero: &Obj,
    attr: &Obj,
    stx: Obj,
    kind: u8,
    global_err: &str,
    syntax_err: &str,
) -> Result<Name, Exception> {
    let attr = Name::cast_ref(attr);
    if kind != 0 {
        return throw_str(m, global_err);
    }
    let lean = lean_obj::LString::cast_ref(lean).as_str().to_owned();
    let simple = crate::core::rt::names::name(&[&lean, "Parser", "Attr", "simple"]);
    let stx = Syntax::from_obj(stx);
    let zero = lean_obj::Nat::cast_ref(zero);
    let one = lean_obj::Nat::from_u64(1);
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), &simple) {
        return throw_str(m, syntax_err);
    }
    if !slean_init::core_data::init::prelude::syntax_matches_ident(
        &slean_init::core_data::init::prelude::syntax_get_arg(&stx, zero),
        attr,
    ) {
        return throw_str(m, syntax_err);
    }
    let args = slean_init::core_data::init::prelude::syntax_get_arg(&stx, &one);
    if !slean_init::core_data::init::prelude::syntax_matches_null(args.clone(), &one) {
        return throw_str(m, syntax_err);
    }
    crate::meta::reserved_name_action::realize_global_const_no_overload(
        m,
        slean_init::core_data::init::prelude::syntax_get_arg(&args, zero),
    )
}

/// `builtin_initialize registerBuiltinAttribute { name := `deferred_doc_check, applicationTime :=
/// .afterCompilation, add := fun decl stx kind => do …; modifyEnv (handlerExt.addEntry · (key,
/// decl)) }` (Postponed.lean:91): its `initFn` (`ref` its own name, `erase` the default).
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Postponed.0.Lean.Doc.DeferredCheck.initFn._@.Lean.Elab.DocString.Builtin.Postponed.1993970768._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_deferred_doc_check_attr() -> Result<Obj, IoError> {
    let attr = sh(crate::core::rt::names::name(&["deferred_doc_check"]));
    crate::meta::startup::register_builtin_attribute(
        sh(crate::core::rt::names::hygienic_private_name(
            &["Lean", "Elab", "DocString", "Builtin", "Postponed"],
            &["Lean", "Doc", "DeferredCheck", "initFn"],
            1993970768,
            2,
        )),
        attr.clone(),
        "Registers a `DeferredCheckHandler` for deferred docstring checks whose data has the named type.",
        lean_types::lean::attributes::AttributeApplicationTime::AfterCompilation,
        deferred_doc_check_add(
            Obj::boxed(0),
            lean_obj::LString::new("Lean").into_obj(),
            lean_obj::Nat::from_u64(0).into_obj(),
            attr.clone().into_obj(),
        ),
        deferred_doc_check_erase(attr.into_obj()),
    )
}

/// `deferred_doc_check`'s `add` (`initFn._lam_1`, over `Name.anonymous`, `"Lean"`, `0` and the
/// attribute's name).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Postponed.0.Lean.Doc.DeferredCheck.initFn._lam_1._@.Lean.Elab.DocString.Builtin.Postponed.1993970768._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn deferred_doc_check_attr_add(
    m: &mut CoreM<'_>,
    _anonymous: Obj,
    lean: Obj,
    zero: &Obj,
    attr: &Obj,
    decl: Obj,
    stx: Obj,
    kind: u8,
) -> Result<Obj, Exception> {
    use crate::core::rt::core_m::CoreOps;
    use lean_types::ProdApi as _;
    use lean_types::init::prelude::NameApi as _;
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    let key = attr_key(
        m,
        &lean,
        zero,
        attr,
        stx,
        kind,
        "invalid attribute `deferred_doc_check`, must be global",
        "invalid `deferred_doc_check` syntax",
    )?;
    let ext = lean_types::lean::environment::PersistentEnvExtension::<Obj, Obj, Obj>::from_obj(
        HANDLER_EXT.get().clone(),
    );
    let async_mode = ext.to_env_extension().async_mode().clone();
    let entry = lean_types::Prod::<Name, Obj>::new(key, decl).into_obj();
    m.modify_env(|env| {
        crate::env::typed::persistent_ext_add_entry(
            ext,
            env,
            entry,
            &async_mode,
            Name::anonymous(),
            lean_types::lean::environment::WriteLog::missing(),
        )
    });
    Ok(Obj::boxed(0))
}

/// Both deferred-check attributes' default `erase` (`initFn._lam_2`, over the attribute's name):
/// ``throwError "Attribute `[{name}]` cannot be erased"``.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Postponed.0.Lean.Doc.DeferredCheck.initFn._lam_2._@.Lean.Elab.DocString.Builtin.Postponed.1993970768._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn deferred_doc_check_attr_erase(
    m: &mut CoreM<'_>,
    attr: Obj,
    _decl: &Obj,
) -> Result<Obj, Exception> {
    crate::meta::startup::attr_cannot_be_erased(m, &attr)
}

/// `builtin_initialize registerBuiltinAttribute { name := `builtin_deferred_doc_check, …, add :=
/// fun decl stx kind => do …; declareBuiltin decl <| mkAppB (.const ``addBuiltinHandler [])
/// (toExpr key) (.const decl []) }` (Postponed.lean:106): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Postponed.0.Lean.Doc.DeferredCheck.initFn._@.Lean.Elab.DocString.Builtin.Postponed.195487833._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_builtin_deferred_doc_check_attr() -> Result<Obj, IoError> {
    let attr = sh(crate::core::rt::names::name(&[
        "builtin_deferred_doc_check",
    ]));
    let s = |x: &str| lean_obj::LString::new(x).into_obj();
    crate::meta::startup::register_builtin_attribute(
        sh(crate::core::rt::names::hygienic_private_name(
            &["Lean", "Elab", "DocString", "Builtin", "Postponed"],
            &["Lean", "Doc", "DeferredCheck", "initFn"],
            195487833,
            2,
        )),
        attr.clone(),
        "Registers a builtin `DeferredCheckHandler` for deferred docstring checks whose data has the named type.",
        lean_types::lean::attributes::AttributeApplicationTime::AfterCompilation,
        builtin_deferred_doc_check_add(
            s("Lean"),
            s("Doc"),
            s("DeferredCheck"),
            lean_obj::Nat::from_u64(0).into_obj(),
            attr.clone().into_obj(),
        ),
        deferred_doc_check_erase(attr.into_obj()),
    )
}

/// `builtin_deferred_doc_check`'s `add` (`initFn._lam_0`, over `"Lean"`, `"Doc"`,
/// `"DeferredCheck"`, `0` and the attribute's name).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Postponed.0.Lean.Doc.DeferredCheck.initFn._lam_0._@.Lean.Elab.DocString.Builtin.Postponed.195487833._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn builtin_deferred_doc_check_attr_add(
    m: &mut CoreM<'_>,
    lean: Obj,
    doc: Obj,
    deferred_check: Obj,
    zero: &Obj,
    attr: &Obj,
    decl: Obj,
    stx: Obj,
    kind: u8,
) -> Result<Obj, Exception> {
    use lean_types::containers::ListApi as _;
    use lean_types::lean::expr::{Expr, ExprApi as _};
    let key = attr_key(
        m,
        &lean,
        zero,
        attr,
        stx,
        kind,
        "invalid attribute `builtin_deferred_doc_check`, must be global",
        "invalid `builtin_deferred_doc_check` syntax",
    )?;
    let str_ = |o: &Obj| lean_obj::LString::cast_ref(o).as_str().to_owned();
    let (lean, doc, deferred_check) = (str_(&lean), str_(&doc), str_(&deferred_check));
    let add_builtin_handler =
        crate::core::rt::names::name(&[&lean, &doc, &deferred_check, "addBuiltinHandler"]);
    let decl = Name::from_obj(decl);
    let value = crate::data::vocab::expr::mk_app_b(
        Expr::r#const(add_builtin_handler, lean_types::List::nil()),
        crate::data::vocab::to_expr::name_to_expr_aux(key),
        Expr::r#const(decl.clone(), lean_types::List::nil()),
    );
    crate::compiler_ir::compiler::init_attr::declare_builtin(m, decl, value)
        .map(|()| lean_obj::Obj::boxed(0))
}

lean_obj::global! {
    pub static HANDLER_EXT: lean_obj::Obj = "l_Lean_Doc_DeferredCheck_handlerExt";
}

lean_obj::import! {
    pap fn lean_output_ext_mk_initial(v: Obj) -> Closure = "l___private_Lean_Elab_DocString_Builtin_0__Lean_Doc_initFn___lam__0_00___x40_Lean_Elab_DocString_Builtin_765136268____hygCtx___hyg_2____boxed" / 2;
    pap fn handler_ext_add_entry() -> Closure = "l___private_Lean_Elab_DocString_Builtin_Postponed_0__Lean_Doc_DeferredCheck_initFn___lam__0_00___x40_Lean_Elab_DocString_Builtin_Postponed_3792406048____hygCtx___hyg_2_" / 2;
    pap fn handler_ext_add_imported() -> Closure = "l___private_Lean_Elab_DocString_Builtin_Postponed_0__Lean_Doc_DeferredCheck_initFn___lam__1_00___x40_Lean_Elab_DocString_Builtin_Postponed_3792406048____hygCtx___hyg_2____boxed" / 1;
    pap fn handler_ext_to_array() -> Closure = "l___private_Lean_Elab_DocString_Builtin_Postponed_0__Lean_Doc_DeferredCheck_initFn___lam__2_00___x40_Lean_Elab_DocString_Builtin_Postponed_3792406048____hygCtx___hyg_2_" / 1;
    pap fn deferred_doc_check_add(anonymous: Obj, lean: Obj, zero: Obj, attr: Obj) -> Closure = "l___private_Lean_Elab_DocString_Builtin_Postponed_0__Lean_Doc_DeferredCheck_initFn___lam__1_00___x40_Lean_Elab_DocString_Builtin_Postponed_1993970768____hygCtx___hyg_2____boxed" / 10;
    pap fn deferred_doc_check_erase(attr: Obj) -> Closure = "l___private_Lean_Elab_DocString_Builtin_Postponed_0__Lean_Doc_DeferredCheck_initFn___lam__2_00___x40_Lean_Elab_DocString_Builtin_Postponed_1993970768____hygCtx___hyg_2____boxed" / 5;
    pap fn builtin_deferred_doc_check_add(lean: Obj, doc: Obj, deferred_check: Obj, zero: Obj, attr: Obj) -> Closure = "l___private_Lean_Elab_DocString_Builtin_Postponed_0__Lean_Doc_DeferredCheck_initFn___lam__0_00___x40_Lean_Elab_DocString_Builtin_Postponed_195487833____hygCtx___hyg_2____boxed" / 11;
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::s;
    lean_obj::import! {
        fn f_l_lean_name_mkstr3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr3";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.instImpl._@.Lean.Elab.DocString.Builtin.Postponed.1706582166._hygCtx._hyg.8", module = "Lean.Elab.DocString.Builtin.Postponed")] pub c_l_lean_doc_instimpl_00_x40_lean_elab_docstring_builtin_postponed_1706582166_hygctx_hyg_8 "Lean.Doc.instImpl._@.Lean.Elab.DocString.Builtin.Postponed.1706582166._hygCtx._hyg.8" = {
        let v181_x_1 = s("PostponedName");
        let v181_x_2 = c_l_lean_doc_instimpl_closed_0_00_x40_lean_elab_docstring_builtin_postponed_1706582166_hygctx_hyg_8();
        let v181_x_3 = c_l_private_lean_elab_docstring_builtin_postponed_0_lean_initfn_closed_6_00_x40_lean_elab_docstring_builtin_postponed_3257731387_hygctx_hyg_4();
        f_l_lean_name_mkstr3(v181_x_3.clone(), v181_x_2.clone(), v181_x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.instImpl._@.Lean.Elab.DocString.Builtin.Postponed.1858815893._hygCtx._hyg.8", module = "Lean.Elab.DocString.Builtin.Postponed")] pub c_l_lean_doc_instimpl_00_x40_lean_elab_docstring_builtin_postponed_1858815893_hygctx_hyg_8 "Lean.Doc.instImpl._@.Lean.Elab.DocString.Builtin.Postponed.1858815893._hygCtx._hyg.8" = {
        let v180_x_1 = s("PostponedKind");
        let v180_x_2 = c_l_lean_doc_instimpl_closed_0_00_x40_lean_elab_docstring_builtin_postponed_1706582166_hygctx_hyg_8();
        let v180_x_3 = c_l_private_lean_elab_docstring_builtin_postponed_0_lean_initfn_closed_6_00_x40_lean_elab_docstring_builtin_postponed_3257731387_hygctx_hyg_4();
        f_l_lean_name_mkstr3(v180_x_3.clone(), v180_x_2.clone(), v180_x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_doc_instimpl_closed_0_00_x40_lean_elab_docstring_builtin_postponed_1706582166_hygctx_hyg_8 "Lean.Doc.instImpl._closed_0._@.Lean.Elab.DocString.Builtin.Postponed.1706582166._hygCtx._hyg.8" = {
        s("Doc")
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.instTypeNamePostponedKind", module = "Lean.Elab.DocString.Builtin.Postponed")] pub c_l_lean_doc_insttypenamepostponedkind "Lean.Doc.instTypeNamePostponedKind" = { c_l_lean_doc_instimpl_00_x40_lean_elab_docstring_builtin_postponed_1858815893_hygctx_hyg_8() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.instTypeNamePostponedName", module = "Lean.Elab.DocString.Builtin.Postponed")] pub c_l_lean_doc_insttypenamepostponedname "Lean.Doc.instTypeNamePostponedName" = { c_l_lean_doc_instimpl_00_x40_lean_elab_docstring_builtin_postponed_1706582166_hygctx_hyg_8() } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_docstring_builtin_postponed_0_lean_initfn_closed_6_00_x40_lean_elab_docstring_builtin_postponed_3257731387_hygctx_hyg_4 "_private.Lean.Elab.DocString.Builtin.Postponed.0.Lean.initFn._closed_6._@.Lean.Elab.DocString.Builtin.Postponed.3257731387._hygCtx._hyg.4" = {
        s("Lean")
    } }
}
