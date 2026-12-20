//! `inherit_doc` (src/Lean/Elab/InheritDoc.lean): the attribute's registration (its `initFn`), its
//! `add` and default `erase` lambdas, and the builtin docstring `@[builtin_doc]` registers for it.
//! The attribute's closures are paps of the lambdas' exported symbols (their ports below): the
//! environment's attribute map holds them, and snapshots compact it.

use crate::core::rt::CoreOps as _;
use crate::core::rt::names::name;
use lean_obj::{LString, Obj, Value};
use lean_types::OptionApi as _;
use lean_types::init::data::format::basic::FormatApi as _;
use lean_types::init::prelude::{Name, NameApi as _, Syntax};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::core_m::StateApi as _;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::exception::Exception;
use lean_types::lean::message::MessageData;
use lean_types::lean::message::MessageDataApi as _;
use lean_types::monad::CoreM;

type CoreResult<T> = Result<T, Exception>;

fn text(s: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(s))
}

/// The `initFn`'s own name (the attribute's `ref`, the builtin docstring's declaration).
fn init_fn_name() -> Name {
    crate::core::rt::names::hygienic_private_name(
        &["Lean", "Elab", "InheritDoc"],
        &["Lean", "initFn"],
        1662202576,
        2,
    )
}

// Lean v4.37.0's hygiene hash of this `initFn` is 1662202576 (v4.36's was 3339340806); its lambdas
// keep their numbers and arguments.

lean_obj::import! {
    pap fn add_pap(c0: lean_obj::Obj, c1: lean_obj::Obj, c2: lean_obj::Obj, c3: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Elab_InheritDoc_0__Lean_initFn___lam__0_00___x40_Lean_Elab_InheritDoc_1662202576____hygCtx___hyg_2____boxed" / 10;
    pap fn erase_pap(attr_name: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Elab_InheritDoc_0__Lean_initFn___lam__1_00___x40_Lean_Elab_InheritDoc_1662202576____hygCtx___hyg_2____boxed" / 5;
}

/// `builtin_initialize registerBuiltinAttribute { name := `inherit_doc, descr, add,
/// applicationTime := .afterCompilation }`: its `initFn` (`ref` is the initFn's own name).
#[lean_obj::lean_export(
    "_private.Lean.Elab.InheritDoc.0.Lean.initFn._@.Lean.Elab.InheritDoc.1662202576._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn() -> Result<Obj, IoError> {
    use lean_types::lean::attributes::{
        AttributeApplicationTime, AttributeImpl, AttributeImplApi as _, AttributeImplCore,
        AttributeImplCoreApi as _,
    };
    let attr_name = name(&["inherit_doc"]);
    let core = AttributeImplCore::mk(
        init_fn_name(),
        attr_name.clone(),
        LString::new("inherit documentation from a specified declaration"),
        AttributeApplicationTime::AfterCompilation,
    );
    // The compiled closure's captures (its closed terms); the port reads none of them.
    let add = add_pap(Obj::boxed(0), Obj::boxed(0), Obj::boxed(0), Obj::boxed(0));
    let erase = erase_pap(attr_name.into_obj());
    let attr = AttributeImpl::mk(
        core,
        add.into_obj(),
        erase.into_obj(),
        crate::env::attributes::default_forwarded_attrs(),
    );
    let attr = lean_obj::Shared::new(attr).into_inner();
    crate::env::attributes::register_builtin_attribute(attr).map(|_| Obj::boxed(0))
}

/// `@[builtin_doc]`'s registration of the `initFn`'s docstring.
#[lean_obj::lean_export(
    "_private.Lean.Elab.InheritDoc.0.Lean.initFn._regBuiltin._private.Lean.Elab.InheritDoc.0.Lean.initFn.docString_1._@.Lean.Elab.InheritDoc.1662202576._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_doc_string() -> Result<Obj, IoError> {
    crate::parser::safe::doc_extension::rest::add_builtin_doc_string(
        init_fn_name(),
        LString::new(
            "Uses documentation from a specified declaration.\n\n`@[inherit_doc decl]` is used to inherit the documentation from the declaration `decl`.",
        ),
    )
    .map(|()| Obj::boxed(0))
}

/// The attribute's default `erase`: ``throwError m!"Attribute `[{name}]` cannot be erased"``.
#[lean_obj::lean_export(
    "_private.Lean.Elab.InheritDoc.0.Lean.initFn._lam_1._@.Lean.Elab.InheritDoc.1662202576._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn init_fn_erase(m: &mut CoreM<'_>, attr_name: Obj, _decl: &Obj) -> CoreResult<Obj> {
    let msg = MessageData::compose(
        MessageData::compose(
            text("Attribute `["),
            crate::data::vocab::message::message_of_name(Name::from_obj(attr_name)),
        ),
        text("]` cannot be erased"),
    );
    crate::core::rt::monad_env::throw_error(m, msg)
}

/// An `IO` result in `CoreM` (`MonadLiftT IO CoreM`): an error becomes an exception at the
/// context's reference.
fn lift_io<T>(m: &mut CoreM<'_>, r: Result<T, IoError>) -> CoreResult<T> {
    use lean_types::lean::core_m::ContextApi as _;
    use lean_types::lean::exception::ExceptionApi as _;
    r.map_err(|e| {
        let s = slean_init::system::init::system::io_error::to_string(e);
        let msg = crate::data::vocab::message::message_of_format(
            lean_types::init::data::format::basic::Format::text(s),
        );
        Exception::error(m.ctx().r#ref().clone(), msg)
    })
}

fn env(m: &mut CoreM<'_>) -> LeanEnvironment {
    m.with_state(|s| s.env().clone())
}

/// `modifyEnv f` in `CoreM` (its cache reset too).
fn modify_env(m: &mut CoreM<'_>, f: impl FnOnce(LeanEnvironment) -> LeanEnvironment) {
    crate::core::rt::CoreOps::modify_env(m, f);
}

/// `withoutExporting x` in `CoreM`: `x` with the environment's exporting flag cleared, restored
/// after (also on error); `x` alone outside a module or when the flag is already clear.
fn without_exporting<T>(
    m: &mut CoreM<'_>,
    x: impl FnOnce(&mut CoreM<'_>) -> CoreResult<T>,
) -> CoreResult<T> {
    use lean_types::lean::environment::{EnvironmentHeaderApi as _, LeanEnvironmentApi as _};
    let e = env(m);
    let old = e.is_exporting();
    if !crate::env::environment::header(&e).is_module() || !old {
        return x(m);
    }
    modify_env(m, |e| crate::env::environment::set_exporting(e, false));
    let r = x(m);
    modify_env(m, |e| crate::env::environment::set_exporting(e, old));
    r
}

/// `inheritDocStringExt.find? (level := .server) env declName`.
fn find_inherited(env: LeanEnvironment, n: &Name) -> Option<Name> {
    use lean_types::init::prelude::{Inhabited, InhabitedApi as _};
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    let ext = crate::lean_globals::lean::doc_string::extension::INHERIT_DOC_STRING_EXT
        .get()
        .clone();
    let mode = lean_types::lean::environment::PersistentEnvExtension::<Obj, Obj, Obj>::from_obj(
        ext.clone().into_obj(),
    )
    .to_env_extension()
    .async_mode()
    .clone();
    let inhabited = Inhabited::mk(Name::anonymous());
    crate::env::env_extension::map_find(
        // v4.37's compiled `MapDeclarationExtension.find?` borrows the instance.
        &inhabited,
        &ext,
        env,
        n.clone(),
        &mode,
        lean_types::lean::environment::OLeanLevel::from_repr(1),
    )
    .get()
    .cloned()
}

/// `addInheritedDocString declName target` (src/Lean/DocString/Extension.lean) in `CoreM`:
/// `declName`'s docstring is `target`'s (copied when a public declaration inherits a private
/// one's, whose importers could not resolve the alias).
fn add_inherited_doc_string(m: &mut CoreM<'_>, decl_name: Name, target: Name) -> CoreResult<()> {
    use lean_types::init::core::SumView;
    let attr_msg = |suffix: &str| {
        MessageData::compose(
            MessageData::compose(
                text("invalid `[inherit_doc]` attribute, declaration `"),
                crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false),
            ),
            text(suffix),
        )
    };
    if crate::env::environment::get_module_idx_for_q(&env(m), &decl_name)
        .get()
        .is_some()
    {
        return crate::core::rt::monad_env::throw_error(m, attr_msg("` is in an imported module"));
    }
    if find_inherited(env(m), &decl_name).is_some() {
        return crate::core::rt::monad_env::throw_error(
            m,
            attr_msg("` already has an `[inherit_doc]` attribute"),
        );
    }
    if find_inherited(env(m), &target).as_ref() == Some(&decl_name) {
        return crate::core::rt::monad_env::throw_error(
            m,
            text("invalid `[inherit_doc]` attribute, cycle detected"),
        );
    }
    let is_private = |n: &Name| crate::core::private_name::is_private_name(n);
    let inherit = |m: &mut CoreM<'_>| {
        modify_env(m, |e| {
            crate::env::typed::map_ext_insert(
                crate::lean_globals::lean::doc_string::extension::INHERIT_DOC_STRING_EXT
                    .get()
                    .clone(),
                e,
                decl_name.clone(),
                target.clone(),
                false,
            )
        })
    };
    if !is_private(&decl_name) && is_private(&target) {
        let doc = crate::parser::safe::doc_extension::rest::find_internal_doc_string_q(
            env(m),
            target.clone(),
            true,
        );
        let doc = lift_io(m, doc)?;
        match doc.get().map(|d| d.view()) {
            Some(SumView::Inl { val: md }) => {
                let md = md.clone();
                modify_env(m, |e| {
                    crate::env::typed::map_ext_insert(
                        crate::lean_globals::lean::doc_string::extension::DOC_STRING_EXT
                            .get()
                            .clone(),
                        e,
                        decl_name.clone(),
                        md,
                        false,
                    )
                });
            }
            Some(SumView::Inr { val: verso }) => {
                let verso = verso.clone();
                modify_env(m, |e| {
                    crate::env::typed::map_ext_insert(
                        crate::lean_globals::lean::doc_string::extension::VERSO_DOC_STRING_EXT
                            .get()
                            .clone(),
                        e,
                        decl_name.clone(),
                        verso,
                        false,
                    )
                });
            }
            None => inherit(m),
            _ => unreachable!("a Sum is inl or inr"),
        }
    } else {
        inherit(m);
    }
    Ok(())
}

/// The attribute's `add decl stx kind` (the `initFn`'s `_lam_0`; its four leading arguments are
/// the compiled closure's closed terms): `stx` must be `inherit_doc id`, a global attribute;
/// `decl` inherits `id`'s docstring, with a warning when `decl` has its own and (outside a module,
/// or in the server) when `id` has none.
#[lean_obj::lean_export(
    "_private.Lean.Elab.InheritDoc.0.Lean.initFn._lam_0._@.Lean.Elab.InheritDoc.1662202576._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn init_fn_add(
    m: &mut CoreM<'_>,
    _c0: Obj,
    _c1: Obj,
    _c2: &Obj,
    _c3: Obj,
    decl: Obj,
    stx: Obj,
    kind: u8,
) -> CoreResult<Obj> {
    let decl = Name::from_obj(decl);
    let stx = Syntax::from_obj(stx);
    let attr_name = name(&["inherit_doc"]);
    if kind != 0 {
        return crate::env::attributes::throw_attr_must_be_global(m, &attr_name, kind);
    }
    let syntax_error = |m: &mut CoreM<'_>| -> CoreResult<Obj> {
        crate::core::rt::monad_env::throw_error(m, text("Invalid `[inherit_doc]` attribute syntax"))
    };
    let arg = |s: &Syntax, i: u64| {
        slean_init::core_data::init::prelude::syntax_get_arg(s, &lean_obj::Nat::from_u64(i))
    };
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx.clone(),
        &name(&["Lean", "Parser", "Attr", "simple"]),
    ) {
        return syntax_error(m);
    }
    let head = arg(&stx, 0);
    if !slean_init::core_data::init::prelude::syntax_matches_ident(&head, &attr_name) {
        return syntax_error(m);
    }
    let rest = arg(&stx, 1);
    let id = if slean_init::core_data::init::meta::defs::syntax_is_none(&rest) {
        None
    } else {
        if !slean_init::core_data::init::prelude::syntax_matches_null(
            rest.clone(),
            &lean_obj::Nat::from_u64(1),
        ) {
            return syntax_error(m);
        }
        let id = arg(&rest, 0);
        if !slean_init::core_data::init::prelude::syntax_is_of_kind(id.clone(), &name(&["ident"])) {
            return syntax_error(m);
        }
        Some(id)
    };
    m.with_ref(head, |m| {
        let Some(id) = id else {
            return crate::core::rt::monad_env::throw_error(
                m,
                text("Invalid `[inherit_doc]` attribute: Could not infer doc source"),
            );
        };
        // allow inheriting private docstrings
        let decl_name = without_exporting(m, |m| {
            crate::elab::info_tree::main::realize_global_const_no_overload_with_info(m, &id, None)
        })?;
        crate::env::core_m_ops::check_deprecated_at(m, &id, &decl_name)?;
        let own = crate::parser::safe::markdown::render::find_simple_doc_string_q(
            env(m),
            decl.clone(),
            false,
            crate::lean_globals::lean::data::options::EMPTY
                .get()
                .clone(),
            Name::anonymous(),
            <lean_types::List<_> as lean_types::ListApi<_>>::nil(),
            lean_types::Option::none(),
        );
        if lift_io(m, own)?.get().is_some() {
            let e = crate::elab::info_tree::main::mk_const_with_level_params(m, &decl)?;
            let msg = MessageData::compose(
                crate::data::vocab::message_format::of_expr_port(e),
                text(" already has a doc string"),
            );
            crate::core::rt::log::log_warning(m, msg)?;
        }
        // Outside the server, we do not have access to all docstrings
        let in_server = {
            use lean_types::lean::data::options::OptionApi as _;
            let opt = crate::lean_globals::lean::core_m::IN_SERVER.get();
            let opts = crate::env::core_m_ops::checked_options(m.ctx());
            crate::data::data::options::get_bool(&opts, opt.name(), opt.def_value().view())
        };
        let is_module = {
            use lean_types::lean::environment::EnvironmentHeaderApi as _;
            crate::env::environment::header(&env(m)).is_module()
        };
        if !is_module || in_server {
            let target_doc = crate::parser::safe::doc_extension::rest::find_internal_doc_string_q(
                env(m),
                decl_name.clone(),
                true,
            );
            if lift_io(m, target_doc)?.get().is_none() {
                let e = crate::elab::info_tree::main::mk_const_with_level_params(m, &decl_name)?;
                let msg = MessageData::compose(
                    crate::data::vocab::message_format::of_expr_port(e),
                    text(" does not have a doc string"),
                );
                crate::core::rt::log::log_warning_at(m, &id, msg)?;
            }
        }
        add_inherited_doc_string(m, decl, decl_name)?;
        Ok(Obj::boxed(0))
    })
}
