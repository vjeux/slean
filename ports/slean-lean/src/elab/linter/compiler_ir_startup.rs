//! Startup code of linter modules the oracle's all-Rust finish line lists as init steps (spec 002
//! FR24). Ported by compiler-ir (the coordinator's reassignment of runtime's remaining init steps,
//! Dec 11).

#![forbid(unsafe_code)]

use lean_obj::Obj;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::environment::PersistentEnvExtensionDescrCoreApi as _;

/// `src/Lean/Linter/DocsOnAlt.lean`'s `builtin_initialize addLinter docsOnAlt`: its `initFn`, the
/// linter as its closed term builds it (`run` the pap of the ported `docsOnAlt._lam_3` over the
/// paps of `_lam_2`, `_lam_1` and `_lam_0`; `name` its private declaration name), FR25/FR26.
#[lean_obj::lean_export(
    "_private.Lean.Linter.DocsOnAlt.0.Lean.Linter.DocsOnAlt.initFn._@.Lean.Linter.DocsOnAlt.3556210182._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_add_docs_on_alt() -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    use lean_types::lean::elab::command::{Linter, LinterApi as _};
    let run = docs_on_alt_run(
        docs_on_alt_lam_2().into_obj(),
        docs_on_alt_lam_1().into_obj(),
        docs_on_alt_lam_0().into_obj(),
    );
    let linter = Linter::mk(
        lean_obj::Shared::new(run.into_obj()).into_inner(),
        lean_obj::Shared::new(crate::data::data::options::private_name(
            "Lean.Linter.DocsOnAlt",
            "Lean.Linter.DocsOnAlt.docsOnAlt",
        ))
        .into_inner(),
    );
    crate::elab::command::add_linter(lean_obj::Shared::new(linter).into_inner())
        .map(|_| Obj::boxed(0))
}

lean_obj::import! {
    pap fn docs_on_alt_run(a: Obj, b: Obj, c: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Linter_DocsOnAlt_0__Lean_Linter_DocsOnAlt_docsOnAlt___lam__3___boxed" / 7;
    pap fn docs_on_alt_lam_0() -> lean_obj::closure::Closure = "l___private_Lean_Linter_DocsOnAlt_0__Lean_Linter_DocsOnAlt_docsOnAlt___lam__0___boxed" / 1;
    pap fn docs_on_alt_lam_1() -> lean_obj::closure::Closure = "l___private_Lean_Linter_DocsOnAlt_0__Lean_Linter_DocsOnAlt_docsOnAlt___lam__1___boxed" / 1;
    pap fn docs_on_alt_lam_2() -> lean_obj::closure::Closure = "l___private_Lean_Linter_DocsOnAlt_0__Lean_Linter_DocsOnAlt_docsOnAlt___lam__2___boxed" / 1;
}

type NameMap =
    lean_types::lean_std::data::tree_map::basic::TreeMap<lean_types::init::prelude::Name, Obj>;

/// `src/Lean/Linter/MissingDocs.lean`'s `builtin_initialize missingDocsExt : PersistentEnvExtension
/// (Name × Name) (Name × Name × Handler) (List (Name × Name) × NameMap Handler) ←
/// registerPersistentEnvExtension { mkInitial, addImportedFn, addEntryFn, exportEntriesFn, statsFn
/// }`: its `initFn`, every callback the pap of an exported lambda the compiled closed terms build
/// (`mkInitial`/`addImportedFn` over `builtinHandlersRef`), FR25/FR26.
#[lean_obj::lean_export(
    "_private.Lean.Linter.MissingDocs.0.Lean.Linter.MissingDocs.initFn._@.Lean.Linter.MissingDocs.103323494._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_missing_docs_ext() -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    use lean_types::OptionApi as _;
    use lean_types::ProdApi as _;
    use lean_types::containers::ListApi as _;
    use lean_types::lean::environment::{
        AsyncMode, AsyncModeApi as _, PersistentEnvExtensionDescr,
        PersistentEnvExtensionDescrApi as _,
    };
    let r = crate::elab::linter::missing_docs::BUILTIN_HANDLERS_REF
        .get()
        .clone();
    let core = lean_types::lean::environment::PersistentEnvExtensionDescrCore::<Obj, Obj, Obj>::mk(
        crate::core::rt::names::name(&["Lean", "Linter", "MissingDocs", "missingDocsExt"]),
        md_mk_initial(r.clone()).into_obj(),
        md_add_imported(r).into_obj(),
        md_add_entry().into_obj(),
        md_export_entries_ex().into_obj(),
        md_stats().into_obj(),
        AsyncMode::main_only(),
        lean_types::Option::none(),
        false,
        false,
    );
    let descr =
        PersistentEnvExtensionDescr::<Obj, Obj, Obj>::mk(core, md_export_entries().into_obj());
    // `σ`'s default (the original's `_redArg` drops it): `([], {})`.
    let default =
        lean_types::Prod::<lean_types::List<Obj>, Obj>::new(lean_types::List::nil(), Obj::boxed(1));
    let inhabited = lean_types::init::prelude::Inhabited::<Obj>::from_obj(default.into_obj());
    crate::env::environment::register_persistent_env_extension_unsafe(
        &inhabited,
        lean_obj::Shared::new(descr).into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// The local entries of `missingDocsExt`'s state `(entries, handlers)`, oldest first.
fn local_entries(s: &Obj) -> lean_obj::LArray<Obj> {
    use lean_obj::Value as _;
    use lean_types::ProdApi as _;
    use lean_types::containers::ListApi as _;
    let st = lean_types::Prod::<lean_types::List<Obj>, Obj>::cast_ref(s);
    let mut v: Vec<Obj> = st.fst().iter().cloned().collect();
    v.reverse();
    lean_obj::LArray::from_vec(v)
}

/// `missingDocsExt`'s `exportEntriesFn := fun s => s.1.reverse.toArray` (`initFn._lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.Linter.MissingDocs.0.Lean.Linter.MissingDocs.initFn._lam_0._@.Lean.Linter.MissingDocs.103323494._hygCtx._hyg.2"
)]
pub fn missing_docs_ext_lam_0(s: Obj) -> Obj {
    use lean_obj::Value as _;
    local_entries(&s).into_obj()
}

/// `missingDocsExt`'s `statsFn := fun s => format "number of local entries: " ++ format
/// s.1.length` (`initFn._lam_1`).
#[lean_obj::lean_export(
    "_private.Lean.Linter.MissingDocs.0.Lean.Linter.MissingDocs.initFn._lam_1._@.Lean.Linter.MissingDocs.103323494._hygCtx._hyg.2"
)]
pub fn missing_docs_ext_lam_1(s: Obj) -> Obj {
    use lean_obj::Value as _;
    use lean_types::ProdApi as _;
    use lean_types::containers::ListApi as _;
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    let st = lean_types::Prod::<lean_types::List<Obj>, Obj>::cast_ref(&s);
    let n = st.fst().iter().count();
    Format::append(
        Format::text(lean_obj::LString::new("number of local entries: ")),
        Format::text(lean_obj::LString::new(&n.to_string())),
    )
    .into_obj()
}

/// `missingDocsExt`'s `exportEntriesFnEx`, derived from `exportEntriesFn` (`initFn._lam_2`): the
/// entries at every `.olean` level.
#[lean_obj::lean_export(
    "_private.Lean.Linter.MissingDocs.0.Lean.Linter.MissingDocs.initFn._lam_2._@.Lean.Linter.MissingDocs.103323494._hygCtx._hyg.2",
    boxed
)]
pub fn missing_docs_ext_lam_2(_env: &Obj, s: Obj) -> Obj {
    use lean_obj::Value as _;
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
    let a = local_entries(&s).into_obj();
    OLeanEntries::<Obj>::mk(a.clone(), a.clone(), a).into_obj()
}

/// `missingDocsExt`'s `addEntryFn := fun (entries, s) (n, k, h) => ((n, k)::entries, s.insert k
/// h)` (`initFn._lam_3`).
#[lean_obj::lean_export(
    "_private.Lean.Linter.MissingDocs.0.Lean.Linter.MissingDocs.initFn._lam_3._@.Lean.Linter.MissingDocs.103323494._hygCtx._hyg.2"
)]
pub fn missing_docs_ext_lam_3(st: Obj, e: Obj) -> Obj {
    use lean_obj::Value as _;
    use lean_types::ProdApi as _;
    use lean_types::containers::ListApi as _;
    use slean_rt::containers::TreeMapExt as _;
    let st = lean_types::Prod::<lean_types::List<Obj>, Obj>::from_obj(st);
    let e = lean_types::Prod::<lean_types::init::prelude::Name, Obj>::from_obj(e);
    let kh = lean_types::Prod::<lean_types::init::prelude::Name, Obj>::cast_ref(e.snd());
    let (k, h) = (kh.fst().clone(), kh.snd().clone());
    let entry =
        lean_types::Prod::<lean_types::init::prelude::Name, lean_types::init::prelude::Name>::new(
            e.fst().clone(),
            k.clone(),
        );
    let entries = lean_types::List::cons(entry.into_obj(), st.fst().clone());
    let s = NameMap::from_obj(st.snd().clone()).insert(slean_rt::containers::name::quick_cmp, k, h);
    lean_types::Prod::<lean_types::List<Obj>, Obj>::new(entries, s.into_obj()).into_obj()
}

/// `missingDocsExt`'s `mkInitial := return ([], ← builtinHandlersRef.get)` (`initFn._lam_4`).
#[lean_obj::lean_export(
    "_private.Lean.Linter.MissingDocs.0.Lean.Linter.MissingDocs.initFn._lam_4._@.Lean.Linter.MissingDocs.103323494._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn missing_docs_ext_lam_4(r: &Obj) -> Obj {
    use lean_types::ProdApi as _;
    use lean_types::containers::ListApi as _;
    let handlers = lean_obj::monad::LeanRef::<NameMap>::new(r.clone())
        .expect("builtinHandlersRef is an IO.Ref")
        .get();
    lean_obj::closure::est_out(Ok(lean_types::Prod::<lean_types::List<Obj>, Obj>::new(
        lean_types::List::nil(),
        handlers.into_obj(),
    )
    .into_obj()))
}

/// `missingDocsExt`'s `addImportedFn` (`initFn._lam_5`, at `ImportM`): the builtin handlers, then
/// every imported `(declName, key)` inserted with `mkHandler declName`.
#[lean_obj::lean_export(
    "_private.Lean.Linter.MissingDocs.0.Lean.Linter.MissingDocs.initFn._lam_5._@.Lean.Linter.MissingDocs.103323494._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn missing_docs_ext_lam_5(r: &Obj, mods: &Obj, ctx: &Obj) -> Obj {
    use lean_obj::Value as _;
    use lean_types::ProdApi as _;
    use lean_types::containers::ListApi as _;
    use slean_rt::containers::TreeMapExt as _;
    let mut s = lean_obj::monad::LeanRef::<NameMap>::new(r.clone())
        .expect("builtinHandlersRef is an IO.Ref")
        .get();
    let ctx = lean_types::lean::environment::Context::cast_ref(ctx);
    for es in lean_obj::LArray::<lean_obj::LArray<Obj>>::cast_ref(mods).iter() {
        for e in es.iter() {
            let nk = lean_types::Prod::<
                lean_types::init::prelude::Name,
                lean_types::init::prelude::Name,
            >::cast_ref(e);
            match crate::elab::linter::missing_docs::mk_handler_unsafe(nk.fst().clone(), ctx) {
                Ok(h) => s = s.insert(slean_rt::containers::name::quick_cmp, nk.snd().clone(), h),
                Err(err) => return lean_obj::closure::est_out(Err(err.into_obj())),
            }
        }
    }
    lean_obj::closure::est_out(Ok(lean_types::Prod::<lean_types::List<Obj>, Obj>::new(
        lean_types::List::nil(),
        s.into_obj(),
    )
    .into_obj()))
}

lean_obj::import! {
    pap fn md_mk_initial(r: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Linter_MissingDocs_0__Lean_Linter_MissingDocs_initFn___lam__4_00___x40_Lean_Linter_MissingDocs_103323494____hygCtx___hyg_2____boxed" / 2;
    pap fn md_add_imported(r: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Linter_MissingDocs_0__Lean_Linter_MissingDocs_initFn___lam__5_00___x40_Lean_Linter_MissingDocs_103323494____hygCtx___hyg_2____boxed" / 4;
    pap fn md_add_entry() -> lean_obj::closure::Closure = "l___private_Lean_Linter_MissingDocs_0__Lean_Linter_MissingDocs_initFn___lam__3_00___x40_Lean_Linter_MissingDocs_103323494____hygCtx___hyg_2_" / 2;
    pap fn md_export_entries_ex() -> lean_obj::closure::Closure = "l___private_Lean_Linter_MissingDocs_0__Lean_Linter_MissingDocs_initFn___lam__2_00___x40_Lean_Linter_MissingDocs_103323494____hygCtx___hyg_2____boxed" / 2;
    pap fn md_stats() -> lean_obj::closure::Closure = "l___private_Lean_Linter_MissingDocs_0__Lean_Linter_MissingDocs_initFn___lam__1_00___x40_Lean_Linter_MissingDocs_103323494____hygCtx___hyg_2_" / 1;
    pap fn md_export_entries() -> lean_obj::closure::Closure = "l___private_Lean_Linter_MissingDocs_0__Lean_Linter_MissingDocs_initFn___lam__0_00___x40_Lean_Linter_MissingDocs_103323494____hygCtx___hyg_2_" / 1;
}

/// `src/Lean/Linter/MissingDocs.lean`'s `builtin_initialize let mkAttr builtin name :=
/// registerBuiltinAttribute {…}; mkAttr true `builtin_missing_docs_handler; mkAttr false
/// `missing_docs_handler`: its `initFn` (`mkAttr` inlined; `ref` the initFn's own name).
#[lean_obj::lean_export(
    "_private.Lean.Linter.MissingDocs.0.Lean.Linter.MissingDocs.initFn._@.Lean.Linter.MissingDocs.573930092._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_missing_docs_handler_attrs() -> Result<Obj, IoError> {
    missing_docs_handler_attr(true, "builtin_missing_docs_handler")?;
    missing_docs_handler_attr(false, "missing_docs_handler")
}

/// `mkAttr builtin name` (`initFn._lam_1`): `add` the pap of the exported `_lam_2` over the
/// closed terms' `"Lean"`, `"Linter"`, `"MissingDocs"`, `builtin`, `.anonymous` and the name;
/// `erase` the default `_lam_0`.
fn missing_docs_handler_attr(builtin: bool, attr_name: &str) -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    use lean_types::init::prelude::NameApi as _;
    let s = |n: lean_types::init::prelude::Name| lean_obj::Shared::new(n).into_inner();
    let r = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Linter", "MissingDocs"],
        &["Lean", "Linter", "MissingDocs", "initFn"],
        573930092,
        2,
    );
    let attr = s(crate::core::rt::names::name(&[attr_name]));
    let descr = format!(
        "{}adds a syntax traversal for the missing docs linter",
        if builtin { "(builtin) " } else { "" }
    );
    let str_ = |v: &str| lean_obj::LString::new(v).into_obj();
    crate::meta::startup::register_builtin_attribute(
        s(r),
        attr.clone(),
        &descr,
        lean_types::lean::attributes::AttributeApplicationTime::AfterCompilation,
        mdh_add(
            str_("Lean"),
            str_("Linter"),
            str_("MissingDocs"),
            Obj::boxed(builtin as usize),
            lean_types::init::prelude::Name::anonymous().into_obj(),
            attr.clone().into_obj(),
        ),
        mdh_erase(attr.into_obj()),
    )
}

/// The missing-docs-handler attributes' default `erase` (`initFn._lam_0`): the attribute cannot
/// be erased.
#[lean_obj::lean_export(
    "_private.Lean.Linter.MissingDocs.0.Lean.Linter.MissingDocs.initFn._lam_0._@.Lean.Linter.MissingDocs.573930092._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn missing_docs_handler_attr_erase(
    m: &mut lean_types::monad::CoreM<'_>,
    attr: Obj,
    _decl: &Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    crate::meta::startup::attr_cannot_be_erased(m, &attr)
}

/// The missing-docs-handler attributes' `add` (`initFn._lam_2`): global only; a non-builtin
/// handler must be `meta` and declared in the current module; the declaration a `Handler` or
/// `SimpleHandler` (else the original's error); then for the builtin attribute `declareBuiltin
/// declName (addBuiltinHandler key h)`, else `missingDocsExt.addEntry env (declName, key, ←
/// mkHandler declName)`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lean.Linter.MissingDocs.0.Lean.Linter.MissingDocs.initFn._lam_2._@.Lean.Linter.MissingDocs.573930092._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn missing_docs_handler_attr_add(
    m: &mut lean_types::monad::CoreM<'_>,
    lean: Obj,
    linter: Obj,
    missing_docs: Obj,
    builtin: u8,
    _anonymous: Obj,
    attr: Obj,
    decl_name: Obj,
    stx: Obj,
    kind: u8,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_obj::Value as _;
    use lean_types::OptionApi as _;
    use lean_types::containers::ListApi as _;
    use lean_types::init::prelude::{Name, NameApi as _};
    use lean_types::lean::expr::{Expr, ExprApi as _};
    use lean_types::lean::message::MessageDataApi as _;
    let builtin = builtin != 0;
    let attr = Name::from_obj(attr);
    let decl_name = Name::from_obj(decl_name);
    let md = |last: &str| {
        let n = Name::str(Name::anonymous(), lean_obj::LString::from_obj(lean.clone()));
        let n = Name::str(n, lean_obj::LString::from_obj(linter.clone()));
        let n = Name::str(n, lean_obj::LString::from_obj(missing_docs.clone()));
        Name::str(n, lean_obj::LString::new(last))
    };
    if kind != 0 {
        return crate::env::attributes::throw_attr_must_be_global(m, &attr, kind);
    }
    if !builtin {
        crate::env::attributes::ensure_attr_decl_is_meta(
            m,
            attr.clone(),
            decl_name.clone(),
            lean_types::lean::attributes::AttributeKind::from_repr(kind),
        )?;
    }
    let env = m.env();
    if !builtin
        && crate::env::environment::get_module_idx_for_q(&env, &decl_name)
            .get()
            .is_some()
    {
        return crate::env::attributes::throw_attr_decl_in_imported_module(m, &attr, &decl_name);
    }
    let decl = crate::core::rt::monad_env::get_const_info(m, decl_name.clone())?;
    let fn_name_stx =
        crate::env::attributes::get_ident(m, lean_types::init::prelude::Syntax::from_obj(stx))?;
    let key = crate::elab::info_tree::main::realize_global_const_no_overload_with_info_entry(
        m,
        fn_name_stx,
        lean_types::Option::none(),
    )?;
    crate::env::extra_mod_uses::record_extra_mod_use_from_decl(m, &key, false)?;
    let ty = crate::data::vocab::declaration::ci_type(&decl);
    let handler = md("Handler");
    let simple = md("SimpleHandler");
    let is_const = |n: &Name| {
        slean_leanobj::expr_eq::expr_eqv(&ty, &Expr::r#const(n.clone(), lean_types::List::nil()))
    };
    let no_levels = {
        use lean_types::containers::ListApi as _;
        crate::data::vocab::declaration::level_params(&decl)
            .iter()
            .next()
            .is_none()
    };
    let (is_handler, is_simple) = (is_const(&handler), is_const(&simple));
    if !(no_levels && (is_handler || is_simple)) {
        use crate::core::rt::message::{indent_expr, of_name, of_str};
        let c = lean_types::lean::message::MessageData::compose;
        let msg = c(
            of_str("Unexpected type for missing docs handler: Expected `"),
            crate::data::vocab::message_format::of_const_name_port(handler, false),
        );
        let msg = c(
            c(msg, of_str("` or `")),
            crate::data::vocab::message_format::of_const_name_port(simple, false),
        );
        let msg = c(c(msg, of_str("`, but `")), of_name(&decl_name));
        let msg = c(c(msg, of_str("` has type")), indent_expr(&ty));
        return crate::core::rt::monad_env::throw_error(m, msg);
    }
    if builtin {
        let h = if is_simple {
            crate::data::vocab::expr::mk_app(
                crate::data::vocab::expr::mk_const(
                    Name::str(simple.clone(), lean_obj::LString::new("toHandler")),
                    lean_types::List::nil(),
                ),
                crate::data::vocab::expr::mk_const(decl_name.clone(), lean_types::List::nil()),
            )
        } else {
            crate::data::vocab::expr::mk_const(decl_name.clone(), lean_types::List::nil())
        };
        let v = crate::data::vocab::expr::mk_app_b(
            crate::data::vocab::expr::mk_const(md("addBuiltinHandler"), lean_types::List::nil()),
            crate::data::vocab::to_expr::name_to_expr_aux(key),
            h,
        );
        return crate::compiler_ir::compiler::init_attr::declare_builtin(m, decl_name, v)
            .map(|()| lean_obj::Obj::boxed(0));
    }
    let ctx = {
        use lean_types::lean::environment::{Context, ContextApi as _};
        Context::mk(
            env.clone(),
            crate::env::core_m_ops::checked_options(m.context()),
        )
    };
    let h = match crate::elab::linter::missing_docs::mk_handler_unsafe(decl_name.clone(), &ctx) {
        Ok(h) => h,
        Err(e) => {
            // `liftM` of `ImportM` into `CoreM`: the error's text as an exception at the reference.
            use lean_types::init::data::format::basic::FormatApi as _;
            use lean_types::lean::exception::ExceptionApi as _;
            let s = slean_init::system::init::system::io_error::to_string(e);
            let msg = crate::data::vocab::message::message_of_format(
                lean_types::init::data::format::basic::Format::text(s),
            );
            return Err(lean_types::lean::exception::Exception::error(m.ref_(), msg));
        }
    };
    let env = crate::elab::linter::missing_docs::add_handler(env, decl_name, key, h);
    m.modify_env(|_| env);
    Ok(Obj::boxed(0))
}

lean_obj::import! {
    pap fn mdh_add(lean: Obj, linter: Obj, missing_docs: Obj, builtin: Obj, anonymous: Obj, attr: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Linter_MissingDocs_0__Lean_Linter_MissingDocs_initFn___lam__2_00___x40_Lean_Linter_MissingDocs_573930092____hygCtx___hyg_2____boxed" / 12;
    pap fn mdh_erase(attr: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Linter_MissingDocs_0__Lean_Linter_MissingDocs_initFn___lam__0_00___x40_Lean_Linter_MissingDocs_573930092____hygCtx___hyg_2____boxed" / 5;
}
