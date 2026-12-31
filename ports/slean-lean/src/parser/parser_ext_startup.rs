//! Startup code of `Lean.Parser.Extension` (`src/Lean/Parser/Extension.lean`): `aliasExtension`,
//! `parserExtension`, the `run_builtin_parser_attribute_hooks`/`run_parser_attribute_hooks`
//! attributes and the `parserAttr` attribute implementation builder, the `initFn`s and their
//! exported lambdas (spec 002 FR24/FR26). Ported by compiler-ir (runtime's finish-line init
//! steps).

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value as _};
use lean_types::init::prelude::Name;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::exception::Exception;

fn sh<T: lean_obj::Value>(v: T) -> T {
    lean_obj::Shared::new(v).into_inner()
}

/// `builtin_initialize aliasExtension : EnvExtension (NameMap ParserAliasValue) ←
/// registerEnvExtension parserAliasesRef.get` (Extension.lean:710): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Parser.Extension.0.Lean.Parser.initFn._@.Lean.Parser.Extension.1918044636._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_alias_extension() -> Result<Obj, IoError> {
    use lean_types::OptionApi as _;
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    crate::env::environment::register_env_extension(
        sh(alias_extension_mk_initial(
            crate::lean_globals::lean::parser::extension::PARSER_ALIASES_REF
                .get()
                .clone(),
        )
        .into_obj()),
        lean_types::Option::none(),
        AsyncMode::main_only(),
        sh(crate::core::rt::names::name(&[
            "Lean",
            "Parser",
            "aliasExtension",
        ])),
        false,
        false,
    )
    .map(lean_obj::Value::into_obj)
}

/// `aliasExtension`'s `mkInitial := parserAliasesRef.get` (`initFn._lam_0`, over the reference).
#[lean_obj::lean_export(
    "_private.Lean.Parser.Extension.0.Lean.Parser.initFn._lam_0._@.Lean.Parser.Extension.1918044636._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn alias_extension_lam_0(r: &Obj) -> Obj {
    let r = lean_obj::monad::LeanRef::<Obj>::new(r.clone()).expect("parserAliasesRef: an IO.Ref");
    lean_obj::closure::est_out(Ok(r.get()))
}

/// `builtin_initialize parserExtension : ParserExtension ← registerScopedEnvExtension {
/// mkInitial := ParserExtension.mkInitial, addEntry := ParserExtension.addEntryImpl, toOLeanEntry
/// := ParserExtension.Entry.toOLeanEntry, ofOLeanEntry := ParserExtension.OLeanEntry.toEntry }`
/// (Extension.lean:348): its `initFn` (`exportEntry?` and `finalizeImport` the defaults, its
/// `_lam_0` and `_lam_1`).
#[lean_obj::lean_export(
    "_private.Lean.Parser.Extension.0.Lean.Parser.initFn._@.Lean.Parser.Extension.227734417._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_parser_extension() -> Result<Obj, IoError> {
    use lean_types::OptionApi as _;

    let descr = lean_types::compat::scoped_env_ext_descr_mk::<Obj, Obj, Obj>(
        sh(crate::core::rt::names::name(&[
            "Lean",
            "Parser",
            "parserExtension",
        ])),
        sh(parser_extension_mk_initial().into_obj()),
        sh(parser_extension_of_olean_entry().into_obj()),
        sh(parser_extension_to_olean_entry().into_obj()),
        sh(parser_extension_add_entry().into_obj()),
        sh(parser_extension_finalize_import().into_obj()),
        sh(parser_extension_export_entry().into_obj()),
        false,
        false,
        lean_types::Option::none(),
    );
    let ext = crate::env::scoped_env_extension::register_scoped_env_extension_unsafe(sh(descr))?;
    // (what `mkInitial` begins with, and the aliases, which `compileParserDescr` looks up)
    use crate::lean_globals::lean::parser::extension as at;
    let reads = [
        at::BUILTIN_TOKEN_TABLE.get(),
        at::BUILTIN_SYNTAX_NODE_KIND_SET_REF.get(),
        at::BUILTIN_PARSER_CATEGORIES_REF.get(),
        at::PARSER_ALIASES_REF.get(),
    ];
    crate::env::parallel_import::note_reads(&ext, &reads, |e| {
        use lean_types::lean::parser::extension::{OLeanEntry, OLeanEntryView};
        match OLeanEntry::cast_ref(e).view() {
            OLeanEntryView::Parser { decl_name, .. } => Some(decl_name),
            _ => None,
        }
    });
    Ok(lean_obj::Value::into_obj(ext))
}

/// `parserExtension`'s `exportEntry?`, the default (`initFn._lam_0`): the entry at every `.olean`
/// level.
#[lean_obj::lean_export(
    "_private.Lean.Parser.Extension.0.Lean.Parser.initFn._lam_0._@.Lean.Parser.Extension.227734417._hygCtx._hyg.2",
    boxed
)]
pub fn parser_extension_lam_0(_s: &Obj, e: Obj) -> Obj {
    use lean_types::OptionApi as _;
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
    let s = lean_types::Option::<Obj>::some(e);
    OLeanEntries::<lean_types::Option<Obj>>::mk(s.clone(), s.clone(), s).into_obj()
}

/// `parserExtension`'s `finalizeImport := id` (`initFn._lam_1`).
#[lean_obj::lean_export(
    "_private.Lean.Parser.Extension.0.Lean.Parser.initFn._lam_1._@.Lean.Parser.Extension.227734417._hygCtx._hyg.2",
    boxed
)]
pub fn parser_extension_lam_1(s: &Obj) -> Obj {
    s.clone()
}

/// A builtin attribute of `Lean.Parser.Extension`: `ref` the `initFn`'s own name,
/// `applicationTime := .afterTypeChecking`.
fn parser_ext_attribute(
    hash: u64,
    name: &str,
    descr: &str,
    add: Closure,
    erase: Closure,
) -> Result<Obj, IoError> {
    use lean_types::lean::attributes::{
        AttributeApplicationTime, AttributeImpl, AttributeImplApi as _, AttributeImplCore,
        AttributeImplCoreApi as _,
    };
    let r = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Parser", "Extension"],
        &["Lean", "Parser", "initFn"],
        hash,
        2,
    );
    let core = AttributeImplCore::mk(
        sh(r),
        sh(crate::core::rt::names::name(&[name])),
        sh(lean_obj::LString::new(descr)),
        AttributeApplicationTime::AfterTypeChecking,
    );
    let attr = AttributeImpl::mk(core, sh(add.into_obj()), sh(erase.into_obj()));
    crate::env::attributes::register_builtin_attribute(sh(attr))
}

/// `builtin_initialize registerBuiltinAttribute { name := `run_builtin_parser_attribute_hooks,
/// descr := "…", add := fun decl stx _ => do Attribute.Builtin.ensureNoArgs stx;
/// runParserAttributeHooks Name.anonymous decl (builtin := true) }` (Extension.lean:322): its
/// `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Parser.Extension.0.Lean.Parser.initFn._@.Lean.Parser.Extension.3646333153._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_run_builtin_parser_attribute_hooks() -> Result<Obj, IoError> {
    let attr = sh(crate::core::rt::names::name(&[
        "run_builtin_parser_attribute_hooks",
    ]));
    parser_ext_attribute(
        3646333153,
        "run_builtin_parser_attribute_hooks",
        "explicitly run hooks normally activated by builtin parser attributes",
        run_builtin_hooks_add(Obj::boxed(0)),
        hooks_attr_erase_pap(attr.into_obj()),
    )
}

/// `builtin_initialize registerBuiltinAttribute { name := `run_parser_attribute_hooks, … (builtin
/// := false) }` (Extension.lean:331): its `initFn` (`erase` the previous one's lambda over this
/// attribute's name).
#[lean_obj::lean_export(
    "_private.Lean.Parser.Extension.0.Lean.Parser.initFn._@.Lean.Parser.Extension.3789407938._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_run_parser_attribute_hooks() -> Result<Obj, IoError> {
    let attr = sh(crate::core::rt::names::name(&[
        "run_parser_attribute_hooks",
    ]));
    parser_ext_attribute(
        3789407938,
        "run_parser_attribute_hooks",
        "explicitly run hooks normally activated by parser attributes",
        run_hooks_add(Obj::boxed(0)),
        hooks_attr_erase_pap(attr.into_obj()),
    )
}

fn run_hooks(
    m: &mut lean_types::monad::CoreM<'_>,
    cat: Obj,
    decl: Obj,
    stx: Obj,
    builtin: bool,
) -> Result<Obj, Exception> {
    crate::env::attributes::ensure_no_args(m, lean_types::init::prelude::Syntax::from_obj(stx))?;
    crate::parser::safe::extension::run_parser_attribute_hooks(
        m,
        Name::from_obj(cat),
        Name::from_obj(decl),
        builtin,
    )?;
    Ok(Obj::boxed(0))
}

/// `run_builtin_parser_attribute_hooks`'s `add` (`initFn._lam_0`, over `Name.anonymous`).
#[lean_obj::lean_export(
    "_private.Lean.Parser.Extension.0.Lean.Parser.initFn._lam_0._@.Lean.Parser.Extension.3646333153._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn run_builtin_hooks_attr_add(
    m: &mut lean_types::monad::CoreM<'_>,
    cat: Obj,
    decl: Obj,
    stx: Obj,
    _kind: u8,
) -> Result<Obj, Exception> {
    run_hooks(m, cat, decl, stx, true)
}

/// `run_parser_attribute_hooks`'s `add` (`initFn._lam_0`, over `Name.anonymous`).
#[lean_obj::lean_export(
    "_private.Lean.Parser.Extension.0.Lean.Parser.initFn._lam_0._@.Lean.Parser.Extension.3789407938._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn run_hooks_attr_add(
    m: &mut lean_types::monad::CoreM<'_>,
    cat: Obj,
    decl: Obj,
    stx: Obj,
    _kind: u8,
) -> Result<Obj, Exception> {
    run_hooks(m, cat, decl, stx, false)
}

/// Both hook attributes' default `erase` (`initFn._lam_1` of the first, over the attribute's
/// name): ``throwError "Attribute `[{name}]` cannot be erased"``.
#[lean_obj::lean_export(
    "_private.Lean.Parser.Extension.0.Lean.Parser.initFn._lam_1._@.Lean.Parser.Extension.3646333153._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn hooks_attr_erase(
    m: &mut lean_types::monad::CoreM<'_>,
    attr: Obj,
    decl: &Obj,
) -> Result<Obj, Exception> {
    crate::parser::safe::extension::attr_lams::erase_lam_0(m, attr, decl)
}

/// `builtin_initialize registerAttributeImplBuilder `parserAttr fun ref args => match args with |
/// [DataValue.ofName attrName, DataValue.ofName catName] => pure $ mkParserAttributeImpl attrName
/// catName ref | _ => throw "invalid parser attribute implementation builder arguments"`
/// (Extension.lean:580): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Parser.Extension.0.Lean.Parser.initFn._@.Lean.Parser.Extension.3896994716._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_parser_attr_builder() -> Result<Obj, IoError> {
    crate::env::attributes::register_attribute_impl_builder(
        sh(crate::core::rt::names::name(&["parserAttr"])),
        sh(parser_attr_builder().into_obj()),
    )
}

/// The `parserAttr` builder (`initFn._lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.Parser.Extension.0.Lean.Parser.initFn._lam_0._@.Lean.Parser.Extension.3896994716._hygCtx._hyg.2"
)]
pub fn parser_attr_builder_lam_0(r: Obj, args: Obj) -> Obj {
    use lean_types::containers::ListApi as _;
    use lean_types::init::prelude::{Except, ExceptApi as _};
    use lean_types::lean::data::kv_map::{DataValue, DataValueView};
    let args = lean_types::List::<DataValue>::from_obj(args);
    let names: Vec<Name> = args
        .iter()
        .filter_map(|d| match d.view() {
            DataValueView::OfName { v } => Some(v.clone()),
            _ => None,
        })
        .collect();
    if args.iter().count() == 2 && names.len() == 2 {
        let attr = crate::parser::safe::extension::mk_parser_attribute_impl(
            names[0].clone(),
            names[1].clone(),
            Name::from_obj(r),
        );
        Except::<lean_obj::LString, Obj>::ok(attr.into_obj()).into_obj()
    } else {
        Except::<lean_obj::LString, Obj>::error(lean_obj::LString::new(
            "invalid parser attribute implementation builder arguments",
        ))
        .into_obj()
    }
}

lean_obj::import! {
    pap fn alias_extension_mk_initial(r: Obj) -> Closure = "l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_1918044636____hygCtx___hyg_2____boxed" / 2;
    pap fn parser_extension_mk_initial() -> Closure = "l___private_Lean_Parser_Extension_0__Lean_Parser_ParserExtension_mkInitial___boxed" / 1;
    pap fn parser_extension_of_olean_entry() -> Closure = "l___private_Lean_Parser_Extension_0__Lean_Parser_ParserExtension_OLeanEntry_toEntry___boxed" / 4;
    pap fn parser_extension_to_olean_entry() -> Closure = "l_Lean_Parser_ParserExtension_Entry_toOLeanEntry" / 1;
    pap fn parser_extension_add_entry() -> Closure = "l_Lean_Parser_ParserExtension_addEntryImpl" / 2;
    pap fn parser_extension_export_entry() -> Closure = "l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2____boxed" / 2;
    pap fn parser_extension_finalize_import() -> Closure = "l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__1_00___x40_Lean_Parser_Extension_227734417____hygCtx___hyg_2____boxed" / 1;
    pap fn run_builtin_hooks_add(cat: Obj) -> Closure = "l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2____boxed" / 7;
    pap fn hooks_attr_erase_pap(attr: Obj) -> Closure = "l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__1_00___x40_Lean_Parser_Extension_3646333153____hygCtx___hyg_2____boxed" / 5;
    pap fn run_hooks_add(cat: Obj) -> Closure = "l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_3789407938____hygCtx___hyg_2____boxed" / 7;
    pap fn parser_attr_builder() -> Closure = "l___private_Lean_Parser_Extension_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Extension_3896994716____hygCtx___hyg_2_" / 2;
}
