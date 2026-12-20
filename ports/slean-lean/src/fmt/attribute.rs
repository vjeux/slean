//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/FmtM/Attribute.lean`
//! (Copyright Lean FRO, Apache 2.0): `FmtProvider`, `CommentCollector`, `StickyTermFn` registries,
//! `@[fmt_provider]`, `@[comment_collector]`, `@[{builtin_}fmt_sticky_term]`, and the four
//! `KeyedDeclsAttribute`s (`fmtAttribute`, `infixFmtAttribute`, `conditionalFmtAttribute`,
//! `quantifierFmtAttribute`).

#![forbid(unsafe_code)]

use crate::core::rt::core_m::{CoreM, CoreOps as _};
use crate::core::rt::names::name;
use crate::core::rt::views::*;
use lean_obj::closure::Closure;
use lean_obj::monad::LeanRef;
use lean_obj::{LArray, LString, Nat, Obj, Shared, Value as _};
use lean_types::init::prelude::Name;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::attributes::{
    AttributeApplicationTime, AttributeImpl, AttributeImplApi as _, AttributeImplCore,
    AttributeImplCoreApi as _, AttributeKind,
};
use lean_types::lean::environment::{
    AsyncMode, LeanEnvironment, PersistentEnvExtension, PersistentEnvExtensionDescr,
    PersistentEnvExtensionDescrApi as _, PersistentEnvExtensionDescrCore,
    PersistentEnvExtensionDescrCoreApi as _,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::fmt::fmt_m::attribute::{
    CommentCollectorEntry, CommentCollectorEntryApi as _, FmtProviderEntry,
    FmtProviderEntryApi as _,
};
use lean_types::lean::keyed_decls_attribute::{Def, DefApi as _, KeyedDeclsAttribute};
use lean_types::{List, Option as LOption, Prod};

lean_obj::import! {
    fn st_mk_ref(v: Obj) -> Obj = "lean_st_mk_ref";
}

lean_obj::global! {
    pub static BUILTIN_FMT_PROVIDERS_REF: Obj = "l___private_Lean_Fmt_FmtM_Attribute_0__Lean_Fmt_builtinFmtProvidersRef";
    pub static BUILTIN_COMMENT_COLLECTORS_REF: Obj = "l___private_Lean_Fmt_FmtM_Attribute_0__Lean_Fmt_builtinCommentCollectorsRef";
    pub static BUILTIN_STICKY_TERM_FNS_REF: Obj = "l___private_Lean_Fmt_FmtM_Attribute_0__Lean_Fmt_builtinStickyTermFnsRef";
    pub static FMT_PROVIDERS_EXT: Obj = "l___private_Lean_Fmt_FmtM_Attribute_0__Lean_Fmt_fmtProvidersExt";
    pub static COMMENT_COLLECTORS_EXT: Obj = "l___private_Lean_Fmt_FmtM_Attribute_0__Lean_Fmt_commentCollectorsExt";
    pub static STICKY_TERM_FNS_EXT: Obj = "l___private_Lean_Fmt_FmtM_Attribute_0__Lean_Fmt_stickyTermFnsExt";
    pub static FMT_ATTRIBUTE: Obj = "l_Lean_Fmt_fmtAttribute";
    pub static INFIX_FMT_ATTRIBUTE: Obj = "l_Lean_Fmt_infixFmtAttribute";
    pub static CONDITIONAL_FMT_ATTRIBUTE: Obj = "l_Lean_Fmt_conditionalFmtAttribute";
    pub static QUANTIFIER_FMT_ATTRIBUTE: Obj = "l_Lean_Fmt_quantifierFmtAttribute";
}

fn s_name(parts: &[&str]) -> Name {
    Shared::new(name(parts)).into_inner()
}

fn private_name(parts: &[&str]) -> Name {
    let m = name(&["_private", "Lean", "Fmt", "FmtM", "Attribute"]);
    parts.iter().fold(Name::num(m, Nat::small(0)), |p, s| {
        Name::str(p, LString::new(s))
    })
}

fn insert_fmt_provider(
    providers: LArray<FmtProviderEntry>,
    entry: FmtProviderEntry,
) -> LArray<FmtProviderEntry> {
    let mut v: Vec<FmtProviderEntry> = providers.iter().cloned().collect();
    let pos = v
        .iter()
        .position(|e| e.priority() < entry.priority())
        .unwrap_or(v.len());
    v.insert(pos, entry);
    LArray::from_vec(v)
}

fn insert_comment_collector(
    collectors: LArray<CommentCollectorEntry>,
    entry: CommentCollectorEntry,
) -> LArray<CommentCollectorEntry> {
    let mut v: Vec<CommentCollectorEntry> = collectors.iter().cloned().collect();
    let pos = v
        .iter()
        .position(|e| e.priority() < entry.priority())
        .unwrap_or(v.len());
    v.insert(pos, entry);
    LArray::from_vec(v)
}

/// `Lean.Fmt.addBuiltinFmtProvider priority provider`.
#[lean_obj::lean_export("Lean.Fmt.addBuiltinFmtProvider", io, boxed)]
pub fn add_builtin_fmt_provider(priority: Nat, provider: Obj) -> Result<(), IoError> {
    let r = LeanRef::<LArray<FmtProviderEntry>>::new(BUILTIN_FMT_PROVIDERS_REF.get().clone())
        .expect("builtinFmtProvidersRef");
    let entry = Shared::new(FmtProviderEntry::mk(priority, provider)).into_inner();
    r.modify(|arr| Shared::new(insert_fmt_provider(arr, entry)).into_inner());
    Ok(())
}

fn name_str(n: &Name) -> String {
    slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
        .as_str()
        .to_string()
}

fn persistent_state(
    ext: &PersistentEnvExtension<Obj, Obj, Obj>,
    env: LeanEnvironment,
    default: Obj,
) -> Obj {
    let inh = lean_types::init::prelude::Inhabited::mk(default);
    crate::env::environment::persistent_get_state(
        inh,
        ext,
        env,
        &AsyncMode::main_only(),
        Name::anonymous(),
        false,
    )
}

/// `Lean.Fmt.getFmtProviders env`.
#[lean_obj::lean_export("Lean.Fmt.getFmtProviders")]
pub fn get_fmt_providers(env: LeanEnvironment) -> LArray<FmtProviderEntry> {
    let ext = PersistentEnvExtension::<Obj, Obj, Obj>::from_obj(FMT_PROVIDERS_EXT.get().clone());
    let st = persistent_state(
        &ext,
        env,
        Prod::new(LArray::<Obj>::new(), LArray::<FmtProviderEntry>::new()).into_obj(),
    );
    let pair = Prod::<Obj, LArray<FmtProviderEntry>>::from_obj(st);
    pair.snd().clone()
}

/// `Lean.Fmt.addBuiltinCommentCollector priority collector`.
#[lean_obj::lean_export("Lean.Fmt.addBuiltinCommentCollector", io, boxed)]
pub fn add_builtin_comment_collector(priority: Nat, collector: Obj) -> Result<(), IoError> {
    let r =
        LeanRef::<LArray<CommentCollectorEntry>>::new(BUILTIN_COMMENT_COLLECTORS_REF.get().clone())
            .expect("builtinCommentCollectorsRef");
    let entry = Shared::new(CommentCollectorEntry::mk(priority, collector)).into_inner();
    r.modify(|arr| Shared::new(insert_comment_collector(arr, entry)).into_inner());
    Ok(())
}

/// `Lean.Fmt.getCommentCollectors env`.
#[lean_obj::lean_export("Lean.Fmt.getCommentCollectors")]
pub fn get_comment_collectors(env: LeanEnvironment) -> LArray<CommentCollectorEntry> {
    let ext =
        PersistentEnvExtension::<Obj, Obj, Obj>::from_obj(COMMENT_COLLECTORS_EXT.get().clone());
    let st = persistent_state(
        &ext,
        env,
        Prod::new(LArray::<Obj>::new(), LArray::<CommentCollectorEntry>::new()).into_obj(),
    );
    let pair = Prod::<Obj, LArray<CommentCollectorEntry>>::from_obj(st);
    pair.snd().clone()
}

/// `Lean.Fmt.addBuiltinStickyTermFn f`.
#[lean_obj::lean_export("Lean.Fmt.addBuiltinStickyTermFn", io, boxed)]
pub fn add_builtin_sticky_term_fn(f: Obj) -> Result<(), IoError> {
    let r = LeanRef::<LArray<Obj>>::new(BUILTIN_STICKY_TERM_FNS_REF.get().clone())
        .expect("builtinStickyTermFnsRef");
    let f = Shared::new(f).into_inner();
    r.modify(|arr| Shared::new(arr.push(f)).into_inner());
    Ok(())
}

/// `Lean.Fmt.propagatesRhsStickiness env t`.
#[lean_obj::lean_export("Lean.Fmt.propagatesRhsStickiness", boxed)]
pub fn propagates_rhs_stickiness(
    env: LeanEnvironment,
    t: lean_types::init::prelude::TSyntax,
) -> bool {
    let ext = PersistentEnvExtension::<Obj, Obj, Obj>::from_obj(STICKY_TERM_FNS_EXT.get().clone());
    let st = persistent_state(
        &ext,
        env,
        Prod::new(LArray::<Obj>::new(), LArray::<Obj>::new()).into_obj(),
    );
    let pair = Prod::<Obj, LArray<Obj>>::from_obj(st);
    pair.snd().iter().any(|f| {
        Closure::from_obj(f.clone())
            .apply1(t.clone().into_obj())
            .unbox()
            == Some(1)
    })
}

fn eval_const_io(
    env: &LeanEnvironment,
    opts: &lean_types::lean::data::options::Options,
    type_name: &Name,
    decl_name: &Name,
) -> Result<Obj, IoError> {
    let res = crate::env::environment::eval_const_check(
        env.clone(),
        opts,
        type_name.clone(),
        decl_name.clone(),
    );
    let c = res.ctor().expect("Except");
    if c.tag() == 1 {
        Ok(c.field(0).clone())
    } else {
        Err(IoError::user_error(LString::cast_ref(c.field(0)).clone()))
    }
}

fn mk_import_m_closure(
    f: impl Fn(&LeanEnvironment, &lean_types::lean::data::options::Options, Obj) -> Result<Obj, IoError>
    + Send
    + Sync
    + 'static,
) -> Obj {
    // `ImportM α = ReaderT ImportCtx IO α`: `(ctx, world) -> EST.Out IoError α`
    Closure::from_fn(2, move |args| {
        let ctx = &args[0];
        let c = ctx.ctor().expect("ImportCtx");
        let env = LeanEnvironment::cast_ref(c.field(0));
        let opts = lean_types::lean::data::options::Options::cast_ref(c.field(1));
        lean_obj::closure::est_out(f(env, opts, ctx.clone()).map_err(Value::into_obj))
    })
    .into_obj()
}

fn mk_import_m_closure_with(
    cap: Obj,
    f: fn(
        &Obj,
        &LeanEnvironment,
        &lean_types::lean::data::options::Options,
        Obj,
    ) -> Result<Obj, IoError>,
) -> Obj {
    // `ImportM α = ReaderT ImportCtx IO α`: `(ctx, world) -> EST.Out IoError α`
    Closure::from_fn_with(vec![cap], 2, move |caps, args| {
        let ctx = &args[0];
        let c = ctx.ctor().expect("ImportCtx");
        let env = LeanEnvironment::cast_ref(c.field(0));
        let opts = lean_types::lean::data::options::Options::cast_ref(c.field(1));
        lean_obj::closure::est_out(f(&caps[0], env, opts, ctx.clone()).map_err(Value::into_obj))
    })
    .into_obj()
}

fn mk_io_closure(f: impl Fn() -> Result<Obj, IoError> + Send + Sync + 'static) -> Obj {
    Closure::from_fn(1, move |_args| {
        lean_obj::closure::est_out(f().map_err(Value::into_obj))
    })
    .into_obj()
}

fn mk_persistent_ext(
    ext_name: Name,
    mk_initial: Obj,
    add_imported_fn: Obj,
    add_entry_fn: Obj,
) -> Result<Obj, IoError> {
    let export_entries_fn =
        Closure::from_fn(1, |args| args[0].ctor().expect("Prod").field(0).clone()).into_obj();
    let export_entries_fn_ex = Closure::from_fn(2, |args| {
        let arr = args[1].ctor().expect("Prod").field(0).clone();
        lean_types::lean::environment::OLeanEntries::<Obj>::mk(arr.clone(), arr.clone(), arr)
            .into_obj()
    })
    .into_obj();
    let stats_fn = Closure::from_fn(1, |_| Obj::boxed(0)).into_obj();
    let core = PersistentEnvExtensionDescrCore::<Obj, Obj, Obj>::mk(
        ext_name,
        mk_initial,
        add_imported_fn,
        add_entry_fn,
        export_entries_fn_ex,
        stats_fn,
        AsyncMode::main_only(),
        LOption::none(),
        false,
        false,
    );
    let descr = PersistentEnvExtensionDescr::<Obj, Obj, Obj>::mk(core, export_entries_fn);
    let inh = lean_types::init::prelude::Inhabited::mk(
        Prod::new(LArray::<Obj>::new(), LArray::<Obj>::new()).into_obj(),
    );
    crate::env::environment::register_persistent_env_extension_unsafe(
        &inh,
        Shared::new(descr).into_inner(),
    )
    .map(Value::into_obj)
}

/// `evalFmtAttributeKey attrName extraKinds builtin stx`.
fn eval_fmt_attribute_key(
    c: &mut CoreM<'_>,
    attr_name: &Name,
    extra_kinds: &[Name],
    builtin: bool,
    stx: Syntax,
) -> Result<Name, Exception> {
    let env = c.env().clone();
    let stx_id = crate::env::attributes::get_ident(c, stx)?;
    let id = match stx_id.view() {
        lean_types::init::prelude::SyntaxView::Ident { val, .. } => val.clone(),
        _ => Name::anonymous(),
    };
    let valid = (builtin
        && crate::env::environment::find_q(env.clone(), id.clone(), true)
            .get()
            .is_some())
        || crate::parser::safe::extension::is_valid_syntax_node_kind(&env, &id)
        || extra_kinds.iter().any(|k| k == &id);
    if !valid {
        let msg = format!(
            "Invalid `[{}]` argument: Unknown syntax kind `{}`",
            name_str(attr_name),
            name_str(&id)
        );
        return Err(Exception::error(
            c.ref_().clone(),
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(&msg)),
        ));
    }
    if crate::env::environment::find_q(c.env().clone(), id.clone(), true)
        .get()
        .is_some()
    {
        crate::env::extra_mod_uses::record_extra_mod_use_from_decl(c, &id, false)?;
    }
    Ok(id)
}

/// `evalFmtAttributeKey attrName extraKinds builtin stx` (exported for compactable `pap` closures).
#[lean_obj::lean_export(
    "_private.Lean.Fmt.FmtM.Attribute.0.Lean.Fmt.evalFmtAttributeKey",
    boxed
)]
pub fn eval_fmt_attribute_key_export(
    c: &mut CoreM<'_>,
    attr_name: Name,
    extra_kinds: &lean_types::List<Name>,
    builtin: bool,
    stx: Syntax,
) -> Result<Name, Exception> {
    let extras: Vec<Name> = extra_kinds.iter().cloned().collect();
    eval_fmt_attribute_key(c, &attr_name, &extras, builtin, stx)
}

lean_obj::import! {
    pap fn eval_fmt_attr_key_pap(attr_name: Obj, extra_kinds: Obj) -> Closure =
        "l___private_Lean_Fmt_FmtM_Attribute_0__Lean_Fmt_evalFmtAttributeKey___boxed" / 7;
    pap fn fmt_attr_on_added_pap() -> Closure =
        "l___private_Lean_PrettyPrinter_Formatter_0__Lean_PrettyPrinter_initFn___lam__0_00___x40_Lean_PrettyPrinter_Formatter_2023902769____hygCtx___hyg_2____boxed" / 6;
}

fn mk_keyed_fmt_attr(
    builtin_name: &[&str],
    attr_name: &'static [&'static str],
    descr: &str,
    value_type: &[&str],
    attr_decl: &[&str],
    extra_kinds: &'static [&'static [&'static str]],
) -> Result<Obj, IoError> {
    use lean_types::ListApi as _;
    let extras_list = extra_kinds
        .iter()
        .rev()
        .fold(lean_types::List::<Name>::nil(), |acc, p| {
            lean_types::List::cons(s_name(p), acc)
        });
    let eval_key = eval_fmt_attr_key_pap(
        s_name(attr_name).into_obj(),
        Shared::new(extras_list).into_inner().into_obj(),
    );
    let on_added = fmt_attr_on_added_pap();
    let def = Def::<Obj>::mk(
        s_name(builtin_name),
        s_name(attr_name),
        Shared::new(LString::new(descr)).into_inner(),
        s_name(value_type),
        eval_key.into_obj(),
        on_added.into_obj(),
    );
    crate::env::keyed_decls_attribute::init(Shared::new(def).into_inner(), s_name(attr_decl))
        .map(Value::into_obj)
}

/// The three `IO.mkRef #[]` initializers (`builtinFmtProvidersRef`,
/// `builtinCommentCollectorsRef`, `builtinStickyTermFnsRef`).
#[lean_obj::lean_export(
    "_private.Lean.Fmt.FmtM.Attribute.0.Lean.Fmt.initFn._@.Lean.Fmt.FmtM.Attribute.1541401052._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_ref_1541401052() -> Result<Obj, IoError> {
    Ok(st_mk_ref(LArray::<Obj>::new().into_obj()))
}

#[lean_obj::lean_export(
    "_private.Lean.Fmt.FmtM.Attribute.0.Lean.Fmt.initFn._@.Lean.Fmt.FmtM.Attribute.4196091313._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_ref_4196091313() -> Result<Obj, IoError> {
    Ok(st_mk_ref(LArray::<Obj>::new().into_obj()))
}

#[lean_obj::lean_export(
    "_private.Lean.Fmt.FmtM.Attribute.0.Lean.Fmt.initFn._@.Lean.Fmt.FmtM.Attribute.4242651859._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_ref_4242651859() -> Result<Obj, IoError> {
    Ok(st_mk_ref(LArray::<Obj>::new().into_obj()))
}

/// `fmtProvidersExt`.
#[lean_obj::lean_export(
    "_private.Lean.Fmt.FmtM.Attribute.0.Lean.Fmt.initFn._@.Lean.Fmt.FmtM.Attribute.107089426._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_fmt_providers_ext() -> Result<Obj, IoError> {
    let mk_initial = mk_io_closure(|| {
        let r = LeanRef::<LArray<FmtProviderEntry>>::new(BUILTIN_FMT_PROVIDERS_REF.get().clone())
            .expect("builtinFmtProvidersRef");
        Ok(Prod::new(LArray::<Obj>::new(), r.get()).into_obj())
    });
    let add_imported = Closure::from_fn(1, |args| {
        mk_import_m_closure_with(args[0].clone(), |imp, env, opts, _| {
            let imported = LArray::<LArray<Prod<Name, Nat>>>::cast_ref(imp);
            let r =
                LeanRef::<LArray<FmtProviderEntry>>::new(BUILTIN_FMT_PROVIDERS_REF.get().clone())
                    .expect("builtinFmtProvidersRef");
            let mut s = r.get();
            let ty = s_name(&["Lean", "Fmt", "FmtProvider"]);
            for arr in imported.iter() {
                for pair in arr.iter() {
                    let provider = eval_const_io(env, opts, &ty, pair.fst())?;
                    let entry = FmtProviderEntry::mk(pair.snd().clone(), provider);
                    s = insert_fmt_provider(s, entry);
                }
            }
            Ok(Prod::new(LArray::<Obj>::new(), s).into_obj())
        })
    })
    .into_obj();
    let add_entry = Closure::from_fn(2, |args| {
        let state =
            Prod::<LArray<Prod<Name, Nat>>, LArray<FmtProviderEntry>>::from_obj(args[0].clone());
        let item = Prod::<Name, FmtProviderEntry>::from_obj(args[1].clone());
        let names = state
            .fst()
            .clone()
            .push(Prod::new(item.fst().clone(), item.snd().priority().clone()));
        let providers = insert_fmt_provider(state.snd().clone(), item.snd().clone());
        Prod::new(names, providers).into_obj()
    })
    .into_obj();
    mk_persistent_ext(
        private_name(&["Lean", "Fmt", "fmtProvidersExt"]),
        mk_initial,
        add_imported,
        add_entry,
    )
}

fn const_info_type(c: &CoreM<'_>, env: &LeanEnvironment, decl: &Name) -> Result<Expr, Exception> {
    let Some(ci) = crate::env::environment::find_q(env.clone(), decl.clone(), false)
        .get()
        .cloned()
    else {
        return Err(Exception::error(
            c.ref_().clone(),
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                &format!("unknown constant `{}`", name_str(decl)),
            )),
        ));
    };
    Ok(crate::data::vocab::declaration::to_constant_val(&ci)
        .r#type()
        .clone())
}

fn add_ext_entry(c: &mut CoreM<'_>, ext_obj: &Obj, env: LeanEnvironment, b: Obj) {
    use lean_types::lean::core_m::StateApi as _;
    let ext = PersistentEnvExtension::<Obj, Obj, Obj>::from_obj(ext_obj.clone());
    let new_env = crate::env::environment::add_entry(
        ext,
        env,
        b,
        &AsyncMode::main_only(),
        Name::anonymous(),
        lean_types::lean::environment::WriteLog::from_obj(Obj::boxed(0)),
    );
    c.state().update(|s| s.with_env(new_env));
}

fn core_add_fmt_provider(
    c: &mut CoreM<'_>,
    decl: Name,
    stx: Syntax,
    kind: AttributeKind,
) -> Result<Obj, Exception> {
    let attr_name = s_name(&["fmt_provider"]);
    let priority = crate::env::attributes::get_prio(c, stx)?;
    crate::env::attributes::ensure_attr_decl_is_meta(c, attr_name.clone(), decl.clone(), kind)?;
    if kind != AttributeKind::Global {
        return Err(Exception::error(
            c.ref_().clone(),
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                "invalid attribute `[fmt_provider]`, must be global",
            )),
        ));
    }
    let env = c.env().clone();
    let expected_ty = s_name(&["Lean", "Fmt", "FmtProvider"]);
    let decl_ty = const_info_type(c, &env, &decl)?;
    if !crate::data::vocab::expr::is_const_of(&decl_ty, &expected_ty) {
        return Err(Exception::error(
            c.ref_().clone(),
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                &format!(
                    "invalid attribute `[fmt_provider]`, declaration `{}` does not have expected type `Lean.Fmt.FmtProvider`",
                    name_str(&decl)
                ),
            )),
        ));
    }
    let opts = c.options().clone();
    let provider = eval_const_io(&env, &opts, &expected_ty, &decl).map_err(|e| {
        Exception::error(
            c.ref_().clone(),
            crate::data::vocab::message_format::string_to_message_data_port(
                slean_init::system::init::system::io_error::to_string(e),
            ),
        )
    })?;
    let entry = FmtProviderEntry::mk(priority, provider);
    add_ext_entry(
        c,
        FMT_PROVIDERS_EXT.get(),
        env,
        Prod::new(decl, entry).into_obj(),
    );
    Ok(Obj::boxed(0))
}

#[lean_obj::lean_export(
    "_private.Lean.Fmt.FmtM.Attribute.0.Lean.Fmt.initFn._lam_0._@.Lean.Fmt.FmtM.Attribute.960770660._hygCtx._hyg.2",
    boxed
)]
pub fn fmt_attr_forwarded_empty(_x1: &Obj) -> LArray<Obj> {
    LArray::<Obj>::new()
}

#[lean_obj::lean_export(
    "_private.Lean.Fmt.FmtM.Attribute.0.Lean.Fmt.initFn._lam_1._@.Lean.Fmt.FmtM.Attribute.1916596973._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn fmt_attr_erase_err(
    c: &mut CoreM<'_>,
    attr_name: Name,
    _decl: &Name,
) -> Result<Obj, Exception> {
    Err(Exception::error(
        c.ref_().clone(),
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(&format!(
            "Attribute `[{}]` cannot be erased",
            name_str(&attr_name)
        ))),
    ))
}

#[lean_obj::lean_export(
    "_private.Lean.Fmt.FmtM.Attribute.0.Lean.Fmt.initFn._lam_2._@.Lean.Fmt.FmtM.Attribute.960770660._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
#[allow(clippy::too_many_arguments)]
pub fn fmt_provider_add_lam(
    c: &mut CoreM<'_>,
    _x1: Obj,
    _x2: Obj,
    _x3: Obj,
    _x4: Obj,
    decl: Name,
    stx: Syntax,
    kind: u8,
) -> Result<Obj, Exception> {
    core_add_fmt_provider(c, decl, stx, AttributeKind::from_repr(kind))
}

#[lean_obj::lean_export(
    "_private.Lean.Fmt.FmtM.Attribute.0.Lean.Fmt.initFn._lam_0._@.Lean.Fmt.FmtM.Attribute.3853185248._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
#[allow(clippy::too_many_arguments)]
pub fn comment_collector_add_lam(
    c: &mut CoreM<'_>,
    _x1: Obj,
    _x2: Obj,
    _x3: Obj,
    _x4: Obj,
    decl: Name,
    stx: Syntax,
    kind: u8,
) -> Result<Obj, Exception> {
    core_add_comment_collector(c, decl, stx, AttributeKind::from_repr(kind))
}

#[lean_obj::lean_export(
    "_private.Lean.Fmt.FmtM.Attribute.0.Lean.Fmt.initFn._lam_2._@.Lean.Fmt.FmtM.Attribute.1916596973._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
#[allow(clippy::too_many_arguments)]
pub fn sticky_term_add_lam(
    c: &mut CoreM<'_>,
    builtin: u8,
    _x2: Obj,
    _x3: Obj,
    _x4: Obj,
    _x5: Obj,
    decl: Name,
    stx: Syntax,
    kind: u8,
) -> Result<Obj, Exception> {
    let is_builtin = builtin != 0;
    let attr_name_str = if is_builtin {
        "builtin_fmt_sticky_term"
    } else {
        "fmt_sticky_term"
    };
    core_add_sticky_term(
        c,
        is_builtin,
        attr_name_str,
        decl,
        stx,
        AttributeKind::from_repr(kind),
    )
}

lean_obj::import! {
    pap fn fmt_forwarded_pap() -> Closure =
        "l___private_Lean_Fmt_FmtM_Attribute_0__Lean_Fmt_initFn___lam__0_00___x40_Lean_Fmt_FmtM_Attribute_960770660____hygCtx___hyg_2____boxed" / 1;
    pap fn fmt_erase_pap(attr_name: Obj) -> Closure =
        "l___private_Lean_Fmt_FmtM_Attribute_0__Lean_Fmt_initFn___lam__1_00___x40_Lean_Fmt_FmtM_Attribute_1916596973____hygCtx___hyg_2____boxed" / 5;
    pap fn fmt_provider_add_pap(x1: Obj, x2: Obj, x3: Obj, x4: Obj) -> Closure =
        "l___private_Lean_Fmt_FmtM_Attribute_0__Lean_Fmt_initFn___lam__2_00___x40_Lean_Fmt_FmtM_Attribute_960770660____hygCtx___hyg_2____boxed" / 10;
    pap fn comment_collector_add_pap(x1: Obj, x2: Obj, x3: Obj, x4: Obj) -> Closure =
        "l___private_Lean_Fmt_FmtM_Attribute_0__Lean_Fmt_initFn___lam__0_00___x40_Lean_Fmt_FmtM_Attribute_3853185248____hygCtx___hyg_2____boxed" / 10;
    pap fn sticky_term_add_pap(builtin: Obj, x2: Obj, x3: Obj, x4: Obj, x5: Obj) -> Closure =
        "l___private_Lean_Fmt_FmtM_Attribute_0__Lean_Fmt_initFn___lam__2_00___x40_Lean_Fmt_FmtM_Attribute_1916596973____hygCtx___hyg_2____boxed" / 11;
}

/// `@[fmt_provider]` attribute.
#[lean_obj::lean_export(
    "_private.Lean.Fmt.FmtM.Attribute.0.Lean.Fmt.initFn._@.Lean.Fmt.FmtM.Attribute.960770660._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_fmt_provider_attr() -> Result<Obj, IoError> {
    let add = fmt_provider_add_pap(Obj::boxed(0), Obj::boxed(0), Obj::boxed(0), Obj::boxed(0));
    let erase = fmt_erase_pap(s_name(&["fmt_provider"]).into_obj());
    let forwarded = fmt_forwarded_pap();
    let core = AttributeImplCore::mk(
        private_name(&["Lean", "Fmt", "initFn"]),
        s_name(&["fmt_provider"]),
        Shared::new(LString::new(
            "Registers a function of type `Lean.Fmt.FmtProvider` that determines the formatters of the syntax node kinds it is responsible for.",
        ))
        .into_inner(),
        AttributeApplicationTime::AfterCompilation,
    );
    let imp = AttributeImpl::mk(core, add.into_obj(), erase.into_obj(), forwarded.into_obj());
    crate::env::attributes::register_builtin_attribute(Shared::new(imp).into_inner())
        .map(|_| Obj::boxed(0))
}

/// `commentCollectorsExt`.
#[lean_obj::lean_export(
    "_private.Lean.Fmt.FmtM.Attribute.0.Lean.Fmt.initFn._@.Lean.Fmt.FmtM.Attribute.3985394414._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_comment_collectors_ext() -> Result<Obj, IoError> {
    let mk_initial = mk_io_closure(|| {
        let r = LeanRef::<LArray<CommentCollectorEntry>>::new(
            BUILTIN_COMMENT_COLLECTORS_REF.get().clone(),
        )
        .expect("builtinCommentCollectorsRef");
        Ok(Prod::new(LArray::<Obj>::new(), r.get()).into_obj())
    });
    let add_imported = Closure::from_fn(1, |args| {
        mk_import_m_closure_with(args[0].clone(), |imp, env, opts, _| {
            let imported = LArray::<LArray<Prod<Name, Nat>>>::cast_ref(imp);
            let r = LeanRef::<LArray<CommentCollectorEntry>>::new(
                BUILTIN_COMMENT_COLLECTORS_REF.get().clone(),
            )
            .expect("builtinCommentCollectorsRef");
            let mut s = r.get();
            let ty = s_name(&["Lean", "Fmt", "CommentCollector"]);
            for arr in imported.iter() {
                for pair in arr.iter() {
                    let collector = eval_const_io(env, opts, &ty, pair.fst())?;
                    let entry = CommentCollectorEntry::mk(pair.snd().clone(), collector);
                    s = insert_comment_collector(s, entry);
                }
            }
            Ok(Prod::new(LArray::<Obj>::new(), s).into_obj())
        })
    })
    .into_obj();
    let add_entry = Closure::from_fn(2, |args| {
        let state = Prod::<LArray<Prod<Name, Nat>>, LArray<CommentCollectorEntry>>::from_obj(
            args[0].clone(),
        );
        let item = Prod::<Name, CommentCollectorEntry>::from_obj(args[1].clone());
        let names = state
            .fst()
            .clone()
            .push(Prod::new(item.fst().clone(), item.snd().priority().clone()));
        let collectors = insert_comment_collector(state.snd().clone(), item.snd().clone());
        Prod::new(names, collectors).into_obj()
    })
    .into_obj();
    mk_persistent_ext(
        private_name(&["Lean", "Fmt", "commentCollectorsExt"]),
        mk_initial,
        add_imported,
        add_entry,
    )
}

fn core_add_comment_collector(
    c: &mut CoreM<'_>,
    decl: Name,
    stx: Syntax,
    kind: AttributeKind,
) -> Result<Obj, Exception> {
    let attr_name = s_name(&["comment_collector"]);
    let priority = crate::env::attributes::get_prio(c, stx)?;
    crate::env::attributes::ensure_attr_decl_is_meta(c, attr_name.clone(), decl.clone(), kind)?;
    if kind != AttributeKind::Global {
        return Err(Exception::error(
            c.ref_().clone(),
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                "invalid attribute `[comment_collector]`, must be global",
            )),
        ));
    }
    let env = c.env().clone();
    let expected_ty = s_name(&["Lean", "Fmt", "CommentCollector"]);
    let decl_ty = const_info_type(c, &env, &decl)?;
    if !crate::data::vocab::expr::is_const_of(&decl_ty, &expected_ty) {
        return Err(Exception::error(
            c.ref_().clone(),
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                &format!(
                    "invalid attribute `[comment_collector]`, declaration `{}` does not have expected type `Lean.Fmt.CommentCollector`",
                    name_str(&decl)
                ),
            )),
        ));
    }
    let opts = c.options().clone();
    let collector = eval_const_io(&env, &opts, &expected_ty, &decl).map_err(|e| {
        Exception::error(
            c.ref_().clone(),
            crate::data::vocab::message_format::string_to_message_data_port(
                slean_init::system::init::system::io_error::to_string(e),
            ),
        )
    })?;
    let entry = CommentCollectorEntry::mk(priority, collector);
    add_ext_entry(
        c,
        COMMENT_COLLECTORS_EXT.get(),
        env,
        Prod::new(decl, entry).into_obj(),
    );
    Ok(Obj::boxed(0))
}

/// `@[comment_collector]` attribute.
#[lean_obj::lean_export(
    "_private.Lean.Fmt.FmtM.Attribute.0.Lean.Fmt.initFn._@.Lean.Fmt.FmtM.Attribute.3853185248._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_comment_collector_attr() -> Result<Obj, IoError> {
    let add = comment_collector_add_pap(Obj::boxed(0), Obj::boxed(0), Obj::boxed(0), Obj::boxed(0));
    let erase = fmt_erase_pap(s_name(&["comment_collector"]).into_obj());
    let forwarded = fmt_forwarded_pap();
    let core = AttributeImplCore::mk(
        private_name(&["Lean", "Fmt", "initFn"]),
        s_name(&["comment_collector"]),
        Shared::new(LString::new(
            "Registers a function of type `Lean.Fmt.CommentCollector` that determines the syntax ranges that the comments of the syntax nodes it is responsible for are associated with.",
        ))
        .into_inner(),
        AttributeApplicationTime::AfterCompilation,
    );
    let imp = AttributeImpl::mk(core, add.into_obj(), erase.into_obj(), forwarded.into_obj());
    crate::env::attributes::register_builtin_attribute(Shared::new(imp).into_inner())
        .map(|_| Obj::boxed(0))
}

/// `fmtAttribute`: `@[{builtin_}fmt]`.
#[lean_obj::lean_export(
    "_private.Lean.Fmt.FmtM.Attribute.0.Lean.Fmt.initFn._@.Lean.Fmt.FmtM.Attribute.3053846778._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_fmt_attribute() -> Result<Obj, IoError> {
    mk_keyed_fmt_attr(
        &["builtin_fmt"],
        &["fmt"],
        "Register an Fmt formatter for a syntax node kind.",
        &["Lean", "Fmt"],
        &["Lean", "Fmt", "fmtAttribute"],
        &[
            &["Lean", "Parser", "Module", "module"],
            &["Lean", "Parser", "Module", "cmds"],
            &["Lean", "Parser", "Module", "header"],
        ],
    )
}

/// `stickyTermFnsExt`.
#[lean_obj::lean_export(
    "_private.Lean.Fmt.FmtM.Attribute.0.Lean.Fmt.initFn._@.Lean.Fmt.FmtM.Attribute.177588460._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_sticky_term_fns_ext() -> Result<Obj, IoError> {
    let mk_initial = mk_io_closure(|| {
        let r = LeanRef::<LArray<Obj>>::new(BUILTIN_STICKY_TERM_FNS_REF.get().clone())
            .expect("builtinStickyTermFnsRef");
        Ok(Prod::new(LArray::<Obj>::new(), r.get()).into_obj())
    });
    let add_imported = Closure::from_fn(1, |args| {
        mk_import_m_closure_with(args[0].clone(), |imp, env, opts, _| {
            let imported = LArray::<LArray<Name>>::cast_ref(imp);
            let r = LeanRef::<LArray<Obj>>::new(BUILTIN_STICKY_TERM_FNS_REF.get().clone())
                .expect("builtinStickyTermFnsRef");
            let mut s = r.get();
            let ty = s_name(&["Lean", "Fmt", "StickyTermFn"]);
            for arr in imported.iter() {
                for n in arr.iter() {
                    let f = eval_const_io(env, opts, &ty, n)?;
                    s = s.push(f);
                }
            }
            Ok(Prod::new(LArray::<Obj>::new(), s).into_obj())
        })
    })
    .into_obj();
    let add_entry = Closure::from_fn(2, |args| {
        let state = Prod::<LArray<Name>, LArray<Obj>>::from_obj(args[0].clone());
        let item = Prod::<Name, Obj>::from_obj(args[1].clone());
        let names = state.fst().clone().push(item.fst().clone());
        let fns = state.snd().clone().push(item.snd().clone());
        Prod::new(names, fns).into_obj()
    })
    .into_obj();
    mk_persistent_ext(
        private_name(&["Lean", "Fmt", "stickyTermFnsExt"]),
        mk_initial,
        add_imported,
        add_entry,
    )
}

fn core_add_sticky_term(
    c: &mut CoreM<'_>,
    builtin: bool,
    attr_name_str: &str,
    decl: Name,
    stx: Syntax,
    kind: AttributeKind,
) -> Result<Obj, Exception> {
    let an2 = s_name(&[attr_name_str]);
    crate::env::attributes::ensure_no_args(c, stx)?;
    if !builtin {
        crate::env::attributes::ensure_attr_decl_is_meta(c, an2.clone(), decl.clone(), kind)?;
    }
    if kind != AttributeKind::Global {
        return Err(Exception::error(
            c.ref_().clone(),
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                &format!("invalid attribute `[{attr_name_str}]`, must be global"),
            )),
        ));
    }
    let env = c.env().clone();
    let expected_ty = s_name(&["Lean", "Fmt", "StickyTermFn"]);
    let decl_ty = const_info_type(c, &env, &decl)?;
    if !crate::data::vocab::expr::is_const_of(&decl_ty, &expected_ty) {
        return Err(Exception::error(
            c.ref_().clone(),
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                &format!(
                    "invalid attribute `[{attr_name_str}]`, declaration `{}` does not have expected type `Lean.Fmt.StickyTermFn`",
                    name_str(&decl)
                ),
            )),
        ));
    }
    if builtin {
        let val = Expr::app(
            Expr::r#const(
                s_name(&["Lean", "Fmt", "addBuiltinStickyTermFn"]),
                List::nil(),
            ),
            Expr::r#const(decl.clone(), List::nil()),
        );
        crate::compiler_ir::compiler::init_attr::declare_builtin(c, decl, val)?;
    } else {
        let opts = c.options().clone();
        let f = eval_const_io(&env, &opts, &expected_ty, &decl).map_err(|e| {
            Exception::error(
                c.ref_().clone(),
                crate::data::vocab::message_format::string_to_message_data_port(
                    slean_init::system::init::system::io_error::to_string(e),
                ),
            )
        })?;
        add_ext_entry(
            c,
            STICKY_TERM_FNS_EXT.get(),
            env,
            Prod::new(decl, f).into_obj(),
        );
    }
    Ok(Obj::boxed(0))
}

/// `@[{builtin_}fmt_sticky_term]` attributes.
#[lean_obj::lean_export(
    "_private.Lean.Fmt.FmtM.Attribute.0.Lean.Fmt.initFn._@.Lean.Fmt.FmtM.Attribute.1916596973._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_sticky_term_attrs() -> Result<Obj, IoError> {
    let mk_attr = |builtin: bool, attr_name_str: &'static str| -> Result<(), IoError> {
        let attr_name = s_name(&[attr_name_str]);
        let add = sticky_term_add_pap(
            Obj::boxed(builtin as usize),
            Obj::boxed(0),
            Obj::boxed(0),
            Obj::boxed(0),
            Obj::boxed(0),
        );
        let erase = fmt_erase_pap(attr_name.clone().into_obj());
        let forwarded = fmt_forwarded_pap();
        let descr = if builtin {
            "(builtin) Marks a function of type `Lean.Fmt.StickyTermFn` that determines whether a term propagates the stickiness of its right-hand side in applications."
        } else {
            "Marks a function of type `Lean.Fmt.StickyTermFn` that determines whether a term propagates the stickiness of its right-hand side in applications."
        };
        let core = AttributeImplCore::mk(
            private_name(&["Lean", "Fmt", "initFn"]),
            attr_name,
            Shared::new(LString::new(descr)).into_inner(),
            AttributeApplicationTime::AfterCompilation,
        );
        let imp = AttributeImpl::mk(core, add.into_obj(), erase.into_obj(), forwarded.into_obj());
        crate::env::attributes::register_builtin_attribute(Shared::new(imp).into_inner()).map(drop)
    };
    mk_attr(true, "builtin_fmt_sticky_term")?;
    mk_attr(false, "fmt_sticky_term")?;
    Ok(Obj::boxed(0))
}

/// `infixFmtAttribute`: `@[{builtin_}infix_fmt]`.
#[lean_obj::lean_export(
    "_private.Lean.Fmt.FmtM.Attribute.0.Lean.Fmt.initFn._@.Lean.Fmt.FmtM.Attribute.32652951._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_infix_fmt_attribute() -> Result<Obj, IoError> {
    mk_keyed_fmt_attr(
        &["builtin_infix_fmt"],
        &["infix_fmt"],
        "Register an Fmt infix operation formatter for a syntax node kind.",
        &["Lean", "Fmt", "InfixOperation"],
        &["Lean", "Fmt", "infixFmtAttribute"],
        &[],
    )
}

/// `conditionalFmtAttribute`: `@[{builtin_}conditional_fmt]`.
#[lean_obj::lean_export(
    "_private.Lean.Fmt.FmtM.Attribute.0.Lean.Fmt.initFn._@.Lean.Fmt.FmtM.Attribute.74447876._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_conditional_fmt_attribute() -> Result<Obj, IoError> {
    mk_keyed_fmt_attr(
        &["builtin_conditional_fmt"],
        &["conditional_fmt"],
        "Register an Fmt conditional formatter for a syntax node kind.",
        &["Lean", "Fmt", "ConditionalFmt"],
        &["Lean", "Fmt", "conditionalFmtAttribute"],
        &[],
    )
}

/// `quantifierFmtAttribute`: `@[{builtin_}quantifier_fmt]`.
#[lean_obj::lean_export(
    "_private.Lean.Fmt.FmtM.Attribute.0.Lean.Fmt.initFn._@.Lean.Fmt.FmtM.Attribute.3375112485._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_quantifier_fmt_attribute() -> Result<Obj, IoError> {
    mk_keyed_fmt_attr(
        &["builtin_quantifier_fmt"],
        &["quantifier_fmt"],
        "Register an Fmt quantifier formatter for a syntax node kind.",
        &["Lean", "Fmt", "QuantifierFmt"],
        &["Lean", "Fmt", "quantifierFmtAttribute"],
        &[],
    )
}

/// `Lean.Fmt.keyedFmtProvider attr mk`.
#[lean_obj::lean_export(
    "Lean.Fmt.keyedFmtProvider",
    erased = [0],
    boxed,
    red_arg(x1 borrowed, x2, x3, x5 borrowed),
    red_arg_boxed
)]
pub fn keyed_fmt_provider(
    attr: &KeyedDeclsAttribute<Obj>,
    mk: Obj,
    env: LeanEnvironment,
    _opts: &lean_types::lean::data::options::Options,
    kind: &Name,
) -> LOption<Prod<Name, Obj>> {
    let entries = crate::env::keyed_decls_attribute::get_entries(attr, env, kind);
    match entries.iter().next() {
        Some(head) => {
            use lean_types::lean::keyed_decls_attribute::{
                AttributeEntryApi as _, OLeanEntryApi as _,
            };
            let decl_name = head.to_o_lean_entry().decl_name().clone();
            let val = Closure::from_obj(mk).apply1(head.value().clone());
            LOption::some(Prod::new(decl_name, val))
        }
        None => LOption::none(),
    }
}
/// `Lean.Fmt.instBEqInfixOperation.beq`, the derived `BEq InfixOperation`: its fields in order,
/// the extended chain kinds compared as `Std.HashSet`s (the same size, and every kind of one in
/// the other).
#[lean_obj::lean_export("Lean.Fmt.instBEqInfixOperation.beq", boxed)]
pub fn inst_beq_infix_operation_beq(
    a: &lean_types::lean::fmt::fmt_m::attribute::InfixOperation,
    b: &lean_types::lean::fmt::fmt_m::attribute::InfixOperation,
) -> bool {
    use lean_types::lean::fmt::fmt_m::attribute::{
        InfixOperationApi as _, InfixOperationPrecsApi as _,
    };
    use slean_rt::containers::hash_map::HashMapExt as _;
    let precs_eq = match (a.precs_q().get(), b.precs_q().get()) {
        (None, None) => true,
        (Some(p), Some(q)) => {
            p.prec() == q.prec() && p.lhs_prec() == q.lhs_prec() && p.rhs_prec() == q.rhs_prec()
        }
        _ => false,
    };
    let (ka, kb) = (
        a.extended_chain_kinds().inner(),
        b.extended_chain_kinds().inner(),
    );
    a.sparse() == b.sparse()
        && a.separate_final_operand() == b.separate_final_operand()
        && precs_eq
        && ka.size() == kb.size()
        && ka.fold(true, |all, k, _| all && kb.contains(k))
}

/// `Lean.Fmt.instBacktrackableBacktrackableStateState._lam_0`: the state's backtrackable part, its
/// field 0.
#[lean_obj::lean_export("Lean.Fmt.instBacktrackableBacktrackableStateState._lam_0", boxed)]
pub fn inst_backtrackable_backtrackable_state_state_lam_0(s: &Obj) -> Obj {
    s.ctor().expect("a State").field(0).clone()
}

/// `Lean.Fmt.instBacktrackableBacktrackableStateState._lam_1`: `{ s with toBacktrackableState := b }`
/// (`State.mk` has six object fields).
#[lean_obj::lean_export("Lean.Fmt.instBacktrackableBacktrackableStateState._lam_1")]
pub fn inst_backtrackable_backtrackable_state_state_lam_1(s: Obj, b: Obj) -> Obj {
    let c = s.ctor().expect("a State");
    let field = |i: usize| c.field(i).clone();
    Obj::new_ctor(0, [b, field(1), field(2), field(3), field(4), field(5)], 0).finish()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj};
    lean_obj::import! {
        fn f_l_private_init_sharecommon_0_sharecommon_internal_mkstateimpl(a0: lean_obj::Obj) -> lean_obj::Obj = "l___private_Init_ShareCommon_0__ShareCommon_Internal_mkStateImpl";
        fn f_lean_mk_array(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "lean_mk_array";
        pap fn p_l_lean_fmt_instbacktrackablebacktrackablestatestate_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Fmt_instBacktrackableBacktrackableStateState___lam__0___boxed" / 1;
        pap fn p_l_lean_fmt_instbacktrackablebacktrackablestatestate_lam_1_0() -> lean_obj::closure::Closure = "l_Lean_Fmt_instBacktrackableBacktrackableStateState___lam__1" / 2;
        pap fn p_l_lean_fmt_instbeqinfixoperation_beq_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Fmt_instBEqInfixOperation_beq___boxed" / 2;
    }
    lean_obj::global! {
        pub static G_L_LEAN_SHARECOMMON_OBJECTFACTORY: lean_obj::Obj = "l_Lean_ShareCommon_objectFactory";
        pub static G_L_LEAN_SYNTAX_INSTINHABITEDRANGE_DEFAULT: lean_obj::Obj = "l_Lean_Syntax_instInhabitedRange_default";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instInhabitedBacktrackableState", module = "Lean.Fmt.FmtM.Attribute")] pub c_l_lean_fmt_instinhabitedbacktrackablestate "Lean.Fmt.instInhabitedBacktrackableState" = {
        let x_1 = c_l_lean_fmt_instinhabitedbacktrackablestate_default();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instInhabitedBacktrackableState.default", module = "Lean.Fmt.FmtM.Attribute")] pub c_l_lean_fmt_instinhabitedbacktrackablestate_default "Lean.Fmt.instInhabitedBacktrackableState.default" = {
        let x_1 = c_l_lean_fmt_instinhabitedbacktrackablestate_default_closed_1();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instinhabitedbacktrackablestate_default_closed_0 "Lean.Fmt.instInhabitedBacktrackableState.default._closed_0" = {
        let x_1 = boxed(0);
        let x_2 = boxed(16);
        let x_3 = f_lean_mk_array(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instinhabitedbacktrackablestate_default_closed_1 "Lean.Fmt.instInhabitedBacktrackableState.default._closed_1" = {
        let x_1 = c_l_lean_fmt_instinhabitedbacktrackablestate_default_closed_0();
        let x_2 = boxed(0);
        let x_3 = ctor(0, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instInhabitedTaggedDoc.default", module = "Lean.Fmt.FmtM.Attribute")] pub c_l_lean_fmt_instinhabitedtaggeddoc_default "Lean.Fmt.instInhabitedTaggedDoc.default" = {
        ctor(0, [boxed(0), boxed(0)], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instInhabitedTaggedDoc", module = "Lean.Fmt.FmtM.Attribute")] pub c_l_lean_fmt_instinhabitedtaggeddoc "Lean.Fmt.instInhabitedTaggedDoc" = {
        c_l_lean_fmt_instinhabitedtaggeddoc_default()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instInhabitedInfixOperation", module = "Lean.Fmt.FmtM.Attribute")] pub c_l_lean_fmt_instinhabitedinfixoperation "Lean.Fmt.instInhabitedInfixOperation" = {
        let x_1 = c_l_lean_fmt_instinhabitedinfixoperation_default();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instInhabitedInfixOperation.default", module = "Lean.Fmt.FmtM.Attribute")] pub c_l_lean_fmt_instinhabitedinfixoperation_default "Lean.Fmt.instInhabitedInfixOperation.default" = {
        let x_1 = c_l_lean_fmt_instinhabitedinfixoperation_default_closed_2();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instinhabitedinfixoperation_default_closed_0 "Lean.Fmt.instInhabitedInfixOperation.default._closed_0" = {
        let x_1 = boxed(0);
        let x_2 = boxed(16);
        let x_3 = f_lean_mk_array(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instinhabitedinfixoperation_default_closed_1 "Lean.Fmt.instInhabitedInfixOperation.default._closed_1" = {
        let x_1 = c_l_lean_fmt_instinhabitedinfixoperation_default_closed_0();
        let x_2 = boxed(0);
        let x_3 = ctor(0, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instinhabitedinfixoperation_default_closed_2 "Lean.Fmt.instInhabitedInfixOperation.default._closed_2" = {
        let x_1 = c_l_lean_fmt_instinhabitedinfixoperation_default_closed_1();
        let x_2 = boxed(0);
        let x_3 = 0u8;
        let x_4 = ctor(0, [x_2.clone(), x_1.clone()], 2).u8(0, x_3).u8(1, x_3).finish();
        x_4
    } }
    #[lean_obj::lean_export("Lean.Fmt.instInhabitedRangeKind", module = "Lean.Fmt.FmtM.Attribute")]
    pub fn c_l_lean_fmt_instinhabitedrangekind() -> u8 {
        0
    }
    #[lean_obj::lean_export(
        "Lean.Fmt.instInhabitedRangeKind.default",
        module = "Lean.Fmt.FmtM.Attribute"
    )]
    pub fn c_l_lean_fmt_instinhabitedrangekind_default() -> u8 {
        0
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instInhabitedState", module = "Lean.Fmt.FmtM.Attribute")] pub c_l_lean_fmt_instinhabitedstate "Lean.Fmt.instInhabitedState" = {
        let x_1 = c_l_lean_fmt_instinhabitedstate_default();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instInhabitedState.default", module = "Lean.Fmt.FmtM.Attribute")] pub c_l_lean_fmt_instinhabitedstate_default "Lean.Fmt.instInhabitedState.default" = {
        let x_1 = c_l_lean_fmt_instinhabitedstate_default_closed_1();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instinhabitedstate_default_closed_0 "Lean.Fmt.instInhabitedState.default._closed_0" = {
        let x_1 = G_L_LEAN_SHARECOMMON_OBJECTFACTORY.get().clone();
        let x_2 = f_l_private_init_sharecommon_0_sharecommon_internal_mkstateimpl(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instinhabitedstate_default_closed_1 "Lean.Fmt.instInhabitedState.default._closed_1" = {
        let x_1 = c_l_lean_fmt_instinhabitedbacktrackablestate_default_closed_1();
        let x_2 = boxed(0);
        let x_3 = c_l_lean_fmt_instinhabitedstate_default_closed_0();
        let x_4 = c_l_lean_fmt_instinhabitedbacktrackablestate_default();
        let x_5 = ctor(0, [x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone(), x_1.clone(), x_1.clone()], 0).finish();
        x_5
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instBacktrackableBacktrackableStateState", module = "Lean.Fmt.FmtM.Attribute")] pub c_l_lean_fmt_instbacktrackablebacktrackablestatestate "Lean.Fmt.instBacktrackableBacktrackableStateState" = {
        let x_1 = c_l_lean_fmt_instbacktrackablebacktrackablestatestate_closed_2();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instbacktrackablebacktrackablestatestate_closed_0 "Lean.Fmt.instBacktrackableBacktrackableStateState._closed_0" = {
        let x_1 = obj(p_l_lean_fmt_instbacktrackablebacktrackablestatestate_lam_0_boxed_0());
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instbacktrackablebacktrackablestatestate_closed_1 "Lean.Fmt.instBacktrackableBacktrackableStateState._closed_1" = {
        let x_1 = obj(p_l_lean_fmt_instbacktrackablebacktrackablestatestate_lam_1_0());
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instbacktrackablebacktrackablestatestate_closed_2 "Lean.Fmt.instBacktrackableBacktrackableStateState._closed_2" = {
        let x_1 = c_l_lean_fmt_instbacktrackablebacktrackablestatestate_closed_1();
        let x_2 = c_l_lean_fmt_instbacktrackablebacktrackablestatestate_closed_0();
        let x_3 = ctor(0, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instBEqInfixOperation", module = "Lean.Fmt.FmtM.Attribute")] pub c_l_lean_fmt_instbeqinfixoperation "Lean.Fmt.instBEqInfixOperation" = {
        let x_1 = c_l_lean_fmt_instbeqinfixoperation_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instbeqinfixoperation_closed_0 "Lean.Fmt.instBEqInfixOperation._closed_0" = {
        let x_1 = obj(p_l_lean_fmt_instbeqinfixoperation_beq_boxed_0());
        x_1
    } }
}
