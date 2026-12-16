//! Helpers the startup ports share (`*_startup.rs`, ported from Lean's `builtin_initialize`
//! blocks for the all-Rust link): extension, attribute and reserved-name registrations as Lean
//! writes them, and `MetaM.run'`. Objects a registration keeps in a global table are built
//! `Shared`; what the environment itself holds (attribute implementations, reserved-name
//! predicates) must be closures over exported entries, never Rust closures (spec 002 FR26: an
//! external object would keep the heap image from saving).

/// A `CoreM`/`MetaM` result.
pub type CoreR<T> = Result<T, lean_types::lean::exception::Exception>;

/// `registerEnvExtension (pure initial) (asyncMode := mode) (logWrites := log_writes)` with
/// `name := decl_name%` and no replay: the `IO` action returning `initial`, as the `initFn`'s
/// `_lam_0` pap is.

pub fn register_pure_env_extension(
    initial: lean_obj::Obj,
    name: lean_types::init::prelude::Name,
    mode: lean_types::lean::environment::AsyncMode,
    log_writes: bool,
) -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let initial = lean_obj::Shared::new(initial).into_inner();
    let mk_initial = lean_obj::closure::Closure::from_fn_with(vec![initial], 1, |caps, _world| {
        lean_obj::closure::est_out(Ok(caps[0].clone()))
    });
    crate::core::rt::compat::register_env_extension::<lean_obj::Obj>(
        lean_obj::Shared::new(lean_obj::Value::into_obj(mk_initial)).into_inner(),
        <lean_types::Option<lean_obj::Obj> as lean_types::OptionApi<lean_obj::Obj>>::none(),
        mode,
        lean_obj::Shared::new(name).into_inner(),
        false,
        log_writes,
    )
    .map(lean_obj::Value::into_obj)
}

/// `mkTagDeclarationExtension name (asyncMode := mode)` (no `logWrites`).

pub fn mk_tag_declaration_extension(
    name: lean_types::init::prelude::Name,
    mode: lean_types::lean::environment::AsyncMode,
) -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    crate::core::rt::compat::mk_tag_declaration_extension(
        lean_obj::Shared::new(name).into_inner(),
        mode,
        false,
    )
}

/// `mkMapDeclarationExtension name` (`asyncMode := .async .mainEnv`, no `logWrites`) with this
/// `exportEntriesFn : Environment → NameMap α → OLeanEntries (Array (Name × α))`.

pub fn mk_map_declaration_extension(
    name: lean_types::init::prelude::Name,
    export_entries: impl Fn(lean_obj::Obj, &lean_obj::Obj) -> lean_obj::Obj + Send + Sync + 'static,
) -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_types::lean::environment::{AsyncBranch, AsyncMode, AsyncModeApi as _};
    let f = lean_obj::closure::Closure::from_fn_with(vec![], 2, move |_, args| {
        let mut it = args.into_iter();
        let env = it.next().expect("the environment");
        let s = it.next().expect("the map");
        export_entries(env, &s)
    });
    crate::core::rt::compat::mk_map_declaration_extension::<lean_obj::Obj>(
        lean_obj::Shared::new(name).into_inner(),
        AsyncMode::r#async(AsyncBranch::MainEnv),
        false,
        lean_obj::Shared::new(lean_obj::Value::into_obj(f)).into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `_private.<module>.0.<name>`: a private declaration's name, multi-threaded.

pub fn private_name(module: &[&str], name: &[&str]) -> lean_types::init::prelude::Name {
    use lean_types::init::prelude::{Name, NameApi as _};
    let mut n = Name::str(Name::anonymous(), lean_obj::LString::new("_private"));
    for p in module {
        n = Name::str(n, lean_obj::LString::new(p));
    }
    n = Name::num(n, lean_obj::Nat::from_u64(0));
    for p in name {
        n = Name::str(n, lean_obj::LString::new(p));
    }
    lean_obj::Shared::new(n).into_inner()
}

/// The empty `PHashMap` (`{}`: an entries root of 32 nulls).

pub fn empty_phash_map() -> lean_obj::Obj {
    use lean_containers::PersistentHashMapExt as _;
    lean_obj::Value::into_obj(
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::<
            lean_types::init::prelude::Name,
            lean_obj::Obj,
        >::empty(),
    )
}

/// `registerSimpleScopedEnvExtension { name, addEntry, initial, finalizeImport, exportEntry? }`
/// (`trackGen`/`logWrites` false, no `entryDecl?`). The closures are Rust: the extension object
/// holds them (global, so the descriptor is `Shared`); the environment holds only states.

pub fn register_simple_scoped_env_extension(
    name: lean_types::init::prelude::Name,
    add_entry: impl Fn(lean_obj::Obj, lean_obj::Obj) -> lean_obj::Obj + Send + Sync + 'static,
    initial: lean_obj::Obj,
    finalize_import: impl Fn(lean_obj::Obj) -> lean_obj::Obj + Send + Sync + 'static,
    export_entry: impl Fn(lean_obj::Obj, lean_obj::Obj) -> lean_obj::Obj + Send + Sync + 'static,
) -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    register_simple_scoped_env_extension_ex(
        name,
        add_entry,
        initial,
        finalize_import,
        export_entry,
        false,
        false,
    )
}

/// [`register_simple_scoped_env_extension`] with its `trackGen` and `logWrites`.
pub fn register_simple_scoped_env_extension_ex(
    name: lean_types::init::prelude::Name,
    add_entry: impl Fn(lean_obj::Obj, lean_obj::Obj) -> lean_obj::Obj + Send + Sync + 'static,
    initial: lean_obj::Obj,
    finalize_import: impl Fn(lean_obj::Obj) -> lean_obj::Obj + Send + Sync + 'static,
    export_entry: impl Fn(lean_obj::Obj, lean_obj::Obj) -> lean_obj::Obj + Send + Sync + 'static,
    track_gen: bool,
    log_writes: bool,
) -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    use lean_obj::closure::Closure;

    let add = Closure::from_fn_with(vec![], 2, move |_, args| {
        let mut it = args.into_iter();
        let s = it.next().expect("the state");
        let e = it.next().expect("the entry");
        add_entry(s, e)
    });
    let fin = Closure::from_fn_with(vec![], 1, move |_, args| {
        finalize_import(args.into_iter().next().expect("the state"))
    });
    let export = Closure::from_fn_with(vec![], 2, move |_, args| {
        let mut it = args.into_iter();
        let env = it.next().expect("the environment");
        let e = it.next().expect("the entry");
        export_entry(env, e)
    });
    let descr = lean_types::compat::simple_scoped_env_ext_descr_mk::<lean_obj::Obj, lean_obj::Obj>(
        name,
        add.into_obj(),
        initial,
        fin.into_obj(),
        export.into_obj(),
        track_gen,
        log_writes,
        <lean_types::Option<lean_obj::Obj> as lean_types::OptionApi<lean_obj::Obj>>::none(),
    );
    crate::env::scoped_env_extension::register_simple_scoped_env_extension(lean_obj::retype(
        lean_obj::Shared::new(descr).into_inner(),
    ))
    .map(lean_obj::Value::from_obj)
}

/// `exportEntry?`'s default, `fun _ a => .uniform (some a)`.

pub fn export_uniform(_env: lean_obj::Obj, a: lean_obj::Obj) -> lean_obj::Obj {
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
    let some = <lean_types::Option<lean_obj::Obj> as lean_types::OptionApi<lean_obj::Obj>>::some(a)
        .into_obj();
    OLeanEntries::<lean_obj::Obj>::mk(some.clone(), some.clone(), some).into_obj()
}

/// `MetaM.run' x` (the default context and state).
pub fn run_meta<T>(
    c: &mut lean_types::monad::CoreM<'_>,
    f: impl FnOnce(&mut crate::meta::basic::MetaM<'_>) -> CoreR<T>,
) -> CoreR<T> {
    use lean_obj::monad::MonadHandle as _;
    let ctx = crate::lean_globals::lean::meta::basic::INST_INHABITED_CONTEXT_DEFAULT
        .get()
        .clone();
    let st = crate::lean_globals::lean::meta::basic::INST_INHABITED_STATE_DEFAULT
        .get()
        .clone();
    let (r, _) = lean_obj::monad::Layer::run(&ctx, st, c.reborrow(), |m2| {
        let mut m3 = m2.reborrow();
        f(&mut m3)
    });
    r
}

/// `registerBuiltinAttribute { ref, name, descr, applicationTime, add, erase }`.
pub fn register_builtin_attribute(
    r#ref: lean_types::init::prelude::Name,
    name: lean_types::init::prelude::Name,
    descr: &str,
    time: lean_types::lean::attributes::AttributeApplicationTime,
    add: lean_obj::closure::Closure,
    erase: lean_obj::closure::Closure,
) -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    use lean_types::lean::attributes::{
        AttributeImpl, AttributeImplApi as _, AttributeImplCore, AttributeImplCoreApi as _,
    };
    let core = AttributeImplCore::mk(r#ref, name, lean_obj::LString::new(descr), time);
    let attr = AttributeImpl::mk(core, add.into_obj(), erase.into_obj());
    crate::env::attributes::register_builtin_attribute(lean_obj::Shared::new(attr).into_inner())
        .map(lean_obj::Value::into_obj)
}

/// The default `erase` of an attribute named `attr` (a captured argument):
/// ``throwError m!"Attribute `[{attr}]` cannot be erased"`` at `AttrM`.
pub fn attr_cannot_be_erased(
    c: &mut lean_types::monad::CoreM<'_>,
    attr: &lean_obj::Obj,
) -> CoreR<lean_obj::Obj> {
    use crate::core::rt::trace::TraceM as _;
    use lean_obj::Value as _;
    use lean_types::lean::exception::ExceptionApi as _;
    let msg = crate::m!(
        "Attribute `[",
        crate::data::vocab::message::message_of_name(
            lean_types::init::prelude::Name::cast_ref(attr).clone()
        ),
        "]` cannot be erased"
    );
    let r = crate::core::rt::core_m::CoreOps::ref_(c);
    let msg = c.add_message_context(msg)?;
    Err(lean_types::lean::exception::Exception::error(r, msg))
}

/// `registerReservedNameAction act` (`act : Name → CoreM Bool`).
pub fn register_reserved_name_action(
    act: impl Fn(&mut lean_types::monad::CoreM<'_>, lean_types::init::prelude::Name) -> CoreR<bool>
    + Send
    + Sync
    + 'static,
) -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    let c = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::CoreFamily>(
        vec![],
        1,
        move |c, _, mut args| {
            let n = lean_types::init::prelude::Name::from_obj(args.pop().expect("the name"));
            act(c, n)
                .map(|b| lean_obj::Obj::boxed(b as usize))
                .map_err(lean_obj::Value::into_obj)
        },
    );
    crate::meta::reserved_name_action::register_reserved_name_action(
        lean_obj::Shared::new(c.into_obj()).into_inner(),
    )
    .map(|()| lean_obj::Obj::boxed(0))
}

/// `registerReservedNamePredicate p` for a predicate closure over an exported entry.

pub fn register_reserved_name_predicate(
    p: lean_obj::closure::Closure,
) -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    // v4.37 takes an `isCandidate : String → Bool` filter first (Lean/ResolveName.lean): with
    // every string a candidate, `p` answers as it did up to v4.36. (The initFns that register
    // Lean's own predicates are held on v4.37 and pass Lean's filters; see ports-compat.txt.)
    slean_version::if_else_ge_4_37!({
        lean_calls::lean::resolve_name::register_reserved_name_predicate( // lean-calls: spec 036 FR4 (v4.37 arity)
            lean_obj::Shared::new(lean_obj::Value::into_obj(
                lean_obj::closure::Closure::from_fn(1, |_| lean_obj::Obj::boxed(1)),
            ))
            .into_inner(),
            lean_obj::Shared::new(lean_obj::Value::into_obj(p)).into_inner(),
        )
    } else {
        crate::env::resolve_name::register_reserved_name_predicate(
            lean_obj::Shared::new(lean_obj::Value::into_obj(p)).into_inner(),
        )
    })
}

/// [`register_reserved_name_predicate`], with `fast` the predicate's form over borrowed arguments
/// (`crate::env::resolve_name::register_fast_reserved_name_predicate`), which `isReservedName`
/// calls instead of applying the closure.
pub fn register_reserved_name_predicate_fast(
    p: lean_obj::closure::Closure,
    fast: crate::env::resolve_name::FastReservedNamePredicate,
) -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    crate::env::resolve_name::register_fast_reserved_name_predicate(
        lean_obj::Value::as_obj(&p),
        fast,
    );
    register_reserved_name_predicate(p)
}

/// `.str p s`'s parts, if `n` is a string name, borrowed (the reserved-name predicates test every
/// resolved name, so the component is compared in place).
pub fn str_parts(
    n: &lean_types::init::prelude::Name,
) -> Option<(&lean_types::init::prelude::Name, &str)> {
    use lean_types::init::prelude::NameView;
    match n.view() {
        NameView::Str { pre, str: s } => Some((pre, s.as_str())),
        _ => None,
    }
}

/// `throwAttrMustBeGlobal attr kind` at `MetaM` (src/Lean/Attributes.lean):
/// ``Invalid attribute scope: Attribute `[attr]` must be global, not `kind` ``.
pub fn throw_attr_must_be_global<T>(
    m: &mut crate::meta::basic::MetaM<'_>,
    attr: &lean_types::init::prelude::Name,
    kind: u8,
) -> CoreR<T> {
    let k = match kind {
        1 => "local",
        2 => "scoped",
        _ => "global",
    };
    crate::meta::imports::throw_error_meta(
        m,
        crate::m!(
            "Invalid attribute scope: Attribute `[",
            crate::data::vocab::message::message_of_name(attr.clone()),
            "]` must be global, not `",
            k,
            "`"
        ),
    )
}
