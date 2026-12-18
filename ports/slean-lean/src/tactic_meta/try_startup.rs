//! Startup code of `Lean.Elab.Tactic.Try` (`src/Lean/Elab/Tactic/Try.lean`, spec 002 FR24): its
//! `builtin_initialize` `initFn`s. Ported by compiler-ir (the coordinator's startup assignment of
//! Dec 11).

use lean_obj::Obj;
use lean_types::init::system::io_error::Error as IoError;

/// `builtin_initialize tryTacticElabAttribute : KeyedDeclsAttribute TryTactic ← do unsafe
/// mkElabAttribute TryTactic `builtin_try_tactic `try_tactic `Lean.Parser.Tactic
/// `Lean.Elab.Tactic.Try.TryTactic "try_tactic"`: its `initFn` (the compiled `unsafe_1` inlined,
/// `attrDeclName` its `decl_name%`), every value multi-threaded (spec 002 FR25).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.initFn._@.Lean.Elab.Tactic.Try.1352056574._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_try_tactic_elab_attribute() -> Result<Obj, IoError> {
    try_tactic_elab_attribute_unsafe_1()
}

/// `tryTacticElabAttribute.unsafe_1`, the `unsafe` term's auxiliary definition: the
/// `mkElabAttribute` call.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.tryTacticElabAttribute.unsafe_1",
    io,
    boxed
)]
pub fn try_tactic_elab_attribute_unsafe_1() -> Result<Obj, IoError> {
    let s = |p: &[&str]| lean_obj::Shared::new(crate::core::rt::names::name(p)).into_inner();
    crate::elab::util::mk_elab_attribute(
        s(&["builtin_try_tactic"]),
        s(&["try_tactic"]),
        s(&["Lean", "Parser", "Tactic"]),
        s(&["Lean", "Elab", "Tactic", "Try", "TryTactic"]),
        lean_obj::Shared::new(lean_obj::LString::new("try_tactic")).into_inner(),
        s(&["Lean", "Elab", "Tactic", "Try", "tryTacticElabAttribute"]),
    )
    .map(lean_obj::Value::into_obj)
}

/// `builtin_initialize trySuggestionExtension : SimpleScopedEnvExtension TrySuggestionEntry (Array
/// TrySuggestionEntry) ← registerSimpleScopedEnvExtension { addEntry := fun entries entry =>
/// (entries.push entry).qsort (·.prio > ·.prio), initial := #[] }`: its `initFn`, the callbacks the
/// paps of the exported lambdas (spec 002 FR26), `finalizeImport`/`exportEntry?` the defaults.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.initFn._@.Lean.Elab.Tactic.Try.1536556303._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_try_suggestion_extension() -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    use lean_types::OptionApi as _;

    let descr = crate::env::scoped_env_extension::simple_scoped_env_ext_descr_mk::<Obj, Obj>(
        crate::core::rt::names::name(&["Lean", "Elab", "Tactic", "Try", "trySuggestionExtension"]),
        try_suggestion_add_entry().into_obj(),
        lean_obj::LArray::<Obj>::from_vec(Vec::new()).into_obj(),
        try_suggestion_finalize_import().into_obj(),
        try_suggestion_export_entry().into_obj(),
        false,
        false,
        lean_types::Option::none(),
    );
    crate::env::scoped_env_extension::register_simple_scoped_env_extension(
        lean_obj::Shared::new(descr).into_inner(),
    )
}

/// `trySuggestionExtension`'s `addEntry` (`initFn._lam_3`): the entry pushed, then Lean's
/// `qsort` by descending priority.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.initFn._lam_3._@.Lean.Elab.Tactic.Try.1536556303._hygCtx._hyg.2"
)]
pub fn try_suggestion_extension_lam_3(entries: Obj, entry: Obj) -> Obj {
    use lean_obj::Value as _;
    use lean_types::lean::elab::tactic::r#try::{TrySuggestionEntry, TrySuggestionEntryApi as _};
    let mut v: Vec<TrySuggestionEntry> = lean_obj::LArray::<TrySuggestionEntry>::from_obj(entries)
        .iter()
        .cloned()
        .collect();
    v.push(TrySuggestionEntry::from_obj(entry));
    crate::data::util::misc::lean_qsort(
        &mut v,
        &mut |a: &TrySuggestionEntry, b: &TrySuggestionEntry| a.prio() > b.prio(),
    );
    lean_obj::LArray::from_vec(v).into_obj()
}

/// `trySuggestionExtension`'s `exportEntry?`, the default (`initFn._lam_2`): the entry at every
/// `.olean` level.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.initFn._lam_2._@.Lean.Elab.Tactic.Try.1536556303._hygCtx._hyg.2",
    boxed
)]
pub fn try_suggestion_extension_lam_2(_s: &Obj, e: Obj) -> Obj {
    use lean_types::OptionApi as _;
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
    let s = lean_types::Option::<Obj>::some(e);
    OLeanEntries::<lean_types::Option<Obj>>::mk(s.clone(), s.clone(), s).into_obj()
}

/// `trySuggestionExtension`'s `finalizeImport := id` (`initFn._lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.initFn._lam_0._@.Lean.Elab.Tactic.Try.1536556303._hygCtx._hyg.2",
    boxed
)]
pub fn try_suggestion_extension_lam_0(s: &Obj) -> Obj {
    s.clone()
}

/// `trySuggestionExtension`'s `ofOLeanEntry := fun _ a => return a` (`initFn._lam_1`, at
/// `ImportM`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.initFn._lam_1._@.Lean.Elab.Tactic.Try.1536556303._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn try_suggestion_extension_lam_1(_s: &Obj, a: Obj, _ctx: &Obj) -> Obj {
    lean_obj::closure::est_out(Ok(a))
}

/// `trySuggestionExtension`'s `mkInitial := return initial` (`initFn._lam_4`, `initial` closed
/// over).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.initFn._lam_4._@.Lean.Elab.Tactic.Try.1536556303._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn try_suggestion_extension_lam_4(initial: Obj) -> Obj {
    lean_obj::closure::est_out(Ok(initial))
}

lean_obj::import! {
    pap fn try_suggestion_add_entry() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Try_0__Lean_Elab_Tactic_Try_initFn___lam__3_00___x40_Lean_Elab_Tactic_Try_1536556303____hygCtx___hyg_2_" / 2;
    pap fn try_suggestion_export_entry() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Try_0__Lean_Elab_Tactic_Try_initFn___lam__2_00___x40_Lean_Elab_Tactic_Try_1536556303____hygCtx___hyg_2____boxed" / 2;
    pap fn try_suggestion_finalize_import() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Try_0__Lean_Elab_Tactic_Try_initFn___lam__0_00___x40_Lean_Elab_Tactic_Try_1536556303____hygCtx___hyg_2____boxed" / 1;
}

/// `builtin_initialize registerBuiltinAttribute { name := `try_suggestion, descr := "…", add :=
/// fun declName stx kind => … }`: its `initFn` (`ref` the initFn's own name, `add` the pap of the
/// exported `_lam_0` over the closed terms' `"Lean"`, `0` and `try_suggestion`, `erase` the
/// default `_lam_1`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.initFn._@.Lean.Elab.Tactic.Try.3684567775._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_try_suggestion_attr() -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    let s = |n: lean_types::init::prelude::Name| lean_obj::Shared::new(n).into_inner();
    let r = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Elab", "Tactic", "Try"],
        &["Lean", "Elab", "Tactic", "Try", "initFn"],
        3684567775,
        2,
    );
    let attr = s(crate::core::rt::names::name(&["try_suggestion"]));
    crate::meta::startup::register_builtin_attribute(
        s(r),
        attr.clone(),
        "Register a tactic suggestion generator for try? (runs after built-in tactics)",
        lean_types::lean::attributes::AttributeApplicationTime::AfterTypeChecking,
        try_suggestion_add(
            lean_obj::LString::new("Lean").into_obj(),
            Obj::boxed(0),
            attr.clone().into_obj(),
        ),
        try_suggestion_erase(attr.into_obj()),
    )
}

/// `try_suggestion`'s `add` (`initFn._lam_0`): the priority from `try_suggestion <num>` (1000
/// without one; any other syntax an error), then `trySuggestionExtension.add {name, prio}` at a
/// local or global kind.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.initFn._lam_0._@.Lean.Elab.Tactic.Try.3684567775._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn try_suggestion_attr_add(
    m: &mut lean_types::monad::CoreM<'_>,
    lean: Obj,
    zero: &Obj,
    attr: &Obj,
    decl_name: Obj,
    stx: Obj,
    kind: u8,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    use lean_obj::Value as _;
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    use lean_types::lean::elab::tactic::r#try::{TrySuggestionEntry, TrySuggestionEntryApi as _};
    let invalid = |m: &mut lean_types::monad::CoreM<'_>| {
        crate::core::rt::monad_env::throw_error(
            m,
            crate::core::rt::message::of_str("invalid `try_suggestion` attribute syntax"),
        )
    };
    let stx = lean_types::init::prelude::Syntax::from_obj(stx);
    let zero = lean_obj::Nat::cast_ref(zero);
    let simple = {
        use lean_types::init::prelude::{Name, NameApi as _};
        let n = Name::str(Name::anonymous(), lean_obj::LString::from_obj(lean));
        let n = Name::str(n, lean_obj::LString::new("Parser"));
        let n = Name::str(n, lean_obj::LString::new("Attr"));
        Name::str(n, lean_obj::LString::new("simple"))
    };
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), &simple) {
        return invalid(m);
    }
    if !slean_init::core_data::init::prelude::syntax_matches_ident(
        &slean_init::core_data::init::prelude::syntax_get_arg(&stx, zero),
        lean_types::init::prelude::Name::cast_ref(attr),
    ) {
        return invalid(m);
    }
    let one = lean_obj::Nat::from_u64(1);
    let a1 = slean_init::core_data::init::prelude::syntax_get_arg(&stx, &one);
    let prio = if slean_init::core_data::init::prelude::syntax_matches_null(a1.clone(), &one) {
        let n = slean_init::core_data::init::prelude::syntax_get_arg(&a1, zero);
        if !slean_init::core_data::init::prelude::syntax_is_of_kind(
            n.clone(),
            &crate::core::rt::names::name(&["num"]),
        ) {
            return invalid(m);
        }
        slean_init::core_data::init::meta::defs::tsyntax_get_nat(lean_obj::Value::cast_ref(
            n.as_obj(),
        ))
    } else if slean_init::core_data::init::prelude::syntax_matches_null(a1, zero) {
        lean_obj::Nat::from_u64(1000)
    } else {
        return invalid(m);
    };
    let attr_kind = if kind == 1 { 1 } else { 0 };
    let entry = TrySuggestionEntry::mk(lean_types::init::prelude::Name::from_obj(decl_name), prio);
    let ns = m.ctx().to_cold().curr_namespace().clone();
    let ext: lean_types::lean::scoped_env_extension::ScopedEnvExtension<
        Obj,
        TrySuggestionEntry,
        Obj,
    > = lean_obj::Value::from_obj(
        crate::lean_globals::lean::elab::tactic::r#try::TRY_SUGGESTION_EXTENSION
            .get()
            .clone(),
    );
    crate::core::rt::core_m::CoreOps::modify_env(m, |env| {
        crate::env::scoped_env_extension::add_core(
            env,
            ::lean_obj::retype(ext),
            ::lean_obj::retype(entry),
            lean_types::lean::attributes::AttributeKind::from_repr(attr_kind),
            ns,
        )
    });
    Ok(Obj::boxed(0))
}

/// `try_suggestion`'s default `erase` (`initFn._lam_1`): the attribute cannot be erased.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.initFn._lam_1._@.Lean.Elab.Tactic.Try.3684567775._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn try_suggestion_attr_erase(
    m: &mut lean_types::monad::CoreM<'_>,
    attr: Obj,
    _decl: &Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    crate::meta::startup::attr_cannot_be_erased(m, &attr)
}

lean_obj::import! {
    pap fn try_suggestion_add(lean: Obj, zero: Obj, attr: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Try_0__Lean_Elab_Tactic_Try_initFn___lam__0_00___x40_Lean_Elab_Tactic_Try_3684567775____hygCtx___hyg_2____boxed" / 9;
    pap fn try_suggestion_erase(attr: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Try_0__Lean_Elab_Tactic_Try_initFn___lam__1_00___x40_Lean_Elab_Tactic_Try_3684567775____hygCtx___hyg_2____boxed" / 5;
}
