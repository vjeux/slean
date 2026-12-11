//! Startup code of this crate's Lean.Meta.* modules (Lean v4.36.0's sources under src/Lean/Meta,
//! Copyright their authors, Apache 2.0): their registerTraceClass, registerInternalExceptionId,
//! `IO.mkRef none` and registerSimpAttr `initFn`s, ported from source for the all-Rust link
//! (tactics, compiler-ir's Meta startup slice, each module's owner agreed). Modules:
//! Lean.Meta.Tactic.FunInd

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "FunInd"];
    namespace [];
    init_fn_meta_fun_ind = 922168289: "Meta.FunInd", false;
}

// ---- Extensions (their descriptors and initial states are global, so built `Shared`) ----

/// `registerEnvExtension (pure initial) (asyncMode := mode) (logWrites := log_writes)` with
/// `name := decl_name%` and no replay: the `IO` action returning `initial`, as the `initFn`'s
/// `_lam_0` pap is.
#[allow(dead_code)]
fn register_pure_env_extension(
    initial: lean_obj::Obj,
    name: lean_types::init::prelude::Name,
    mode: lean_types::lean::environment::AsyncMode,
    log_writes: bool,
) -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let initial = lean_obj::Shared::new(initial).into_inner();
    let mk_initial = lean_obj::closure::Closure::from_fn_with(vec![initial], 1, |caps, _world| {
        lean_obj::closure::est_out(Ok(caps[0].clone()))
    });
    lean_calls::lean::environment::register_env_extension::<lean_obj::Obj>(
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
#[allow(dead_code)]
fn mk_tag_declaration_extension(
    name: lean_types::init::prelude::Name,
    mode: lean_types::lean::environment::AsyncMode,
) -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    lean_calls::lean::env_extension::mk_tag_declaration_extension(
        lean_obj::Shared::new(name).into_inner(),
        mode,
        false,
    )
}

/// `mkMapDeclarationExtension name` (`asyncMode := .async .mainEnv`, no `logWrites`) with this
/// `exportEntriesFn : Environment → NameMap α → OLeanEntries (Array (Name × α))`.
#[allow(dead_code)]
fn mk_map_declaration_extension(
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
    lean_calls::lean::env_extension::mk_map_declaration_extension::<lean_obj::Obj>(
        lean_obj::Shared::new(name).into_inner(),
        AsyncMode::r#async(AsyncBranch::MainEnv),
        false,
        lean_obj::Shared::new(lean_obj::Value::into_obj(f)).into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `_private.<module>.0.<name>`: a private declaration's name, multi-threaded.
#[allow(dead_code)]
fn private_name(module: &[&str], name: &[&str]) -> lean_types::init::prelude::Name {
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
#[allow(dead_code)]
fn empty_phash_map() -> lean_obj::Obj {
    use lean_containers::PersistentHashMapExt as _;
    lean_obj::Value::into_obj(
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::<
            lean_types::init::prelude::Name,
            lean_obj::Obj,
        >::empty(),
    )
}

/// `builtin_initialize auxLemmasExt : EnvExtension AuxLemmas ← registerEnvExtension (pure {})
/// (asyncMode := .local)` (Lean.Meta.Tactic.AuxLemma): its `initFn`.
pub fn init_fn_aux_lemmas_ext() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error>
{
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    register_pure_env_extension(
        empty_phash_map(),
        slean_core::rt::names::name(&["Lean", "Meta", "auxLemmasExt"]),
        AsyncMode::local(),
        false,
    )
}

/// `builtin_initialize cbvTheoremsLookup : EnvExtension CbvTheoremsLookupState ←
/// registerEnvExtension (pure {}) (asyncMode := .local)` (Lean.Meta.Tactic.Cbv.TheoremsLookup, a
/// private declaration): its `initFn`.
pub fn init_fn_cbv_theorems_lookup()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    use lean_types::lean::meta::tactic::cbv::theorems_lookup::{
        CbvTheoremsLookupState, CbvTheoremsLookupStateApi as _,
    };
    let initial =
        CbvTheoremsLookupState::mk(empty_phash_map(), empty_phash_map(), empty_phash_map());
    register_pure_env_extension(
        lean_obj::Value::into_obj(initial),
        private_name(
            &["Lean", "Meta", "Tactic", "Cbv", "TheoremsLookup"],
            &["Lean", "Meta", "Tactic", "Cbv", "cbvTheoremsLookup"],
        ),
        AsyncMode::local(),
        false,
    )
}

/// `registerSimpleScopedEnvExtension { name, addEntry, initial, finalizeImport, exportEntry? }`
/// (`trackGen`/`logWrites` false, no `entryDecl?`). The closures are Rust: the extension object
/// holds them (global, so the descriptor is `Shared`); the environment holds only states.
#[allow(dead_code)]
fn register_simple_scoped_env_extension(
    name: lean_types::init::prelude::Name,
    add_entry: impl Fn(lean_obj::Obj, lean_obj::Obj) -> lean_obj::Obj + Send + Sync + 'static,
    initial: lean_obj::Obj,
    finalize_import: impl Fn(lean_obj::Obj) -> lean_obj::Obj + Send + Sync + 'static,
    export_entry: impl Fn(lean_obj::Obj, lean_obj::Obj) -> lean_obj::Obj + Send + Sync + 'static,
) -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    use lean_obj::closure::Closure;
    use lean_types::lean::scoped_env_extension::{
        SimpleScopedEnvExtensionDescr, SimpleScopedEnvExtensionDescrApi as _,
    };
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
    let descr = SimpleScopedEnvExtensionDescr::<lean_obj::Obj, lean_obj::Obj>::mk(
        name,
        add.into_obj(),
        initial,
        fin.into_obj(),
        export.into_obj(),
        false,
        false,
        <lean_types::Option<lean_obj::Obj> as lean_types::OptionApi<lean_obj::Obj>>::none(),
    );
    lean_calls::lean::scoped_env_extension::register_simple_scoped_env_extension::<
        lean_obj::Obj,
        lean_obj::Obj,
    >(lean_obj::Shared::new(descr).into_inner())
}

/// `exportEntry?`'s default, `fun _ a => .uniform (some a)`.
#[allow(dead_code)]
fn export_uniform(_env: lean_obj::Obj, a: lean_obj::Obj) -> lean_obj::Obj {
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
    let some = <lean_types::Option<lean_obj::Obj> as lean_types::OptionApi<lean_obj::Obj>>::some(a)
        .into_obj();
    OLeanEntries::<lean_obj::Obj>::mk(some.clone(), some.clone(), some).into_obj()
}

/// `builtin_initialize extExtension : SimpleScopedEnvExtension ExtTheorem ExtTheorems ←
/// registerSimpleScopedEnvExtension { addEntry := fun { tree, erased } thm => { tree :=
/// tree.insertKeyValue thm.keys thm, erased := erased.erase thm.declName }, initial := {} }`
/// (Lean.Meta.Tactic.Ext): its `initFn`.
pub fn init_fn_ext_extension() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_containers::PersistentHashSetExt as _;
    use lean_obj::Value as _;
    use lean_types::lean::meta::tactic::ext::{
        ExtTheorem, ExtTheoremApi as _, ExtTheorems, ExtTheoremsApi as _,
    };
    let initial = ExtTheorems::mk(
        lean_obj::Value::from_obj(slean_meta::discr_tree::basic::empty().into_obj()),
        lean_obj::Value::from_obj(
            lean_types::lean::data::persistent_hash_set::PersistentHashSet::<
                lean_types::init::prelude::Name,
            >::empty()
            .into_obj(),
        ),
    );
    register_simple_scoped_env_extension(
        slean_core::rt::names::name(&["Lean", "Meta", "Ext", "extExtension"]),
        |s, thm| {
            let s = ExtTheorems::from_obj(s);
            let t = ExtTheorem::cast_ref(&thm).clone();
            let beq = lean_calls::lean::meta::tactic::ext::INST_B_EQ_EXT_THEOREM
                .get()
                .clone();
            let tree = slean_meta::discr_tree::basic::insert_key_value(
                beq.into_obj(),
                lean_obj::Value::from_obj(s.tree().clone().into_obj()),
                t.keys(),
                thm,
            );
            let erased = lean_types::lean::data::persistent_hash_set::PersistentHashSet::<
                lean_types::init::prelude::Name,
            >::from_obj(s.erased().clone().into_obj())
            .erase(t.decl_name());
            ExtTheorems::mk(
                lean_obj::Value::from_obj(tree.into_obj()),
                lean_obj::Value::from_obj(erased.into_obj()),
            )
            .into_obj()
        },
        initial.into_obj(),
        |s| s,
        export_uniform,
    )
}

/// `builtin_initialize cbvOpaqueExt : CbvOpaqueExtension ← registerSimpleScopedEnvExtension {
/// name := `cbvOpaqueExt, initial := {}, addEntry := fun s n => s.insert n }`
/// (Lean.Meta.Tactic.Cbv.Opaque; a `Std.HashSet Name`): its `initFn`.
pub fn init_fn_cbv_opaque_ext() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error>
{
    use lean_containers::HashSetExt as _;
    use lean_types::lean_std::data::hash_set::basic::HashSet;
    register_simple_scoped_env_extension(
        slean_core::rt::names::name(&["cbvOpaqueExt"]),
        |s, n| {
            HashSet::<lean_types::init::prelude::Name>::from_obj(s)
                .insert(lean_types::init::prelude::Name::from_obj(n))
                .into_obj()
        },
        HashSet::<lean_types::init::prelude::Name>::empty().into_obj(),
        |s| s,
        export_uniform,
    )
}

/// `builtin_initialize cbvEvalExt : CbvEvalExtension ← registerSimpleScopedEnvExtension { name :=
/// `cbvEvalExt, initial := {}, addEntry := CbvEvalState.addEntry, exportEntry? := … }`
/// (Lean.Meta.Tactic.Cbv.CbvEvalExt): its `initFn`. An entry exports at every level, a private
/// theorem's privately only, a theorem with no declaration at none.
pub fn init_fn_cbv_eval_ext() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    use lean_types::OptionApi as _;
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
    use lean_types::lean::meta::tactic::cbv::cbv_eval_ext::{
        CbvEvalEntry, CbvEvalEntryApi as _, CbvEvalState, CbvEvalStateApi as _,
    };
    let initial = CbvEvalState::mk(lean_obj::Obj::boxed(1), lean_obj::Obj::boxed(1));
    register_simple_scoped_env_extension(
        slean_core::rt::names::name(&["cbvEvalExt"]),
        |s, e| {
            crate::meta::tactic::cbv::cbv_eval_ext::cbv_eval_state_add_entry(
                CbvEvalState::from_obj(s),
                &CbvEvalEntry::from_obj(e),
            )
            .into_obj()
        },
        initial.into_obj(),
        |s| s,
        |_env, e| {
            let entry = CbvEvalEntry::cast_ref(&e).clone();
            let none = lean_types::Option::<lean_obj::Obj>::none().into_obj();
            let some = lean_types::Option::<lean_obj::Obj>::some(e).into_obj();
            match crate::meta::tactic::cbv::cbv_eval_ext::theorem_decl_name(entry.thm()) {
                None => OLeanEntries::<lean_obj::Obj>::mk(none.clone(), none.clone(), none),
                Some(n) if lean_calls::lean::private_name::is_private_name(&n) => {
                    OLeanEntries::<lean_obj::Obj>::mk(none.clone(), none, some)
                }
                Some(_) => OLeanEntries::<lean_obj::Obj>::mk(some.clone(), some.clone(), some),
            }
            .into_obj()
        },
    )
}

// ---- Reserved-name actions: they live in a global ref (outside the environment), so they are
// Rust closures, built `Shared`.

type CoreR<T> = Result<T, lean_types::lean::exception::Exception>;

/// `registerReservedNameAction act` (`act : Name → CoreM Bool`).
#[allow(dead_code)]
fn register_reserved_name_action(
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
    lean_calls::lean::reserved_name_action::register_reserved_name_action(
        lean_obj::Shared::new(c.into_obj()).into_inner(),
    )
}

/// `MetaM.run' x` (the default context and state).
#[allow(dead_code)]
fn run_meta<T>(
    c: &mut lean_types::monad::CoreM<'_>,
    f: impl FnOnce(&mut lean_types::monad::MetaM<'_>) -> CoreR<T>,
) -> CoreR<T> {
    use lean_obj::monad::MonadHandle as _;
    let ctx = lean_calls::lean::meta::basic::INST_INHABITED_CONTEXT_DEFAULT
        .get()
        .clone();
    let st = lean_calls::lean::meta::basic::INST_INHABITED_STATE_DEFAULT
        .get()
        .clone();
    let (r, _) = lean_obj::monad::Layer::run(&ctx, st, c.reborrow(), |m2| {
        let mut m3 = m2.reborrow();
        f(&mut m3)
    });
    r
}

/// `registerReservedNamePredicate p` for a predicate closure over an exported entry (the
/// environment's extension state holds predicates, so never a Rust closure).
fn register_reserved_name_predicate(
    p: lean_obj::closure::Closure,
) -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    lean_calls::lean::resolve_name::register_reserved_name_predicate(
        lean_obj::Shared::new(lean_obj::Value::into_obj(p)).into_inner(),
    )
}

/// FunInd's `builtin_initialize` of `registerReservedNamePredicate isFunInductName`,
/// `registerReservedNamePredicate isFunCasesName` (both entries) and the action deriving the
/// `induct`/`fun_cases` principles of a safe definition: its `initFn`.
pub fn init_fn_fun_ind_reserved_names()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    register_reserved_name_predicate(is_fun_induct_name_pap())?;
    register_reserved_name_predicate(is_fun_cases_name_pap())?;
    register_reserved_name_action(|c, name| {
        use lean_types::init::prelude::NameView;
        let env = slean_core::rt::core_m::CoreOps::env(c);
        let induct = crate::meta::tactic::fun_ind::is_fun_induct_name(&env, &name);
        let cases = !induct && crate::meta::tactic::fun_ind::is_fun_cases_name(&env, &name);
        if !induct && !cases {
            return Ok(false);
        }
        let NameView::Str { pre: p, str: s } = name.view() else {
            return Ok(false);
        };
        let (p, s) = (p.clone(), s.as_str().to_string());
        if !lean_calls::lean::environment::is_safe_definition(env, p.clone()) {
            return Ok(false);
        }
        if induct {
            let unfolding = s.ends_with("_unfolding");
            run_meta(c, |m| {
                crate::meta::tactic::fun_ind::derive_induction(m, unfolding, &p)
            })?;
        } else {
            let unfolding = s == "fun_cases_unfolding";
            run_meta(c, |m| {
                crate::meta::tactic::fun_ind::derive_cases(m, unfolding, &p)
            })?;
        }
        Ok(true)
    })
}

lean_obj::import! {
    pap fn is_fun_induct_name_pap() -> lean_obj::closure::Closure = "l_Lean_Tactic_FunInd_isFunInductName___boxed" / 2;
    pap fn is_fun_cases_name_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_FunInd_0__Lean_Tactic_FunInd_isFunCasesName___boxed" / 2;
}
