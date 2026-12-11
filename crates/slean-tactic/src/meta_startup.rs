//! Startup code of this crate's Lean.Meta.* modules (Lean v4.36.0's sources under src/Lean/Meta,
//! Copyright their authors, Apache 2.0): their registerTraceClass, registerInternalExceptionId,
//! `IO.mkRef none` and registerSimpAttr `initFn`s, ported from source for the all-Rust link
//! (tactics, compiler-ir's Meta startup slice, each module's owner agreed). Modules:
//! Lean.Meta.Tactic.AC.Main Lean.Meta.Tactic.Acyclic Lean.Meta.Tactic.Cases
//! Lean.Meta.Tactic.Contradiction Lean.Meta.Tactic.Induction Lean.Meta.Tactic.Injection
//! Lean.Meta.Tactic.LibrarySearch Lean.Meta.Tactic.NormCast Lean.Meta.Tactic.Rewrites
//! Lean.Meta.Tactic.SolveByElim Lean.Meta.Tactic.SplitIf Lean.Meta.Tactic.Subst

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "AC", "Main"];
    namespace ["Lean", "Meta", "AC"];
    init_fn_meta_a_c = 4236260923: "Meta.AC", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Acyclic"];
    namespace ["Lean", "MVarId"];
    init_fn_meta_tactic_acyclic = 1360063758: "Meta.Tactic.acyclic", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Cases"];
    namespace ["Lean", "Meta"];
    init_fn_meta_tactic_cases = 4241171151: "Meta.Tactic.cases", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Contradiction"];
    namespace ["Lean", "Meta"];
    init_fn_meta_tactic_contradiction = 911661800: "Meta.Tactic.contradiction", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Induction"];
    namespace ["Lean", "Meta"];
    init_fn_meta_tactic_induction = 2221195325: "Meta.Tactic.induction", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Injection"];
    namespace [];
    init_fn_meta_tactic_injection = 1583609249: "Meta.Tactic.injection", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "LibrarySearch"];
    namespace ["Lean", "Meta", "LibrarySearch"];
    init_fn_tactic_library_search = 4259869437: "Tactic.librarySearch", false;
    init_fn_tactic_library_search_lemmas = 472600257: "Tactic.librarySearch.lemmas", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Rewrites"];
    namespace ["Lean", "Meta", "Rewrites"];
    init_fn_tactic_rewrites = 2316440083: "Tactic.rewrites", false;
    init_fn_tactic_rewrites_lemmas = 414759425: "Tactic.rewrites.lemmas", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "SolveByElim"];
    namespace ["Lean", "Meta", "SolveByElim"];
    init_fn_meta_tactic_solve_by_elim = 1979843508: "Meta.Tactic.solveByElim", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "SplitIf"];
    namespace ["Lean", "Meta"];
    init_fn_meta_tactic_split_if = 3526097586: "Meta.Tactic.splitIf", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Subst"];
    namespace ["Lean", "Meta"];
    init_fn_meta_tactic_subst = 1630641459: "Meta.Tactic.subst", false;
}

/// `builtin_initialize … : IO.Ref (Option …) ← IO.mkRef none` (Lean.Meta.Tactic.LibrarySearch): its `initFn`.
pub fn init_fn_library_search_ref_2955776588()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    Ok(
        lean_obj::monad::LeanRef::<lean_obj::Obj>::alloc(lean_obj::Obj::boxed(0))
            .as_obj()
            .clone(),
    )
}

/// `builtin_initialize … : IO.Ref (Option …) ← IO.mkRef none` (Lean.Meta.Tactic.LibrarySearch): its `initFn`.
pub fn init_fn_library_search_ref_858108106()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    Ok(
        lean_obj::monad::LeanRef::<lean_obj::Obj>::alloc(lean_obj::Obj::boxed(0))
            .as_obj()
            .clone(),
    )
}

/// `builtin_initialize … ← registerInternalExceptionId `Lean.Meta.LibrarySearch.abortSpeculation` (Lean.Meta.Tactic.LibrarySearch): its `initFn`.
pub fn init_fn_lean_meta_library_search_abort_speculation_exception_id() -> Result<
    lean_types::lean::internal_exception_id::InternalExceptionId,
    lean_types::init::system::io_error::Error,
> {
    lean_calls::lean::internal_exception_id::register_internal_exception_id(
        lean_obj::Shared::new(slean_core::rt::names::name(&[
            "Lean",
            "Meta",
            "LibrarySearch",
            "abortSpeculation",
        ]))
        .into_inner(),
    )
}

/// `builtin_initialize … ← registerSimpAttr `push_cast` (Lean.Meta.Tactic.NormCast): its `initFn`.
pub fn init_fn_push_cast_simp_attr()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    lean_calls::lean::meta::tactic::simp::attr::register_simp_attr(
        lean_obj::Shared::new(slean_core::rt::names::name(&["push_cast"])).into_inner(),
        lean_obj::Shared::new(lean_obj::LString::new("The `push_cast` simp attribute uses `norm_cast` lemmas to move casts toward the leaf nodes of the expression.")).into_inner(),
        lean_obj::Shared::new(slean_core::rt::names::name(&["Lean", "Meta", "NormCast", "pushCastExt"])).into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `builtin_initialize … : IO.Ref (Option …) ← IO.mkRef none` (Lean.Meta.Tactic.Rewrites): its `initFn`.
pub fn init_fn_rewrites_ref_1824551397()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    Ok(
        lean_obj::monad::LeanRef::<lean_obj::Obj>::alloc(lean_obj::Obj::boxed(0))
            .as_obj()
            .clone(),
    )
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

/// `builtin_initialize funIndInfoExt : MapDeclarationExtension FunIndInfo ←
/// mkMapDeclarationExtension` (Lean.Meta.Tactic.FunIndInfo; the default `exportEntriesFn`): its
/// `initFn`.
pub fn init_fn_fun_ind_info_ext() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error>
{
    mk_map_declaration_extension(
        slean_core::rt::names::name(&["Lean", "Meta", "funIndInfoExt"]),
        |env, s| slean_meta::eqns_startup::init_fn_eqn_options_ext_lam_0(env, s),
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

/// `builtin_initialize customEliminatorExt : SimpleScopedEnvExtension CustomEliminator
/// CustomEliminators ← registerSimpleScopedEnvExtension { initial := {}, addEntry :=
/// addCustomEliminatorEntry, finalizeImport := fun { map } => { map := map.switch } }`
/// (Lean.Meta.Tactic.ElimInfo; `CustomEliminators` is its `SMap`): its `initFn`.
pub fn init_fn_custom_eliminator_ext()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_containers::SMapExt as _;
    use lean_types::lean::data::s_map::SMap;
    use lean_types::lean::meta::tactic::elim_info::{CustomEliminator, CustomEliminators};
    register_simple_scoped_env_extension(
        slean_core::rt::names::name(&["Lean", "Meta", "customEliminatorExt"]),
        |s, e| {
            crate::meta::tactic::elim_info::add_custom_eliminator_entry(
                &CustomEliminators::from_obj(s),
                &CustomEliminator::from_obj(e),
            )
            .into_obj()
        },
        SMap::<lean_types::init::prelude::Name, lean_obj::Obj>::empty().into_obj(),
        |s| {
            SMap::<lean_types::init::prelude::Name, lean_obj::Obj>::from_obj(s)
                .switch()
                .into_obj()
        },
        export_uniform,
    )
}

/// `builtin_initialize symmExt : SimpleScopedEnvExtension (Name × Array DiscrTree.Key) (DiscrTree
/// Name) ← registerSimpleScopedEnvExtension { addEntry := fun dt (n, ks) => dt.insertKeyValue ks
/// n, initial := {} }` (Lean.Meta.Tactic.Symm): its `initFn`.
pub fn init_fn_symm_ext() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    use lean_types::{Prod, ProdApi as _};
    register_simple_scoped_env_extension(
        slean_core::rt::names::name(&["Lean", "Meta", "Symm", "symmExt"]),
        |dt, e| {
            let e = Prod::<lean_obj::Obj, lean_obj::Obj>::from_obj(e);
            let keys = lean_obj::LArray::from_obj(e.snd().clone());
            let eq = |a: &lean_obj::Obj, b: &lean_obj::Obj| {
                lean_calls::init::prelude::name_beq(
                    lean_types::init::prelude::Name::cast_ref(a),
                    lean_types::init::prelude::Name::cast_ref(b),
                )
            };
            slean_meta::discr_tree::basic::insert_key_value_with(
                &eq,
                lean_obj::Value::from_obj(dt),
                &keys,
                e.fst().clone(),
            )
            .into_obj()
        },
        lean_obj::Value::into_obj(slean_meta::discr_tree::basic::empty()),
        |s| s,
        export_uniform,
    )
}

// ---- Builtin attributes: `attributeExtension`'s state holds every `AttributeImpl`, so `add` and
// `erase` are exported functions (their `initFn` lambdas' entries, the compiled closures' hoisted
// constants among their arguments) and the registration holds paps of their symbols, never Rust
// closures (an external object in the environment keeps the heap image from saving).

type CoreR<T> = Result<T, lean_types::lean::exception::Exception>;

/// `MetaM.run' x` (the default context and state).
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

/// `registerBuiltinAttribute { ref, name, descr, applicationTime, add, erase }`.
fn register_builtin_attribute(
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
    lean_calls::lean::attributes::register_builtin_attribute(
        lean_obj::Shared::new(attr).into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// The default `erase` of an attribute named `attr` (a captured argument):
/// ``throwError m!"Attribute `[{attr}]` cannot be erased"`` at `AttrM`.
fn attr_cannot_be_erased(
    c: &mut lean_types::monad::CoreM<'_>,
    attr: &lean_obj::Obj,
) -> CoreR<lean_obj::Obj> {
    use lean_obj::Value as _;
    use lean_types::lean::exception::ExceptionApi as _;
    use slean_core::rt::trace::TraceM as _;
    let msg = slean_core::m!(
        "Attribute `[",
        lean_calls::lean::message::of_name(lean_types::init::prelude::Name::cast_ref(attr).clone()),
        "]` cannot be erased"
    );
    let r = slean_core::rt::core_m::CoreOps::ref_(c);
    let msg = c.add_message_context(msg)?;
    Err(lean_types::lean::exception::Exception::error(r, msg))
}

/// Symm's `symm` attribute's `add` (`_lam_0`; the first two arguments are hoisted constants):
/// at `MetaM.run'`, the declaration's type a lemma `x ∼ y → y ∼ x` (its conclusion reduced),
/// then `symmExt.add (decl, key) kind` with the relation's discrimination-tree path.
pub fn symm_attr_add(
    c: &mut lean_types::monad::CoreM<'_>,
    _x0: lean_obj::Obj,
    _x1: lean_obj::Obj,
    decl: lean_obj::Obj,
    _stx: &lean_obj::Obj,
    kind: u8,
) -> CoreR<lean_obj::Obj> {
    use lean_obj::Value as _;
    use lean_types::ProdApi as _;
    use lean_types::lean::declaration::ConstantValApi as _;
    use lean_types::lean::expr::ExprView;
    use slean_meta::basic::MetaOps as _;
    let decl = lean_types::init::prelude::Name::from_obj(decl);
    let kind = lean_types::lean::attributes::AttributeKind::from_repr(kind);
    run_meta(c, |m| {
        let info = slean_core::rt::monad_env::get_const_info(m, decl.clone())?;
        let decl_ty = crate::calls::constant_info_val(&info).r#type().clone();
        let fail = |m: &mut lean_types::monad::MetaM<'_>| -> CoreR<lean_obj::Obj> {
            crate::meta::tactic::util::throw_error(
                m,
                slean_core::m!(
                    "@[symm] attribute only applies to lemmas proving x ∼ y → y ∼ x, got ",
                    slean_core::rt::message::of_expr(&decl_ty)
                ),
            )
        };
        let (xs, _, target_ty) = m.with_reducible(|m| {
            slean_meta::meta_telescope::forall_meta_telescope_reducing_aux(
                m,
                decl_ty.clone(),
                true,
                None,
                lean_types::lean::metavar_context::MetavarKind::Natural,
            )
        })?;
        if xs.is_empty() {
            return fail(m);
        }
        let target_ty = slean_meta::reduce::reduce(m, &target_ty, true, true, true)?;
        let rel = match target_ty.view() {
            ExprView::App { r#fn: f, .. } => match f.view() {
                ExprView::App { r#fn: rel, .. } => rel.clone(),
                _ => return fail(m),
            },
            _ => return fail(m),
        };
        let key = m.with_reducible(|m| slean_meta::discr_tree::main::mk_path(m, rel, false))?;
        let entry = lean_types::Prod::<lean_obj::Obj, lean_obj::Obj>::new(
            decl.clone().into_obj(),
            key.into_obj(),
        );
        let ns = {
            use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
            m.inner().ctx().to_cold().curr_namespace().clone()
        };
        let ext =
            lean_obj::Value::from_obj(lean_calls::lean::meta::tactic::symm::SYMM_EXT.get().clone());
        slean_meta::imports::meta_modify_env(m, |env| {
            slean_env::scoped_env_extension::add_core(env, ext, entry.into_obj(), kind, ns)
        });
        Ok(lean_obj::Obj::boxed(0))
    })
}

/// Symm's `symm` attribute's `erase` (`_lam_1`; the attribute's name captured): the default.
pub fn symm_attr_erase(
    c: &mut lean_types::monad::CoreM<'_>,
    attr: lean_obj::Obj,
    _decl: &lean_obj::Obj,
) -> CoreR<lean_obj::Obj> {
    attr_cannot_be_erased(c, &attr)
}

/// Symm's `builtin_initialize registerBuiltinAttribute { name := `symm, … }`: its `initFn`.
pub fn init_fn_symm_attr() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let r = slean_core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "Tactic", "Symm"],
        &["Lean", "Meta", "Symm", "initFn"],
        3447505512,
        2,
    );
    let name = slean_core::rt::names::name(&["symm"]);
    register_builtin_attribute(
        r,
        name.clone(),
        "symmetric relation",
        lean_types::lean::attributes::AttributeApplicationTime::AfterTypeChecking,
        symm_attr_add_pap(lean_obj::Obj::boxed(0), lean_obj::Obj::boxed(1)),
        symm_attr_erase_pap(lean_obj::Shared::new(name).into_inner().into_obj()),
    )
}

lean_obj::import! {
    pap fn symm_attr_add_pap(x0: lean_obj::Obj, x1: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_Symm_0__Lean_Meta_Symm_initFn___lam__0_00___x40_Lean_Meta_Tactic_Symm_3447505512____hygCtx___hyg_2____boxed" / 8;
    pap fn symm_attr_erase_pap(attr: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_Symm_0__Lean_Meta_Symm_initFn___lam__1_00___x40_Lean_Meta_Tactic_Symm_3447505512____hygCtx___hyg_2____boxed" / 5;
}

/// ElimInfo's `induction_eliminator` attribute's `add` (`_lam_0`; two hoisted constants first):
/// `discard <| addCustomEliminator declName attrKind (induction := true) |>.run {} {}`.
pub fn induction_eliminator_attr_add(
    c: &mut lean_types::monad::CoreM<'_>,
    _x0: lean_obj::Obj,
    _x1: lean_obj::Obj,
    decl: lean_obj::Obj,
    _stx: &lean_obj::Obj,
    kind: u8,
) -> CoreR<lean_obj::Obj> {
    let decl = lean_types::init::prelude::Name::from_obj(decl);
    run_meta(c, |m| {
        crate::meta::tactic::elim_info::add_custom_eliminator(m, &decl, kind, true)
    })?;
    Ok(lean_obj::Obj::boxed(0))
}

/// ElimInfo's `cases_eliminator` attribute's `add` (`_lam_0`; two hoisted constants first):
/// `discard <| addCustomEliminator declName attrKind (induction := false) |>.run {} {}`.
pub fn cases_eliminator_attr_add(
    c: &mut lean_types::monad::CoreM<'_>,
    _x0: lean_obj::Obj,
    _x1: lean_obj::Obj,
    decl: lean_obj::Obj,
    _stx: &lean_obj::Obj,
    kind: u8,
) -> CoreR<lean_obj::Obj> {
    let decl = lean_types::init::prelude::Name::from_obj(decl);
    run_meta(c, |m| {
        crate::meta::tactic::elim_info::add_custom_eliminator(m, &decl, kind, false)
    })?;
    Ok(lean_obj::Obj::boxed(0))
}

/// ElimInfo's attributes' shared `erase` (`_lam_1` of the first; the attribute's name
/// captured): the default.
pub fn elim_info_attr_erase(
    c: &mut lean_types::monad::CoreM<'_>,
    attr: lean_obj::Obj,
    _decl: &lean_obj::Obj,
) -> CoreR<lean_obj::Obj> {
    attr_cannot_be_erased(c, &attr)
}

/// ElimInfo's `builtin_initialize registerBuiltinAttribute { name := `induction_eliminator, … }`:
/// its `initFn`.
pub fn init_fn_induction_eliminator_attr()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let r = slean_core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "Tactic", "ElimInfo"],
        &["Lean", "Meta", "initFn"],
        2729305610,
        2,
    );
    let name = slean_core::rt::names::name(&["induction_eliminator"]);
    register_builtin_attribute(
        r,
        name.clone(),
        "custom `rec`-like eliminator for the `induction` tactic",
        lean_types::lean::attributes::AttributeApplicationTime::AfterTypeChecking,
        induction_eliminator_attr_add_pap(lean_obj::Obj::boxed(0), lean_obj::Obj::boxed(1)),
        elim_info_attr_erase_pap(lean_obj::Value::into_obj(
            lean_obj::Shared::new(name).into_inner(),
        )),
    )
}

/// ElimInfo's `builtin_initialize registerBuiltinAttribute { name := `cases_eliminator, … }`: its
/// `initFn`.
pub fn init_fn_cases_eliminator_attr()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let r = slean_core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "Tactic", "ElimInfo"],
        &["Lean", "Meta", "initFn"],
        913872705,
        2,
    );
    let name = slean_core::rt::names::name(&["cases_eliminator"]);
    register_builtin_attribute(
        r,
        name.clone(),
        "custom `casesOn`-like eliminator for the `cases` tactic",
        lean_types::lean::attributes::AttributeApplicationTime::AfterTypeChecking,
        cases_eliminator_attr_add_pap(lean_obj::Obj::boxed(0), lean_obj::Obj::boxed(1)),
        elim_info_attr_erase_pap(lean_obj::Value::into_obj(
            lean_obj::Shared::new(name).into_inner(),
        )),
    )
}

lean_obj::import! {
    pap fn induction_eliminator_attr_add_pap(x0: lean_obj::Obj, x1: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_ElimInfo_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Tactic_ElimInfo_2729305610____hygCtx___hyg_2____boxed" / 8;
    pap fn cases_eliminator_attr_add_pap(x0: lean_obj::Obj, x1: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_ElimInfo_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Tactic_ElimInfo_913872705____hygCtx___hyg_2____boxed" / 8;
    pap fn elim_info_attr_erase_pap(attr: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_ElimInfo_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_Tactic_ElimInfo_2729305610____hygCtx___hyg_2____boxed" / 5;
}
