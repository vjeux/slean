//! Startup code of this crate's Lean.Meta.* modules (Lean v4.37.0's sources under src/Lean/Meta,
//! Copyright their authors, Apache 2.0): their registerTraceClass, registerInternalExceptionId,
//! `IO.mkRef none` and registerSimpAttr `initFn`s, ported from source for the all-Rust link
//! (tactics, compiler-ir's Meta startup slice, each module's owner agreed). Modules:
//! Lean.Meta.Tactic.AC.Main Lean.Meta.Tactic.Acyclic Lean.Meta.Tactic.Cases
//! Lean.Meta.Tactic.Contradiction
//! Lean.Meta.Tactic.LibrarySearch Lean.Meta.Tactic.NormCast Lean.Meta.Tactic.Rewrites
//! Lean.Meta.Tactic.SolveByElim Lean.Meta.Tactic.SplitIf (Induction, Injection and Subst: slean-meta)

#[allow(unused_imports)]
use crate::meta::startup::*;
crate::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "AC", "Main"];
    namespace ["Lean", "Meta", "AC"];
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.AC.Main.0.Lean.Meta.AC.initFn._@.Lean.Meta.Tactic.AC.Main.4236260923._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_meta_a_c = 4236260923: "Meta.AC", false;
}

crate::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Acyclic"];
    namespace ["Lean", "MVarId"];
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Acyclic.0.Lean.MVarId.initFn._@.Lean.Meta.Tactic.Acyclic.1360063758._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_meta_tactic_acyclic = 1360063758: "Meta.Tactic.acyclic", false;
}

crate::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Cases"];
    namespace ["Lean", "Meta"];
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Cases.0.Lean.Meta.initFn._@.Lean.Meta.Tactic.Cases.4241171151._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_meta_tactic_cases = 4241171151: "Meta.Tactic.cases", false;
}

crate::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Contradiction"];
    namespace ["Lean", "Meta"];
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Contradiction.0.Lean.Meta.initFn._@.Lean.Meta.Tactic.Contradiction.911661800._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_meta_tactic_contradiction = 911661800: "Meta.Tactic.contradiction", false;
}

crate::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "LibrarySearch"];
    namespace ["Lean", "Meta", "LibrarySearch"];
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.LibrarySearch.0.Lean.Meta.LibrarySearch.initFn._@.Lean.Meta.Tactic.LibrarySearch.4259869437._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_tactic_library_search = 4259869437: "Tactic.librarySearch", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.LibrarySearch.0.Lean.Meta.LibrarySearch.initFn._@.Lean.Meta.Tactic.LibrarySearch.472600257._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_tactic_library_search_lemmas = 472600257: "Tactic.librarySearch.lemmas", false;
}

crate::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Rewrites"];
    namespace ["Lean", "Meta", "Rewrites"];
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Rewrites.0.Lean.Meta.Rewrites.initFn._@.Lean.Meta.Tactic.Rewrites.2316440083._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_tactic_rewrites = 2316440083: "Tactic.rewrites", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Rewrites.0.Lean.Meta.Rewrites.initFn._@.Lean.Meta.Tactic.Rewrites.414759425._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_tactic_rewrites_lemmas = 414759425: "Tactic.rewrites.lemmas", false;
}

crate::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "SolveByElim"];
    namespace ["Lean", "Meta", "SolveByElim"];
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.SolveByElim.0.Lean.Meta.SolveByElim.initFn._@.Lean.Meta.Tactic.SolveByElim.1979843508._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_meta_tactic_solve_by_elim = 1979843508: "Meta.Tactic.solveByElim", false;
}

crate::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "SplitIf"];
    namespace ["Lean", "Meta"];
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.SplitIf.0.Lean.Meta.initFn._@.Lean.Meta.Tactic.SplitIf.3526097586._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_meta_tactic_split_if = 3526097586: "Meta.Tactic.splitIf", false;
}

/// `builtin_initialize … : IO.Ref (Option …) ← IO.mkRef none` (Lean.Meta.Tactic.LibrarySearch): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.LibrarySearch.0.Lean.Meta.LibrarySearch.initFn._@.Lean.Meta.Tactic.LibrarySearch.2955776588._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_library_search_ref_2955776588()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    Ok(
        lean_obj::monad::LeanRef::<lean_obj::Obj>::alloc(lean_obj::Obj::boxed(0))
            .as_obj()
            .clone(),
    )
}

/// `builtin_initialize … : IO.Ref (Option …) ← IO.mkRef none` (Lean.Meta.Tactic.LibrarySearch): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.LibrarySearch.0.Lean.Meta.LibrarySearch.initFn._@.Lean.Meta.Tactic.LibrarySearch.858108106._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_library_search_ref_858108106()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    Ok(
        lean_obj::monad::LeanRef::<lean_obj::Obj>::alloc(lean_obj::Obj::boxed(0))
            .as_obj()
            .clone(),
    )
}

/// `builtin_initialize … ← registerInternalExceptionId `Lean.Meta.LibrarySearch.abortSpeculation` (Lean.Meta.Tactic.LibrarySearch): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.LibrarySearch.0.Lean.Meta.LibrarySearch.initFn._@.Lean.Meta.Tactic.LibrarySearch.989218885._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_lean_meta_library_search_abort_speculation_exception_id() -> Result<
    lean_types::lean::internal_exception_id::InternalExceptionId,
    lean_types::init::system::io_error::Error,
> {
    crate::env::internal_exception_id::register_internal_exception_id(
        lean_obj::Shared::new(crate::core::rt::names::name(&[
            "Lean",
            "Meta",
            "LibrarySearch",
            "abortSpeculation",
        ]))
        .into_inner(),
    )
}

/// `builtin_initialize … ← registerSimpAttr `push_cast` (Lean.Meta.Tactic.NormCast): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.NormCast.0.Lean.Meta.NormCast.initFn._@.Lean.Meta.Tactic.NormCast.1498661328._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_push_cast_simp_attr()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    crate::simp::attr::exports::register_simp_attr(
        lean_obj::Shared::new(crate::core::rt::names::name(&["push_cast"])).into_inner(),
        lean_obj::Shared::new(lean_obj::LString::new("The `push_cast` simp attribute uses `norm_cast` lemmas to move casts toward the leaf nodes of the expression.")).into_inner(),
        lean_obj::Shared::new(crate::core::rt::names::name(&["Lean", "Meta", "NormCast", "pushCastExt"])).into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `builtin_initialize … : IO.Ref (Option …) ← IO.mkRef none` (Lean.Meta.Tactic.Rewrites): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Rewrites.0.Lean.Meta.Rewrites.initFn._@.Lean.Meta.Tactic.Rewrites.1824551397._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_rewrites_ref_1824551397()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    Ok(
        lean_obj::monad::LeanRef::<lean_obj::Obj>::alloc(lean_obj::Obj::boxed(0))
            .as_obj()
            .clone(),
    )
}

// ---- Extensions (their descriptors and initial states are global, so built `Shared`) ----

/// `builtin_initialize funIndInfoExt : MapDeclarationExtension FunIndInfo ←
/// mkMapDeclarationExtension` (Lean.Meta.Tactic.FunIndInfo; the default `exportEntriesFn`): its
/// `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.FunIndInfo.0.Lean.Meta.initFn._@.Lean.Meta.Tactic.FunIndInfo.2193198776._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_fun_ind_info_ext() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error>
{
    mk_map_declaration_extension(
        crate::core::rt::names::name(&["Lean", "Meta", "funIndInfoExt"]),
        |env, s| crate::meta::eqns_startup::init_fn_eqn_options_ext_lam_0(env, s),
    )
}

/// `builtin_initialize customEliminatorExt : SimpleScopedEnvExtension CustomEliminator
/// CustomEliminators ← registerSimpleScopedEnvExtension { initial := {}, addEntry :=
/// addCustomEliminatorEntry, finalizeImport := fun { map } => { map := map.switch } }`
/// (Lean.Meta.Tactic.ElimInfo; `CustomEliminators` is its `SMap`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.ElimInfo.0.Lean.Meta.initFn._@.Lean.Meta.Tactic.ElimInfo.1692558223._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_custom_eliminator_ext()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_types::lean::data::s_map::SMap;
    use lean_types::lean::meta::tactic::elim_info::{CustomEliminator, CustomEliminators};
    use slean_rt::containers::SMapExt as _;
    register_simple_scoped_env_extension(
        crate::core::rt::names::name(&["Lean", "Meta", "customEliminatorExt"]),
        |s, e| {
            crate::tactic::meta::tactic::elim_info::add_custom_eliminator_entry(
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
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Symm.0.Lean.Meta.Symm.initFn._@.Lean.Meta.Tactic.Symm.1414739777._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_symm_ext() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    use lean_types::{Prod, ProdApi as _};
    register_simple_scoped_env_extension(
        crate::core::rt::names::name(&["Lean", "Meta", "Symm", "symmExt"]),
        |dt, e| {
            let e = Prod::<lean_obj::Obj, lean_obj::Obj>::from_obj(e);
            let keys = lean_obj::LArray::from_obj(e.snd().clone());
            let eq = |a: &lean_obj::Obj, b: &lean_obj::Obj| {
                lean_types::externs::init::prelude::name_beq(
                    lean_types::init::prelude::Name::cast_ref(a),
                    lean_types::init::prelude::Name::cast_ref(b),
                )
            };
            crate::meta::discr_tree::basic::insert_key_value_with(
                &eq,
                lean_obj::Value::from_obj(dt),
                &keys,
                e.fst().clone(),
            )
            .into_obj()
        },
        lean_obj::Value::into_obj(crate::meta::discr_tree::basic::empty()),
        |s| s,
        export_uniform,
    )
}

/// `builtin_initialize monotoneExt : SimpleScopedEnvExtension (Name × Array DiscrTree.Key)
/// (DiscrTree Name) ← registerSimpleScopedEnvExtension { addEntry := fun dt (n, ks) =>
/// dt.insertKeyValue ks n, initial := {} }` (Lean.Elab.Tactic.Monotonicity): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Monotonicity.0.Lean.Meta.Monotonicity.initFn._@.Lean.Elab.Tactic.Monotonicity.4195581025._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_monotone_ext() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    use lean_types::{Prod, ProdApi as _};
    register_simple_scoped_env_extension(
        crate::core::rt::names::name(&["Lean", "Meta", "Monotonicity", "monotoneExt"]),
        |dt, e| {
            let e = Prod::<lean_obj::Obj, lean_obj::Obj>::from_obj(e);
            let keys = lean_obj::LArray::from_obj(e.snd().clone());
            let eq = |a: &lean_obj::Obj, b: &lean_obj::Obj| {
                lean_types::externs::init::prelude::name_beq(
                    lean_types::init::prelude::Name::cast_ref(a),
                    lean_types::init::prelude::Name::cast_ref(b),
                )
            };
            crate::meta::discr_tree::basic::insert_key_value_with(
                &eq,
                lean_obj::Value::from_obj(dt),
                &keys,
                e.fst().clone(),
            )
            .into_obj()
        },
        lean_obj::Value::into_obj(crate::meta::discr_tree::basic::empty()),
        |s| s,
        export_uniform,
    )
}

// ---- Builtin attributes: `attributeExtension`'s state holds every `AttributeImpl`, so `add` and
// `erase` are exported functions (their `initFn` lambdas' entries, the compiled closures' hoisted
// constants among their arguments) and the registration holds paps of their symbols, never Rust
// closures (an external object in the environment keeps the heap image from saving).

/// Symm's `symm` attribute's `add` (`_lam_0`; the first two arguments are hoisted constants):
/// at `MetaM.run'`, the declaration's type a lemma `x ∼ y → y ∼ x` (its conclusion reduced),
/// then `symmExt.add (decl, key) kind` with the relation's discrimination-tree path.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Symm.0.Lean.Meta.Symm.initFn._lam_0._@.Lean.Meta.Tactic.Symm.3447505512._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn symm_attr_add(
    c: &mut lean_types::monad::CoreM<'_>,
    _x0: lean_obj::Obj,
    _x1: lean_obj::Obj,
    decl: lean_obj::Obj,
    _stx: &lean_obj::Obj,
    kind: u8,
) -> CoreR<lean_obj::Obj> {
    use crate::meta::basic::MetaOps as _;
    use lean_obj::Value as _;
    use lean_types::ProdApi as _;
    use lean_types::lean::declaration::ConstantValApi as _;
    use lean_types::lean::expr::ExprView;
    let decl = lean_types::init::prelude::Name::from_obj(decl);
    let kind = lean_types::lean::attributes::AttributeKind::from_repr(kind);
    run_meta(c, |m| {
        let info = crate::core::rt::monad_env::get_const_info(m, decl.clone())?;
        let decl_ty = crate::tactic::calls::constant_info_val(&info)
            .r#type()
            .clone();
        let fail = |m: &mut lean_types::monad::MetaM<'_>| -> CoreR<lean_obj::Obj> {
            crate::tactic::meta::tactic::util::throw_error(
                m,
                crate::m!(
                    "@[symm] attribute only applies to lemmas proving x ∼ y → y ∼ x, got ",
                    crate::core::rt::message::of_expr(&decl_ty)
                ),
            )
        };
        let (xs, _, target_ty) = m.with_reducible(|m| {
            crate::meta::meta_telescope::forall_meta_telescope_reducing_aux(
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
        let target_ty = crate::meta::reduce::reduce(m, &target_ty, true, true, true)?;
        let rel = match target_ty.view() {
            ExprView::App { r#fn: f, .. } => match f.view() {
                ExprView::App { r#fn: rel, .. } => rel.clone(),
                _ => return fail(m),
            },
            _ => return fail(m),
        };
        let key = m.with_reducible(|m| crate::meta::discr_tree::main::mk_path(m, rel, false))?;
        let entry = lean_types::Prod::<lean_obj::Obj, lean_obj::Obj>::new(
            decl.clone().into_obj(),
            key.into_obj(),
        );
        let ns = {
            use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
            m.inner().ctx().to_cold().curr_namespace().clone()
        };
        let ext = lean_obj::Value::from_obj(
            crate::lean_globals::lean::meta::tactic::symm::SYMM_EXT
                .get()
                .clone(),
        );
        crate::meta::imports::meta_modify_env(m, |env| {
            crate::env::scoped_env_extension::add_core(env, ext, entry.into_obj(), kind, ns)
        });
        Ok(lean_obj::Obj::boxed(0))
    })
}

/// Symm's `symm` attribute's `erase` (`_lam_1`; the attribute's name captured): the default.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Symm.0.Lean.Meta.Symm.initFn._lam_1._@.Lean.Meta.Tactic.Symm.3447505512._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn symm_attr_erase(
    c: &mut lean_types::monad::CoreM<'_>,
    attr: lean_obj::Obj,
    _decl: &lean_obj::Obj,
) -> CoreR<lean_obj::Obj> {
    attr_cannot_be_erased(c, &attr)
}

/// Symm's `builtin_initialize registerBuiltinAttribute { name := `symm, … }`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Symm.0.Lean.Meta.Symm.initFn._@.Lean.Meta.Tactic.Symm.3447505512._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_symm_attr() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let r = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "Tactic", "Symm"],
        &["Lean", "Meta", "Symm", "initFn"],
        3447505512,
        2,
    );
    let name = crate::core::rt::names::name(&["symm"]);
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
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.ElimInfo.0.Lean.Meta.initFn._lam_0._@.Lean.Meta.Tactic.ElimInfo.2729305610._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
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
        crate::tactic::meta::tactic::elim_info::add_custom_eliminator(m, &decl, kind, true)
    })?;
    Ok(lean_obj::Obj::boxed(0))
}

/// ElimInfo's `cases_eliminator` attribute's `add` (`_lam_0`; two hoisted constants first):
/// `discard <| addCustomEliminator declName attrKind (induction := false) |>.run {} {}`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.ElimInfo.0.Lean.Meta.initFn._lam_0._@.Lean.Meta.Tactic.ElimInfo.913872705._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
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
        crate::tactic::meta::tactic::elim_info::add_custom_eliminator(m, &decl, kind, false)
    })?;
    Ok(lean_obj::Obj::boxed(0))
}

/// ElimInfo's attributes' shared `erase` (`_lam_1` of the first; the attribute's name
/// captured): the default.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.ElimInfo.0.Lean.Meta.initFn._lam_1._@.Lean.Meta.Tactic.ElimInfo.2729305610._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn elim_info_attr_erase(
    c: &mut lean_types::monad::CoreM<'_>,
    attr: lean_obj::Obj,
    _decl: &lean_obj::Obj,
) -> CoreR<lean_obj::Obj> {
    attr_cannot_be_erased(c, &attr)
}

/// ElimInfo's `builtin_initialize registerBuiltinAttribute { name := `induction_eliminator, … }`:
/// its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.ElimInfo.0.Lean.Meta.initFn._@.Lean.Meta.Tactic.ElimInfo.2729305610._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_induction_eliminator_attr()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let r = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "Tactic", "ElimInfo"],
        &["Lean", "Meta", "initFn"],
        2729305610,
        2,
    );
    let name = crate::core::rt::names::name(&["induction_eliminator"]);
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
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.ElimInfo.0.Lean.Meta.initFn._@.Lean.Meta.Tactic.ElimInfo.913872705._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_cases_eliminator_attr()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let r = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "Tactic", "ElimInfo"],
        &["Lean", "Meta", "initFn"],
        913872705,
        2,
    );
    let name = crate::core::rt::names::name(&["cases_eliminator"]);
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

/// NormCast's `builtin_initialize normCastExt : NormCastExtension ← pure { up := ← mkSimpExt
/// (decl_name% ++ `up), down := ← mkSimpExt (decl_name% ++ `down), squash := ← mkSimpExt
/// (decl_name% ++ `squash) }`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.NormCast.0.Lean.Meta.NormCast.initFn._@.Lean.Meta.Tactic.NormCast.1076155456._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_norm_cast_ext() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_types::lean::meta::tactic::norm_cast::{NormCastExtension, NormCastExtensionApi as _};
    let ext = |s: &str| {
        crate::simp::simp_theorems::exports::mk_simp_ext(
            lean_obj::Shared::new(crate::core::rt::names::name(&[
                "Lean",
                "Meta",
                "NormCast",
                "normCastExt",
                s,
            ]))
            .into_inner(),
        )
    };
    let up = ext("up")?;
    let down = ext("down")?;
    let squash = ext("squash")?;
    Ok(
        lean_obj::Shared::new(NormCastExtension::mk(up, down, squash))
            .into_inner()
            .into_obj(),
    )
}

/// `unreachable!` at the `norm_cast` attribute's `add` (Lean/Meta/Tactic/NormCast.lean, line
/// `line`, column `col`): the panic message, then `MetaM`'s default (the default exception).
fn norm_cast_unreachable<T>(line: usize, col: usize) -> CoreR<T> {
    use lean_types::init::prelude::InhabitedApi as _;
    let text = format!(
        "PANIC at _private.Lean.Meta.Tactic.NormCast.0.Lean.Meta.NormCast.initFn Lean.Meta.Tactic.NormCast:{line}:{col}: unreachable code has been reached"
    );
    let _: lean_obj::Nat = lean_types::externs::init::prelude::panic_core(
        &lean_types::init::prelude::Inhabited::mk(lean_obj::Nat::small(0)),
        lean_obj::LString::new(&text),
    );
    Err(
        crate::lean_globals::lean::exception::INST_INHABITED_EXCEPTION
            .get()
            .default()
            .clone(),
    )
}

/// NormCast's `norm_cast` attribute's `add` (`_lam_1`; five hoisted constants first), at
/// ``MetaM.run'``: `` let `(attr| norm_cast $[$label:normCastLabel]? $[$prio]?) := stx |
/// unreachable! ``, the priority from the numeral (default 1000), then the label's string literal
/// (`isStrLit?`) picks `addElim`, `addMove` or `addSquash`, and none `addInfer`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.NormCast.0.Lean.Meta.NormCast.initFn._lam_1._@.Lean.Meta.Tactic.NormCast.1115639401._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn norm_cast_attr_add(
    c: &mut lean_types::monad::CoreM<'_>,
    _x0: lean_obj::Obj,
    _x1: lean_obj::Obj,
    _x2: lean_obj::Obj,
    _x3: lean_obj::Obj,
    _x4: &lean_obj::Obj,
    decl: lean_obj::Obj,
    stx: lean_obj::Obj,
    kind: u8,
) -> CoreR<lean_obj::Obj> {
    use lean_types::OptionApi as _;
    use lean_types::init::prelude::Syntax;
    let decl = lean_types::init::prelude::Name::from_obj(decl);
    let stx = Syntax::from_obj(stx);
    let get_arg = |s: &Syntax, i: usize| {
        slean_init::core_data::init::prelude::syntax_get_arg(s, &lean_obj::Nat::small(i))
    };
    let is_none = |s: &Syntax| crate::tactic::syntax::is_none(s);
    let one = lean_obj::Nat::small(1);
    run_meta(c, |m| {
        let attr_kind = |s: &str| crate::core::rt::names::name(&["Lean", "Parser", "Attr", s]);
        if !slean_init::core_data::init::prelude::syntax_is_of_kind(
            stx.clone(),
            &attr_kind("norm_cast"),
        ) {
            return norm_cast_unreachable(158, 71);
        }
        let l = get_arg(&stx, 1);
        let label = if is_none(&l) {
            None
        } else {
            if !slean_init::core_data::init::prelude::syntax_matches_null(l.clone(), &one) {
                return norm_cast_unreachable(158, 71);
            }
            let lab = get_arg(&l, 0);
            if !slean_init::core_data::init::prelude::syntax_is_of_kind(
                lab.clone(),
                &attr_kind("normCastLabel"),
            ) {
                return norm_cast_unreachable(158, 71);
            }
            Some(lab)
        };
        let p = get_arg(&stx, 2);
        let prio = if is_none(&p) {
            lean_obj::Nat::small(1000)
        } else {
            if !slean_init::core_data::init::prelude::syntax_matches_null(p.clone(), &one) {
                return norm_cast_unreachable(158, 71);
            }
            slean_init::core_data::init::meta::defs::syntax_is_nat_lit_q(&get_arg(&p, 0))
                .get()
                .cloned()
                .unwrap_or_else(|| lean_obj::Nat::small(1000))
        };
        let label = label.and_then(|l| {
            slean_init::core_data::init::meta::defs::syntax_is_str_lit_q(&l)
                .get()
                .cloned()
        });
        use crate::tactic::meta::tactic::norm_cast as nc;
        match label.as_ref().map(|s| s.as_str()) {
            None => nc::add_infer(m, &decl, kind, &prio),
            Some("elim") => nc::add_elim(m, &decl, kind, &prio),
            Some("move") => nc::add_move(m, &decl, kind, &prio),
            Some("squash") => nc::add_squash(m, &decl, kind, &prio),
            Some(_) => norm_cast_unreachable(165, 11),
        }
    })?;
    Ok(lean_obj::Obj::boxed(0))
}

/// NormCast's `norm_cast` attribute's `erase` (`_lam_2`; the attribute's name captured): the
/// default.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.NormCast.0.Lean.Meta.NormCast.initFn._lam_2._@.Lean.Meta.Tactic.NormCast.1115639401._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn norm_cast_attr_erase(
    c: &mut lean_types::monad::CoreM<'_>,
    attr: lean_obj::Obj,
    _decl: &lean_obj::Obj,
) -> CoreR<lean_obj::Obj> {
    attr_cannot_be_erased(c, &attr)
}

/// NormCast's `builtin_initialize registerBuiltinAttribute { name := `norm_cast, … }`: its
/// `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.NormCast.0.Lean.Meta.NormCast.initFn._@.Lean.Meta.Tactic.NormCast.1115639401._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_norm_cast_attr() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error>
{
    let r = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "Tactic", "NormCast"],
        &["Lean", "Meta", "NormCast", "initFn"],
        1115639401,
        2,
    );
    let name = crate::core::rt::names::name(&["norm_cast"]);
    register_builtin_attribute(
        r,
        name.clone(),
        "attribute for norm_cast",
        lean_types::lean::attributes::AttributeApplicationTime::AfterTypeChecking,
        norm_cast_attr_add_pap(
            lean_obj::Value::into_obj(
                lean_obj::Shared::new(lean_obj::LString::new("Lean")).into_inner(),
            ),
            lean_obj::Value::into_obj(
                lean_obj::Shared::new(lean_obj::LString::new("norm_cast")).into_inner(),
            ),
            lean_obj::Obj::boxed(0),
            lean_obj::Obj::boxed(1),
            lean_obj::Obj::boxed(2),
        ),
        norm_cast_attr_erase_pap(lean_obj::Value::into_obj(
            lean_obj::Shared::new(name).into_inner(),
        )),
    )
}

lean_obj::import! {
    pap fn norm_cast_attr_add_pap(x0: lean_obj::Obj, x1: lean_obj::Obj, x2: lean_obj::Obj, x3: lean_obj::Obj, x4: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_NormCast_0__Lean_Meta_NormCast_initFn___lam__1_00___x40_Lean_Meta_Tactic_NormCast_1115639401____hygCtx___hyg_2____boxed" / 11;
    pap fn norm_cast_attr_erase_pap(attr: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_NormCast_0__Lean_Meta_NormCast_initFn___lam__2_00___x40_Lean_Meta_Tactic_NormCast_1115639401____hygCtx___hyg_2____boxed" / 5;
}
