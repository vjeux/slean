//! Startup code of this crate's Lean.Meta.* modules (Lean v4.36.0's sources under src/Lean/Meta,
//! Copyright their authors, Apache 2.0): their registerTraceClass, registerInternalExceptionId,
//! `IO.mkRef none` and registerSimpAttr `initFn`s, ported from source for the all-Rust link
//! (tactics, compiler-ir's Meta startup slice, each module's owner agreed). Modules:
//! Lean.Meta.Tactic.Simp.Attr Lean.Meta.Tactic.Simp.Main Lean.Meta.Tactic.Simp.SimpAll

#[allow(unused_imports)]
use slean_meta::startup::*;
slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Simp", "SimpAll"];
    namespace ["Lean", "Meta"];
    init_fn_meta_tactic_simp_all = 816399212: "Meta.Tactic.simp.all", false;
}

/// `builtin_initialize … ← registerSimpAttr `seval` (Lean.Meta.Tactic.Simp.Attr): its `initFn`.
pub fn init_fn_seval_simp_attr() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error>
{
    lean_calls::lean::meta::tactic::simp::attr::register_simp_attr(
        lean_obj::Shared::new(slean_core::rt::names::name(&["seval"])).into_inner(),
        lean_obj::Shared::new(lean_obj::LString::new("symbolic evaluator theorem")).into_inner(),
        lean_obj::Shared::new(slean_core::rt::names::name(&[
            "Lean",
            "Meta",
            "sevalSimpExtension",
        ]))
        .into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `builtin_initialize … ← registerSimpAttr `simp` (Lean.Meta.Tactic.Simp.Attr): its `initFn`.
pub fn init_fn_simp_simp_attr() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error>
{
    lean_calls::lean::meta::tactic::simp::attr::register_simp_attr(
        lean_obj::Shared::new(slean_core::rt::names::name(&["simp"])).into_inner(),
        lean_obj::Shared::new(lean_obj::LString::new("simplification theorem")).into_inner(),
        lean_obj::Shared::new(slean_core::rt::names::name(&[
            "Lean",
            "Meta",
            "simpExtension",
        ]))
        .into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `builtin_initialize … ← registerInternalExceptionId `congrHypothesisFailed` (Lean.Meta.Tactic.Simp.Main): its `initFn`.
pub fn init_fn_congr_hypothesis_failed_exception_id() -> Result<
    lean_types::lean::internal_exception_id::InternalExceptionId,
    lean_types::init::system::io_error::Error,
> {
    lean_calls::lean::internal_exception_id::register_internal_exception_id(
        lean_obj::Shared::new(slean_core::rt::names::name(&["congrHypothesisFailed"])).into_inner(),
    )
}

/// SimpCongrTheorems' `builtin_initialize congrExtension : SimpleScopedEnvExtension
/// SimpCongrTheorem SimpCongrTheorems ← registerSimpleScopedEnvExtension { initial := {},
/// addEntry := addSimpCongrTheoremEntry, finalizeImport := fun s => { s with lemmas :=
/// s.lemmas.switch } }` (`SimpCongrTheorems` is its `SMap`): its `initFn`.
pub fn init_fn_congr_extension() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error>
{
    use lean_containers::SMapExt as _;
    use lean_types::lean::data::s_map::SMap;
    use lean_types::lean::meta::tactic::simp::simp_congr_theorems::{
        SimpCongrTheorem, SimpCongrTheorems,
    };
    register_simple_scoped_env_extension(
        slean_core::rt::names::name(&["Lean", "Meta", "congrExtension"]),
        |s, e| {
            crate::simp_congr_theorems::add_simp_congr_theorem_entry(
                SimpCongrTheorems::from_obj(s),
                SimpCongrTheorem::from_obj(e),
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

/// SimpCongrTheorems' `congr` attribute's `add` (`_lam_0`; two hoisted constants first): the
/// priority from `stx[1]`, then `addSimpCongrTheorem declName attrKind prio` at `MetaM.run`.
pub fn congr_attr_add(
    c: &mut lean_types::monad::CoreM<'_>,
    _x0: lean_obj::Obj,
    _x1: lean_obj::Obj,
    decl: lean_obj::Obj,
    stx: &lean_obj::Obj,
    kind: u8,
) -> CoreR<lean_obj::Obj> {
    use lean_obj::Value as _;
    let decl = lean_types::init::prelude::Name::from_obj(decl);
    let stx = lean_types::init::prelude::Syntax::cast_ref(stx);
    let prio = slean_env::attributes::get_attr_param_opt_prio(
        c,
        lean_calls::init::prelude::get_arg(stx, &lean_obj::Nat::small(1)),
    )?;
    run_meta(c, |m| {
        crate::simp_congr_theorems::add_simp_congr_theorem(m, &decl, kind, prio)
    })?;
    Ok(lean_obj::Obj::boxed(0))
}

/// SimpCongrTheorems' `congr` attribute's `erase` (`_lam_1`; the attribute's name captured): the
/// default.
pub fn congr_attr_erase(
    c: &mut lean_types::monad::CoreM<'_>,
    attr: lean_obj::Obj,
    _decl: &lean_obj::Obj,
) -> CoreR<lean_obj::Obj> {
    attr_cannot_be_erased(c, &attr)
}

/// SimpCongrTheorems' `builtin_initialize registerBuiltinAttribute { name := `congr, … }`: its
/// `initFn`.
pub fn init_fn_congr_attr() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let r = slean_core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "Tactic", "Simp", "SimpCongrTheorems"],
        &["Lean", "Meta", "initFn"],
        3428004144,
        2,
    );
    let name = slean_core::rt::names::name(&["congr"]);
    register_builtin_attribute(
        r,
        name.clone(),
        "congruence theorem",
        lean_types::lean::attributes::AttributeApplicationTime::AfterTypeChecking,
        congr_attr_add_pap(lean_obj::Obj::boxed(0), lean_obj::Obj::boxed(0)),
        congr_attr_erase_pap(lean_obj::Value::into_obj(
            lean_obj::Shared::new(name).into_inner(),
        )),
    )
}

lean_obj::import! {
    pap fn congr_attr_add_pap(x0: lean_obj::Obj, x1: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_Simp_SimpCongrTheorems_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Tactic_Simp_SimpCongrTheorems_3428004144____hygCtx___hyg_2____boxed" / 8;
    pap fn congr_attr_erase_pap(attr: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_Simp_SimpCongrTheorems_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_Tactic_Simp_SimpCongrTheorems_3428004144____hygCtx___hyg_2____boxed" / 5;
}
