//! Startup code of this crate's modules (spec 002 FR24): their `registerTraceClass` `initFn`s
//! (`ref := decl_name%`, the initFn's own name). Ported by compiler-ir (the coordinator's startup
//! assignment of Dec 11).

use crate::core::rt::names::hygienic_private_name;
use crate::core::rt::trace::register_trace_classes;
use lean_obj::Obj;
use lean_types::init::system::io_error::Error as IoError;

/// `src/Lean/Elab/Tactic/Do/ProofMode/Cases.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Do.ProofMode.Cases.0.Lean.Elab.Tactic.Do.ProofMode.initFn._@.Lean.Elab.Tactic.Do.ProofMode.Cases.723085142._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_cases_723085142() -> Result<Obj, IoError> {
    register_trace_classes(
        &[(name!("Meta.Tactic.Do.cases"), false)],
        hygienic_private_name(
            &["Lean", "Elab", "Tactic", "Do", "ProofMode", "Cases"],
            &["Lean", "Elab", "Tactic", "Do", "ProofMode", "initFn"],
            723085142,
            2,
        ),
    )
}

/// `src/Lean/Elab/Tactic/Do/ProofMode/Specialize.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Do.ProofMode.Specialize.0.Lean.Elab.Tactic.Do.ProofMode.initFn._@.Lean.Elab.Tactic.Do.ProofMode.Specialize.1458348229._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_specialize_1458348229() -> Result<Obj, IoError> {
    register_trace_classes(
        &[(name!("Meta.Tactic.Do.specialize"), false)],
        hygienic_private_name(
            &["Lean", "Elab", "Tactic", "Do", "ProofMode", "Specialize"],
            &["Lean", "Elab", "Tactic", "Do", "ProofMode", "initFn"],
            1458348229,
            2,
        ),
    )
}

/// `src/Lean/Elab/Tactic/Do/Spec.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Do.Spec.0.Lean.Elab.Tactic.Do.initFn._@.Lean.Elab.Tactic.Do.Spec.1517127360._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_spec_1517127360() -> Result<Obj, IoError> {
    register_trace_classes(
        &[(name!("Elab.Tactic.Do.spec"), false)],
        hygienic_private_name(
            &["Lean", "Elab", "Tactic", "Do", "Spec"],
            &["Lean", "Elab", "Tactic", "Do", "initFn"],
            1517127360,
            2,
        ),
    )
}

/// `src/Lean/Elab/Tactic/Do/VCGen/Basic.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Do.VCGen.Basic.0.Lean.Elab.Tactic.Do.initFn._@.Lean.Elab.Tactic.Do.VCGen.Basic.4153898153._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_basic_4153898153() -> Result<Obj, IoError> {
    register_trace_classes(
        &[(name!("Elab.Tactic.Do.vcgen.split"), false)],
        hygienic_private_name(
            &["Lean", "Elab", "Tactic", "Do", "VCGen", "Basic"],
            &["Lean", "Elab", "Tactic", "Do", "initFn"],
            4153898153,
            2,
        ),
    )
}

/// `src/Lean/Elab/Tactic/Do/VCGen/Basic.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Do.VCGen.Basic.0.Lean.Elab.Tactic.Do.initFn._@.Lean.Elab.Tactic.Do.VCGen.Basic.540456248._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_basic_540456248() -> Result<Obj, IoError> {
    register_trace_classes(
        &[(name!("Elab.Tactic.Do.vcgen"), false)],
        hygienic_private_name(
            &["Lean", "Elab", "Tactic", "Do", "VCGen", "Basic"],
            &["Lean", "Elab", "Tactic", "Do", "initFn"],
            540456248,
            2,
        ),
    )
}

/// `src/Lean/Elab/Tactic/Do/Internal/VCGen/FrameProcAttr.lean`'s `builtin_initialize frameProcExt :
/// FrameProcExtension ← registerScopedEnvExtension { mkInitial := return {}, ofOLeanEntry := fun _
/// declName => toFrameProcEntry declName, toOLeanEntry := (·.1), addEntry := fun s (_, fp) =>
/// s.insert fp }`: its `initFn`, every callback the pap of an exported lambda the compiled closed
/// terms build (spec 002 FR26), `finalizeImport`/`exportEntry?` the defaults.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Do.Internal.VCGen.FrameProcAttr.0.Lean.Elab.Tactic.Do.Internal.VCGen.initFn._@.Lean.Elab.Tactic.Do.Internal.VCGen.FrameProcAttr.1134118175._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_frame_proc_ext() -> Result<Obj, IoError> {
    use lean_obj::Value as _;

    let descr = lean_types::compat::scoped_env_ext_descr_mk::<Obj, Obj, Obj>(
        crate::core::rt::names::name(&[
            "Lean",
            "Elab",
            "Tactic",
            "Do",
            "Internal",
            "VCGen",
            "frameProcExt",
        ]),
        frame_proc_mk_initial(
            crate::tactic_do::vc_gen::frame_proc::inst_inhabited_frame_procs().into_obj(),
        )
        .into_obj(),
        frame_proc_of_olean_entry().into_obj(),
        frame_proc_to_olean_entry().into_obj(),
        frame_proc_add_entry().into_obj(),
        frame_proc_finalize_import().into_obj(),
        frame_proc_export_entry().into_obj(),
    );
    crate::env::scoped_env_extension::register_scoped_env_extension_unsafe(
        lean_obj::Shared::new(descr).into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `frameProcExt`'s `finalizeImport := id` (`initFn._lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Do.Internal.VCGen.FrameProcAttr.0.Lean.Elab.Tactic.Do.Internal.VCGen.initFn._lam_0._@.Lean.Elab.Tactic.Do.Internal.VCGen.FrameProcAttr.1134118175._hygCtx._hyg.2",
    boxed
)]
pub fn frame_proc_ext_lam_0(s: &Obj) -> Obj {
    s.clone()
}

/// `frameProcExt`'s `exportEntry?`, the default (`initFn._lam_1`): the entry at every `.olean`
/// level.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Do.Internal.VCGen.FrameProcAttr.0.Lean.Elab.Tactic.Do.Internal.VCGen.initFn._lam_1._@.Lean.Elab.Tactic.Do.Internal.VCGen.FrameProcAttr.1134118175._hygCtx._hyg.2",
    boxed
)]
pub fn frame_proc_ext_lam_1(_s: &Obj, e: Obj) -> Obj {
    use lean_types::OptionApi as _;
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
    let s = lean_types::Option::<Obj>::some(e);
    OLeanEntries::<lean_types::Option<Obj>>::mk(s.clone(), s.clone(), s).into_obj()
}

/// `frameProcExt`'s `addEntry := fun s (_declName, fp) => s.insert fp` (`initFn._lam_2`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Do.Internal.VCGen.FrameProcAttr.0.Lean.Elab.Tactic.Do.Internal.VCGen.initFn._lam_2._@.Lean.Elab.Tactic.Do.Internal.VCGen.FrameProcAttr.1134118175._hygCtx._hyg.2"
)]
pub fn frame_proc_ext_lam_2(s: Obj, e: Obj) -> Obj {
    use lean_types::ProdApi as _;
    let fp = lean_types::Prod::<Obj, Obj>::from_obj(e).snd().clone();
    crate::tactic_do::vc_gen::frame_proc::frame_procs_insert(
        lean_types::lean::elab::tactic::r#do::internal::vc_gen::frame_proc::FrameProcs::from_obj(s),
        lean_obj::Value::from_obj(fp),
    )
    .into_obj()
}

/// `frameProcExt`'s `toOLeanEntry := fun (declName, _) => declName` (`initFn._lam_3`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Do.Internal.VCGen.FrameProcAttr.0.Lean.Elab.Tactic.Do.Internal.VCGen.initFn._lam_3._@.Lean.Elab.Tactic.Do.Internal.VCGen.FrameProcAttr.1134118175._hygCtx._hyg.2",
    boxed
)]
pub fn frame_proc_ext_lam_3(e: &Obj) -> Obj {
    use lean_obj::Value as _;
    use lean_types::ProdApi as _;
    lean_types::Prod::<Obj, Obj>::cast_ref(e).fst().clone()
}

/// `frameProcExt`'s `ofOLeanEntry := fun _ declName => toFrameProcEntry declName` (`initFn._lam_4`,
/// at `ImportM`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Do.Internal.VCGen.FrameProcAttr.0.Lean.Elab.Tactic.Do.Internal.VCGen.initFn._lam_4._@.Lean.Elab.Tactic.Do.Internal.VCGen.FrameProcAttr.1134118175._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn frame_proc_ext_lam_4(_s: &Obj, decl_name: Obj, ctx: &Obj) -> Obj {
    let r = crate::tactic_do::vc_gen::frame_proc_attr::to_frame_proc_entry(
        &lean_types::init::prelude::Name::from_obj(decl_name),
        lean_obj::Value::cast_ref(ctx),
    );
    lean_obj::closure::est_out(r.map(|p| p.into_obj()).map_err(|e| e.into_obj()))
}

/// `frameProcExt`'s `mkInitial := return {}` (`initFn._lam_5`, `{}` the closed term's).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Do.Internal.VCGen.FrameProcAttr.0.Lean.Elab.Tactic.Do.Internal.VCGen.initFn._lam_5._@.Lean.Elab.Tactic.Do.Internal.VCGen.FrameProcAttr.1134118175._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn frame_proc_ext_lam_5(empty: Obj) -> Obj {
    lean_obj::closure::est_out(Ok(empty))
}

/// `src/Lean/Elab/Tactic/Do/Internal/VCGen/FrameProcAttr.lean`'s `builtin_initialize registerBuiltinAttribute
/// { ref := decl_name%, name := `frameproc, descr := "…", applicationTime := .afterCompilation, add
/// := fun declName _stx kind => addFrameProcAttr declName kind }`: its `initFn` (`ref` its own
/// name, `erase` the default over the attribute's name).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Do.Internal.VCGen.FrameProcAttr.0.Lean.Elab.Tactic.Do.Internal.VCGen.initFn._@.Lean.Elab.Tactic.Do.Internal.VCGen.FrameProcAttr.1192303900._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_frameproc_attr() -> Result<Obj, IoError> {
    let s = |n: lean_types::init::prelude::Name| lean_obj::Shared::new(n).into_inner();
    let r = hygienic_private_name(
        &[
            "Lean",
            "Elab",
            "Tactic",
            "Do",
            "Internal",
            "VCGen",
            "FrameProcAttr",
        ],
        &[
            "Lean", "Elab", "Tactic", "Do", "Internal", "VCGen", "initFn",
        ],
        1192303900,
        2,
    );
    let attr = s(crate::core::rt::names::name(&["frameproc"]));
    crate::meta::startup::register_builtin_attribute(
        s(r),
        attr.clone(),
        "register a frame inference procedure for `vcgen`",
        lean_types::lean::attributes::AttributeApplicationTime::AfterCompilation,
        frameproc_add(),
        frameproc_erase(attr.into_obj()),
    )
}

/// `frameproc`'s `add := fun declName _stx kind => addFrameProcAttr declName kind`
/// (`initFn._lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Do.Internal.VCGen.FrameProcAttr.0.Lean.Elab.Tactic.Do.Internal.VCGen.initFn._lam_0._@.Lean.Elab.Tactic.Do.Internal.VCGen.FrameProcAttr.1192303900._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn frameproc_attr_add(
    m: &mut lean_types::monad::CoreM<'_>,
    decl_name: Obj,
    _stx: &Obj,
    kind: u8,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    crate::tactic_do::vc_gen::frame_proc_attr::add_frame_proc_attr(
        m,
        &lean_types::init::prelude::Name::from_obj(decl_name),
        lean_types::lean::attributes::AttributeKind::from_repr(kind),
    )?;
    Ok(Obj::boxed(0))
}

/// `frameproc`'s default `erase` (`initFn._lam_1`): the attribute cannot be erased.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Do.Internal.VCGen.FrameProcAttr.0.Lean.Elab.Tactic.Do.Internal.VCGen.initFn._lam_1._@.Lean.Elab.Tactic.Do.Internal.VCGen.FrameProcAttr.1192303900._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn frameproc_attr_erase(
    m: &mut lean_types::monad::CoreM<'_>,
    attr: Obj,
    _decl: &Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    crate::meta::startup::attr_cannot_be_erased(m, &attr)
}

lean_obj::import! {
    pap fn frame_proc_mk_initial(empty: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Do_Internal_VCGen_FrameProcAttr_0__Lean_Elab_Tactic_Do_Internal_VCGen_initFn___lam__5_00___x40_Lean_Elab_Tactic_Do_Internal_VCGen_FrameProcAttr_1134118175____hygCtx___hyg_2____boxed" / 2;
    pap fn frame_proc_of_olean_entry() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Do_Internal_VCGen_FrameProcAttr_0__Lean_Elab_Tactic_Do_Internal_VCGen_initFn___lam__4_00___x40_Lean_Elab_Tactic_Do_Internal_VCGen_FrameProcAttr_1134118175____hygCtx___hyg_2____boxed" / 4;
    pap fn frame_proc_to_olean_entry() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Do_Internal_VCGen_FrameProcAttr_0__Lean_Elab_Tactic_Do_Internal_VCGen_initFn___lam__3_00___x40_Lean_Elab_Tactic_Do_Internal_VCGen_FrameProcAttr_1134118175____hygCtx___hyg_2____boxed" / 1;
    pap fn frame_proc_add_entry() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Do_Internal_VCGen_FrameProcAttr_0__Lean_Elab_Tactic_Do_Internal_VCGen_initFn___lam__2_00___x40_Lean_Elab_Tactic_Do_Internal_VCGen_FrameProcAttr_1134118175____hygCtx___hyg_2_" / 2;
    pap fn frame_proc_finalize_import() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Do_Internal_VCGen_FrameProcAttr_0__Lean_Elab_Tactic_Do_Internal_VCGen_initFn___lam__0_00___x40_Lean_Elab_Tactic_Do_Internal_VCGen_FrameProcAttr_1134118175____hygCtx___hyg_2____boxed" / 1;
    pap fn frame_proc_export_entry() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Do_Internal_VCGen_FrameProcAttr_0__Lean_Elab_Tactic_Do_Internal_VCGen_initFn___lam__1_00___x40_Lean_Elab_Tactic_Do_Internal_VCGen_FrameProcAttr_1134118175____hygCtx___hyg_2____boxed" / 2;
    pap fn frameproc_add() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Do_Internal_VCGen_FrameProcAttr_0__Lean_Elab_Tactic_Do_Internal_VCGen_initFn___lam__0_00___x40_Lean_Elab_Tactic_Do_Internal_VCGen_FrameProcAttr_1192303900____hygCtx___hyg_2____boxed" / 6;
    pap fn frameproc_erase(attr: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Do_Internal_VCGen_FrameProcAttr_0__Lean_Elab_Tactic_Do_Internal_VCGen_initFn___lam__1_00___x40_Lean_Elab_Tactic_Do_Internal_VCGen_FrameProcAttr_1192303900____hygCtx___hyg_2____boxed" / 5;
}
