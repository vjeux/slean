//! Startup code of this crate's modules (spec 002 FR24): their `registerTraceClass` `initFn`s
//! (`ref := decl_name%`, the initFn's own name). Ported by compiler-ir (the coordinator's startup
//! assignment of Dec 11).

use crate::core::rt::names::hygienic_private_name;
use crate::core::rt::trace::register_trace_classes;
use lean_obj::Obj;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::env_extension::SimplePersistentEnvExtensionDescrApi as _;
use slean_base::names::NameLit;

/// `src/Lean/Elab/App.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.App.0.Lean.Elab.Term.initFn._@.Lean.Elab.App.86049619._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_app_86049619() -> Result<Obj, IoError> {
    register_trace_classes(
        &[
            (name!("Elab.app"), false),
            (name!("Elab.app.args"), true),
            (name!("Elab.app.propagateExpectedType"), true),
            (name!("Elab.app.finalize"), true),
            (name!("Elab.app.elab_as_elim"), true),
        ],
        hygienic_private_name(
            &["Lean", "Elab", "App"],
            &["Lean", "Elab", "Term", "initFn"],
            86049619,
            2,
        ),
    )
}

/// `src/Lean/Elab/Binders.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Binders.0.Lean.Elab.Term.initFn._@.Lean.Elab.Binders.415587511._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_binders_415587511() -> Result<Obj, IoError> {
    register_trace_classes(
        &[
            (name!("Elab.let"), false),
            (name!("Elab.let.decl"), false),
            (name!("Elab.autoParam"), false),
        ],
        hygienic_private_name(
            &["Lean", "Elab", "Binders"],
            &["Lean", "Elab", "Term", "initFn"],
            415587511,
            2,
        ),
    )
}

/// `src/Lean/Elab/BuiltinEvalCommand.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinEvalCommand.0.Lean.Elab.Command.initFn._@.Lean.Elab.BuiltinEvalCommand.1487900547._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_builtin_eval_command_1487900547() -> Result<Obj, IoError> {
    register_trace_classes(
        &[(name!("Elab.eval"), false)],
        hygienic_private_name(
            &["Lean", "Elab", "BuiltinEvalCommand"],
            &["Lean", "Elab", "Command", "initFn"],
            1487900547,
            2,
        ),
    )
}

/// `src/Lean/Elab/ConfigEval/Util.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.ConfigEval.Util.0.Lean.Elab.ConfigEval.initFn._@.Lean.Elab.ConfigEval.Util.1975219684._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_util_1975219684() -> Result<Obj, IoError> {
    register_trace_classes(
        &[(name!("Elab.ConfigEval"), false)],
        hygienic_private_name(
            &["Lean", "Elab", "ConfigEval", "Util"],
            &["Lean", "Elab", "ConfigEval", "initFn"],
            1975219684,
            2,
        ),
    )
}

/// `src/Lean/Elab/Declaration.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Declaration.0.Lean.Elab.Command.initFn._@.Lean.Elab.Declaration.2472336260._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_declaration_2472336260() -> Result<Obj, IoError> {
    register_trace_classes(
        &[(name!("Elab.axiom"), false)],
        hygienic_private_name(
            &["Lean", "Elab", "Declaration"],
            &["Lean", "Elab", "Command", "initFn"],
            2472336260,
            2,
        ),
    )
}

/// `src/Lean/Elab/DefView.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DefView.0.Lean.Elab.Command.initFn._@.Lean.Elab.DefView.1745620379._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_def_view_1745620379() -> Result<Obj, IoError> {
    register_trace_classes(
        &[(name!("Elab.definition"), false)],
        hygienic_private_name(
            &["Lean", "Elab", "DefView"],
            &["Lean", "Elab", "Command", "initFn"],
            1745620379,
            2,
        ),
    )
}

/// `src/Lean/Elab/DefView.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DefView.0.Lean.Elab.Command.initFn._@.Lean.Elab.DefView.2390142386._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_def_view_2390142386() -> Result<Obj, IoError> {
    register_trace_classes(
        &[(name!("Elab.instance.mkInstanceName"), false)],
        hygienic_private_name(
            &["Lean", "Elab", "DefView"],
            &["Lean", "Elab", "Command", "initFn"],
            2390142386,
            2,
        ),
    )
}

/// `src/Lean/Elab/Extra.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Extra.0.Lean.Elab.Term.Op.initFn._@.Lean.Elab.Extra.2859506122._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_extra_2859506122() -> Result<Obj, IoError> {
    register_trace_classes(
        &[(name!("Elab.binop"), false), (name!("Elab.binrel"), false)],
        hygienic_private_name(
            &["Lean", "Elab", "Extra"],
            &["Lean", "Elab", "Term", "Op", "initFn"],
            2859506122,
            2,
        ),
    )
}

/// `src/Lean/Elab/Match.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Match.0.Lean.Elab.Term.initFn._@.Lean.Elab.Match.2183939381._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_match_2183939381() -> Result<Obj, IoError> {
    register_trace_classes(
        &[(name!("Elab.match"), false)],
        hygienic_private_name(
            &["Lean", "Elab", "Match"],
            &["Lean", "Elab", "Term", "initFn"],
            2183939381,
            2,
        ),
    )
}

/// `src/Lean/Elab/PreDefinition/Main.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Main.0.Lean.Elab.initFn._@.Lean.Elab.PreDefinition.Main.3839929778._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_main_3839929778() -> Result<Obj, IoError> {
    register_trace_classes(
        &[
            (name!("Elab.definition.body"), false),
            (name!("Elab.definition.scc"), false),
        ],
        hygienic_private_name(
            &["Lean", "Elab", "PreDefinition", "Main"],
            &["Lean", "Elab", "initFn"],
            3839929778,
            2,
        ),
    )
}

/// `src/Lean/Elab/PreDefinition/Structural/Basic.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Structural.Basic.0.initFn._@.Lean.Elab.PreDefinition.Structural.Basic.2093547783._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_basic_2093547783() -> Result<Obj, IoError> {
    register_trace_classes(
        &[(name!("Elab.definition.structural"), false)],
        hygienic_private_name(
            &["Lean", "Elab", "PreDefinition", "Structural", "Basic"],
            &["initFn"],
            2093547783,
            2,
        ),
    )
}

/// `src/Lean/Elab/PreDefinition/WF/Main.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.WF.Main.0.Lean.Elab.initFn._@.Lean.Elab.PreDefinition.WF.Main.1197449596._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_main_1197449596() -> Result<Obj, IoError> {
    register_trace_classes(
        &[(name!("Elab.definition.wf"), false)],
        hygienic_private_name(
            &["Lean", "Elab", "PreDefinition", "WF", "Main"],
            &["Lean", "Elab", "initFn"],
            1197449596,
            2,
        ),
    )
}

/// `src/Lean/Elab/Quotation.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Quotation.0.Lean.Elab.Term.Quotation.initFn._@.Lean.Elab.Quotation.576365152._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_quotation_576365152() -> Result<Obj, IoError> {
    register_trace_classes(
        &[
            (name!("Elab.match_syntax"), false),
            (name!("Elab.match_syntax.alt"), true),
            (name!("Elab.match_syntax.result"), true),
            (name!("Elab.match_syntax.onMatch"), false),
        ],
        hygienic_private_name(
            &["Lean", "Elab", "Quotation"],
            &["Lean", "Elab", "Term", "Quotation", "initFn"],
            576365152,
            2,
        ),
    )
}

/// `src/Lean/Elab/StructInst.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.initFn._@.Lean.Elab.StructInst.3342835160._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_struct_inst_3342835160() -> Result<Obj, IoError> {
    register_trace_classes(
        &[
            (name!("Elab.structInst"), false),
            (name!("Elab.structInst.modifyOp"), false),
        ],
        hygienic_private_name(
            &["Lean", "Elab", "StructInst"],
            &["Lean", "Elab", "Term", "StructInst", "initFn"],
            3342835160,
            2,
        ),
    )
}

/// `src/Lean/Elab/Syntax.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Syntax.0.Lean.Elab.Command.initFn._@.Lean.Elab.Syntax.2578068214._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_syntax_2578068214() -> Result<Obj, IoError> {
    register_trace_classes(
        &[(name!("Elab.defaultInstance"), false)],
        hygienic_private_name(
            &["Lean", "Elab", "Syntax"],
            &["Lean", "Elab", "Command", "initFn"],
            2578068214,
            2,
        ),
    )
}

/// `src/Lean/Elab/SyntheticMVars.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.SyntheticMVars.0.Lean.Elab.Term.initFn._@.Lean.Elab.SyntheticMVars.1767111920._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_synthetic_m_vars_1767111920() -> Result<Obj, IoError> {
    register_trace_classes(
        &[(name!("Elab.resume"), false)],
        hygienic_private_name(
            &["Lean", "Elab", "SyntheticMVars"],
            &["Lean", "Elab", "Term", "initFn"],
            1767111920,
            2,
        ),
    )
}

/// `src/Lean/Elab/Term.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Term.0.Lean.Elab.initFn._@.Lean.Elab.Term.2544510742._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_term_2544510742() -> Result<Obj, IoError> {
    register_trace_classes(
        &[
            (name!("Elab.postpone"), false),
            (name!("Elab.coe"), false),
            (name!("Elab.debug"), false),
            (name!("Elab.reuse"), false),
        ],
        hygienic_private_name(
            &["Lean", "Elab", "Term"],
            &["Lean", "Elab", "initFn"],
            2544510742,
            2,
        ),
    )
}

/// `src/Lean/Elab/Term.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Term.0.Lean.Elab.initFn._@.Lean.Elab.Term.3314678858._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_term_3314678858() -> Result<Obj, IoError> {
    register_trace_classes(
        &[(name!("Elab.implicitForall"), false)],
        hygienic_private_name(
            &["Lean", "Elab", "Term"],
            &["Lean", "Elab", "initFn"],
            3314678858,
            2,
        ),
    )
}

/// `src/Lean/Elab/Term/TermElabM.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Term.TermElabM.0.Lean.Elab.Term.initFn._@.Lean.Elab.Term.TermElabM.803622605._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_term_elab_m_803622605() -> Result<Obj, IoError> {
    register_trace_classes(
        &[(name!("Elab.letrec"), false)],
        hygienic_private_name(
            &["Lean", "Elab", "Term", "TermElabM"],
            &["Lean", "Elab", "Term", "initFn"],
            803622605,
            2,
        ),
    )
}

/// `src/Lean/Elab/Util.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Util.0.Lean.Elab.initFn._@.Lean.Elab.Util.2034298159._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_util_2034298159() -> Result<Obj, IoError> {
    register_trace_classes(
        &[
            (name!("Elab"), false),
            (name!("Elab.step"), false),
            (name!("Elab.step.result"), true),
        ],
        hygienic_private_name(
            &["Lean", "Elab", "Util"],
            &["Lean", "Elab", "initFn"],
            2034298159,
            2,
        ),
    )
}

/// A tag attribute's `validate := fun _ => pure ()`: the `initFn`'s `_lam_0`.
fn validate_unit() -> Obj {
    lean_obj::closure::est_out(Ok(Obj::boxed(0)))
}

/// `registerTagAttribute name descr` with the default `validate` (`validateTag`, the initFn's
/// compiled `_lam_0` as a closure), `applicationTime := .afterTypeChecking`, `asyncMode :=
/// .mainOnly` and `ref := decl_name%`.
pub fn register_tag_attribute(
    name: NameLit,
    descr: &str,
    validate: lean_obj::closure::Closure,
    r: NameLit,
) -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    let s = |v: NameLit| lean_obj::Shared::new(crate::data::names::of(v)).into_inner();
    crate::env::attributes::register_tag_attribute(
        s(name),
        lean_obj::Shared::new(lean_obj::LString::new(descr)).into_inner(),
        lean_obj::Shared::new(validate.into_obj()).into_inner(),
        s(r),
        lean_types::lean::attributes::AttributeApplicationTime::from_repr(0),
        AsyncMode::main_only(),
        false,
    )
    .map(lean_obj::Value::into_obj)
}

/// Instructs the elaborator to elaborate applications of the given declaration without an expected
/// type. This may prevent the elaborator from incorrectly inferring implicit arguments.
#[lean_obj::builtin_doc(
    decl = "Lean.Elab.Term.elabWithoutExpectedTypeAttr",
    lean_src = "Lean/Elab/App.lean:23",
    doc,
    range = "23:0-29:147",
    selection = "28:19-28:46"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.App.0.Lean.Elab.Term.initFn._@.Lean.Elab.App.3067922437._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_elab_without_expected_type_attr() -> Result<Obj, IoError> {
    register_tag_attribute(
        name!("elab_without_expected_type"),
        "mark that applications of the given declaration should be elaborated without the expected type",
        elab_without_expected_type_validate(),
        name!("Lean.Elab.Term.elabWithoutExpectedTypeAttr"),
    )
}

/// `elabWithoutExpectedTypeAttr`'s `validate := fun _ => pure ()`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.App.0.Lean.Elab.Term.initFn._lam_0._@.Lean.Elab.App.3067922437._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn init_fn_elab_without_expected_type_attr_lam_0(_decl: &Obj, _ctx: &Obj, _s: &Obj) -> Obj {
    validate_unit()
}

/// Marks an elaborator (tactic or command, currently) as supporting incremental elaboration.
///
/// For unmarked elaborators, the corresponding snapshot bundle field in the elaboration context is
/// unset so as to prevent accidental, incorrect reuse.
#[lean_obj::builtin_doc(
    decl = "Lean.Elab.incrementalAttr",
    lean_src = "Lean/Elab/Term.lean:30",
    doc,
    range = "30:0-40:88",
    selection = "37:19-37:34"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Term.0.Lean.Elab.initFn._@.Lean.Elab.Term.725559045._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_incremental_attr() -> Result<Obj, IoError> {
    register_tag_attribute(
        name!("incremental"),
        "Marks an elaborator (tactic or command, currently) as supporting incremental elaboration. For unmarked elaborators, the corresponding snapshot bundle field in the elaboration context is unset so as to prevent accidental, incorrect reuse.",
        incremental_validate(),
        name!("Lean.Elab.incrementalAttr"),
    )
}

/// `incrementalAttr`'s `validate := fun _ => pure ()`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Term.0.Lean.Elab.initFn._lam_0._@.Lean.Elab.Term.725559045._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn init_fn_incremental_attr_lam_0(_decl: &Obj, _ctx: &Obj, _s: &Obj) -> Obj {
    validate_unit()
}

/// `src/Lean/Elab/Term.lean`'s `builtin_initialize builtinIncrementalElabs : IO.Ref NameSet ←
/// IO.mkRef {}`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Term.0.Lean.Elab.initFn._@.Lean.Elab.Term.428335796._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_builtin_incremental_elabs() -> Result<Obj, IoError> {
    name_set_ref()
}

/// `src/Lean/Elab/Term/TermElabM.lean`'s `builtin_initialize derivableRef : IO.Ref NameSet ←
/// IO.mkRef {}`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Term.TermElabM.0.Lean.Elab.Term.initFn._@.Lean.Elab.Term.TermElabM.1888513512._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_derivable_ref() -> Result<Obj, IoError> {
    name_set_ref()
}

/// `IO.mkRef ({} : NameSet)`.
fn name_set_ref() -> Result<Obj, IoError> {
    let empty = crate::lean_globals::lean::data::name_map::basic::NAME_SET_EMPTY
        .get()
        .clone()
        .into_obj();
    Ok(lean_obj::monad::LeanRef::<Obj>::alloc(empty)
        .as_obj()
        .clone())
}

lean_obj::import! {
    pap fn elab_without_expected_type_validate() -> lean_obj::closure::Closure = "l___private_Lean_Elab_App_0__Lean_Elab_Term_initFn___lam__0_00___x40_Lean_Elab_App_3067922437____hygCtx___hyg_2____boxed" / 4;
    pap fn incremental_validate() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Term_0__Lean_Elab_initFn___lam__0_00___x40_Lean_Elab_Term_725559045____hygCtx___hyg_2____boxed" / 4;
}

/// `toArrayFn es := es.toArray` (`Lean.Elab.DeprecatedArg`'s `initFn._lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.DeprecatedArg.0.Lean.Elab.initFn._lam_0._@.Lean.Elab.DeprecatedArg.2070725456._hygCtx._hyg.2"
)]
pub fn deprecated_arg_to_array(es: Obj) -> Obj {
    use lean_obj::Value as _;
    use lean_types::containers::ListApi as _;
    lean_obj::LArray::from_iter(lean_types::List::<Obj>::from_obj(es).iter().cloned()).into_obj()
}

/// `src/Lean/Elab/DeprecatedArg.lean`'s `builtin_initialize deprecatedArgExt :
/// SimplePersistentEnvExtension DeprecatedArgEntry DeprecatedArgState ←
/// registerSimplePersistentEnvExtension { addEntryFn := addDeprecatedArgEntry, addImportedFn :=
/// mkStateFromImportedEntries addDeprecatedArgEntry {} }`: its `initFn` (the callbacks the paps
/// the compiled closed terms build, spec 002 FR26; `mkStateFromImportedEntries` slean-env's).
#[lean_obj::lean_export(
    "_private.Lean.Elab.DeprecatedArg.0.Lean.Elab.initFn._@.Lean.Elab.DeprecatedArg.2070725456._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_deprecated_arg_ext() -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    use lean_types::containers::OptionApi as _;

    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    let shared = |o: Obj| lean_obj::Shared::new(o).into_inner();
    let empty = Obj::boxed(1); // `{}`: `Std.TreeMap`'s leaf.
    let descr = lean_types::lean::env_extension::SimplePersistentEnvExtensionDescr::<Obj, Obj>::mk(
        lean_obj::Shared::new(crate::core::rt::names::name(&[
            "Lean",
            "Elab",
            "deprecatedArgExt",
        ]))
        .into_inner(),
        shared(add_deprecated_arg_entry().into_obj()),
        shared(
            deprecated_arg_imported(add_deprecated_arg_entry().into_obj(), empty.clone())
                .into_obj(),
        ),
        shared(deprecated_arg_to_array_pap().into_obj()),
        lean_types::Option::none(),
        AsyncMode::main_only(),
        lean_types::Option::none(),
        false,
    );
    let inhabited = lean_types::init::prelude::Inhabited::<Obj>::from_obj(empty);
    crate::env::env_extension::register_simple_persistent_env_extension(
        &inhabited,
        lean_obj::Shared::new(descr).into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

lean_obj::import! {
    pap fn add_deprecated_arg_entry() -> lean_obj::closure::Closure = "l___private_Lean_Elab_DeprecatedArg_0__Lean_Elab_addDeprecatedArgEntry" / 2;
    pap fn deprecated_arg_imported(add: Obj, init: Obj) -> lean_obj::closure::Closure = "l_Lean_mkStateFromImportedEntries___redArg" / 3;
    pap fn deprecated_arg_to_array_pap() -> lean_obj::closure::Closure = "l___private_Lean_Elab_DeprecatedArg_0__Lean_Elab_initFn___lam__0_00___x40_Lean_Elab_DeprecatedArg_2070725456____hygCtx___hyg_2_" / 1;
}

/// Registers a term elaborator for the given syntax node kind.
///
/// A term elaborator should have type `Lean.Elab.Term.TermElab` (which is
/// `Lean.Syntax → Option Lean.Expr → Lean.Elab.Term.TermElabM Lean.Expr`), i.e. should take syntax of
/// the given syntax node kind and an optional expected type as parameters and produce an expression.
///
/// The `elab_rules` and `elab` commands should usually be preferred over using this attribute
/// directly.
#[lean_obj::builtin_doc(
    decl = "Lean.Elab.Term.termElabAttribute",
    lean_src = "Lean/Elab/Term/TermElabM.lean:647",
    doc,
    range = "647:0-658:100",
    selection = "658:19-658:36"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Term.TermElabM.0.Lean.Elab.Term.initFn._@.Lean.Elab.Term.TermElabM.4065920628._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_term_elab_attribute() -> Result<Obj, IoError> {
    crate::elab::term::term_elab_m::mk_term_elab_attribute_unsafe(
        lean_obj::Shared::new(crate::core::rt::names::name(&[
            "Lean",
            "Elab",
            "Term",
            "termElabAttribute",
        ]))
        .into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// Registers a macro expander for a given syntax node kind.
///
/// A macro expander should have type `Lean.Macro` (which is `Lean.Syntax → Lean.MacroM Lean.Syntax`),
/// i.e. should take syntax of the given syntax node kind as a parameter and produce different syntax
/// in the same syntax category.
///
/// The `macro_rules` and `macro` commands should usually be preferred over using this attribute
/// directly.
#[lean_obj::builtin_doc(
    decl = "Lean.Elab.macroAttribute",
    lean_src = "Lean/Elab/Util.lean:140",
    doc,
    range = "140:0-151:91",
    selection = "151:19-151:33"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Util.0.Lean.Elab.initFn._@.Lean.Elab.Util.1238572749._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_macro_attribute() -> Result<Obj, IoError> {
    crate::elab::util::mk_macro_attribute_unsafe(
        lean_obj::Shared::new(crate::core::rt::names::name(&[
            "Lean",
            "Elab",
            "macroAttribute",
        ]))
        .into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `src/Lean/Elab/PreDefinition/EqUnfold.lean`'s `builtin_initialize registerReservedNameAction fun
/// name => …`: its `initFn`, the action the pap of the exported `_lam_0` (spec 002 FR26).
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.EqUnfold.0.Lean.Meta.initFn._@.Lean.Elab.PreDefinition.EqUnfold.1356299382._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_eq_unfold_reserved_name_action() -> Result<Obj, IoError> {
    crate::meta::reserved_name_action::register_reserved_name_action(
        lean_obj::Shared::new(lean_obj::Value::into_obj(
            eq_unfold_reserved_name_action_pap(),
        ))
        .into_inner(),
    )
    .map(|()| Obj::boxed(0))
}

/// The `eq_unfold` reserved-name action (`initFn._lam_0`): for `p.eq_unfold`, whether `p` (or
/// its user name, when private) is a safe definition whose unfold equation `getConstUnfoldEqnFor?`
/// realizes, on the environment with exporting off.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.EqUnfold.0.Lean.Meta.initFn._lam_0._@.Lean.Elab.PreDefinition.EqUnfold.1356299382._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn eq_unfold_reserved_name_action(
    m: &mut lean_types::monad::CoreM<'_>,
    name: Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::OptionApi as _;
    use lean_types::init::prelude::NameView;
    let name = lean_types::init::prelude::Name::from_obj(name);
    let NameView::Str { pre, str } = name.view() else {
        return Ok(Obj::boxed(0));
    };
    if str.as_bytes()
        != crate::lean_globals::lean::meta::eqns::EQ_UNFOLD_THM_SUFFIX
            .get()
            .as_bytes()
    {
        return Ok(Obj::boxed(0));
    }
    let env = crate::env::environment::set_exporting(m.env(), false);
    let user = crate::core::private_name::private_to_user_name(pre.clone());
    for p in [pre.clone(), user] {
        if crate::env::environment::is_safe_definition(env.clone(), p.clone()) {
            let r = crate::meta::startup::run_meta(m, |mm| {
                crate::elab::pre_definition::eq_unfold::get_const_unfold_eqn_for_q(mm, p.clone())
            })?;
            return Ok(Obj::boxed(r.get().is_some() as usize));
        }
    }
    Ok(Obj::boxed(0))
}

lean_obj::import! {
    pap fn eq_unfold_reserved_name_action_pap() -> lean_obj::closure::Closure = "l___private_Lean_Elab_PreDefinition_EqUnfold_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Elab_PreDefinition_EqUnfold_1356299382____hygCtx___hyg_2____boxed" / 4;
}

// `src/Lean/Elab/MutualDef.lean`'s `@[builtin_doc] builtin_initialize registerBuiltinAttribute {
// name := `expose, descr := "…", add := fun _ _ _ => throwError "…" }`: its `initFn`, `add` the
// pap of the exported `_lam_0`, `erase` the default (`_lam_1` over the attribute's name), `ref` the
// initFn's own name; the `///` lines below are the original's doc string (spec 002 FR19).
/// Makes the bodies of definitions available to importing modules.
///
/// This only has an effect if both the module the definition is defined in and the importing module
/// have the module system enabled.
#[lean_obj::builtin_doc(
    decl = "_private.Lean.Elab.MutualDef.0.Lean.Elab.initFn._@.Lean.Elab.MutualDef.2791506682._hygCtx._hyg.2",
    lean_src = "Lean/Elab/MutualDef.lean:21",
    doc
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualDef.0.Lean.Elab.initFn._@.Lean.Elab.MutualDef.2791506682._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_expose_attr() -> Result<Obj, IoError> {
    mutual_def_attr(
        2791506682,
        "expose",
        "(module system) Make bodies of definitions available to importing modules.",
        expose_add(),
    )
}

// `MutualDef.lean`'s `no_expose` attribute: as `expose`.
/// Negates a previous `@[expose]` attribute. This is useful for declaring definitions that shouldn't.
/// be exposed in a section tagged `@[expose]`
///
/// This only has an effect if both the module the definition is defined in and the importing module
/// have the module system enabled.
#[lean_obj::builtin_doc(
    decl = "_private.Lean.Elab.MutualDef.0.Lean.Elab.initFn._@.Lean.Elab.MutualDef.4023349454._hygCtx._hyg.2",
    lean_src = "Lean/Elab/MutualDef.lean:37",
    doc
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualDef.0.Lean.Elab.initFn._@.Lean.Elab.MutualDef.4023349454._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_no_expose_attr() -> Result<Obj, IoError> {
    mutual_def_attr(
        4023349454,
        "no_expose",
        "(module system) Negate previous `[expose]` attribute.",
        no_expose_add(),
    )
}

/// `MutualDef`'s `expose` attribute `initFn`'s doc string (`@[builtin_doc]`, the
/// `_regBuiltin….docString_1` entry): `addBuiltinDocString` on the `initFn`'s name (spec 002 FR24).
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualDef.0.Lean.Elab.initFn._regBuiltin._private.Lean.Elab.MutualDef.0.Lean.Elab.initFn.docString_1._@.Lean.Elab.MutualDef.2791506682._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_expose_attr_doc() -> Result<(), IoError> {
    mutual_def_attr_doc(
        2791506682,
        "Makes the bodies of definitions available to importing modules.\n\nThis only has an effect if both the module the definition is defined in and the importing module\nhave the module system enabled.",
    )
}

/// `MutualDef`'s `no_expose` attribute `initFn`'s doc string: as `expose`'s.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualDef.0.Lean.Elab.initFn._regBuiltin._private.Lean.Elab.MutualDef.0.Lean.Elab.initFn.docString_1._@.Lean.Elab.MutualDef.4023349454._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_no_expose_attr_doc() -> Result<(), IoError> {
    mutual_def_attr_doc(
        4023349454,
        "Negates a previous `@[expose]` attribute. This is useful for declaring definitions that shouldn't.\nbe exposed in a section tagged `@[expose]`\n\nThis only has an effect if both the module the definition is defined in and the importing module\nhave the module system enabled.",
    )
}

/// `addBuiltinDocString` on `MutualDef`'s attribute `initFn` of hygiene context `ctx`.
fn mutual_def_attr_doc(ctx: u64, doc: &str) -> Result<(), IoError> {
    let n = hygienic_private_name(
        &["Lean", "Elab", "MutualDef"],
        &["Lean", "Elab", "initFn"],
        ctx,
        2,
    );
    crate::parser::safe::doc_extension::rest::add_builtin_doc_string(
        lean_obj::Shared::new(n).into_inner(),
        lean_obj::Shared::new(lean_obj::LString::new(doc)).into_inner(),
    )
    .map(drop)
}

/// `registerBuiltinAttribute` for `MutualDef`'s two attributes, `ref` its initFn's name.
fn mutual_def_attr(
    ctx: u64,
    name: &str,
    descr: &str,
    add: lean_obj::closure::Closure,
) -> Result<Obj, IoError> {
    let s = |n: lean_types::init::prelude::Name| lean_obj::Shared::new(n).into_inner();
    let r = hygienic_private_name(
        &["Lean", "Elab", "MutualDef"],
        &["Lean", "Elab", "initFn"],
        ctx,
        2,
    );
    let attr = s(crate::core::rt::names::name(&[name]));
    crate::meta::startup::register_builtin_attribute(
        s(r),
        attr.clone(),
        descr,
        lean_types::lean::attributes::AttributeApplicationTime::AfterTypeChecking,
        add,
        cannot_be_erased(lean_obj::Value::into_obj(attr)),
    )
}

/// `expose`'s `add` (`initFn._lam_0`): the attribute is only added when declaring a `def`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualDef.0.Lean.Elab.initFn._lam_0._@.Lean.Elab.MutualDef.2791506682._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn expose_attr_add(
    m: &mut lean_types::monad::CoreM<'_>,
    _decl: &Obj,
    _stx: &Obj,
    _kind: u8,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    crate::core::rt::monad_env::throw_error(
        m,
        crate::core::rt::message::of_str(
            "Cannot add attribute `[expose]`: This attribute can only be added when declaring a `def`",
        ),
    )
}

/// `no_expose`'s `add` (`initFn._lam_0`): as `expose`'s.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualDef.0.Lean.Elab.initFn._lam_0._@.Lean.Elab.MutualDef.4023349454._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn no_expose_attr_add(
    m: &mut lean_types::monad::CoreM<'_>,
    _decl: &Obj,
    _stx: &Obj,
    _kind: u8,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    crate::core::rt::monad_env::throw_error(
        m,
        crate::core::rt::message::of_str(
            "Cannot add attribute `[no_expose]`: This attribute can only be added when declaring a `def`",
        ),
    )
}

/// The default `erase` (`expose`'s `initFn._lam_1`, `no_expose`'s too): the attribute cannot be
/// erased.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualDef.0.Lean.Elab.initFn._lam_1._@.Lean.Elab.MutualDef.2791506682._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn mutual_def_attr_erase(
    m: &mut lean_types::monad::CoreM<'_>,
    attr: Obj,
    _decl: &Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    crate::meta::startup::attr_cannot_be_erased(m, &attr)
}

lean_obj::import! {
    pap fn expose_add() -> lean_obj::closure::Closure = "l___private_Lean_Elab_MutualDef_0__Lean_Elab_initFn___lam__0_00___x40_Lean_Elab_MutualDef_2791506682____hygCtx___hyg_2____boxed" / 6;
    pap fn no_expose_add() -> lean_obj::closure::Closure = "l___private_Lean_Elab_MutualDef_0__Lean_Elab_initFn___lam__0_00___x40_Lean_Elab_MutualDef_4023349454____hygCtx___hyg_2____boxed" / 6;
    pap fn cannot_be_erased(attr: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Elab_MutualDef_0__Lean_Elab_initFn___lam__1_00___x40_Lean_Elab_MutualDef_2791506682____hygCtx___hyg_2____boxed" / 5;
}

/// `src/Lean/Elab/AssertExists.lean`'s `builtin_initialize assertExistsExt :
/// SimplePersistentEnvExtension AssertExists (Std.HashSet AssertExists) ←
/// registerSimplePersistentEnvExtension { addImportedFn := fun as => as.foldl
/// Std.HashSet.insertMany {}, addEntryFn := .insert }`: its `initFn`, the callbacks the paps of
/// the exported lambdas (spec 002 FR26).
#[lean_obj::lean_export(
    "_private.Lean.Elab.AssertExists.0.Lean.Elab.Command.initFn._@.Lean.Elab.AssertExists.2003177635._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_assert_exists_ext() -> Result<Obj, IoError> {
    use lean_types::OptionApi as _;

    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    let shared = |o: Obj| lean_obj::Shared::new(o).into_inner();
    let descr = lean_types::lean::env_extension::SimplePersistentEnvExtensionDescr::<Obj, Obj>::mk(
        lean_obj::Shared::new(crate::core::rt::names::name(&[
            "Lean",
            "Elab",
            "Command",
            "assertExistsExt",
        ]))
        .into_inner(),
        shared(lean_obj::Value::into_obj(assert_exists_add_entry())),
        shared(lean_obj::Value::into_obj(assert_exists_add_imported())),
        shared(lean_obj::Value::into_obj(assert_exists_to_array())),
        lean_types::Option::none(),
        AsyncMode::main_only(),
        lean_types::Option::none(),
        false,
    );
    let empty: AssertExistsSet = slean_rt::containers::HashSetExt::empty();
    let inhabited =
        lean_types::init::prelude::Inhabited::<Obj>::from_obj(lean_obj::Value::into_obj(empty));
    crate::env::env_extension::register_simple_persistent_env_extension(
        &inhabited,
        lean_obj::Shared::new(descr).into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

type AssertExistsSet = lean_types::lean_std::data::hash_set::basic::HashSet<
    lean_types::lean::elab::assert_exists::AssertExists,
>;

/// `assertExistsExt`'s `toArrayFn es := es.toArray` (`initFn._lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.AssertExists.0.Lean.Elab.Command.initFn._lam_0._@.Lean.Elab.AssertExists.2003177635._hygCtx._hyg.2"
)]
pub fn assert_exists_ext_lam_0(es: Obj) -> Obj {
    use lean_types::containers::ListApi as _;
    lean_obj::Value::into_obj(lean_obj::LArray::from_iter(
        lean_types::List::<Obj>::from_obj(es).iter().cloned(),
    ))
}

/// `assertExistsExt`'s `addImportedFn := fun as => as.foldl Std.HashSet.insertMany {}`
/// (`initFn._lam_1`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.AssertExists.0.Lean.Elab.Command.initFn._lam_1._@.Lean.Elab.AssertExists.2003177635._hygCtx._hyg.2",
    boxed
)]
pub fn assert_exists_ext_lam_1(entries: &Obj) -> Obj {
    use lean_obj::Value as _;
    use slean_rt::containers::HashSetExt as _;
    let mods = lean_obj::LArray::<
        lean_obj::LArray<lean_types::lean::elab::assert_exists::AssertExists>,
    >::cast_ref(entries);
    let empty: AssertExistsSet = slean_rt::containers::HashSetExt::empty();
    mods.iter()
        .fold(empty, |s, es| es.iter().fold(s, |s, e| s.insert(e.clone())))
        .into_obj()
}

/// `assertExistsExt`'s `addEntryFn := .insert` (`initFn._lam_2`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.AssertExists.0.Lean.Elab.Command.initFn._lam_2._@.Lean.Elab.AssertExists.2003177635._hygCtx._hyg.2"
)]
pub fn assert_exists_ext_lam_2(s: Obj, e: Obj) -> Obj {
    use slean_rt::containers::HashSetExt as _;
    AssertExistsSet::from_obj(s)
        .insert(lean_types::lean::elab::assert_exists::AssertExists::from_obj(e))
        .into_obj()
}

lean_obj::import! {
    pap fn assert_exists_add_entry() -> lean_obj::closure::Closure = "l___private_Lean_Elab_AssertExists_0__Lean_Elab_Command_initFn___lam__2_00___x40_Lean_Elab_AssertExists_2003177635____hygCtx___hyg_2_" / 2;
    pap fn assert_exists_add_imported() -> lean_obj::closure::Closure = "l___private_Lean_Elab_AssertExists_0__Lean_Elab_Command_initFn___lam__1_00___x40_Lean_Elab_AssertExists_2003177635____hygCtx___hyg_2____boxed" / 1;
    pap fn assert_exists_to_array() -> lean_obj::closure::Closure = "l___private_Lean_Elab_AssertExists_0__Lean_Elab_Command_initFn___lam__0_00___x40_Lean_Elab_AssertExists_2003177635____hygCtx___hyg_2_" / 1;
}

/// Registers a double backtick syntax quotation pre-check.
///
/// `@[quot_precheck k]` registers a declaration of type `Lean.Elab.Term.Quotation.Precheck` for the
/// syntax node kind `k`. It should implement eager name analysis on the passed syntax by throwing an
/// exception on unbound identifiers, and calling `precheck` recursively on nested terms, potentially
/// with an extended local context (`withNewLocal`). Macros without registered precheck hook are
/// unfolded, and identifier-less syntax is ultimately assumed to be well-formed.
#[lean_obj::builtin_doc(
    decl = "Lean.Elab.Term.Quotation.precheckAttribute",
    lean_src = "Lean/Elab/Quotation/Precheck.lean:41",
    doc,
    range = "41:0-57:3",
    selection = "51:26-51:43"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Quotation.Precheck.0.Lean.Elab.Term.Quotation.initFn._@.Lean.Elab.Quotation.Precheck.4121763900._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_precheck_attribute() -> Result<Obj, IoError> {
    use lean_types::lean::keyed_decls_attribute::{Def, DefApi as _};
    let s = |p: &[&str]| lean_obj::Shared::new(crate::core::rt::names::name(p)).into_inner();
    let def = Def::<Obj>::mk(
        s(&["builtin_quot_precheck"]),
        s(&["quot_precheck"]),
        lean_obj::Shared::new(lean_obj::LString::new(
            "Register a double backtick syntax quotation pre-check.",
        ))
        .into_inner(),
        s(&["Lean", "Elab", "Term", "Quotation", "Precheck"]),
        lean_obj::Value::into_obj(precheck_eval_key()),
        lean_obj::Value::into_obj(precheck_on_added()),
    );
    crate::env::keyed_decls_attribute::init(
        lean_obj::Shared::new(def).into_inner(),
        s(&["Lean", "Elab", "Term", "Quotation", "precheckAttribute"]),
    )
    .map(lean_obj::Value::into_obj)
}

/// `precheckAttribute`'s `evalKey`, the `Def` default (`initFn._lam_0`): `evalIdentKey stx`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Quotation.Precheck.0.Lean.Elab.Term.Quotation.initFn._lam_0._@.Lean.Elab.Quotation.Precheck.4121763900._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn precheck_attribute_eval_key(
    m: &mut lean_types::monad::CoreM<'_>,
    _builtin: u8,
    stx: Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    crate::env::keyed_decls_attribute::eval_ident_key(
        m,
        lean_types::init::prelude::Syntax::from_obj(stx),
    )
    .map(lean_obj::Value::into_obj)
}

/// `precheckAttribute`'s `onAdded`, the `Def` default (`initFn._lam_1`): `pure ()`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Quotation.Precheck.0.Lean.Elab.Term.Quotation.initFn._lam_1._@.Lean.Elab.Quotation.Precheck.4121763900._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn precheck_attribute_on_added(
    _m: &mut lean_types::monad::CoreM<'_>,
    _builtin: u8,
    _decl: &Obj,
    _key: &Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    Ok(Obj::boxed(0))
}

lean_obj::import! {
    pap fn precheck_eval_key() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Quotation_Precheck_0__Lean_Elab_Term_Quotation_initFn___lam__0_00___x40_Lean_Elab_Quotation_Precheck_4121763900____hygCtx___hyg_2____boxed" / 5;
    pap fn precheck_on_added() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Quotation_Precheck_0__Lean_Elab_Term_Quotation_initFn___lam__1_00___x40_Lean_Elab_Quotation_Precheck_4121763900____hygCtx___hyg_2____boxed" / 6;
}
