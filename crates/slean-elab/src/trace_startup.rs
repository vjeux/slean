//! Startup code of this crate's modules (spec 002 FR24): their `registerTraceClass` `initFn`s
//! (`ref := decl_name%`, the initFn's own name). Ported by compiler-ir (the coordinator's startup
//! assignment of Dec 11).

use lean_obj::Obj;
use lean_types::init::system::io_error::Error as IoError;
use slean_core::rt::names::hygienic_private_name;
use slean_core::rt::trace::register_trace_classes;

/// `src/Lean/Elab/App.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
pub fn init_fn_trace_app_86049619() -> Result<Obj, IoError> {
    register_trace_classes(
        &[
            ("Elab.app", false),
            ("Elab.app.args", true),
            ("Elab.app.propagateExpectedType", true),
            ("Elab.app.finalize", true),
            ("Elab.app.elab_as_elim", true),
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
pub fn init_fn_trace_binders_415587511() -> Result<Obj, IoError> {
    register_trace_classes(
        &[
            ("Elab.let", false),
            ("Elab.let.decl", false),
            ("Elab.autoParam", false),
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
pub fn init_fn_trace_builtin_eval_command_1487900547() -> Result<Obj, IoError> {
    register_trace_classes(
        &[("Elab.eval", false)],
        hygienic_private_name(
            &["Lean", "Elab", "BuiltinEvalCommand"],
            &["Lean", "Elab", "Command", "initFn"],
            1487900547,
            2,
        ),
    )
}

/// `src/Lean/Elab/ConfigEval/Util.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
pub fn init_fn_trace_util_1975219684() -> Result<Obj, IoError> {
    register_trace_classes(
        &[("Elab.ConfigEval", false)],
        hygienic_private_name(
            &["Lean", "Elab", "ConfigEval", "Util"],
            &["Lean", "Elab", "ConfigEval", "initFn"],
            1975219684,
            2,
        ),
    )
}

/// `src/Lean/Elab/Declaration.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
pub fn init_fn_trace_declaration_2472336260() -> Result<Obj, IoError> {
    register_trace_classes(
        &[("Elab.axiom", false)],
        hygienic_private_name(
            &["Lean", "Elab", "Declaration"],
            &["Lean", "Elab", "Command", "initFn"],
            2472336260,
            2,
        ),
    )
}

/// `src/Lean/Elab/DefView.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
pub fn init_fn_trace_def_view_1745620379() -> Result<Obj, IoError> {
    register_trace_classes(
        &[("Elab.definition", false)],
        hygienic_private_name(
            &["Lean", "Elab", "DefView"],
            &["Lean", "Elab", "Command", "initFn"],
            1745620379,
            2,
        ),
    )
}

/// `src/Lean/Elab/DefView.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
pub fn init_fn_trace_def_view_2390142386() -> Result<Obj, IoError> {
    register_trace_classes(
        &[("Elab.instance.mkInstanceName", false)],
        hygienic_private_name(
            &["Lean", "Elab", "DefView"],
            &["Lean", "Elab", "Command", "initFn"],
            2390142386,
            2,
        ),
    )
}

/// `src/Lean/Elab/Extra.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
pub fn init_fn_trace_extra_2859506122() -> Result<Obj, IoError> {
    register_trace_classes(
        &[("Elab.binop", false), ("Elab.binrel", false)],
        hygienic_private_name(
            &["Lean", "Elab", "Extra"],
            &["Lean", "Elab", "Term", "Op", "initFn"],
            2859506122,
            2,
        ),
    )
}

/// `src/Lean/Elab/Match.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
pub fn init_fn_trace_match_2183939381() -> Result<Obj, IoError> {
    register_trace_classes(
        &[("Elab.match", false)],
        hygienic_private_name(
            &["Lean", "Elab", "Match"],
            &["Lean", "Elab", "Term", "initFn"],
            2183939381,
            2,
        ),
    )
}

/// `src/Lean/Elab/PreDefinition/FixedParams.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
pub fn init_fn_trace_fixed_params_791000795() -> Result<Obj, IoError> {
    register_trace_classes(
        &[("Elab.definition.fixedParams", false)],
        hygienic_private_name(
            &["Lean", "Elab", "PreDefinition", "FixedParams"],
            &["initFn"],
            791000795,
            2,
        ),
    )
}

/// `src/Lean/Elab/PreDefinition/Main.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
pub fn init_fn_trace_main_3839929778() -> Result<Obj, IoError> {
    register_trace_classes(
        &[
            ("Elab.definition.body", false),
            ("Elab.definition.scc", false),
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
pub fn init_fn_trace_basic_2093547783() -> Result<Obj, IoError> {
    register_trace_classes(
        &[("Elab.definition.structural", false)],
        hygienic_private_name(
            &["Lean", "Elab", "PreDefinition", "Structural", "Basic"],
            &["initFn"],
            2093547783,
            2,
        ),
    )
}

/// `src/Lean/Elab/PreDefinition/WF/Main.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
pub fn init_fn_trace_main_1197449596() -> Result<Obj, IoError> {
    register_trace_classes(
        &[("Elab.definition.wf", false)],
        hygienic_private_name(
            &["Lean", "Elab", "PreDefinition", "WF", "Main"],
            &["Lean", "Elab", "initFn"],
            1197449596,
            2,
        ),
    )
}

/// `src/Lean/Elab/Quotation.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
pub fn init_fn_trace_quotation_576365152() -> Result<Obj, IoError> {
    register_trace_classes(
        &[
            ("Elab.match_syntax", false),
            ("Elab.match_syntax.alt", true),
            ("Elab.match_syntax.result", true),
            ("Elab.match_syntax.onMatch", false),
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
pub fn init_fn_trace_struct_inst_3342835160() -> Result<Obj, IoError> {
    register_trace_classes(
        &[
            ("Elab.structInst", false),
            ("Elab.structInst.modifyOp", false),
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
pub fn init_fn_trace_syntax_2578068214() -> Result<Obj, IoError> {
    register_trace_classes(
        &[("Elab.defaultInstance", false)],
        hygienic_private_name(
            &["Lean", "Elab", "Syntax"],
            &["Lean", "Elab", "Command", "initFn"],
            2578068214,
            2,
        ),
    )
}

/// `src/Lean/Elab/SyntheticMVars.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
pub fn init_fn_trace_synthetic_m_vars_1767111920() -> Result<Obj, IoError> {
    register_trace_classes(
        &[("Elab.resume", false)],
        hygienic_private_name(
            &["Lean", "Elab", "SyntheticMVars"],
            &["Lean", "Elab", "Term", "initFn"],
            1767111920,
            2,
        ),
    )
}

/// `src/Lean/Elab/Term.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
pub fn init_fn_trace_term_2544510742() -> Result<Obj, IoError> {
    register_trace_classes(
        &[
            ("Elab.postpone", false),
            ("Elab.coe", false),
            ("Elab.debug", false),
            ("Elab.reuse", false),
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
pub fn init_fn_trace_term_3314678858() -> Result<Obj, IoError> {
    register_trace_classes(
        &[("Elab.implicitForall", false)],
        hygienic_private_name(
            &["Lean", "Elab", "Term"],
            &["Lean", "Elab", "initFn"],
            3314678858,
            2,
        ),
    )
}

/// `src/Lean/Elab/Term/TermElabM.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
pub fn init_fn_trace_term_elab_m_803622605() -> Result<Obj, IoError> {
    register_trace_classes(
        &[("Elab.letrec", false)],
        hygienic_private_name(
            &["Lean", "Elab", "Term", "TermElabM"],
            &["Lean", "Elab", "Term", "initFn"],
            803622605,
            2,
        ),
    )
}

/// `src/Lean/Elab/Util.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
pub fn init_fn_trace_util_2034298159() -> Result<Obj, IoError> {
    register_trace_classes(
        &[
            ("Elab", false),
            ("Elab.step", false),
            ("Elab.step.result", true),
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
fn register_tag_attribute(
    name: &str,
    descr: &str,
    validate: lean_obj::closure::Closure,
    r: &str,
) -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    let s = |v: &str| lean_obj::Shared::new(slean_data::data::options::name(v)).into_inner();
    lean_calls::lean::attributes::register_tag_attribute(
        s(name),
        lean_obj::Shared::new(lean_obj::LString::new(descr)).into_inner(),
        lean_obj::Shared::new(validate.into_obj()).into_inner(),
        s(r),
        0,
        AsyncMode::main_only(),
        false,
    )
    .map(lean_obj::Value::into_obj)
}

/// `src/Lean/Elab/App.lean`'s `builtin_initialize elabWithoutExpectedTypeAttr : TagAttribute ←
/// registerTagAttribute `elab_without_expected_type "…"`: its `initFn`.
pub fn init_fn_elab_without_expected_type_attr() -> Result<Obj, IoError> {
    register_tag_attribute(
        "elab_without_expected_type",
        "mark that applications of the given declaration should be elaborated without the expected type",
        elab_without_expected_type_validate(),
        "Lean.Elab.Term.elabWithoutExpectedTypeAttr",
    )
}

/// `elabWithoutExpectedTypeAttr`'s `validate := fun _ => pure ()`.
pub fn init_fn_elab_without_expected_type_attr_lam_0(_decl: &Obj, _ctx: &Obj, _s: &Obj) -> Obj {
    validate_unit()
}

/// `src/Lean/Elab/Term.lean`'s `@[builtin_doc] builtin_initialize incrementalAttr : TagAttribute ←
/// registerTagAttribute `incremental "…"`: its `initFn` (the builtin doc is its own registration).
pub fn init_fn_incremental_attr() -> Result<Obj, IoError> {
    register_tag_attribute(
        "incremental",
        "Marks an elaborator (tactic or command, currently) as supporting incremental elaboration. For unmarked elaborators, the corresponding snapshot bundle field in the elaboration context is unset so as to prevent accidental, incorrect reuse.",
        incremental_validate(),
        "Lean.Elab.incrementalAttr",
    )
}

/// `incrementalAttr`'s `validate := fun _ => pure ()`.
pub fn init_fn_incremental_attr_lam_0(_decl: &Obj, _ctx: &Obj, _s: &Obj) -> Obj {
    validate_unit()
}

/// `src/Lean/Elab/Term.lean`'s `builtin_initialize builtinIncrementalElabs : IO.Ref NameSet ←
/// IO.mkRef {}`: its `initFn`.
pub fn init_fn_builtin_incremental_elabs() -> Result<Obj, IoError> {
    name_set_ref()
}

/// `src/Lean/Elab/Term/TermElabM.lean`'s `builtin_initialize derivableRef : IO.Ref NameSet ←
/// IO.mkRef {}`: its `initFn`.
pub fn init_fn_derivable_ref() -> Result<Obj, IoError> {
    name_set_ref()
}

/// `IO.mkRef ({} : NameSet)`.
fn name_set_ref() -> Result<Obj, IoError> {
    let empty = lean_calls::lean::data::name_map::basic::NAME_SET_EMPTY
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
pub fn init_fn_deprecated_arg_ext() -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    use lean_types::containers::OptionApi as _;
    use lean_types::lean::env_extension::{
        SimplePersistentEnvExtensionDescr, SimplePersistentEnvExtensionDescrApi as _,
    };
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    let shared = |o: Obj| lean_obj::Shared::new(o).into_inner();
    let empty = Obj::boxed(1); // `{}`: `Std.TreeMap`'s leaf.
    let descr = SimplePersistentEnvExtensionDescr::<Obj, Obj>::mk(
        lean_obj::Shared::new(slean_core::rt::names::name(&[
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
    lean_calls::lean::env_extension::register_simple_persistent_env_extension(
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

/// `src/Lean/Elab/Term/TermElabM.lean`'s `builtin_initialize termElabAttribute : KeyedDeclsAttribute
/// TermElab ← mkTermElabAttribute decl_name%`: its `initFn` (`mkTermElabAttributeUnsafe`).
pub fn init_fn_term_elab_attribute() -> Result<Obj, IoError> {
    crate::term::term_elab_m::mk_term_elab_attribute_unsafe(
        lean_obj::Shared::new(slean_core::rt::names::name(&[
            "Lean",
            "Elab",
            "Term",
            "termElabAttribute",
        ]))
        .into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `src/Lean/Elab/Util.lean`'s `builtin_initialize macroAttribute : KeyedDeclsAttribute Macro ←
/// mkMacroAttribute decl_name%`: its `initFn` (`mkMacroAttributeUnsafe`).
pub fn init_fn_macro_attribute() -> Result<Obj, IoError> {
    crate::util::mk_macro_attribute_unsafe(
        lean_obj::Shared::new(slean_core::rt::names::name(&[
            "Lean",
            "Elab",
            "macroAttribute",
        ]))
        .into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `src/Lean/Elab/ComputedFields.lean`'s `builtin_initialize computedFieldAttr : TagAttribute ←
/// registerTagAttribute `computed_field "…" fun _ => …`: its `initFn`.
pub fn init_fn_computed_field_attr() -> Result<Obj, IoError> {
    register_tag_attribute(
        "computed_field",
        "Marks a function as a computed field of an inductive",
        computed_field_validate(),
        "Lean.Elab.ComputedFields.computedFieldAttr",
    )
}

/// `computedFieldAttr`'s `validate` (`initFn._lam_0`): ``unless (← getOptions).getBool
/// `elaboratingComputedFields do throwError "…"``.
pub fn init_fn_computed_field_attr_lam_0(
    m: &mut lean_types::monad::CoreM<'_>,
    _decl: &Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    use slean_core::rt::core_m::CoreOps as _;
    // `getOptions` at `CoreM`: `checkedOptions` (the original's panic inside a computation
    // recording its dependencies).
    let opts = slean_env::core_m_ops::checked_options(m.context());
    let on = slean_data::data::options::get_bool_q(
        &opts,
        &slean_core::rt::names::name(&["elaboratingComputedFields"]),
    )
    .unwrap_or(false);
    if !on {
        return slean_core::rt::monad_env::throw_error(
            m,
            slean_core::rt::message::of_str(
                "The `[computed_field]` attribute can only be used in the with-block of an inductive",
            ),
        );
    }
    Ok(Obj::boxed(0))
}

lean_obj::import! {
    pap fn computed_field_validate() -> lean_obj::closure::Closure = "l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2____boxed" / 4;
}
