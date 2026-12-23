//! Closed-term constants of Lean v4.37.0's `src/Lean/Linter/List.lean`,
//! `src/Lean/Linter/InternalModule.lean`, `src/Lean/Linter/Coe.lean`,
//! `src/Lean/Linter/UnusedVariables.lean` and `src/Lean/Linter/Omit.lean` (Copyright Microsoft
//! Corporation / Lean FRO, LLC, Apache 2.0), built from their definitions (spec 002 FR16) instead
//! of copied from the compiled originals' globals.

use lean_obj::{LArray, LString};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::prelude::*;
use slean_base::names::NameLit;

fn strings(xs: &[&str]) -> List<LString> {
    List::from_vec(xs.iter().map(|s| LString::new(s)).collect())
}

/// `List.allowedIndices`.
#[lean_obj::lean_export("Lean.Linter.List.allowedIndices", module = "Lean.Linter.List")]
pub fn allowed_indices() -> List<LString> {
    strings(&["i", "j", "k", "start", "stop", "step"])
}
/// `List.allowedWidths`.
#[lean_obj::lean_export("Lean.Linter.List.allowedWidths", module = "Lean.Linter.List")]
pub fn allowed_widths() -> List<LString> {
    strings(&["n", "m", "k", "l", "size"])
}
/// `List.allowedBitVecWidths`.
#[lean_obj::lean_export("Lean.Linter.List.allowedBitVecWidths", module = "Lean.Linter.List")]
pub fn allowed_bit_vec_widths() -> List<LString> {
    strings(&["w"])
}
/// `["ws", "xs", "ys", "zs", "as", "bs", "cs", "ds", "acc"]`: the closed term `allowedArrayNames`,
/// `allowedVectorNames` and the tail of `allowedListNames` share, one object as in Lean's
/// closed-term cache.
static SHARED_NAMES: lean_obj::LeanLazy<List<LString>> =
    lean_obj::LeanLazy::new(|| strings(&["ws", "xs", "ys", "zs", "as", "bs", "cs", "ds", "acc"]));

/// `List.allowedListNames`: `["l", "r", "s", "t", "tl"]` onto the shared names.
#[lean_obj::lean_export("Lean.Linter.List.allowedListNames", module = "Lean.Linter.List")]
pub fn allowed_list_names() -> List<LString> {
    ["l", "r", "s", "t", "tl"]
        .iter()
        .rev()
        .fold(SHARED_NAMES.get().clone(), |l, x| {
            List::cons(LString::new(x), l)
        })
}
/// `List.allowedArrayNames`.
#[lean_obj::lean_export("Lean.Linter.List.allowedArrayNames", module = "Lean.Linter.List")]
pub fn allowed_array_names() -> List<LString> {
    SHARED_NAMES.get().clone()
}
/// `List.allowedVectorNames`.
#[lean_obj::lean_export("Lean.Linter.List.allowedVectorNames", module = "Lean.Linter.List")]
pub fn allowed_vector_names() -> List<LString> {
    SHARED_NAMES.get().clone()
}

/// `InternalModule.internalNameComponents`: `#["Internal"]`.
#[lean_obj::lean_export(
    "Lean.Linter.InternalModule.internalNameComponents",
    module = "Lean.Linter.InternalModule"
)]
pub fn internal_name_components() -> LArray<LString> {
    LArray::from_vec(vec![LString::new("Internal")])
}
/// `InternalModule.internalModulePrefixes`.
#[lean_obj::lean_export(
    "Lean.Linter.InternalModule.internalModulePrefixes",
    module = "Lean.Linter.InternalModule"
)]
pub fn internal_module_prefixes() -> LArray<Name> {
    LArray::from_vec(
        [
            name!("Init.Omega"),
            name!("Init.Grind"),
            name!("Lean"),
            name!("Lake"),
            name!("IMLinterTest"),
        ]
        .map(crate::data::names::of)
        .to_vec(),
    )
}
/// `InternalModule.internalDeclNamespaces`: `#[`Lean, `Lake]`.
#[lean_obj::lean_export(
    "Lean.Linter.InternalModule.internalDeclNamespaces",
    module = "Lean.Linter.InternalModule"
)]
pub fn internal_decl_namespaces() -> LArray<Name> {
    LArray::from_vec(vec![lean_name!("Lean"), lean_name!("Lake")])
}

/// `Coe.coercionsBannedInCore`: `#[``optionCoe, ``instCoeSubarrayArray]`.
#[lean_obj::lean_export("Lean.Linter.Coe.coercionsBannedInCore", module = "Lean.Linter.Coe")]
pub fn coercions_banned_in_core() -> LArray<Name> {
    LArray::from_vec(vec![
        lean_name!("optionCoe"),
        lean_name!("instCoeSubarrayArray"),
    ])
}

// The linters whose `run` is one lambda (`def l : Linter where run := fun stx => …`): `run` is a
// native closure of the ported lambda (never a Rust closure), `name` the declaration's name
// (`decl_name%`).
lean_obj::import! {
    pap fn coe_linter_run() -> lean_obj::closure::Closure = "l_Lean_Linter_Coe_coeLinter___lam__0___boxed" / 4;
    pap fn missing_docs_run() -> lean_obj::closure::Closure =
        "l_Lean_Linter_MissingDocs_missingDocs___lam__0___boxed" / 4;
    pap fn unused_simp_args_run() -> lean_obj::closure::Closure =
        "l_Lean_Linter_unusedSimpArgs___lam__0___boxed" / 4;
    pap fn constructor_name_as_variable_run() -> lean_obj::closure::Closure =
        "l_Lean_Linter_constructorNameAsVariable___lam__0___boxed" / 4;
    pap fn suspicious_unexpander_patterns_run() -> lean_obj::closure::Closure =
        "l_Lean_Linter_suspiciousUnexpanderPatterns___lam__0___boxed" / 4;
}

fn linter(
    run: lean_obj::closure::Closure,
    decl: NameLit,
) -> lean_types::lean::elab::command::Linter {
    use lean_types::lean::elab::command::{Linter, LinterApi};
    Linter::mk(lean_obj::Value::into_obj(run), crate::data::names::of(decl))
}

/// `Coe.coeLinter`.
#[lean_obj::lean_export("Lean.Linter.Coe.coeLinter", module = "Lean.Linter.Coe")]
pub fn coe_linter() -> lean_types::lean::elab::command::Linter {
    linter(coe_linter_run(), name!("Lean.Linter.Coe.coeLinter"))
}
/// `MissingDocs.missingDocs`.
#[lean_obj::lean_export(
    "Lean.Linter.MissingDocs.missingDocs",
    module = "Lean.Linter.MissingDocs"
)]
pub fn missing_docs() -> lean_types::lean::elab::command::Linter {
    linter(
        missing_docs_run(),
        name!("Lean.Linter.MissingDocs.missingDocs"),
    )
}
/// `unusedSimpArgs`.
#[lean_obj::lean_export("Lean.Linter.unusedSimpArgs", module = "Lean.Linter.UnusedSimpArgs")]
pub fn unused_simp_args() -> lean_types::lean::elab::command::Linter {
    linter(unused_simp_args_run(), name!("Lean.Linter.unusedSimpArgs"))
}
/// `constructorNameAsVariable`.
#[lean_obj::lean_export(
    "Lean.Linter.constructorNameAsVariable",
    module = "Lean.Linter.ConstructorAsVariable"
)]
pub fn constructor_name_as_variable() -> lean_types::lean::elab::command::Linter {
    linter(
        constructor_name_as_variable_run(),
        name!("Lean.Linter.constructorNameAsVariable"),
    )
}
/// `suspiciousUnexpanderPatterns`.
#[lean_obj::lean_export(
    "Lean.Linter.suspiciousUnexpanderPatterns",
    module = "Lean.Linter.Builtin"
)]
pub fn suspicious_unexpander_patterns() -> lean_types::lean::elab::command::Linter {
    linter(
        suspicious_unexpander_patterns_run(),
        name!("Lean.Linter.suspiciousUnexpanderPatterns"),
    )
}

// The linters whose `run` is `withSetOptionIn fun stx => …`: `run` is `withSetOptionIn` applied
// to a native closure of the ported lambda (its first, erased argument passed as `box(0)`).

lean_obj::import! {
    pap fn with_set_option_in_pap(erased: lean_obj::Obj, cmd: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l_Lean_withSetOptionIn___boxed" / 6;
}

lean_obj::import! {
    pap fn check_univs_lam() -> lean_obj::closure::Closure =
        "l_Lean_Linter_CheckUnivs_checkUnivsLinter___lam__0___boxed" / 4;
    pap fn def_prop_lam() -> lean_obj::closure::Closure =
        "l_Lean_Linter_DefProp_defPropLinter___lam__0___boxed" / 4;
    pap fn index_linter_lam() -> lean_obj::closure::Closure = "l_Lean_Linter_List_indexLinter___lam__0___boxed" / 4;
    pap fn list_variables_linter_lam() -> lean_obj::closure::Closure =
        "l_Lean_Linter_List_listVariablesLinter___lam__0___boxed" / 4;
    pap fn unreachable_tactic_lam(inst: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l_Lean_Linter_Extra_UnreachableTactic_unreachableTacticLinter___lam__0___boxed" / 5;
}

// spec 036 FR4: `Lean.Linter.InternalModule` was added in v4.34.

lean_obj::import! {
    pap fn internal_module_linter_lam() -> lean_obj::closure::Closure =
        "l_Lean_Linter_InternalModule_internalModuleLinter___lam__0___boxed" / 4;
}

fn with_set_option_in(cmd: lean_obj::closure::Closure) -> lean_obj::closure::Closure {
    with_set_option_in_pap(lean_obj::Obj::boxed(0), lean_obj::Value::into_obj(cmd))
}

/// `CheckUnivs.checkUnivsLinter`.
#[lean_obj::lean_export(
    "Lean.Linter.CheckUnivs.checkUnivsLinter",
    module = "Lean.Linter.CheckUnivs"
)]
pub fn check_univs_linter() -> lean_types::lean::elab::command::Linter {
    linter(
        with_set_option_in(check_univs_lam()),
        name!("Lean.Linter.CheckUnivs.checkUnivsLinter"),
    )
}
/// `DefProp.defPropLinter`.
#[lean_obj::lean_export("Lean.Linter.DefProp.defPropLinter", module = "Lean.Linter.DefProp")]
pub fn def_prop_linter() -> lean_types::lean::elab::command::Linter {
    linter(
        with_set_option_in(def_prop_lam()),
        name!("Lean.Linter.DefProp.defPropLinter"),
    )
}
/// `List.indexLinter`.
#[lean_obj::lean_export("Lean.Linter.List.indexLinter", module = "Lean.Linter.List")]
pub fn index_linter() -> lean_types::lean::elab::command::Linter {
    linter(
        with_set_option_in(index_linter_lam()),
        name!("Lean.Linter.List.indexLinter"),
    )
}
/// `List.listVariablesLinter`.
#[lean_obj::lean_export("Lean.Linter.List.listVariablesLinter", module = "Lean.Linter.List")]
pub fn list_variables_linter() -> lean_types::lean::elab::command::Linter {
    linter(
        with_set_option_in(list_variables_linter_lam()),
        name!("Lean.Linter.List.listVariablesLinter"),
    )
}

/// `InternalModule.internalModuleLinter`.
#[lean_obj::lean_export(
    "Lean.Linter.InternalModule.internalModuleLinter",
    module = "Lean.Linter.InternalModule"
)]
pub fn internal_module_linter() -> lean_types::lean::elab::command::Linter {
    linter(
        with_set_option_in(internal_module_linter_lam()),
        name!("Lean.Linter.InternalModule.internalModuleLinter"),
    )
}

lean_obj::import! {
    pap fn dup_namespace_lam_0() -> lean_obj::closure::Closure =
        "l_Lean_Linter_Extra_DupNamespaceLinter_dupNamespace___lam__0___boxed" / 1;
    pap fn dup_namespace_lam_1(is_export: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l_Lean_Linter_Extra_DupNamespaceLinter_dupNamespace___lam__1___boxed" / 5;
}

/// `Extra.DupNamespaceLinter.dupNamespace`: `withSetOptionIn` of the run body over its syntax
/// predicate (`_lam_1 _lam_0`).
#[lean_obj::lean_export(
    "Lean.Linter.Extra.DupNamespaceLinter.dupNamespace",
    module = "Lean.Linter.Extra.DupNamespace"
)]
pub fn dup_namespace_linter() -> lean_types::lean::elab::command::Linter {
    linter(
        with_set_option_in(dup_namespace_lam_1(lean_obj::Value::into_obj(
            dup_namespace_lam_0(),
        ))),
        name!("Lean.Linter.Extra.DupNamespaceLinter.dupNamespace"),
    )
}

lean_obj::import! {
    pap fn unnecessary_seq_focus_lam() -> lean_obj::closure::Closure =
        "l_Lean_Linter_Extra_UnnecessarySeqFocus_unnecessarySeqFocusLinter___lam__1___boxed" / 4;
}

/// `Extra.UnnecessarySeqFocus.unnecessarySeqFocusLinter`.
#[lean_obj::lean_export(
    "Lean.Linter.Extra.UnnecessarySeqFocus.unnecessarySeqFocusLinter",
    module = "Lean.Linter.Extra.UnnecessarySeqFocus"
)]
pub fn unnecessary_seq_focus_linter() -> lean_types::lean::elab::command::Linter {
    linter(
        with_set_option_in(unnecessary_seq_focus_lam()),
        name!("Lean.Linter.Extra.UnnecessarySeqFocus.unnecessarySeqFocusLinter"),
    )
}

lean_obj::import! {
    pap fn unused_decidable_in_type_lam() -> lean_obj::closure::Closure =
        "l_Lean_Linter_Extra_UnusedDecidableInType_unusedDecidableInTypeLinter___lam__0___boxed" / 4;
}

lean_obj::import! {
    pap fn global_attribute_in_lam() -> lean_obj::closure::Closure =
        "l___private_Lean_Linter_GlobalAttributeIn_0__Lean_Linter_globalAttributeIn___lam__0___boxed" / 4;
}

/// `globalAttributeIn` (private, src/Lean/Linter/GlobalAttributeIn.lean): `run := withSetOptionIn
/// _lam_0`, named by its private name (`name := decl_name%`).
#[lean_obj::lean_export(
    "_private.Lean.Linter.GlobalAttributeIn.0.Lean.Linter.globalAttributeIn",
    module = "Lean.Linter.GlobalAttributeIn"
)]
pub fn global_attribute_in_linter() -> lean_types::lean::elab::command::Linter {
    use lean_types::lean::elab::command::{Linter, LinterApi};
    let mut n = Name::str(Name::anonymous(), LString::new("_private"));
    for p in ["Lean", "Linter", "GlobalAttributeIn"] {
        n = Name::str(n, LString::new(p));
    }
    n = Name::num(n, lean_obj::Nat::small(0));
    for p in ["Lean", "Linter", "globalAttributeIn"] {
        n = Name::str(n, LString::new(p));
    }
    Linter::mk(
        lean_obj::Value::into_obj(with_set_option_in(global_attribute_in_lam())),
        n,
    )
}

/// `Extra.UnusedDecidableInType.unusedDecidableInTypeLinter`.
#[lean_obj::lean_export(
    "Lean.Linter.Extra.UnusedDecidableInType.unusedDecidableInTypeLinter",
    module = "Lean.Linter.Extra.UnusedDecidableInType"
)]
pub fn unused_decidable_in_type_linter() -> lean_types::lean::elab::command::Linter {
    linter(
        with_set_option_in(unused_decidable_in_type_lam()),
        name!("Lean.Linter.Extra.UnusedDecidableInType.unusedDecidableInTypeLinter"),
    )
}

// The unused-variables and `omit` linters: `run` is a closure of the ported lambda over the
// argument compiled code fixes (the linter-sets state's default, `omit`'s syntax predicate).
lean_obj::import! {
    pap fn unused_variables_run(inst: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l_Lean_Linter_UnusedVariables_unusedVariables___lam__0___boxed" / 5;
    pap fn omit_pred() -> lean_obj::closure::Closure = "l_Lean_Linter_omit___lam__0___boxed" / 1;
    pap fn omit_run(pred: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Linter_omit___lam__1___boxed" / 5;
}

lean_obj::global! {
    /// `Lean.Linter.instInhabitedLinterSetsState.default`.
    pub static INST_INHABITED_LINTER_SETS_STATE_DEFAULT: lean_obj::Obj =
        "l_Lean_Linter_instInhabitedLinterSetsState_default";
}

/// `UnusedVariables.unusedVariables`.
#[lean_obj::lean_export(
    "Lean.Linter.UnusedVariables.unusedVariables",
    module = "Lean.Linter.UnusedVariables"
)]
pub fn unused_variables() -> lean_types::lean::elab::command::Linter {
    linter(
        unused_variables_run(INST_INHABITED_LINTER_SETS_STATE_DEFAULT.get().clone()),
        name!("Lean.Linter.UnusedVariables.unusedVariables"),
    )
}
/// `«omit»`.
#[lean_obj::lean_export("Lean.Linter.omit", module = "Lean.Linter.Omit")]
pub fn omit() -> lean_types::lean::elab::command::Linter {
    linter(
        omit_run(lean_obj::Value::into_obj(omit_pred())),
        name!("Lean.Linter.omit"),
    )
}

/// `Extra.UnreachableTactic.unreachableTacticLinter`: `withSetOptionIn` over its `run`, which
/// closes over the parser extension's `instInhabitedState.default` (for `getState`).
#[lean_obj::lean_export(
    "Lean.Linter.Extra.UnreachableTactic.unreachableTacticLinter",
    module = "Lean.Linter.Extra.UnreachableTactic"
)]
pub fn unreachable_tactic_linter() -> lean_types::lean::elab::command::Linter {
    let inst = crate::lean_globals::lean::parser::extension::INST_INHABITED_STATE_DEFAULT
        .get()
        .clone();
    linter(
        with_set_option_in(unreachable_tactic_lam(lean_obj::Value::into_obj(inst))),
        name!("Lean.Linter.Extra.UnreachableTactic.unreachableTacticLinter"),
    )
}
