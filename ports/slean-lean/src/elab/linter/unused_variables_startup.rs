//! Startup code of `Lean.Linter.UnusedVariables` (`src/Lean/Linter/UnusedVariables.lean`): the
//! builtin `IgnoreFunction`s its `builtin_initialize addBuiltinUnusedVariablesIgnoreFn (fun _
//! stack opts => …)` blocks register, each lambda an exported entry (spec 002 FR26) and each
//! `initFn` its registration. Ported by kernel perf (the all-Rust finish line's init steps).

use crate::core::rt::names::name;
use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Value as _};
use lean_types::init::prelude::{Name, NameApi as _, Syntax};
use lean_types::lean::environment::PersistentEnvExtensionDescrCoreApi as _;
use lean_types::lean::environment::WriteLogApi as _;
use lean_types::lean::linter::init::LinterOptions;
use lean_types::{List, Prod, ProdApi as _};

type IoResult<T> = Result<T, lean_types::init::system::io_error::Error>;

/// `stx.isOfKind k`.
fn kind_is(stx: &Syntax, k: &[&str]) -> bool {
    slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), &name(k))
}

/// The syntax stack's entries, innermost first (`Syntax.Stack := List (Syntax × Nat)`).
fn entries(stack: &Obj) -> Vec<(Syntax, Nat)> {
    use lean_types::containers::ListApi as _;
    List::<Obj>::cast_ref(stack)
        .iter()
        .map(|e| {
            let p = Prod::<Syntax, Nat>::cast_ref(e);
            (p.fst().clone(), p.snd().clone())
        })
        .collect()
}

/// `stack.matches pattern` (`Syntax.Stack.matches`): at least as long as the pattern, and each
/// entry of the kind its pattern element names (`none` matches any).
fn matches(stack: &[(Syntax, Nat)], pattern: &[Option<&[&str]>]) -> bool {
    stack.len() >= pattern.len()
        && stack
            .iter()
            .zip(pattern)
            .all(|((s, _), p)| p.is_none_or(|k| kind_is(s, k)))
}

/// `stack[i]? |>.any fun (stx, _) => kinds.any stx.isOfKind`.
fn at_is_any(stack: &[(Syntax, Nat)], i: usize, kinds: &[&[&str]]) -> bool {
    stack
        .get(i)
        .is_some_and(|(s, _)| kinds.iter().any(|k| kind_is(s, k)))
}

fn fun_args(opts: &Obj) -> bool {
    crate::elab::linter::unused_variables::get_linter_unused_variables_fun_args(
        LinterOptions::cast_ref(opts),
    )
}

const NULL: Option<&[&str]> = Some(&["null"]);
const OPT_DECL_SIG: &[&str] = &["Lean", "Parser", "Command", "optDeclSig"];
const DECL_SIG: &[&str] = &["Lean", "Parser", "Command", "declSig"];

/// `variable (unused : Nat)`: `stack.matches [`null, none, `null, ``Command.variable]`.
#[lean_obj::lean_export(
    "_private.Lean.Linter.UnusedVariables.0.Lean.Linter.initFn._lam_0._@.Lean.Linter.UnusedVariables.3567963054._hygCtx._hyg.2",
    boxed
)]
pub fn ignore_variable(_decl: &Obj, stack: Obj, _opts: &Obj) -> u8 {
    let s = entries(&stack);
    u8::from(matches(
        &s,
        &[
            NULL,
            None,
            NULL,
            Some(&["Lean", "Parser", "Command", "variable"]),
        ],
    ))
}

/// `structure Foo (unused : Nat)`, `inductive Foo (unused : Foo)`.
#[lean_obj::lean_export(
    "_private.Lean.Linter.UnusedVariables.0.Lean.Linter.initFn._lam_0._@.Lean.Linter.UnusedVariables.1718240125._hygCtx._hyg.2",
    boxed
)]
pub fn ignore_structure_inductive_binder(_decl: &Obj, stack: Obj, _opts: &Obj) -> u8 {
    let s = entries(&stack);
    u8::from(
        matches(&s, &[NULL, None, NULL, Some(OPT_DECL_SIG), None])
            && at_is_any(
                &s,
                4,
                &[
                    &["Lean", "Parser", "Command", "structure"],
                    &["Lean", "Parser", "Command", "inductive"],
                ],
            ),
    )
}

/// `structure Foo where foo (unused : Nat) : Nat`, `inductive Foo where | mk (unused : Nat) :
/// Foo`.
#[lean_obj::lean_export(
    "_private.Lean.Linter.UnusedVariables.0.Lean.Linter.initFn._lam_0._@.Lean.Linter.UnusedVariables.4137261419._hygCtx._hyg.2",
    boxed
)]
pub fn ignore_ctor_field_binder(_decl: &Obj, stack: Obj, _opts: &Obj) -> u8 {
    let s = entries(&stack);
    u8::from(
        matches(&s, &[NULL, None, NULL, Some(OPT_DECL_SIG), None])
            && at_is_any(
                &s,
                4,
                &[
                    &["Lean", "Parser", "Command", "ctor"],
                    &["Lean", "Parser", "Command", "structSimpleBinder"],
                ],
            ),
    )
}

/// `opaque foo (unused : Nat) : Nat`, `axiom foo (unused : Nat) : Nat`.
#[lean_obj::lean_export(
    "_private.Lean.Linter.UnusedVariables.0.Lean.Linter.initFn._lam_0._@.Lean.Linter.UnusedVariables.1582690914._hygCtx._hyg.2",
    boxed
)]
pub fn ignore_opaque_axiom_binder(_decl: &Obj, stack: Obj, _opts: &Obj) -> u8 {
    let s = entries(&stack);
    u8::from(
        matches(&s, &[NULL, None, NULL, Some(DECL_SIG), None])
            && at_is_any(
                &s,
                4,
                &[
                    &["Lean", "Parser", "Command", "opaque"],
                    &["Lean", "Parser", "Command", "axiom"],
                ],
            ),
    )
}

/// Dependent arrow, `def foo : (unused : Nat) → Nat := id`.
#[lean_obj::lean_export(
    "_private.Lean.Linter.UnusedVariables.0.Lean.Linter.initFn._lam_0._@.Lean.Linter.UnusedVariables.2270162977._hygCtx._hyg.2",
    boxed
)]
pub fn ignore_dep_arrow(_decl: &Obj, stack: Obj, _opts: &Obj) -> u8 {
    let s = entries(&stack);
    u8::from(matches(
        &s,
        &[
            NULL,
            Some(&["Lean", "Parser", "Term", "explicitBinder"]),
            Some(&["Lean", "Parser", "Term", "depArrow"]),
        ],
    ))
}

/// A function argument in a let declaration, `def foo := let x (unused : Nat) := 1; x` (when
/// `linter.unusedVariables.funArgs` is false).
#[lean_obj::lean_export(
    "_private.Lean.Linter.UnusedVariables.0.Lean.Linter.initFn._lam_0._@.Lean.Linter.UnusedVariables.2349931167._hygCtx._hyg.2",
    boxed
)]
pub fn ignore_let_fun_arg(_decl: &Obj, stack: Obj, opts: &Obj) -> u8 {
    if fun_args(opts) {
        return 0;
    }
    let s = entries(&stack);
    u8::from(
        matches(
            &s,
            &[
                NULL,
                None,
                NULL,
                Some(&["Lean", "Parser", "Term", "letIdDecl"]),
                None,
            ],
        ) && s.get(3).is_some_and(|(_, pos)| pos == &Nat::small(1))
            && s.get(5).is_some_and(|(stx, _)| {
                !kind_is(stx, &["Lean", "Parser", "Term", "structInstField"])
            }),
    )
}

/// A function argument in a declaration signature, `def foo (unused : Nat) := 1` (when
/// `linter.unusedVariables.funArgs` is false).
#[lean_obj::lean_export(
    "_private.Lean.Linter.UnusedVariables.0.Lean.Linter.initFn._lam_0._@.Lean.Linter.UnusedVariables.3301546665._hygCtx._hyg.2",
    boxed
)]
pub fn ignore_decl_sig_fun_arg(_decl: &Obj, stack: Obj, opts: &Obj) -> u8 {
    if fun_args(opts) {
        return 0;
    }
    let s = entries(&stack);
    u8::from(
        matches(&s, &[NULL, None, NULL, None])
            && s.get(3).is_some_and(|(stx, pos)| {
                pos == &Nat::small(0) && [OPT_DECL_SIG, DECL_SIG].iter().any(|k| kind_is(stx, k))
            }),
    )
}

/// A function argument in a function definition, `def foo := fun (unused : Nat) => 1` (when
/// `linter.unusedVariables.funArgs` is false).
#[lean_obj::lean_export(
    "_private.Lean.Linter.UnusedVariables.0.Lean.Linter.initFn._lam_0._@.Lean.Linter.UnusedVariables.625197502._hygCtx._hyg.2",
    boxed
)]
pub fn ignore_fun_binder(_decl: &Obj, stack: Obj, opts: &Obj) -> u8 {
    if fun_args(opts) {
        return 0;
    }
    let s = entries(&stack);
    let basic_fun: &[&str] = &["Lean", "Parser", "Term", "basicFun"];
    u8::from(
        matches(&s, &[NULL, Some(basic_fun)])
            || matches(
                &s,
                &[
                    Some(&["Lean", "Parser", "Term", "typeAscription"]),
                    NULL,
                    Some(basic_fun),
                ],
            ),
    )
}

/// A pattern variable, `def foo := match 0 with | unused => 1` (when
/// `linter.unusedVariables.patternVars` is false).
#[lean_obj::lean_export(
    "_private.Lean.Linter.UnusedVariables.0.Lean.Linter.initFn._lam_0._@.Lean.Linter.UnusedVariables.727354328._hygCtx._hyg.2",
    boxed
)]
pub fn ignore_pattern_var(_decl: &Obj, stack: Obj, opts: &Obj) -> u8 {
    if crate::elab::linter::unused_variables::get_linter_unused_variables_pattern_vars(
        LinterOptions::cast_ref(opts),
    ) {
        return 0;
    }
    let s = entries(&stack);
    u8::from(s.iter().any(|(stx, pos)| {
        (kind_is(stx, &["Lean", "Parser", "Term", "matchAlt"]) && pos == &Nat::small(1))
            || (kind_is(stx, &["Lean", "Parser", "Tactic", "inductionAltLHS"])
                && pos == &Nat::small(2))
    }))
}

fn arg(stx: &Syntax, i: usize) -> Syntax {
    slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::small(i))
}

fn matches_null(stx: &Syntax, n: usize) -> bool {
    slean_init::core_data::init::prelude::syntax_matches_null(stx.clone(), &Nat::small(n))
}

/// `Syntax.isNone`: `missing`, or a null node without arguments.
fn is_none(stx: &Syntax) -> bool {
    use lean_types::init::prelude::SyntaxView;
    match stx.view() {
        SyntaxView::Node { kind, args, .. } => *kind == name(&["null"]) && args.is_empty(),
        SyntaxView::Missing => true,
        _ => false,
    }
}

/// An optional part `$[k]?` of a quotation pattern: absent, or a one-element null node holding
/// a node of kind `k` (any node when `k` is `None`).
fn optional(stx: &Syntax, k: Option<&[&str]>) -> bool {
    is_none(stx) || (matches_null(stx, 1) && k.is_none_or(|k| kind_is(&arg(stx, 0), k)))
}

/// `match mods with | `(declModifiersT| $[$_:docComment]? @[$[$attrs:attr],*] $[$vis]?
/// $[protected]? $[noncomputable]?) => attrs.any (fun attr => attr.raw.isOfKind
/// ``Parser.Attr.extern || attr matches `(attr| implemented_by $_)) | _ => false`, as the
/// quotation compiles: the attributes present, every instance without an attribute kind, no
/// `unsafe` and no `partial`/`nonrec`.
fn foreign_attrs(mods: &Syntax) -> bool {
    let cmd = |k: &'static str| -> [&'static str; 4] { ["Lean", "Parser", "Command", k] };
    if !kind_is(mods, &cmd("declModifiers")) || !optional(&arg(mods, 0), Some(&cmd("docComment"))) {
        return false;
    }
    let attrs_opt = arg(mods, 1);
    if !matches_null(&attrs_opt, 1) {
        return false;
    }
    let attributes = arg(&attrs_opt, 0);
    if !kind_is(&attributes, &["Lean", "Parser", "Term", "attributes"]) {
        return false;
    }
    // `$[$attrs:attr],*`: the separated list's elements, each an `attrInstance` with an empty
    // `attrKind`, their attributes collected.
    let elems = slean_init::core_data::init::prelude::syntax_get_args(&arg(&attributes, 1));
    let mut attrs = Vec::new();
    for inst in elems.iter().step_by(2) {
        if !kind_is(inst, &["Lean", "Parser", "Term", "attrInstance"]) {
            return false;
        }
        let kind = arg(inst, 0);
        if !kind_is(&kind, &["Lean", "Parser", "Term", "attrKind"])
            || !matches_null(&arg(&kind, 0), 0)
        {
            return false;
        }
        attrs.push(arg(inst, 1));
    }
    if !optional(&arg(mods, 2), None)
        || !optional(&arg(mods, 3), Some(&cmd("protected")))
        || !optional(&arg(mods, 4), Some(&cmd("noncomputable")))
        || !matches_null(&arg(mods, 5), 0)
        || !matches_null(&arg(mods, 6), 0)
    {
        return false;
    }
    let implemented_by = name(&["implemented_by"]);
    attrs.iter().any(|a| {
        kind_is(a, &["Lean", "Parser", "Attr", "extern"])
            || (kind_is(a, &["Lean", "Parser", "Attr", "simple"])
                && slean_init::core_data::init::prelude::syntax_matches_ident(
                    &arg(a, 0),
                    &implemented_by,
                )
                && matches_null(&arg(a, 1), 1))
    })
}

/// A definition with a foreign implementation, `@[extern "bla"] def foo (unused : Nat) : Nat :=
/// …` or `@[implemented_by bla] def foo (unused : Nat) : Nat := …`.
#[lean_obj::lean_export(
    "_private.Lean.Linter.UnusedVariables.0.Lean.Linter.initFn._lam_0._@.Lean.Linter.UnusedVariables.1110682914._hygCtx._hyg.2",
    boxed
)]
pub fn ignore_foreign_def_binder(_decl: &Obj, stack: Obj, _opts: &Obj) -> u8 {
    let s = entries(&stack);
    u8::from(
        matches(
            &s,
            &[
                NULL,
                None,
                NULL,
                None,
                None,
                Some(&["Lean", "Parser", "Command", "declaration"]),
            ],
        ) && at_is_any(&s, 3, &[OPT_DECL_SIG, DECL_SIG])
            && s.get(5).is_some_and(|(stx, _)| foreign_attrs(&arg(stx, 0))),
    )
}

lean_obj::import! {
    pap fn variable_pap() -> Closure = "l___private_Lean_Linter_UnusedVariables_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_UnusedVariables_3567963054____hygCtx___hyg_2____boxed" / 3;
    pap fn structure_inductive_pap() -> Closure = "l___private_Lean_Linter_UnusedVariables_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_UnusedVariables_1718240125____hygCtx___hyg_2____boxed" / 3;
    pap fn ctor_field_pap() -> Closure = "l___private_Lean_Linter_UnusedVariables_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_UnusedVariables_4137261419____hygCtx___hyg_2____boxed" / 3;
    pap fn opaque_axiom_pap() -> Closure = "l___private_Lean_Linter_UnusedVariables_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_UnusedVariables_1582690914____hygCtx___hyg_2____boxed" / 3;
    pap fn dep_arrow_pap() -> Closure = "l___private_Lean_Linter_UnusedVariables_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_UnusedVariables_2270162977____hygCtx___hyg_2____boxed" / 3;
    pap fn let_fun_arg_pap() -> Closure = "l___private_Lean_Linter_UnusedVariables_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_UnusedVariables_2349931167____hygCtx___hyg_2____boxed" / 3;
    pap fn decl_sig_fun_arg_pap() -> Closure = "l___private_Lean_Linter_UnusedVariables_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_UnusedVariables_3301546665____hygCtx___hyg_2____boxed" / 3;
    pap fn fun_binder_pap() -> Closure = "l___private_Lean_Linter_UnusedVariables_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_UnusedVariables_625197502____hygCtx___hyg_2____boxed" / 3;
    pap fn pattern_var_pap() -> Closure = "l___private_Lean_Linter_UnusedVariables_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_UnusedVariables_727354328____hygCtx___hyg_2____boxed" / 3;
    pap fn foreign_def_pap() -> Closure = "l___private_Lean_Linter_UnusedVariables_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_UnusedVariables_1110682914____hygCtx___hyg_2____boxed" / 3;
}

/// `addBuiltinUnusedVariablesIgnoreFn h`.
fn add(h: Closure) -> IoResult<()> {
    crate::elab::linter::unused_variables::add_builtin_unused_variables_ignore_fn(h.into_obj())
}

/// The `initFn`s: `builtin_initialize addBuiltinUnusedVariablesIgnoreFn (…)`, in the source's order.
#[lean_obj::lean_export(
    "_private.Lean.Linter.UnusedVariables.0.Lean.Linter.initFn._@.Lean.Linter.UnusedVariables.3567963054._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_ignore_variable() -> IoResult<()> {
    add(variable_pap())
}
#[lean_obj::lean_export(
    "_private.Lean.Linter.UnusedVariables.0.Lean.Linter.initFn._@.Lean.Linter.UnusedVariables.1718240125._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_ignore_structure_inductive_binder() -> IoResult<()> {
    add(structure_inductive_pap())
}
#[lean_obj::lean_export(
    "_private.Lean.Linter.UnusedVariables.0.Lean.Linter.initFn._@.Lean.Linter.UnusedVariables.4137261419._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_ignore_ctor_field_binder() -> IoResult<()> {
    add(ctor_field_pap())
}
#[lean_obj::lean_export(
    "_private.Lean.Linter.UnusedVariables.0.Lean.Linter.initFn._@.Lean.Linter.UnusedVariables.1582690914._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_ignore_opaque_axiom_binder() -> IoResult<()> {
    add(opaque_axiom_pap())
}
#[lean_obj::lean_export(
    "_private.Lean.Linter.UnusedVariables.0.Lean.Linter.initFn._@.Lean.Linter.UnusedVariables.2270162977._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_ignore_dep_arrow() -> IoResult<()> {
    add(dep_arrow_pap())
}
#[lean_obj::lean_export(
    "_private.Lean.Linter.UnusedVariables.0.Lean.Linter.initFn._@.Lean.Linter.UnusedVariables.2349931167._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_ignore_let_fun_arg() -> IoResult<()> {
    add(let_fun_arg_pap())
}
#[lean_obj::lean_export(
    "_private.Lean.Linter.UnusedVariables.0.Lean.Linter.initFn._@.Lean.Linter.UnusedVariables.3301546665._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_ignore_decl_sig_fun_arg() -> IoResult<()> {
    add(decl_sig_fun_arg_pap())
}
#[lean_obj::lean_export(
    "_private.Lean.Linter.UnusedVariables.0.Lean.Linter.initFn._@.Lean.Linter.UnusedVariables.625197502._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_ignore_fun_binder() -> IoResult<()> {
    add(fun_binder_pap())
}
#[lean_obj::lean_export(
    "_private.Lean.Linter.UnusedVariables.0.Lean.Linter.initFn._@.Lean.Linter.UnusedVariables.727354328._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_ignore_pattern_var() -> IoResult<()> {
    add(pattern_var_pap())
}
#[lean_obj::lean_export(
    "_private.Lean.Linter.UnusedVariables.0.Lean.Linter.initFn._@.Lean.Linter.UnusedVariables.1110682914._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_ignore_foreign_def_binder() -> IoResult<()> {
    add(foreign_def_pap())
}

// ----- `unusedVariablesIgnoreFnsExt` -----

crate::static_name! {
    IGNORE_FNS_EXT = "Lean.Linter.unusedVariablesIgnoreFnsExt";
}

lean_obj::import! {
    /// The extension's `exportEntriesFn` (`initFn._lam_0`).
    pap fn ext_export_entries_fn() -> Closure = "l___private_Lean_Linter_UnusedVariables_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_UnusedVariables_217797861____hygCtx___hyg_2_" / 1;
    /// Its `statsFn` (`initFn._lam_1`).
    pap fn ext_stats_fn() -> Closure = "l___private_Lean_Linter_UnusedVariables_0__Lean_Linter_initFn___lam__1_00___x40_Lean_Linter_UnusedVariables_217797861____hygCtx___hyg_2_" / 1;
    /// Its `exportEntriesFnEx` (`initFn._lam_2`).
    pap fn ext_export_entries_fn_ex() -> Closure = "l___private_Lean_Linter_UnusedVariables_0__Lean_Linter_initFn___lam__2_00___x40_Lean_Linter_UnusedVariables_217797861____hygCtx___hyg_2____boxed" / 2;
    /// Its `addEntryFn` (`initFn._lam_3`).
    pap fn ext_add_entry_fn() -> Closure = "l___private_Lean_Linter_UnusedVariables_0__Lean_Linter_initFn___lam__3_00___x40_Lean_Linter_UnusedVariables_217797861____hygCtx___hyg_2_" / 2;
    /// Its `mkInitial` (`initFn._lam_4`, over the builtin ref).
    pap fn ext_mk_initial(builtin_ref: Obj) -> Closure = "l___private_Lean_Linter_UnusedVariables_0__Lean_Linter_initFn___lam__4_00___x40_Lean_Linter_UnusedVariables_217797861____hygCtx___hyg_2____boxed" / 2;
    /// Its `addImportedFn` (`initFn._lam_5`, over the builtin ref).
    pap fn ext_add_imported_fn(builtin_ref: Obj) -> Closure = "l___private_Lean_Linter_UnusedVariables_0__Lean_Linter_initFn___lam__5_00___x40_Lean_Linter_UnusedVariables_217797861____hygCtx___hyg_2____boxed" / 4;
}

/// `s.1.reverse.toArray`: the local entries' names in their registration order.
fn local_names(s: &Obj) -> lean_obj::LArray<Obj> {
    use lean_types::containers::ListApi as _;
    let names: Vec<Obj> = List::<Obj>::cast_ref(Prod::<Obj, Obj>::cast_ref(s).fst())
        .iter()
        .cloned()
        .collect();
    lean_obj::LArray::from_iter(names.into_iter().rev())
}

/// The builtin ignore functions: `builtinUnusedVariablesIgnoreFnsRef.get`.
fn builtin_ignore_fns(builtin_ref: &Obj) -> Obj {
    lean_obj::monad::LeanRef::<Obj>::new(builtin_ref.clone())
        .expect("builtinUnusedVariablesIgnoreFnsRef: an IO.Ref")
        .get()
}

/// `builtin_initialize unusedVariablesIgnoreFnsExt : PersistentEnvExtension Name (Name ×
/// IgnoreFunction) (List Name × Array IgnoreFunction) ← registerPersistentEnvExtension {…}`: its
/// `initFn` (`name := decl_name%`, `asyncMode := .mainOnly`, no replay).
#[lean_obj::lean_export(
    "_private.Lean.Linter.UnusedVariables.0.Lean.Linter.initFn._@.Lean.Linter.UnusedVariables.217797861._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_ignore_fns_ext() -> IoResult<Obj> {
    use lean_types::containers::ListApi as _;
    use lean_types::containers::OptionApi as _;
    use lean_types::lean::environment::{
        AsyncMode, AsyncModeApi as _, PersistentEnvExtensionDescr,
        PersistentEnvExtensionDescrApi as _,
    };
    let builtin_ref = crate::elab::linter::unused_variables::BUILTIN_IGNORE_FNS_REF
        .get()
        .clone();
    let core = lean_types::lean::environment::PersistentEnvExtensionDescrCore::<Obj, Obj, Obj>::mk(
        IGNORE_FNS_EXT.get().clone(),
        ext_mk_initial(builtin_ref.clone()).into_obj(),
        ext_add_imported_fn(builtin_ref).into_obj(),
        ext_add_entry_fn().into_obj(),
        ext_export_entries_fn_ex().into_obj(),
        ext_stats_fn().into_obj(),
        AsyncMode::main_only(),
        lean_types::Option::none(),
        false,
        false,
    );
    let descr =
        PersistentEnvExtensionDescr::<Obj, Obj, Obj>::mk(core, ext_export_entries_fn().into_obj());
    // `Inhabited σ`, unused by the registration (the compiled `_redArg` drops it).
    let inhabited = lean_types::init::prelude::Inhabited::<Obj>::from_obj(
        Prod::<Obj, Obj>::new(
            List::<Obj>::nil().into_obj(),
            lean_obj::LArray::<Obj>::new().into_obj(),
        )
        .into_obj(),
    );
    crate::env::environment::register_persistent_env_extension_unsafe(
        &inhabited,
        lean_obj::Shared::new(descr).into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `exportEntriesFn s := s.1.reverse.toArray` (`initFn._lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.Linter.UnusedVariables.0.Lean.Linter.initFn._lam_0._@.Lean.Linter.UnusedVariables.217797861._hygCtx._hyg.2"
)]
pub fn ext_lam_0(s: Obj) -> Obj {
    local_names(&s).into_obj()
}

/// `statsFn s := format "number of local entries: " ++ format s.1.length` (`initFn._lam_1`).
#[lean_obj::lean_export(
    "_private.Lean.Linter.UnusedVariables.0.Lean.Linter.initFn._lam_1._@.Lean.Linter.UnusedVariables.217797861._hygCtx._hyg.2"
)]
pub fn ext_lam_1(s: Obj) -> Obj {
    use lean_types::containers::ListApi as _;
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    let n = List::<Obj>::cast_ref(Prod::<Obj, Obj>::cast_ref(&s).fst())
        .iter()
        .count();
    Format::append(
        Format::text(LString::new("number of local entries: ")),
        Format::text(slean_init::core_data::init::data::repr::nat_repr_fast(
            Nat::from_u64(n as u64),
        )),
    )
    .into_obj()
}

/// `exportEntriesFnEx _ s := exportEntriesFn s` at every level (`initFn._lam_2`).
#[lean_obj::lean_export(
    "_private.Lean.Linter.UnusedVariables.0.Lean.Linter.initFn._lam_2._@.Lean.Linter.UnusedVariables.217797861._hygCtx._hyg.2",
    boxed
)]
pub fn ext_lam_2(_env: &Obj, s: Obj) -> Obj {
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
    let a = local_names(&s);
    OLeanEntries::<lean_obj::LArray<Obj>>::mk(a.clone(), a.clone(), a).into_obj()
}

/// `addEntryFn (entries, s) (n, h) := (n :: entries, s.push h)` (`initFn._lam_3`).
#[lean_obj::lean_export(
    "_private.Lean.Linter.UnusedVariables.0.Lean.Linter.initFn._lam_3._@.Lean.Linter.UnusedVariables.217797861._hygCtx._hyg.2"
)]
pub fn ext_lam_3(s: Obj, e: Obj) -> Obj {
    use lean_types::containers::ListApi as _;
    let s = Prod::<Obj, Obj>::from_obj(s);
    let e = Prod::<Obj, Obj>::from_obj(e);
    let names = List::<Obj>::cons(e.fst().clone(), List::<Obj>::from_obj(s.fst().clone()));
    let fns = lean_obj::LArray::<Obj>::from_obj(s.snd().clone()).push(e.snd().clone());
    Prod::<Obj, Obj>::new(names.into_obj(), fns.into_obj()).into_obj()
}

/// `mkInitial := return ([], ← builtinUnusedVariablesIgnoreFnsRef.get)` (`initFn._lam_4`, over
/// the ref): the `EST.Out` the compiled lambda returns.
#[lean_obj::lean_export(
    "_private.Lean.Linter.UnusedVariables.0.Lean.Linter.initFn._lam_4._@.Lean.Linter.UnusedVariables.217797861._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn ext_lam_4(builtin_ref: &Obj) -> Obj {
    use lean_types::containers::ListApi as _;
    let state = Prod::<Obj, Obj>::new(
        List::<Obj>::nil().into_obj(),
        builtin_ignore_fns(builtin_ref),
    );
    lean_obj::closure::est_out(Ok(state.into_obj()))
}

/// `addImportedFn as := do ([], ·) <$> as.foldlM (init := ← builtinUnusedVariablesIgnoreFnsRef.get)
/// fun s as => as.foldlM (init := s) fun s n => s.push <$> mkIgnoreFn n` (`initFn._lam_5`, over
/// the ref): the `EST.Out` the compiled lambda returns.
#[lean_obj::lean_export(
    "_private.Lean.Linter.UnusedVariables.0.Lean.Linter.initFn._lam_5._@.Lean.Linter.UnusedVariables.217797861._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn ext_lam_5(builtin_ref: &Obj, imported: &Obj, ctx: &Obj) -> Obj {
    use lean_types::containers::ListApi as _;
    use lean_types::lean::environment::Context;
    let ctx = Context::cast_ref(ctx);
    let mut fns = lean_obj::LArray::<Obj>::from_obj(builtin_ignore_fns(builtin_ref));
    for names in lean_obj::LArray::<lean_obj::LArray<Name>>::cast_ref(imported).iter() {
        for n in names.iter() {
            match crate::elab::linter::unused_variables::mk_ignore_fn_impl(n.clone(), ctx) {
                Ok(h) => fns = fns.push(h),
                Err(e) => return lean_obj::closure::est_out(Err(e.into_obj())),
            }
        }
    }
    let state = Prod::<Obj, Obj>::new(List::<Obj>::nil().into_obj(), fns.into_obj());
    lean_obj::closure::est_out(Ok(state.into_obj()))
}

// ----- `@[builtin_unused_variables_ignore_fn]` and `@[unused_variables_ignore_fn]` -----

lean_obj::import! {
    /// The attributes' `add` (`initFn._lam_2`, over `builtin`, `.anonymous`, `"Lean"`, `"Linter"`
    /// and the attribute's name).
    pap fn attr_add_pap(builtin: Obj, anonymous: Obj, lean: Obj, linter: Obj, attr: Obj) -> Closure = "l___private_Lean_Linter_UnusedVariables_0__Lean_Linter_initFn___lam__3_00___x40_Lean_Linter_UnusedVariables_1088826556____hygCtx___hyg_2____boxed" / 11;
    /// Their `erase`, `AttributeImpl`'s default (`initFn._lam_0`, over the attribute's name).
    pap fn attr_erase_pap(attr: Obj) -> Closure = "l___private_Lean_Linter_UnusedVariables_0__Lean_Linter_initFn___lam__1_00___x40_Lean_Linter_UnusedVariables_1088826556____hygCtx___hyg_2____boxed" / 5;
}

/// `mkAttr builtin name`: `registerBuiltinAttribute { name, descr, applicationTime :=
/// .afterCompilation, add }` (`initFn._lam_3`).
fn mk_attr(builtin: bool, attr: Name) -> IoResult<Obj> {
    use lean_types::lean::attributes::{
        AttributeApplicationTime, AttributeImpl, AttributeImplApi as _, AttributeImplCore,
        AttributeImplCoreApi as _,
    };
    let r = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Linter", "UnusedVariables"],
        &["Lean", "Linter", "initFn"],
        1088826556,
        2,
    );
    let descr = format!(
        "{}Marks a function of type `Lean.Linter.IgnoreFunction` for suppressing unused variable warnings",
        if builtin { "(builtin) " } else { "" }
    );
    let core = AttributeImplCore::mk(
        r,
        attr.clone(),
        LString::new(&descr),
        AttributeApplicationTime::AfterCompilation,
    );
    let add = attr_add_pap(
        Obj::boxed(usize::from(builtin)),
        Name::anonymous().into_obj(),
        LString::new("Lean").into_obj(),
        LString::new("Linter").into_obj(),
        attr.clone().into_obj(),
    );
    let attr_impl = AttributeImpl::mk(
        core,
        add.into_obj(),
        attr_erase_pap(attr.into_obj()).into_obj(),
        crate::env::attributes::default_forwarded_attrs(),
    );
    crate::env::attributes::register_builtin_attribute(
        lean_obj::Shared::new(attr_impl).into_inner(),
    )
    .map(|_| Obj::boxed(0))
}

/// `builtin_initialize let mkAttr … ; mkAttr true `builtin_unused_variables_ignore_fn; mkAttr false
/// `unused_variables_ignore_fn`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Linter.UnusedVariables.0.Lean.Linter.initFn._@.Lean.Linter.UnusedVariables.1088826556._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_ignore_fn_attrs() -> IoResult<Obj> {
    mk_attr(true, name(&["builtin_unused_variables_ignore_fn"]))?;
    mk_attr(false, name(&["unused_variables_ignore_fn"]))
}

/// The attributes' `add decl stx kind` (`initFn._lam_2`, over `builtin`, `.anonymous`, `"Lean"`,
/// `"Linter"` and the attribute's name): no arguments, `meta` for the non-builtin one, global, a
/// declaration of type `IgnoreFunction`; then `declareBuiltin decl (mkApp (mkConst
/// ``addBuiltinUnusedVariablesIgnoreFn) (mkConst decl))`, or the extension's new entry `(decl, ←
/// mkIgnoreFn decl)`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lean.Linter.UnusedVariables.0.Lean.Linter.initFn._lam_3._@.Lean.Linter.UnusedVariables.1088826556._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn attr_add(
    m: &mut lean_types::monad::CoreM<'_>,
    builtin: u8,
    _anonymous: Obj,
    _lean: Obj,
    _linter: Obj,
    attr: Obj,
    decl: Obj,
    stx: Obj,
    kind: u8,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::containers::ListApi as _;
    use lean_types::init::data::format::basic::FormatApi as _;
    use lean_types::lean::attributes::AttributeKind;
    use lean_types::lean::environment::ContextApi as _;
    use lean_types::lean::exception::ExceptionApi as _;
    use lean_types::lean::expr::{Expr, ExprApi as _};
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    let attr = Name::from_obj(attr);
    let decl = Name::from_obj(decl);
    let builtin = builtin != 0;
    crate::env::attributes::ensure_no_args(m, Syntax::from_obj(stx))?;
    if !builtin {
        crate::env::attributes::ensure_attr_decl_is_meta(
            m,
            attr.clone(),
            decl.clone(),
            AttributeKind::from_repr(kind),
        )?;
    }
    if AttributeKind::from_repr(kind) != AttributeKind::Global {
        return crate::env::attributes::throw_attr_must_be_global(m, &attr, kind);
    }
    let info = crate::core::rt::monad_env::get_const_info(m, decl.clone())?;
    let ty = crate::data::vocab::declaration::ci_type(&info);
    let ignore_function = name(&["Lean", "Linter", "IgnoreFunction"]);
    if !crate::data::vocab::expr::is_const_of(&ty, &ignore_function) {
        let s = |x: &str| {
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(x))
        };
        let expected = Expr::r#const(ignore_function, List::nil());
        let parts = [
            s("Cannot add attribute `["),
            crate::data::vocab::message::message_of_name(attr.clone()),
            s("]`: Declaration `"),
            crate::data::vocab::message_format::of_const_name_port(decl, false),
            s("` has type"),
            crate::data::vocab::message_format::indent_expr_port(ty),
            s("\nbut `["),
            crate::data::vocab::message::message_of_name(attr),
            s("]` can only be added to declarations of type"),
            crate::data::vocab::message_format::indent_expr_port(expected),
        ];
        let msg = parts
            .into_iter()
            .reduce(MessageData::compose)
            .expect("a message");
        return crate::core::rt::monad_env::throw_error::<_, Obj>(m, msg);
    }
    let env = m.env().clone();
    if builtin {
        let h = Expr::r#const(decl.clone(), List::nil());
        let add = Expr::r#const(
            name(&["Lean", "Linter", "addBuiltinUnusedVariablesIgnoreFn"]),
            List::nil(),
        );
        return crate::compiler_ir::compiler::init_attr::declare_builtin(
            m,
            decl,
            Expr::app(add, h),
        )
        .map(|()| lean_obj::Obj::boxed(0));
    }
    let ctx = lean_types::lean::environment::Context::mk(
        env.clone(),
        crate::env::core_m_ops::checked_options(m.context()),
    );
    let h = match crate::elab::linter::unused_variables::mk_ignore_fn_impl(decl.clone(), &ctx) {
        Ok(h) => h,
        Err(e) => {
            // `liftM (IO) into CoreM`: the IO error as an `Exception.error` at the current ref.
            let text = slean_init::system::init::system::io_error::to_string(e);
            let msg = crate::data::vocab::message::message_of_format(
                lean_types::init::data::format::basic::Format::text(text),
            );
            return Err(lean_types::lean::exception::Exception::error(m.ref_(), msg));
        }
    };
    let entry = Prod::<Obj, Obj>::new(decl.into_obj(), h);
    m.modify_env(|env| {
        use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
        let ext = lean_types::lean::environment::PersistentEnvExtension::<Obj, Obj, Obj>::from_obj(
            crate::elab::linter::unused_variables::UNUSED_VARIABLES_IGNORE_FNS_EXT
                .get()
                .clone(),
        );
        let async_mode = ext.to_env_extension().async_mode().clone();
        crate::env::environment::add_entry(
            ext,
            env,
            entry.into_obj(),
            &async_mode,
            Name::anonymous(),
            lean_types::lean::environment::WriteLog::missing(),
        )
    });
    Ok(Obj::boxed(0))
}

/// `AttributeImpl`'s default `erase`: ``throwError m!"Attribute `[{attr}]` cannot be erased"``
/// (`initFn._lam_0`, over the attribute's name).
#[lean_obj::lean_export(
    "_private.Lean.Linter.UnusedVariables.0.Lean.Linter.initFn._lam_1._@.Lean.Linter.UnusedVariables.1088826556._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn attr_erase(
    m: &mut lean_types::monad::CoreM<'_>,
    attr: Obj,
    _decl: &Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    let s =
        |x: &str| crate::data::vocab::message_format::string_to_message_data_port(LString::new(x));
    let msg = MessageData::compose(
        MessageData::compose(
            s("Attribute `["),
            crate::data::vocab::message::message_of_name(Name::from_obj(attr)),
        ),
        s("]` cannot be erased"),
    );
    crate::core::rt::monad_env::throw_error::<_, Obj>(m, msg)
}
