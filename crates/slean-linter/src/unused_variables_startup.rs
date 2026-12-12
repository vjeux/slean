//! Startup code of `Lean.Linter.UnusedVariables` (`src/Lean/Linter/UnusedVariables.lean`): the
//! builtin `IgnoreFunction`s its `builtin_initialize addBuiltinUnusedVariablesIgnoreFn (fun _
//! stack opts => …)` blocks register, each lambda an exported entry (spec 002 FR26) and each
//! `initFn` its registration. Ported by kernel perf (the all-Rust finish line's init steps).
//! The `@[extern]`/`@[implemented_by]` one (its quotation match over `declModifiers`) is still
//! compiled.

use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Value as _};
use lean_types::init::prelude::{Name, NameApi as _, Syntax};
use lean_types::lean::linter::init::LinterOptions;
use lean_types::{List, Prod, ProdApi as _};

type IoResult<T> = Result<T, lean_types::init::system::io_error::Error>;

fn name(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}

/// `stx.isOfKind k`.
fn kind_is(stx: &Syntax, k: &[&str]) -> bool {
    lean_calls::init::prelude::is_of_kind(stx.clone(), &name(k))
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
    crate::unused_variables::get_linter_unused_variables_fun_args(LinterOptions::cast_ref(opts))
}

const NULL: Option<&[&str]> = Some(&["null"]);
const OPT_DECL_SIG: &[&str] = &["Lean", "Parser", "Command", "optDeclSig"];
const DECL_SIG: &[&str] = &["Lean", "Parser", "Command", "declSig"];

/// `variable (unused : Nat)`: `stack.matches [`null, none, `null, ``Command.variable]`.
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
pub fn ignore_pattern_var(_decl: &Obj, stack: Obj, opts: &Obj) -> u8 {
    if crate::unused_variables::get_linter_unused_variables_pattern_vars(LinterOptions::cast_ref(
        opts,
    )) {
        return 0;
    }
    let s = entries(&stack);
    u8::from(s.iter().any(|(stx, pos)| {
        (kind_is(stx, &["Lean", "Parser", "Term", "matchAlt"]) && pos == &Nat::small(1))
            || (kind_is(stx, &["Lean", "Parser", "Tactic", "inductionAltLHS"])
                && pos == &Nat::small(2))
    }))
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
}

/// `addBuiltinUnusedVariablesIgnoreFn h`.
fn add(h: Closure) -> IoResult<()> {
    crate::unused_variables::add_builtin_unused_variables_ignore_fn(h.into_obj())
}

/// The `initFn`s: `builtin_initialize addBuiltinUnusedVariablesIgnoreFn (…)`, in the source's order.
pub fn init_fn_ignore_variable() -> IoResult<()> {
    add(variable_pap())
}
pub fn init_fn_ignore_structure_inductive_binder() -> IoResult<()> {
    add(structure_inductive_pap())
}
pub fn init_fn_ignore_ctor_field_binder() -> IoResult<()> {
    add(ctor_field_pap())
}
pub fn init_fn_ignore_opaque_axiom_binder() -> IoResult<()> {
    add(opaque_axiom_pap())
}
pub fn init_fn_ignore_dep_arrow() -> IoResult<()> {
    add(dep_arrow_pap())
}
pub fn init_fn_ignore_let_fun_arg() -> IoResult<()> {
    add(let_fun_arg_pap())
}
pub fn init_fn_ignore_decl_sig_fun_arg() -> IoResult<()> {
    add(decl_sig_fun_arg_pap())
}
pub fn init_fn_ignore_fun_binder() -> IoResult<()> {
    add(fun_binder_pap())
}
pub fn init_fn_ignore_pattern_var() -> IoResult<()> {
    add(pattern_var_pap())
}
