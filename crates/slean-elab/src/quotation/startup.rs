//! Startup code of `Lean.Elab.Quotation` (`src/Lean/Elab/Quotation.lean`) and
//! `Lean.Elab.Quotation.Precheck` (`src/Lean/Elab/Quotation/Precheck.lean`): the five
//! `elab_stx_quot` registrations of `elabQuot` in `termElabAttribute`, `precheckAttribute` and its
//! default `evalKey`/`onAdded` lambdas (exported entries, spec 002 FR26), and Precheck's two
//! `register_builtin_option`s. Ported by kernel perf (the all-Rust finish line's init steps).

use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Value as _};
use lean_types::init::prelude::{Name, NameApi as _};

type IoResult<T> = Result<T, lean_types::init::system::io_error::Error>;

fn name(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}

/// `Lean.Elab.Term.Quotation.elabQuot._@.Lean.Elab.Quotation.<ctx>._hygCtx._hyg.3`: the
/// hygienic name of one `elab_stx_quot` expansion's `elabQuot`.
fn elab_quot_name(ctx: u64) -> Name {
    let s = |p: Name, x: &str| Name::str(p, LString::new(x));
    let n = name(&[
        "Lean",
        "Elab",
        "Term",
        "Quotation",
        "elabQuot",
        "_@",
        "Lean",
        "Elab",
        "Quotation",
    ]);
    let n = Name::num(n, Nat::from_u64(ctx));
    let n = s(s(n, "_hygCtx"), "_hyg");
    Name::num(n, Nat::small(3))
}

lean_obj::import! {
    pap fn elab_quot_term_pap() -> Closure = "l_Lean_Elab_Term_Quotation_elabQuot_00___x40_Lean_Elab_Quotation_3282600398____hygCtx___hyg_3____boxed" / 9;
    pap fn elab_quot_tactic_pap() -> Closure = "l_Lean_Elab_Term_Quotation_elabQuot_00___x40_Lean_Elab_Quotation_3453465178____hygCtx___hyg_3____boxed" / 9;
    pap fn elab_quot_tactic_seq_pap() -> Closure = "l_Lean_Elab_Term_Quotation_elabQuot_00___x40_Lean_Elab_Quotation_2128791227____hygCtx___hyg_3____boxed" / 9;
    pap fn elab_quot_dynamic_pap() -> Closure = "l_Lean_Elab_Term_Quotation_elabQuot_00___x40_Lean_Elab_Quotation_1964439861____hygCtx___hyg_3____boxed" / 9;
    pap fn elab_quot_command_pap() -> Closure = "l_Lean_Elab_Term_Quotation_elabQuot_00___x40_Lean_Elab_Quotation_360195806____hygCtx___hyg_3____boxed" / 9;
}

/// `@[builtin_term_elab kind] def elabQuot`'s registration: `addBuiltin termElabAttribute kind
/// elabQuot (elabQuot)`.
fn reg_elab_quot(kind: &[&str], ctx: u64, value: Closure) -> IoResult<Obj> {
    slean_env::keyed_decls_attribute::add_builtin(
        lean_calls::lean::elab::term::term_elab_m::TERM_ELAB_ATTRIBUTE.get(),
        name(kind),
        elab_quot_name(ctx),
        value.into_obj(),
    )?;
    Ok(Obj::boxed(0))
}

/// `elab_stx_quot Parser.Term.quot`: its `_regBuiltin` `initFn`.
pub fn init_fn_reg_elab_quot_term() -> IoResult<Obj> {
    reg_elab_quot(
        &["Lean", "Parser", "Term", "quot"],
        3282600398,
        elab_quot_term_pap(),
    )
}
/// `elab_stx_quot Parser.Tactic.quot`: its `_regBuiltin` `initFn`.
pub fn init_fn_reg_elab_quot_tactic() -> IoResult<Obj> {
    reg_elab_quot(
        &["Lean", "Parser", "Tactic", "quot"],
        3453465178,
        elab_quot_tactic_pap(),
    )
}
/// `elab_stx_quot Parser.Tactic.quotSeq`: its `_regBuiltin` `initFn`.
pub fn init_fn_reg_elab_quot_tactic_seq() -> IoResult<Obj> {
    reg_elab_quot(
        &["Lean", "Parser", "Tactic", "quotSeq"],
        2128791227,
        elab_quot_tactic_seq_pap(),
    )
}
/// `elab_stx_quot Parser.Term.dynamicQuot`: its `_regBuiltin` `initFn`.
pub fn init_fn_reg_elab_quot_dynamic() -> IoResult<Obj> {
    reg_elab_quot(
        &["Lean", "Parser", "Term", "dynamicQuot"],
        1964439861,
        elab_quot_dynamic_pap(),
    )
}
/// `elab_stx_quot Parser.Command.quot`: its `_regBuiltin` `initFn`.
pub fn init_fn_reg_elab_quot_command() -> IoResult<Obj> {
    reg_elab_quot(
        &["Lean", "Parser", "Command", "quot"],
        360195806,
        elab_quot_command_pap(),
    )
}

// ----- Lean.Elab.Quotation.Precheck -----

slean_data::builtin_options! {
    namespace "Lean.Elab.Term.Quotation";
    init_fn_quot_precheck = "quotPrecheck": Bool = true,
        "Enable eager name analysis on notations in order to find unbound identifiers early.\nNote that type-sensitive syntax (\"elaborators\") needs special support for this kind of check, so it might need to be turned off when using such syntax.";
    init_fn_quot_precheck_allow_section_vars = "quotPrecheck.allowSectionVars": Bool = false,
        "Allow occurrences of section variables in checked quotations, it is useful when declaring local notation.";
}

lean_obj::import! {
    /// `precheckAttribute`'s `evalKey` (`initFn._lam_0`).
    pap fn precheck_eval_key_pap() -> Closure = "l___private_Lean_Elab_Quotation_Precheck_0__Lean_Elab_Term_Quotation_initFn___lam__0_00___x40_Lean_Elab_Quotation_Precheck_4121763900____hygCtx___hyg_2____boxed" / 5;
    /// `precheckAttribute`'s `onAdded` (`initFn._lam_1`).
    pap fn precheck_on_added_pap() -> Closure = "l___private_Lean_Elab_Quotation_Precheck_0__Lean_Elab_Term_Quotation_initFn___lam__1_00___x40_Lean_Elab_Quotation_Precheck_4121763900____hygCtx___hyg_2____boxed" / 6;
}

/// `unsafe builtin_initialize precheckAttribute : KeyedDeclsAttribute Precheck ←
/// KeyedDeclsAttribute.init { builtinName := `builtin_quot_precheck, name := `quot_precheck, descr
/// := …, valueTypeName := ``Precheck }`: its `initFn` (`evalKey`/`onAdded` the structure's
/// defaults).
pub fn init_fn_precheck_attribute() -> IoResult<Obj> {
    use lean_types::lean::keyed_decls_attribute::{Def, DefApi as _};
    let def = Def::<Obj>::mk(
        name(&["builtin_quot_precheck"]),
        name(&["quot_precheck"]),
        LString::new("Register a double backtick syntax quotation pre-check."),
        name(&["Lean", "Elab", "Term", "Quotation", "Precheck"]),
        precheck_eval_key_pap().into_obj(),
        precheck_on_added_pap().into_obj(),
    );
    lean_calls::lean::keyed_decls_attribute::init(
        def,
        name(&["Lean", "Elab", "Term", "Quotation", "precheckAttribute"]),
    )
    .map(lean_obj::Value::into_obj)
}

/// `Def.evalKey`'s default, `fun _ stx => evalIdentKey stx` (`initFn._lam_0`).
pub fn precheck_eval_key(
    m: &mut lean_types::monad::CoreM<'_>,
    _builtin: u8,
    stx: Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    slean_env::keyed_decls_attribute::eval_ident_key(
        m,
        lean_types::init::prelude::Syntax::from_obj(stx),
    )
    .map(lean_obj::Value::into_obj)
}

/// `Def.onAdded builtin declName key`'s default, `pure ()` (`initFn._lam_1`).
pub fn precheck_on_added(
    _m: &mut lean_types::monad::CoreM<'_>,
    _builtin: u8,
    _decl_name: &Obj,
    _key: &Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    Ok(Obj::boxed(0))
}
