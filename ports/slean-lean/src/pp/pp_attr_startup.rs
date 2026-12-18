//! Startup code of `Lean.PrettyPrinter.Formatter` and `Lean.PrettyPrinter.Parenthesizer` (Lean
//! v4.36.0's `src/Lean/PrettyPrinter/Formatter.lean` and `Parenthesizer.lean`, Copyright Microsoft
//! Corporation and Lean FRO, Apache 2.0): the `formatter`, `parenthesizer` and
//! `category_parenthesizer` attributes (`KeyedDeclsAttribute.init`, their `evalKey`s) and the
//! `combinator_formatter`/`combinator_parenthesizer` attributes
//! (`ParserCompiler.registerCombinatorAttribute`), as their `initFn`s and lambdas.

use lean_obj::closure::Closure;
use lean_obj::{LString, Obj, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::exception::Exception;
use lean_types::lean::keyed_decls_attribute::KeyedDeclsAttribute;
use lean_types::lean::parser_compiler::attribute::CombinatorAttribute;
use lean_types::monad::CoreM;
use lean_types::prelude::*;

type CoreResult<T> = Result<T, Exception>;

fn name(parts: &[&str]) -> Name {
    lean_obj::Shared::new(crate::core::rt::names::name(parts)).into_inner()
}

lean_obj::import! {
    pap fn formatter_on_added_pap() -> Closure =
        "l___private_Lean_PrettyPrinter_Formatter_0__Lean_PrettyPrinter_initFn___lam__0_00___x40_Lean_PrettyPrinter_Formatter_2023902769____hygCtx___hyg_2____boxed" / 6;
    pap fn formatter_eval_key_pap() -> Closure =
        "l___private_Lean_PrettyPrinter_Formatter_0__Lean_PrettyPrinter_initFn___lam__1_00___x40_Lean_PrettyPrinter_Formatter_2023902769____hygCtx___hyg_2____boxed" / 5;
    pap fn parenthesizer_on_added_pap() -> Closure =
        "l___private_Lean_PrettyPrinter_Parenthesizer_0__Lean_PrettyPrinter_initFn___lam__0_00___x40_Lean_PrettyPrinter_Parenthesizer_3524817857____hygCtx___hyg_2____boxed" / 6;
    pap fn parenthesizer_eval_key_pap() -> Closure =
        "l___private_Lean_PrettyPrinter_Parenthesizer_0__Lean_PrettyPrinter_initFn___lam__1_00___x40_Lean_PrettyPrinter_Parenthesizer_3524817857____hygCtx___hyg_2____boxed" / 5;
    pap fn category_parenthesizer_eval_key_pap(inh: Obj) -> Closure =
        "l___private_Lean_PrettyPrinter_Parenthesizer_0__Lean_PrettyPrinter_initFn___lam__1_00___x40_Lean_PrettyPrinter_Parenthesizer_50797107____hygCtx___hyg_2____boxed" / 6;
}

/// `KeyedDeclsAttribute.init { builtinName, name, descr, valueTypeName, evalKey, onAdded }
/// attrDeclName` (`attrDeclName := decl_name%`, the attribute constant's own name).
fn keyed_attr(
    builtin_name: &str,
    attr: &str,
    descr: &str,
    value_type_name: &[&str],
    eval_key: Closure,
    on_added: Closure,
    attr_decl_name: &[&str],
) -> Result<KeyedDeclsAttribute<Obj>, IoError> {
    use lean_types::lean::keyed_decls_attribute::{Def, DefApi as _};
    let def = Def::<Obj>::mk(
        name(&[builtin_name]),
        name(&[attr]),
        lean_obj::Shared::new(LString::new(descr)).into_inner(),
        name(value_type_name),
        eval_key.into_obj(),
        on_added.into_obj(),
    );
    crate::env::keyed_decls_attribute::init(
        lean_obj::Shared::new(def).into_inner(),
        name(attr_decl_name),
    )
}

// ----- `formatterAttribute`, `combinatorFormatterAttribute` (Formatter.lean) -----

/// Registers a formatter for a parser.
///
/// `@[formatter k]` registers a declaration of type `Lean.PrettyPrinter.Formatter` to be used for
/// formatting syntax of kind `k`.
#[lean_obj::builtin_doc(
    decl = "Lean.PrettyPrinter.formatterAttribute",
    lean_src = "Lean/PrettyPrinter/Formatter.lean:65",
    doc,
    doc_end = "\n",
    range = "65:0-91:3",
    selection = "72:26-72:44"
)]
#[lean_obj::lean_export(
    "_private.Lean.PrettyPrinter.Formatter.0.Lean.PrettyPrinter.initFn._@.Lean.PrettyPrinter.Formatter.2023902769._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_formatter_attribute() -> Result<KeyedDeclsAttribute<Obj>, IoError> {
    keyed_attr(
        "builtin_formatter",
        "formatter",
        "Register a formatter for a parser.",
        &["Lean", "PrettyPrinter", "Formatter"],
        formatter_eval_key_pap(),
        formatter_on_added_pap(),
        &["Lean", "PrettyPrinter", "formatterAttribute"],
    )
}

/// `formatterAttribute`'s `onAdded`, the `Def` default (`_lam_0`): `pure ()`.
#[lean_obj::lean_export(
    "_private.Lean.PrettyPrinter.Formatter.0.Lean.PrettyPrinter.initFn._lam_0._@.Lean.PrettyPrinter.Formatter.2023902769._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn formatter_on_added_l(
    _m: &mut CoreM<'_>,
    _builtin: u8,
    _decl: &Obj,
    _key: &Obj,
) -> CoreResult<Obj> {
    Ok(Obj::boxed(0))
}

/// `formatterAttribute`'s `evalKey builtin stx` (`_lam_1`).
#[lean_obj::lean_export(
    "_private.Lean.PrettyPrinter.Formatter.0.Lean.PrettyPrinter.initFn._lam_1._@.Lean.PrettyPrinter.Formatter.2023902769._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn formatter_eval_key_l(m: &mut CoreM<'_>, builtin: u8, stx: Obj) -> CoreResult<Obj> {
    eval_syntax_kind_key(m, builtin != 0, Syntax::from_obj(stx), "formatter").map(Value::into_obj)
}

/// Registers a formatter for a parser combinator.
///
/// `@[combinator_formatter c]` registers a declaration of type `Lean.PrettyPrinter.Formatter` for the
/// `Parser` declaration `c`. Note that, unlike with `@[formatter]`, this is not a node kind since
/// combinators usually do not introduce their own node kinds. The tagged declaration may optionally
/// accept parameters corresponding to (a prefix of) those of `c`, where `Parser` is replaced with
/// `Formatter` in the parameter types.
#[lean_obj::builtin_doc(
    decl = "Lean.PrettyPrinter.combinatorFormatterAttribute",
    lean_src = "Lean/PrettyPrinter/Formatter.lean:93",
    doc,
    doc_end = "\n",
    range = "93:0-107:54",
    selection = "103:26-103:54"
)]
#[lean_obj::lean_export(
    "_private.Lean.PrettyPrinter.Formatter.0.Lean.PrettyPrinter.initFn._@.Lean.PrettyPrinter.Formatter.4150507199._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_combinator_formatter_attribute() -> Result<CombinatorAttribute, IoError> {
    crate::pp::parser_compiler::register_combinator_attribute(
        name(&["combinator_formatter"]),
        LString::new("Register a formatter for a parser combinator"),
        name(&["Lean", "PrettyPrinter", "mkCombinatorFormatterAttribute"]),
    )
}

// ----- `parenthesizerAttribute`, `categoryParenthesizerAttribute`,
// `combinatorParenthesizerAttribute` (Parenthesizer.lean) -----

/// Registers a parenthesizer for a parser.
///
/// `@[parenthesizer k]` registers a declaration of type `Lean.PrettyPrinter.Parenthesizer` to be used
/// for parenthesizing syntax of kind `k`.
#[lean_obj::builtin_doc(
    decl = "Lean.PrettyPrinter.parenthesizerAttribute",
    lean_src = "Lean/PrettyPrinter/Parenthesizer.lean:122",
    doc,
    doc_end = "\n",
    range = "122:0-148:3",
    selection = "129:26-129:48"
)]
#[lean_obj::lean_export(
    "_private.Lean.PrettyPrinter.Parenthesizer.0.Lean.PrettyPrinter.initFn._@.Lean.PrettyPrinter.Parenthesizer.3524817857._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_parenthesizer_attribute() -> Result<KeyedDeclsAttribute<Obj>, IoError> {
    keyed_attr(
        "builtin_parenthesizer",
        "parenthesizer",
        "Register a parenthesizer for a parser.",
        &["Lean", "PrettyPrinter", "Parenthesizer"],
        parenthesizer_eval_key_pap(),
        parenthesizer_on_added_pap(),
        &["Lean", "PrettyPrinter", "parenthesizerAttribute"],
    )
}

/// `parenthesizerAttribute`'s `onAdded` (and `categoryParenthesizerAttribute`'s), the `Def`
/// default (`_lam_0`): `pure ()`.
#[lean_obj::lean_export(
    "_private.Lean.PrettyPrinter.Parenthesizer.0.Lean.PrettyPrinter.initFn._lam_0._@.Lean.PrettyPrinter.Parenthesizer.3524817857._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn parenthesizer_on_added_l(
    _m: &mut CoreM<'_>,
    _builtin: u8,
    _decl: &Obj,
    _key: &Obj,
) -> CoreResult<Obj> {
    Ok(Obj::boxed(0))
}

/// `parenthesizerAttribute`'s `evalKey builtin stx` (`_lam_1`).
#[lean_obj::lean_export(
    "_private.Lean.PrettyPrinter.Parenthesizer.0.Lean.PrettyPrinter.initFn._lam_1._@.Lean.PrettyPrinter.Parenthesizer.3524817857._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn parenthesizer_eval_key_l(m: &mut CoreM<'_>, builtin: u8, stx: Obj) -> CoreResult<Obj> {
    eval_syntax_kind_key(m, builtin != 0, Syntax::from_obj(stx), "parenthesizer")
        .map(Value::into_obj)
}

/// Registers a parenthesizer for a syntax category.
///
/// `@[category_parenthesizer cat]` registers a declaration of type
/// `Lean.PrettyPrinter.CategoryParenthesizer` for the syntax category `cat`, which is used when
/// parenthesizing occurrences of `cat:prec` (`categoryParser cat prec`). Implementations should call
/// `maybeParenthesize` with the precedence and `cat`. If no category parenthesizer is registered, the
/// category will never be parenthesized, but still traversed for parenthesizing nested categories.
#[lean_obj::builtin_doc(
    decl = "Lean.PrettyPrinter.categoryParenthesizerAttribute",
    lean_src = "Lean/PrettyPrinter/Parenthesizer.lean:152",
    doc,
    doc_end = "\n",
    range = "152:0-179:3",
    selection = "162:26-162:56"
)]
#[lean_obj::lean_export(
    "_private.Lean.PrettyPrinter.Parenthesizer.0.Lean.PrettyPrinter.initFn._@.Lean.PrettyPrinter.Parenthesizer.50797107._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_category_parenthesizer_attribute() -> Result<KeyedDeclsAttribute<Obj>, IoError> {
    let inh = crate::lean_globals::lean::parser::extension::INST_INHABITED_STATE
        .get()
        .clone()
        .into_obj();
    keyed_attr(
        "builtin_category_parenthesizer",
        "category_parenthesizer",
        "Register a parenthesizer for a syntax category.",
        &["Lean", "PrettyPrinter", "CategoryParenthesizer"],
        category_parenthesizer_eval_key_pap(inh),
        parenthesizer_on_added_pap(),
        &["Lean", "PrettyPrinter", "categoryParenthesizerAttribute"],
    )
}

/// `categoryParenthesizerAttribute`'s `evalKey _ stx` (`_lam_1`, given the parser extension's
/// `Inhabited` state): the category must exist; its declaration's module is recorded as a use and
/// the identifier gets its info.
#[lean_obj::lean_export(
    "_private.Lean.PrettyPrinter.Parenthesizer.0.Lean.PrettyPrinter.initFn._lam_1._@.Lean.PrettyPrinter.Parenthesizer.50797107._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn category_parenthesizer_eval_key_l(
    m: &mut CoreM<'_>,
    _inh: &Obj,
    _builtin: u8,
    stx: Obj,
) -> CoreResult<Obj> {
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::parser::basic::ParserCategoryApi as _;
    let env = m.with_state(|s| s.env().clone());
    let stx = crate::env::attributes::get_ident(m, Syntax::from_obj(stx))?;
    let id = slean_init::core_data::init::prelude::syntax_get_id(&stx);
    let cat = crate::parser::safe::entries2::get_parser_category(env, &id);
    let Some(cat) = cat.get() else {
        let msg = crate::m!(
            "Invalid `[category_parenthesizer]` argument: Unknown parser category `",
            slean_init::core_data::init::data::to_string::name::name_to_string(id, true)
                .as_str()
                .to_string(),
            "`"
        );
        return crate::core::rt::monad_env::throw_error(m, msg);
    };
    record_and_add_info(m, &stx, cat.decl_name())?;
    Ok(id.into_obj())
}

/// Registers a parenthesizer for a parser combinator.
///
/// `@[combinator_parenthesizer c, expose]` registers a declaration of type `Lean.PrettyPrinter.Parenthesizer`
/// for the `Parser` declaration `c`. Note that, unlike with `@[parenthesizer]`, this is not a node kind
/// since combinators usually do not introduce their own node kinds. The tagged declaration may
/// optionally accept parameters corresponding to (a prefix of) those of `c`, where `Parser` is
/// replaced with `Parenthesizer` in the parameter types.
#[lean_obj::builtin_doc(
    decl = "Lean.PrettyPrinter.combinatorParenthesizerAttribute",
    lean_src = "Lean/PrettyPrinter/Parenthesizer.lean:181",
    doc,
    doc_end = "\n",
    range = "181:0-195:58",
    selection = "191:26-191:58"
)]
#[lean_obj::lean_export(
    "_private.Lean.PrettyPrinter.Parenthesizer.0.Lean.PrettyPrinter.initFn._@.Lean.PrettyPrinter.Parenthesizer.3994661577._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_combinator_parenthesizer_attribute() -> Result<CombinatorAttribute, IoError> {
    crate::pp::parser_compiler::register_combinator_attribute(
        name(&["combinator_parenthesizer"]),
        LString::new("Register a parenthesizer for a parser combinator."),
        name(&[
            "Lean",
            "PrettyPrinter",
            "mkCombinatorParenthesizerAttribute",
        ]),
    )
}

// ----- The `evalKey`s' shared steps -----

/// `if (← getEnv).contains decl then recordExtraModUseFromDecl (isMeta := false) decl; if (←
/// Elab.getInfoState).enabled then Elab.addConstInfo stx decl none`.
fn record_and_add_info(m: &mut CoreM<'_>, stx: &Syntax, decl: &Name) -> CoreResult<()> {
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::elab::info_tree::types::InfoStateApi as _;
    let env = m.with_state(|s| s.env().clone());
    if !crate::env::environment::contains(env, decl.clone(), true) {
        return Ok(());
    }
    crate::env::extra_mod_uses::record_extra_mod_use_from_decl(m, decl, false)?;
    if m.with_state(|s| s.info_state().enabled()) {
        crate::meta::info_core::add_const_info_core(m, stx, decl, None)?;
    }
    Ok(())
}

/// The formatter's and parenthesizer's `evalKey builtin stx`: the identifier must name a syntax
/// kind (a builtin attribute also accepts any declaration, the kind set being updated only in the
/// next stage).
fn eval_syntax_kind_key(
    m: &mut CoreM<'_>,
    builtin: bool,
    stx: Syntax,
    attr: &str,
) -> CoreResult<Name> {
    use lean_types::lean::core_m::StateApi as _;
    let env = m.with_state(|s| s.env().clone());
    let stx = crate::env::attributes::get_ident(m, stx)?;
    let id = slean_init::core_data::init::prelude::syntax_get_id(&stx);
    let known = (builtin
        && crate::env::environment::find_q(env.clone(), id.clone(), false)
            .get()
            .is_some())
        || crate::parser::safe::extension::wrap_entries::is_valid_syntax_node_kind(env, id.clone());
    if !known {
        let msg = crate::m!(
            format!("Invalid `[{attr}]` argument: Unknown syntax kind `").as_str(),
            crate::data::vocab::message::message_of_name(id.clone()),
            "`"
        );
        return crate::core::rt::monad_env::throw_error(m, msg);
    }
    record_and_add_info(m, &stx, &id)?;
    Ok(id)
}
