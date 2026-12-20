//! Port of Lean v4.37.0's `src/Lean/Elab/SetOption.lean` (Copyright (c) 2021 Microsoft
//! Corporation, Apache 2.0): `set_option`'s option name and value elaborated into `Options`
//! (`elabSetOption`, `validateOptionValue`) and the deprecation warning
//! (`checkDeprecatedOption`).
//!
//! Lean's functions are generic over the monad (`[MonadOptions m] [MonadError m]
//! [MonadLiftT (EIO Exception) m] [MonadInfoTree m]`, and `[MonadLog m] [AddMessageContext m]`
//! for the warning). Here each is written once over the Rust trait [`SetOptionM`] (static
//! dispatch, as [`crate::elab::info_tree::main`]'s `InfoTreeM`, spec 023 DEC-1), which the callers'
//! monad handles implement. The `register_builtin_option linter.deprecated.options` initializer
//! stays Lean's. Safe code over lean-types handles.

use crate::core::rt::message::{indent_d, indent_expr, of_expr, of_format};
use crate::elab::info_tree::main::{InfoTreeM, add_completion_info, push_info_leaf};
use crate::elab::quot::{args, name};
use crate::m;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Value};
use lean_types::List;
use lean_types::init::data::format::basic::{Format, ToFormatApi};
use lean_types::init::prelude::{Name, Syntax, SyntaxView};
use lean_types::lean::data::kv_map::{DataValue, DataValueApi, DataValueView};
use lean_types::lean::data::options::{OptionDecl, OptionDeclApi, OptionDeprecationApi, Options};
use lean_types::lean::elab::info_tree::types::{
    CompletionInfo, CompletionInfoApi, Info, InfoApi, OptionInfo, OptionInfoApi,
};
use lean_types::lean::exception::{Exception, ExceptionApi};
use lean_types::lean::expr::{Expr, ExprApi};
use lean_types::lean::message::MessageData;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

/// The operations of the monad `SetOption.lean`'s functions run in, beyond `MonadInfoTree`:
/// `MonadRef.getRef`, `MonadOptions.getOptions`, `MonadError`'s `throwError`, and `MonadLog`'s
/// `logWarning` (with the monad's `AddMessageContext`).
pub trait SetOptionM: InfoTreeM {
    /// `getRef`.
    fn get_ref(&mut self) -> Syntax;
    /// `getOptions`.
    fn get_options(&mut self) -> Options;
    /// `throwError msg`: an error at the current reference with the monad's message context.
    fn throw_error<T>(&mut self, msg: MessageData) -> Res<T>;
    /// `logWarning msg`.
    fn log_warning(&mut self, msg: MessageData) -> Res<()>;
    /// `getEnv`: whose imports' options `set_option` knows (spec 011 FR32).
    fn get_env(&mut self) -> lean_types::lean::environment::LeanEnvironment;
}

/// `throwUnconfigurable optionName` (private).
fn throw_unconfigurable<M: SetOptionM, T>(m: &mut M, option_name: &Name) -> Res<T> {
    m.throw_error(m!(
        "Invalid `set_option` command: The option `",
        option_name,
        "` cannot be configured using `set_option`"
    ))
}

/// `ctorType? v` (private): the type of `v`'s constructor, `None` when `set_option` notation
/// cannot write a value of it.
fn ctor_type_q(v: &DataValue) -> Option<Expr> {
    let n = match v.view() {
        DataValueView::OfString { .. } => "String",
        DataValueView::OfNat { .. } => "Nat",
        DataValueView::OfBool { .. } => "Bool",
        DataValueView::OfInt { .. }
        | DataValueView::OfName { .. }
        | DataValueView::OfSyntax { .. } => return None,
    };
    Some(Expr::r#const(name(&[n]), List::nil()))
}

/// `ctorType? v`: the entry for compiled callers (`validateOptionValue`'s call-site
/// specializations in other modules).
#[lean_obj::lean_export("_private.Lean.Elab.SetOption.0.Lean.Elab.ctorType?", boxed)]
pub fn entry_ctor_type_q(v: &DataValue) -> lean_types::Option<Expr> {
    use lean_types::OptionApi as _;
    lean_types::Option::from_option(ctor_type_q(v))
}

/// `validateOptionValue optionName decl val`: an error unless `val` has the constructor of the
/// option's default value.
pub fn validate_option_value<M: SetOptionM>(
    m: &mut M,
    option_name: &Name,
    decl: &OptionDecl,
    val: &DataValue,
) -> Res<()> {
    if !crate::data::data::kv_map::same_ctor(decl.def_value(), val) {
        return validate_option_value_throw_mistyped_option_value(
            m,
            option_name,
            val,
            decl.def_value(),
        );
    }
    Ok(())
}

/// `toMessageData v` for a `DataValue` (through `instToFormatDataValue`).
fn data_value_to_message_data(v: &DataValue) -> MessageData {
    let inst = crate::lean_globals::lean::data::format::INST_TO_FORMAT_DATA_VALUE.get();
    let f = Closure::cast_ref(inst.format()).apply1(v.clone().into_obj());
    of_format(Format::from_obj(f))
}

/// `validateOptionValue.throwMistypedOptionValue found defVal`.
fn validate_option_value_throw_mistyped_option_value<M: SetOptionM, T>(
    m: &mut M,
    option_name: &Name,
    found: &DataValue,
    def_val: &DataValue,
) -> Res<T> {
    match ctor_type_q(def_val) {
        Some(def_val_type) => {
            // `ctorType? found |>.get!`
            let found_type = ctor_type_q(found).unwrap_or_else(|| {
                ::lean_obj::retype(slean_init::system::init::util::panic_with_pos_with_decl(
                    ::lean_obj::retype_ref(
                        crate::lean_globals::lean::expr::INST_INHABITED_EXPR.get(),
                    ),
                    &lean_obj::LString::new("Init.Data.Option.BasicAux"),
                    &lean_obj::LString::new("Option.get!"),
                    lean_obj::Nat::small(22),
                    lean_obj::Nat::small(14),
                    &lean_obj::LString::new("value is none"),
                ))
            });
            m.throw_error(m!(
                "set_option value type mismatch: The value",
                indent_d(data_value_to_message_data(found)),
                "\nhas type",
                indent_d(of_expr(&found_type)),
                "\nbut the option `",
                option_name,
                "` expects a value of type",
                indent_expr(&def_val_type)
            ))
        }
        None => throw_unconfigurable(m, option_name),
    }
}

/// `elabSetOption id val`: `id` elaborated as an option name with value `val`, with the
/// completion and option info in the info trees; the value checked against the option's type.
/// Returns the updated `Options` (the monad's own options are not updated) and the option's
/// declaration.
pub fn elab_set_option<M: SetOptionM>(
    m: &mut M,
    id: &Syntax,
    val: &Syntax,
) -> Res<(Options, OptionDecl)> {
    let r = m.get_ref();
    // For completion purposes, we discard `val` and any later arguments. We include the first
    // argument (the keyword) for position information in case `id` is `missing`.
    let first3: Vec<Syntax> = args(&r).into_iter().take(3).collect();
    add_completion_info(
        m,
        CompletionInfo::option(slean_init::core_data::init::syntax::syntax_set_args(
            r.clone(),
            LArray::from_vec(first3),
        )),
    );
    let option_name = slean_init::core_data::init::prelude::name_erase_macro_scopes(
        &slean_init::core_data::init::prelude::syntax_get_id(id),
    );
    // `IO.toEIO (fun ex => Exception.error ref ex.toString) (getOptionDecl optionName)`
    let env = m.get_env();
    let decl =
        crate::data::data::options::option_decl(Some(&env), option_name.clone()).map_err(|ex| {
            Exception::error(
                r.clone(),
                crate::data::vocab::message_format::string_to_message_data_port(
                    slean_init::system::init::system::io_error::to_string(ex),
                ),
            )
        })?;
    push_info_leaf(
        m,
        Info::of_option_info(OptionInfo::mk(
            id.clone(),
            option_name.clone(),
            decl.decl_name().clone(),
        )),
    );
    if option_name == crate::core::rt::names::name(&["meta", "restrict"]) {
        return throw_unconfigurable(m, &option_name);
    }
    if let Some(s) = slean_init::core_data::init::meta::defs::syntax_is_str_lit_q(val).get() {
        return elab_set_option_set_option(m, &option_name, &decl, DataValue::of_string(s.clone()));
    }
    if let Some(n) = slean_init::core_data::init::meta::defs::syntax_is_nat_lit_q(val).get() {
        return elab_set_option_set_option(m, &option_name, &decl, DataValue::of_nat(n.clone()));
    }
    if let SyntaxView::Atom { val: a, .. } = val.view() {
        match a.as_str() {
            "true" => {
                return elab_set_option_set_option(
                    m,
                    &option_name,
                    &decl,
                    DataValue::of_bool(true),
                );
            }
            "false" => {
                return elab_set_option_set_option(
                    m,
                    &option_name,
                    &decl,
                    DataValue::of_bool(false),
                );
            }
            _ => {}
        }
    }
    match ctor_type_q(decl.def_value()) {
        Some(ctor_type) => m.throw_error(m!(
            "Unexpected set_option value `",
            val,
            "`; expected a literal of type `",
            ctor_type,
            "`"
        )),
        None => throw_unconfigurable(m, &option_name),
    }
}

/// `elabSetOption.setOption val`: `val` validated and set in the current options.
fn elab_set_option_set_option<M: SetOptionM>(
    m: &mut M,
    option_name: &Name,
    decl: &OptionDecl,
    val: DataValue,
) -> Res<(Options, OptionDecl)> {
    validate_option_value(m, option_name, decl, &val)?;
    let opts = crate::data::data::options::insert(m.get_options(), option_name.clone(), val);
    Ok((opts, decl.clone()))
}

/// `checkDeprecatedOption optionName decl`: a warning when the option is deprecated (and
/// `linter.deprecated.options`, default `true`, is set).
pub fn check_deprecated_option<M: SetOptionM>(
    m: &mut M,
    option_name: &Name,
    decl: &OptionDecl,
) -> Res<()> {
    // `linter.deprecated.options.get (← getOptions)`: the registered option's name and default.
    let opts = m.get_options();
    if !crate::data::data::options::get_bool(
        &opts,
        &name(&["linter", "deprecated", "options"]),
        true,
    ) {
        return Ok(());
    }
    let Some(dep) = decl.deprecation_q().get() else {
        return Ok(());
    };
    let new_name: Option<&Name> = dep.new_name_q().get();
    let extra_msg = match (dep.text_q().get(), new_name) {
        (Some(text), _) => m!(
            ": ",
            crate::data::vocab::message_format::string_to_message_data_port(text.clone())
        ),
        (None, Some(new_name)) => m!(": Use `", new_name, "` instead"),
        (None, None) => m!(""),
    };
    m.log_warning(m!("`", option_name, "` has been deprecated", extra_msg))
}
