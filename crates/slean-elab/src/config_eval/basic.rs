//! Port of Lean v4.36.0's `src/Lean/Elab/ConfigEval/Basic.lean` (Copyright Lean FRO, Apache 2.0)
//! on lean-obj's safe API: configuration items (`ConfigItem`), their interpretation
//! (`foldConfigM` at `TermElabM`) and the `EvalConfigItem` drivers tactics call.

#![forbid(unsafe_code)]

use lean_obj::LString;
use lean_types::List;
use lean_types::init::prelude::{Name, NameApi, NameView, Syntax, SyntaxView};
use lean_types::lean::elab::config_eval::types::{ConfigItem, ConfigItemApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::monad::TermM;
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;

fn name(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}

fn s(text: &str) -> MessageData {
    lean_calls::lean::message::string_to_message_data(LString::new(text))
}

fn cat(parts: Vec<MessageData>) -> MessageData {
    parts
        .into_iter()
        .reduce(MessageData::compose)
        .unwrap_or_else(|| s(""))
}

pub(crate) mod imports {
    lean_obj::import! {
        /// `throwErrorAt ref msg` at `TermElabM`, as compiled `ConfigItem.checkNotBool` specializes it.
        pub fn throw_error_at(m: &mut lean_types::monad::TermM<'_>, r#ref: lean_types::init::prelude::Syntax, msg: lean_types::lean::message::MessageData) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> =
            "l_Lean_throwErrorAt___at___00Lean_Elab_ConfigEval_ConfigItem_checkNotBool_spec__0___redArg"(r#ref, msg, m..6);
        /// `throwError msg` at `MetaM`, as compiled `EvalExpr.withWHNF` specializes it.
        pub fn throw_error_meta(m: &mut lean_types::monad::MetaM<'_>, msg: lean_types::lean::message::MessageData) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> =
            "l_Lean_throwError___at___00Lean_Elab_ConfigEval_EvalExpr_withWHNF_spec__0___redArg"(msg, m..4);
    }
}

/// `throwErrorAt ref msg` at `TermElabM`.
pub(crate) fn throw_error_at<T>(m: &mut TermM<'_>, r#ref: Syntax, msg: MessageData) -> R<T> {
    imports::throw_error_at(m, r#ref, msg)?;
    unreachable!("throwErrorAt returned")
}

// ---------------------------------------------------------------------------------------------
// Configuration items (Basic.lean: ConfigItem.isAnonymous … ConfigItem.addCompletionInfo)

/// `ConfigItem.isAnonymous item`: no option components left.
pub fn is_anonymous(item: &ConfigItem) -> bool {
    item.option_comps().iter().next().is_none()
}

/// `ConfigItem.root item`: the first option component, or `.missing`.
pub fn root(item: &ConfigItem) -> Syntax {
    item.option_comps()
        .iter()
        .next()
        .cloned()
        .unwrap_or_else(Syntax::missing)
}

/// `ConfigItem.getRootStr item`: the root's last string component, or `""`.
pub fn get_root_str(item: &ConfigItem) -> LString {
    match lean_calls::init::prelude::get_id(&root(item)).view() {
        NameView::Str { str, .. } => str.clone(),
        _ => LString::new(""),
    }
}

/// `ConfigItem.prevRoot? item`.
pub fn prev_root_q(item: &ConfigItem) -> Option<Syntax> {
    item.prev_option_comps().iter().next().cloned()
}

/// `ConfigItem.prevRoot item`.
pub fn prev_root(item: &ConfigItem) -> Syntax {
    prev_root_q(item).unwrap_or_else(Syntax::missing)
}

/// `ConfigItem.getCurrOptionName item`: the remaining components' names, appended.
pub fn get_curr_option_name(item: &ConfigItem) -> Name {
    item.option_comps()
        .iter()
        .fold(Name::anonymous(), |acc, c| {
            lean_calls::init::prelude::name_append_core(&acc, lean_calls::init::prelude::get_id(c))
        })
}

/// `ConfigItem.shift item`: the first component moved to the front of `prevOptionComps`.
pub fn shift(item: ConfigItem) -> ConfigItem {
    let r = root(&item);
    let tail = match item
        .option_comps()
        .iter()
        .skip(1)
        .cloned()
        .collect::<Vec<_>>()
    {
        v => List::from_vec(v),
    };
    let prev = List::cons(r, item.prev_option_comps().clone());
    item.with_option_comps(tail).with_prev_option_comps(prev)
}

/// `ConfigItem.checkNotBool item`.
pub fn check_not_bool(m: &mut TermM<'_>, item: &ConfigItem) -> R<()> {
    if item.bool_q().get().is_some() {
        let msg = cat(vec![
            s("Option is not boolean-valued, so `("),
            lean_calls::lean::message::of_name(item.orig_option_name().clone()),
            s(" := ...)` syntax must be used"),
        ]);
        return throw_error_at(m, item.option().raw().clone(), msg);
    }
    Ok(())
}

/// The ` `name`` and ` for `S`` parts of the invalid-option messages.
fn option_msgs(item: &ConfigItem, struct_name: Option<&Name>) -> (MessageData, MessageData) {
    let n = item.orig_option_name();
    let name_msg = if lean_calls::lean::data::name::is_anonymous(n) {
        s("")
    } else {
        cat(vec![
            s(" `"),
            lean_calls::lean::message::of_name(n.clone()),
            s("`"),
        ])
    };
    let struct_msg = match struct_name {
        Some(sn) => cat(vec![
            s(" for `"),
            lean_calls::lean::message::of_const_name(sn.clone(), false),
            s("`"),
        ]),
        None => s(""),
    };
    (name_msg, struct_msg)
}

/// `ConfigItem.throwInvalidOption item structName?`.
pub fn throw_invalid_option<T>(
    m: &mut TermM<'_>,
    item: &ConfigItem,
    struct_name: Option<&Name>,
) -> R<T> {
    let (name_msg, struct_msg) = option_msgs(item, struct_name);
    let msg = cat(vec![
        s("Invalid configuration option"),
        name_msg,
        struct_msg,
        s(""),
    ]);
    throw_error_at(m, item.option().raw().clone(), msg)
}

/// `ConfigItem.throwCannotSetOption item structName?`.
pub fn throw_cannot_set_option<T>(
    m: &mut TermM<'_>,
    item: &ConfigItem,
    struct_name: Option<&Name>,
) -> R<T> {
    let (name_msg, struct_msg) = option_msgs(item, struct_name);
    let msg = cat(vec![
        s("Cannot set option"),
        name_msg,
        struct_msg,
        s(" using configuration syntax."),
    ]);
    throw_error_at(m, item.option().raw().clone(), msg)
}

fn info_enabled(m: &TermM<'_>) -> bool {
    use crate::info_tree::main::InfoTreeM as _;
    use lean_types::lean::elab::info_tree::types::InfoStateApi as _;
    m.get_info_state().enabled()
}

fn env_contains(m: &TermM<'_>, n: &Name) -> bool {
    use lean_types::lean::core_m::StateApi as _;
    let env = m.inner().inner().with_state(|s| s.env().clone());
    lean_calls::lean::environment::contains(env, n.clone(), true)
}

/// `ConfigItem.addConstInfo item projFn`: hover information for the root (when `projFn` exists).
pub fn add_const_info(m: &mut TermM<'_>, item: &ConfigItem, proj_fn: &Name) -> R<()> {
    if info_enabled(m) && env_contains(m, proj_fn) {
        crate::info_tree::main::add_const_info(
            m.inner_mut().inner_mut(),
            &root(item),
            proj_fn,
            None,
        )?;
    }
    Ok(())
}

/// `ConfigItem.addCompletionInfo item structName`: field completion at the root.
pub fn add_completion_info(m: &mut TermM<'_>, item: &ConfigItem, struct_name: &Name) -> R<()> {
    use lean_types::lean::elab::info_tree::types::{CompletionInfo, CompletionInfoApi as _};
    if info_enabled(m) && env_contains(m, struct_name) {
        let r = root(item);
        let id = lean_calls::init::prelude::get_id(&r);
        let lctx = lean_calls::lean::local_context::EMPTY.get().clone();
        let info =
            CompletionInfo::field_id(r, lean_types::Option::some(id), lctx, struct_name.clone());
        crate::info_tree::main::add_completion_info(m, info);
    }
    Ok(())
}

/// `stripParens t` (private): `((t))` unwrapped, as compiled code matches the quotation.
pub fn strip_parens(mut t: Syntax) -> Syntax {
    let is = |s: &Syntax, k: &[&str]| lean_calls::init::prelude::is_of_kind(s.clone(), &name(k));
    let arg = |s: &Syntax, i: usize| match s.view() {
        SyntaxView::Node { args, .. } => {
            args.iter().nth(i).cloned().unwrap_or_else(Syntax::missing)
        }
        _ => Syntax::missing(),
    };
    loop {
        if !is(&t, &["Lean", "Parser", "Term", "paren"]) {
            return t;
        }
        let lp = arg(&t, 0);
        if !is(&lp, &["Lean", "Parser", "Term", "hygienicLParen"]) {
            return t;
        }
        let hi = arg(&lp, 1);
        if !is(&hi, &["Lean", "Parser", "Term", "hygieneInfo"]) {
            return t;
        }
        if !lean_calls::init::prelude::matches_ident(&arg(&hi, 0), &Name::anonymous()) {
            return t;
        }
        t = arg(&t, 1);
    }
}
