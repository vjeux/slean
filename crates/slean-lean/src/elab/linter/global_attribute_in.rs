//! Port of Lean v4.36.0's `src/Lean/Linter/GlobalAttributeIn.lean` (Copyright Lean FRO, Apache
//! 2.0) on lean-obj's safe API: the linter, which every command runs (under the compiled
//! `withSetOptionIn`), rejecting `attribute [attr] id in cmd` where `attr` is global
//! (`getGlobalAttributesIn?`, `globalAttributeIn._lam_0`).

#![forbid(unsafe_code)]

use lean_obj::{LString, Obj};
use lean_types::init::prelude::{Name, Syntax, SyntaxView};
use lean_types::lean::exception::Exception;
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::monad::CommandM;
use lean_types::prelude::*;

use crate::core::rt::names::name;

/// `logErrorAt ref msg` at `CommandElabM` (the compiled `globalAttributeIn`'s specialization).
fn log_error_at(m: &mut CommandM<'_>, r#ref: Syntax, msg: MessageData) -> Result<Obj, Exception> {
    crate::core::rt::log::log_error_at(m, &r#ref, msg).map(|()| Obj::boxed(0))
}

fn kind(stx: &Syntax) -> Name {
    slean_init::core_data::init::prelude::syntax_get_kind(stx.clone())
}

fn arg(stx: &Syntax, i: usize) -> Syntax {
    match stx.view() {
        SyntaxView::Node { args, .. } => {
            args.iter().nth(i).cloned().unwrap_or_else(Syntax::missing)
        }
        _ => Syntax::missing(),
    }
}

fn args(stx: &Syntax) -> Vec<Syntax> {
    match stx.view() {
        SyntaxView::Node { args, .. } => args.iter().cloned().collect(),
        _ => Vec::new(),
    }
}

/// `stx.matchesNull n`: a null node with `n` arguments.
fn matches_null(stx: &Syntax, n: usize) -> bool {
    match stx.view() {
        SyntaxView::Node { kind, args, .. } => {
            *kind
                == slean_init::lean_globals::init::prelude::NULL_KIND
                    .get()
                    .clone()
                && args.iter().count() == n
        }
        _ => false,
    }
}

/// `getGlobalAttributesIn? stx` (private): for `attribute [x,*] id in _`, the identifier and the
/// attributes that are neither erased (`-attr`) nor `local` or `scoped`.
pub fn get_global_attributes_in(stx: &Syntax) -> Option<(Syntax, Vec<Syntax>)> {
    let term = |k: &str| name(&["Lean", "Parser", "Term", k]);
    if kind(stx) != name(&["Lean", "Parser", "Command", "in"]) {
        return None;
    }
    let attr_cmd = arg(stx, 0);
    if kind(&attr_cmd) != name(&["Lean", "Parser", "Command", "attribute"]) {
        return None;
    }
    let ids = arg(&attr_cmd, 4);
    if !matches_null(&ids, 1) {
        return None;
    }
    let id = arg(&ids, 0);
    let elems: Vec<Syntax> = args(&arg(&attr_cmd, 2)).into_iter().step_by(2).collect();
    let xs = elems
        .into_iter()
        .filter(|a| {
            if kind(a) == name(&["Lean", "Parser", "Command", "eraseAttr"]) {
                return false;
            }
            if kind(a) != term("attrInstance") {
                return true;
            }
            let attr_kind = arg(a, 0);
            if kind(&attr_kind) != term("attrKind") {
                return true;
            }
            let k = arg(&attr_kind, 0);
            if !matches_null(&k, 1) {
                return true;
            }
            let kk = kind(&arg(&k, 0));
            kk != term("local") && kk != term("scoped")
        })
        .collect();
    Some((id, xs))
}

/// `for s in topDownSkipQuot stx do f s`: every node in preorder, quotations (and their contents)
/// skipped.
fn top_down_skip_quot<E>(
    stx: &Syntax,
    f: &mut dyn FnMut(&Syntax) -> Result<(), E>,
) -> Result<(), E> {
    if crate::data::vocab::syntax::is_quot(stx) {
        return Ok(());
    }
    f(stx)?;
    if let SyntaxView::Node { args, .. } = stx.view() {
        for a in args.iter() {
            top_down_skip_quot(a, f)?;
        }
    }
    Ok(())
}

fn s(text: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(text))
}

/// `globalAttributeIn.run stx`.
pub fn run(m: &mut CommandM<'_>, stx: &Syntax) -> Result<(), Exception> {
    top_down_skip_quot(stx, &mut |node| {
        if let Some((id, attrs)) = get_global_attributes_in(node) {
            for attr in attrs {
                let msg = [
                    s("Despite the `in`, the attribute "),
                    crate::data::vocab::message_format::of_syntax(attr.clone()),
                    s(" is added globally to "),
                    crate::data::vocab::message_format::of_syntax(id.clone()),
                    s("\nplease remove the `in` or make this a `local "),
                    crate::data::vocab::message_format::of_syntax(attr.clone()),
                    s("`"),
                ]
                .into_iter()
                .reduce(MessageData::compose)
                .unwrap();
                log_error_at(m, attr, msg)?;
            }
        }
        Ok(())
    })
}

/// Port entries of the `globalAttributeIn` linter.
pub mod entries {
    use super::*;

    /// `getGlobalAttributesIn?` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Linter.GlobalAttributeIn.0.Lean.Linter.getGlobalAttributesIn?"
    )]
    pub fn get_global_attributes_in(
        stx: Syntax,
    ) -> lean_types::Option<lean_types::Prod<Syntax, lean_obj::LArray<Syntax>>> {
        match super::get_global_attributes_in(&stx) {
            Some((id, xs)) => {
                lean_types::Option::some(lean_types::Prod::new(id, lean_obj::LArray::from_vec(xs)))
            }
            None => lean_types::Option::none(),
        }
    }
    /// `globalAttributeIn._lam_0` (`run`'s body under `withSetOptionIn`).
    #[lean_obj::lean_export(
        "_private.Lean.Linter.GlobalAttributeIn.0.Lean.Linter.globalAttributeIn._lam_0",
        via = "Lean.Elab.Command.CommandElabM",
        boxed
    )]
    pub fn lam_0(m: &mut CommandM<'_>, stx: Obj) -> Result<Obj, Exception> {
        run(m, &Syntax::from_obj(stx))?;
        Ok(Obj::boxed(0))
    }
}
