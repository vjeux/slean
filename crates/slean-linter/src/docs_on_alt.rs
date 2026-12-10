//! Port of Lean v4.36.0's `src/Lean/Linter/DocsOnAlt.lean` (Copyright Lean FRO, Apache 2.0) on
//! lean-obj's safe API: the linter, which every command runs, warning about documentation on a
//! tactic alternative (`docsOnAlt._lam_3`, its node predicates `_lam_0`..`_lam_2` and `isAltAttr`).

#![forbid(unsafe_code)]

use crate::info_util::syntax_find;
use lean_containers::persistent_array::PersistentArrayExt;
use lean_obj::{LString, Obj};
use lean_types::init::prelude::{Name, NameApi, Syntax, SyntaxView};
use lean_types::lean::elab::info_tree::types::{InfoTree, InfoView};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::ExprView;
use lean_types::lean::linter::init::LinterOptions;
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::monad::CommandM;
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;

fn name(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}

fn cmd(k: &str) -> Name {
    name(&["Lean", "Parser", "Command", k])
}

lean_obj::import! {
    /// `getLinterOptions` at `CommandElabM`, as compiled `docsOnAlt` specializes it.
    fn get_linter_options(m: &mut CommandM<'_>) -> Result<LinterOptions, Exception> =
        "l_Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_DocsOnAlt_0__Lean_Linter_DocsOnAlt_docsOnAlt_spec__1"(m..2);
    /// `logLint` at `CommandElabM`, as compiled `docsOnAlt` specializes it.
    fn log_lint(m: &mut CommandM<'_>, opt: Obj, stx: Syntax, msg: MessageData) -> Result<Obj, Exception> =
        "l_Lean_Linter_logLint___at___00__private_Lean_Linter_DocsOnAlt_0__Lean_Linter_DocsOnAlt_docsOnAlt_spec__2"(opt, stx, msg, m..2);
    /// `findInternalDocString? env declName includeBuiltin`.
    fn find_internal_doc_string(env: lean_types::lean::environment::LeanEnvironment, decl: Name, include_builtin: bool) -> Result<lean_types::Option<LString>, lean_types::init::system::io_error::Error> =
        "l_Lean_findInternalDocString_x3f";
}

lean_obj::global! {
    /// `linter.tactic.docsOnAlt : Lean.Option Bool`.
    pub static LINTER_DOCS_ON_ALT: Obj = "l_Lean_Linter_linter_tactic_docsOnAlt";
}

fn kind(stx: &Syntax) -> Name {
    lean_calls::init::prelude::get_kind(stx.clone())
}

/// `getLinterDocsOnAlt o` (private).
pub fn get_linter_docs_on_alt(o: &LinterOptions) -> bool {
    crate::init::get_linter_value(&name(&["linter", "tactic", "docsOnAlt"]), true, o)
}

/// `docsOnAlt.isAltAttr stx`: a `tactic_alt` attribute.
pub fn is_alt_attr(stx: &Syntax) -> bool {
    kind(stx) == name(&["Lean", "Parser", "Attr", "tactic_alt"])
}

fn is_attribute_cmd(stx: &Syntax) -> bool {
    kind(stx) == cmd("attribute")
}

fn is_doc_comment(stx: &Syntax) -> bool {
    kind(stx) == cmd("docComment")
}

fn is_modifiers(stx: &Syntax) -> bool {
    let k = kind(stx);
    k == cmd("declModifiers") || k == cmd("syntax")
}

fn arg(stx: &Syntax, i: usize) -> Syntax {
    match stx.view() {
        SyntaxView::Node { args, .. } => {
            args.iter().nth(i).cloned().unwrap_or_else(Syntax::missing)
        }
        _ => Syntax::missing(),
    }
}

fn s(text: &str) -> MessageData {
    lean_calls::lean::message::string_to_message_data(LString::new(text))
}

/// `docsOnAlt.run stx`: a doc comment on a declaration (or syntax) carrying `tactic_alt`, or the
/// documented constants an `attribute [tactic_alt ...]` command names.
pub fn run(m: &mut CommandM<'_>, stx: &Syntax) -> R<()> {
    use lean_types::lean::elab::command::StateApi as _;
    use lean_types::lean::elab::info_tree::types::{
        CommandContextInfoApi as _, ContextInfoApi as _, ElabInfoApi as _, InfoStateApi as _,
        TermInfoApi as _,
    };
    let lo = get_linter_options(m)?;
    if !get_linter_docs_on_alt(&lo) {
        return Ok(());
    }
    if let Some(mods) = syntax_find(stx, &is_modifiers) {
        if syntax_find(&mods, &is_alt_attr).is_some() {
            if let Some(doc) = syntax_find(&mods, &is_doc_comment) {
                let msg = s("Documentation is ignored on a tactic alternative.");
                log_lint(m, LINTER_DOCS_ON_ALT.get().clone(), doc, msg)?;
            }
        }
    } else if let Some(c) = syntax_find(stx, &is_attribute_cmd) {
        let attrs = arg(&c, 2);
        let names: Vec<Syntax> = match arg(&c, 4).view() {
            SyntaxView::Node { args, .. } => args.iter().cloned().collect(),
            _ => Vec::new(),
        };
        if syntax_find(&attrs, &is_alt_attr).is_some() {
            let trees: Vec<InfoTree> = m.with_state(|st| {
                st.info_state().trees().foldl(Vec::new(), |mut v, t| {
                    v.push(t.clone());
                    v
                })
            });
            for tree in &trees {
                crate::info_util::visit_m_post(tree, None, &mut |ci, info, _| -> R<()> {
                    let InfoView::OfTermInfo { i: ti } = info.view() else {
                        return Ok(());
                    };
                    let ti_stx = ti.to_elab_info().stx().clone();
                    if !names
                        .iter()
                        .any(|n| lean_calls::init::meta::defs::struct_eq(n, &ti_stx))
                    {
                        return Ok(());
                    }
                    let ExprView::Const { decl_name: x, .. } = ti.expr().view() else {
                        return Ok(());
                    };
                    let x = x.clone();
                    // `liftIO`: an I/O error becomes an error at the command's reference.
                    let env = ci.to_command_context_info().env().clone();
                    let doc = match find_internal_doc_string(env, x.clone(), true) {
                        Ok(d) => d,
                        Err(e) => {
                            use lean_types::lean::elab::command::ContextApi as _;
                            use lean_types::lean::exception::ExceptionApi as _;
                            // `↑(toString e) : MessageData` is `ofFormat (format _)`
                            let msg = {
                                use lean_types::init::data::format::basic::{Format, FormatApi};
                                lean_calls::lean::message::of_format(Format::text(
                                    lean_calls::init::system::io_error::to_string(e),
                                ))
                            };
                            return Err(Exception::error(m.ctx().r#ref().clone(), msg));
                        }
                    };
                    if doc.get().is_some() {
                        let msg = [
                            s("Documentation for `"),
                            lean_calls::lean::message::of_const_name(x, false),
                            s("` is ignored because it is a tactic alternative."),
                        ]
                        .into_iter()
                        .reduce(MessageData::compose)
                        .unwrap();
                        log_lint(m, LINTER_DOCS_ON_ALT.get().clone(), ti_stx, msg)?;
                    }
                    Ok(())
                })?;
            }
        }
    }
    Ok(())
}

/// Port entries of the `docsOnAlt` linter.
pub mod entries {
    use super::*;

    /// `getLinterDocsOnAlt` (private).
    pub fn get_linter_docs_on_alt(o: &LinterOptions) -> bool {
        super::get_linter_docs_on_alt(o)
    }
    /// `docsOnAlt.isAltAttr`.
    pub fn is_alt_attr(stx: Syntax) -> bool {
        super::is_alt_attr(&stx)
    }
    /// `docsOnAlt._lam_0`: an `attribute` command.
    pub fn lam_0(x: Obj) -> u8 {
        is_attribute_cmd(&Syntax::from_obj(x)) as u8
    }
    /// `docsOnAlt._lam_1`: a doc comment.
    pub fn lam_1(x: Obj) -> u8 {
        is_doc_comment(&Syntax::from_obj(x)) as u8
    }
    /// `docsOnAlt._lam_2`: declaration modifiers or a `syntax` command.
    pub fn lam_2(x: Obj) -> u8 {
        is_modifiers(&Syntax::from_obj(x)) as u8
    }
    /// `docsOnAlt._lam_3` (`run`, given the predicates `_lam_0`..`_lam_2`).
    pub fn lam_3(
        m: &mut CommandM<'_>,
        _f0: Obj,
        _f1: Obj,
        _f2: Obj,
        stx: Obj,
    ) -> Result<Obj, Exception> {
        run(m, &Syntax::from_obj(stx))?;
        Ok(Obj::boxed(0))
    }
}
