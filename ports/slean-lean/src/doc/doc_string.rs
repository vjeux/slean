//! Port of Lean v4.36.0's `src/Lean/DocString.lean` (Copyright Microsoft Corporation; Apache 2.0):
//! the query interface that assembles user-visible docstrings.

use lean_obj::LString;
use lean_types::init::prelude::Name;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::open_decl::OpenDecl;
use lean_types::lean::data::options::Options;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::{List, Option as LOption, OptionApi};

/// `findDocString? env declName includeBuiltin options currNamespace openDecls`: the docstring of
/// the declaration, or of the tactic it is an alternative form of, followed by its tactic
/// extensions and recommended spellings, with manual links rewritten.
#[lean_obj::lean_export("Lean.findDocString?", io, boxed)]
pub fn find_doc_string_q(
    env: LeanEnvironment,
    decl_name: Name,
    include_builtin: bool,
    options: Options,
    curr_namespace: Name,
    open_decls: List<OpenDecl>,
) -> Result<LOption<LString>, IoError> {
    let decl_name = crate::tactic_meta::parser_tactic_doc::alternative_of_tactic(
        env.clone(),
        decl_name.clone(),
    )
    .get()
    .cloned()
    .unwrap_or(decl_name);
    let exts = crate::tactic_meta::parser_tactic_doc::entries::get_tactic_extension_string(
        env.clone(),
        decl_name.clone(),
    );
    let spellings = crate::parser::safe::term_doc::entries::get_recommended_spelling_string(
        env.clone(),
        decl_name.clone(),
    );
    let str = crate::parser::safe::markdown::render::find_simple_doc_string_q(
        env,
        decl_name,
        include_builtin,
        options,
        curr_namespace,
        open_decls,
        LOption::none(),
    )?;
    Ok(match str.get() {
        Some(s) => {
            let mut out = String::with_capacity(
                s.as_str().len() + exts.as_str().len() + spellings.as_str().len(),
            );
            out.push_str(s.as_str());
            out.push_str(exts.as_str());
            out.push_str(spellings.as_str());
            LOption::some(crate::parser::safe::links::entries::rewrite_manual_links(
                LString::new(&out),
            ))
        }
        None => LOption::none(),
    })
}

pub mod add;
