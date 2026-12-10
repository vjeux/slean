//! Port of Lean v4.36.0's `src/Lean/Elab/ErrorExplanation.lean` (Copyright Microsoft
//! Corporation, Apache 2.0) on lean-obj's safe API: the named-error macros
//! (`throwNamedError`, `logNamedWarningAt`, …), expanded to calls of the named-error functions.

#![forbid(unsafe_code)]

use crate::macro_m::{MResult, MacroM};
use crate::quot::{arg, get_id, is_of_kind, matches_null, name, quote_name};
use lean_types::init::prelude::{
    Context, Exception as MacroException, Name, Result as EResult, State, Syntax,
};

fn term(k: &str) -> Name {
    name(&["Lean", "Parser", "Term", k])
}

/// The named-error macros: their syntax kind, the function they call and whether they take a
/// reference first (`…At`).
const MACROS: [(&str, &str, bool); 6] = [
    ("throwNamedErrorMacro", "throwNamedError", false),
    ("throwNamedErrorAtMacro", "throwNamedErrorAt", true),
    ("logNamedErrorMacro", "logNamedError", false),
    ("logNamedErrorAtMacro", "logNamedErrorAt", true),
    ("logNamedWarningMacro", "logNamedWarning", false),
    ("logNamedWarningAtMacro", "logNamedWarningAt", true),
];

/// `expandNamedErrorMacro stx`: ``(Lean.<fn> $[$ref]? $(quote id.getId) m! $msg)`` for an
/// interpolated-string message, ``(Lean.<fn> $[$ref]? $(quote id.getId) $msg)`` otherwise.
pub fn expand_named_error_macro(m: &mut MacroM, stx: &Syntax) -> MResult<Syntax> {
    for (kind, f, at) in MACROS {
        if !is_of_kind(stx, &term(kind)) {
            continue;
        }
        // `identWithPartialTrailingDot`: the identifier, then no trailing `.ident`.
        let (r, id, msg) = if at {
            if !matches_null(&arg(stx, 3), 0) {
                return m.throw_unsupported();
            }
            (Some(arg(stx, 1)), arg(stx, 2), arg(stx, 4))
        } else {
            if !matches_null(&arg(stx, 2), 0) {
                return m.throw_unsupported();
            }
            (None, arg(stx, 1), arg(stx, 3))
        };
        // `throwNamedError`'s interpolated-string pattern is `$id:ident $msg:interpolatedStr`.
        let interpolated = is_of_kind(&msg, &name(&["interpolatedStrKind"]))
            && (kind != "throwNamedErrorMacro" || is_of_kind(&id, &name(&["ident"])));
        let q = m.quot();
        let f_id = q.global(&format!("Lean.{f}"), name(&["Lean", f]));
        let msg = if interpolated {
            q.node(name(&["Lean", "termM!_"]), vec![q.atom("m!"), msg])
        } else {
            msg
        };
        let mut args: Vec<Syntax> = r.into_iter().collect();
        args.push(quote_name(&get_id(&id)));
        args.push(msg);
        return Ok(q.node(term("app"), vec![f_id, q.null(args)]));
    }
    m.throw_unsupported()
}

/// Port entries of `ErrorExplanation`.
pub mod entries {
    use super::*;

    /// `expandNamedErrorMacro` (a `Macro`).
    pub fn expand_named_error_macro(
        stx: Syntax,
        ctx: &Context,
        st: State,
    ) -> EResult<MacroException, State, Syntax> {
        let mut m = MacroM::new(ctx, st);
        let r = super::expand_named_error_macro(&mut m, &stx);
        m.finish(r)
    }
}

/// `macroDeclMap` (private): each named-error macro's kind to the module and the declaration
/// its expansion needs.
pub fn macro_decl_map() -> lean_obj::Obj {
    use lean_types::prelude::*;
    let pair = |a: lean_obj::Obj, b: lean_obj::Obj| lean_obj::Obj::new_ctor(0, [a, b], 0).finish();
    let entry = |kind: &str, module: &str, decl: &str| {
        pair(
            term(kind).into_obj(),
            pair(
                name(&["Lean", module]).into_obj(),
                name(&["Lean", decl]).into_obj(),
            ),
        )
    };
    let entries = vec![
        entry("throwNamedErrorMacro", "Exception", "throwNamedError"),
        entry("throwNamedErrorAtMacro", "Exception", "throwNamedErrorAt"),
        entry("logNamedErrorMacro", "Log", "logNamedError"),
        entry("logNamedErrorAtMacro", "Log", "logNamedErrorAt"),
        entry("logNamedWarningMacro", "Log", "logNamedWarning"),
        entry("logNamedWarningAtMacro", "Log", "logNamedWarningAt"),
    ];
    let l = lean_types::List::from_vec(
        entries
            .into_iter()
            .map(lean_types::Prod::<Name, lean_obj::Obj>::from_obj)
            .collect(),
    );
    lean_calls::lean_std::data::hash_map::basic::of_list(
        lean_calls::init::prelude::INST_B_EQ.get().clone(),
        lean_calls::init::prelude::INST_HASHABLE_NAME.get().clone(),
        l,
    )
    .into_obj()
}
