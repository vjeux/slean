//! Port of Lean v4.37.0's `src/Lean/Elab/DocString/Builtin/Scopes.lean` (Copyright Lean FRO,
//! LLC; Apache 2.0) on the safe API: the `imports` parser and `FromDocArg DocScope`.

use super::parsing::{self, ParseM as _};
use crate::core::rt::names::name as name_of;
use lean_obj::{LArray, LString, LeanLazy, Nat, Value};
use lean_types::init::prelude::{Name, NameApi as _, Syntax, TSyntax, TSyntaxApi as _};
use lean_types::lean::elab::doc_string::builtin::scopes::{DocScope, DocScopeApi as _};
use lean_types::lean::elab::doc_string::{DocArg, DocArgView, FromDocArg};
use lean_types::lean::exception::Exception;
use lean_types::lean::message::{MessageData, MessageDataApi as _};
use lean_types::lean::parser::types::{Parser, ParserApi as _};
use lean_types::monad::TermM;

type R<T> = core::result::Result<T, Exception>;

/// The kind of `imports`, a private declaration's name.
static IMPORTS_KIND: LeanLazy<Name> = LeanLazy::new(|| {
    let scopes = name_of(&["_private", "Lean", "Elab", "DocString", "Builtin", "Scopes"]);
    let lean = Name::str(Name::num(scopes, Nat::small(0)), LString::new("Lean"));
    Name::str(
        Name::str(lean, LString::new("Doc")),
        LString::new("imports"),
    )
});

/// `imports`: `leading_parser sepBy1 ident ", "`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Scopes.0.Lean.Doc.imports",
    module = "Lean.Elab.DocString.Builtin.Scopes"
)]
pub fn imports() -> Parser {
    let kind = IMPORTS_KIND.get().clone();
    crate::parser::safe::entries::with_cache(
        kind.clone(),
        crate::parser::safe::entries::with_antiquot(
            crate::parser::safe::entries::mk_antiquot(
                LString::new("imports"),
                kind.clone(),
                true,
                false,
            ),
            crate::parser::safe::entries::leading_node(
                kind,
                Nat::small(1024),
                crate::parser::safe::entries::sep_by1(
                    crate::lean_globals::lean::parser::extra::IDENT
                        .get()
                        .clone(),
                    LString::new(", "),
                    crate::parser::safe::entries::symbol(LString::new(", ")),
                    false,
                ),
            ),
        ),
    )
}

/// `importsM`: `imports` (built as its own global, so that neither initializer reads the other).
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Scopes.0.Lean.Doc.importsM",
    module = "Lean.Elab.DocString.Builtin.Scopes"
)]
pub fn imports_m() -> Parser {
    imports()
}

mod paps {
    lean_obj::import! {
        /// `whitespace`, as a `ParserFn`.
        pub pap fn whitespace() -> lean_obj::closure::Closure = "l_Lean_Parser_whitespace" / 2;
        /// `p >> q` on `ParserFn`s.
        pub pap fn andthen_fn(p: lean_obj::Obj, q: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_andthenFn" / 4;
        /// `instFromDocArgDocScope`'s method.
        pub pap fn from_doc_arg() -> lean_obj::closure::Closure = "l_Lean_Doc_instFromDocArgDocScope___private__1___boxed" / 8;
    }
}

fn str_msg(s: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(s))
}

/// `` m!"{a}{stx}{b}" ``.
fn around(a: &str, stx: &Syntax, b: &str) -> MessageData {
    MessageData::compose(
        MessageData::compose(
            str_msg(a),
            crate::data::vocab::message_format::of_syntax(stx.clone()),
        ),
        str_msg(b),
    )
}

/// `instFromDocArgDocScope`'s `fromDocArg v`: a string of comma-separated module names (the
/// scope of those imports) or the identifier `local`.
#[lean_obj::lean_export("Lean.Doc.instFromDocArgDocScope._private_1", boxed)]
pub fn from_doc_arg_doc_scope(t: &mut TermM<'_>, v: DocArg) -> R<DocScope> {
    match v.view() {
        DocArgView::Str { val: s } => {
            let imports_fn =
                crate::lean_globals::lean::elab::doc_string::builtin::scopes::IMPORTS_M
                    .get()
                    .r#fn()
                    .clone();
            let p = paps::andthen_fn(paps::whitespace().into_obj(), imports_fn).into_obj();
            let s = s.clone();
            let stx = crate::doc::doc_string::add::term_with_ref(t, s.raw(), |t| {
                parsing::parse_quoted_str_lit(t, &p, &s)
            })?;
            if !slean_init::core_data::init::prelude::syntax_is_of_kind(
                stx.clone(),
                IMPORTS_KIND.get(),
            ) {
                let msg = around("Expected comma-separated imports list, got `", &stx, "`");
                return t.pm_throw_error_at(&stx, msg);
            }
            let first = slean_init::core_data::init::prelude::syntax_get_arg(&stx, &Nat::small(0));
            let args = slean_init::core_data::init::prelude::syntax_get_args(&first);
            // `TSepArray.getElems`: the elements, at the even indices.
            let names: Vec<Name> = args
                .iter()
                .step_by(2)
                .map(|x| {
                    slean_init::core_data::init::meta::defs::tsyntax_get_id(&TSyntax::mk(x.clone()))
                })
                .collect();
            Ok(DocScope::import(LArray::from_vec(names)))
        }
        DocArgView::Ident { val: x } => {
            let y = slean_init::core_data::init::prelude::name_erase_macro_scopes(
                &slean_init::core_data::init::meta::defs::tsyntax_get_id(x),
            );
            if y == name_of(&["local"]) {
                Ok(DocScope::local())
            } else {
                t.pm_throw_error_at(
                    x.raw(),
                    str_msg("Unexpected identifier, expected `local` or a string of imports"),
                )
            }
        }
        DocArgView::Num { val: n } => {
            let msg = around("Unexpected number `", n.raw(), "`");
            t.pm_throw_error_at(n.raw(), msg)
        }
        DocArgView::_Phantom(..) => unreachable!(),
    }
}

/// `instFromDocArgDocScope` (spec 002 FR16): an `import!` pap of its ported method.
#[lean_obj::lean_export(
    "Lean.Doc.instFromDocArgDocScope",
    module = "Lean.Elab.DocString.Builtin.Scopes"
)]
pub fn inst_from_doc_arg_doc_scope() -> FromDocArg<DocScope> {
    FromDocArg::from_obj(paps::from_doc_arg().into_obj())
}
