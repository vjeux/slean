//! Port of Lean v4.36.0's `src/Lean/DocString/Extension.lean` (Copyright Lean FRO, LLC; Apache
//! 2.0): the definitions of the docstring extensions' module referenced from outside it (the rest
//! is evidenced unreferenced in ports.txt).

use lean_obj::{LString, Obj, Value};
use lean_types::init::prelude::{Monad, NameView, Syntax, SyntaxView, TSyntax};
use lean_types::lean::exception::MonadError;
use lean_types::prelude::*;

/// Whether `n` is `Lean.Parser.Command.commentBody`.
fn is_comment_body(n: &lean_types::init::prelude::Name) -> bool {
    let mut parts = Vec::new();
    let mut n = n.clone();
    loop {
        let next = match n.view() {
            NameView::Str { pre, str } => {
                parts.push(str.as_str().to_string());
                pre.clone()
            }
            NameView::Anonymous => break,
            _ => return false,
        };
        n = next;
    }
    parts == ["commentBody", "Command", "Parser", "Lean"]
}

/// `getDocStringText stx`: the text of a Markdown doc comment's body
/// (`commentBody #[.atom _ text, _]`), else `throwErrorAt stx "unexpected doc string{indentD stx}"`.
pub fn get_doc_string_text(inst_monad: Monad<Obj>, inst_error: MonadError<Obj>, stx: TSyntax) -> Obj {
    let raw = Syntax::from_obj(stx.into_obj());
    let body = lean_calls::init::prelude::get_arg(&raw, &lean_obj::Nat::from_u64(1));
    if let SyntaxView::Node { kind, args, .. } = body.view()
        && is_comment_body(kind)
        && args.len() == 2
        && let Some(SyntaxView::Atom { val, .. }) = args.get(0).map(|a| a.view())
    {
        let text: LString = val.clone();
        let pure = lean_obj::closure::Closure::cast_ref(inst_monad.to_applicative().to_pure().pure());
        return pure.apply2(Obj::boxed(0), text.into_obj());
    }
    let msg = lean_types::lean::message::MessageData::compose(
        lean_calls::lean::message::string_to_message_data(LString::new("unexpected doc string")),
        lean_calls::lean::message::indent_d(lean_calls::lean::message::of_syntax(raw.clone())),
    );
    lean_calls::lean::exception::throw_error_at(inst_monad, inst_error, raw, msg)
}
