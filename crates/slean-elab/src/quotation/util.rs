//! Port of Lean v4.36.0's `src/Lean/Elab/Quotation/Util.lean` (Copyright (c) 2020 Sebastian
//! Ullrich, Apache 2.0): the pattern variables of syntax patterns.

use crate::quot::{arg, is_of_kind, matches_null, name};
use lean_obj::{LArray, LString, LeanLazy, Obj};
use lean_types::init::prelude::{Name, Syntax, SyntaxApi, SyntaxView, TSyntax};
use lean_types::lean::exception::Exception;
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::monad::TermM;
use lean_types::{Option as LOption, OptionApi};

lean_obj::import! {
    /// `throwErrorAt ref msg` at `TermElabM`, as compiled `getAntiquotationIds` specializes it.
    fn throw_error_at(m: &mut TermM<'_>, r#ref: &Syntax, msg: MessageData) -> Result<Obj, Exception> =
        "l_Lean_throwErrorAt___at___00Lean_Elab_Term_Quotation_getAntiquotationIds_spec__0___redArg"(r#ref, msg, m..6);
}

static HOLE: LeanLazy<Name> = LeanLazy::new(|| name(&["Lean", "Parser", "Term", "hole"]));
static IDENT: LeanLazy<Name> = LeanLazy::new(|| name(&["ident"]));
static NAMED_PATTERN: LeanLazy<Name> =
    LeanLazy::new(|| name(&["Lean", "Parser", "Term", "namedPattern"]));
static CHOICE: LeanLazy<Name> = LeanLazy::new(|| name(&["choice"]));

fn text(s: &str) -> MessageData {
    lean_calls::lean::message::string_to_message_data(LString::new(s))
}

fn fail<T>(m: &mut TermM<'_>, r: &Syntax, msg: MessageData) -> Result<T, Exception> {
    throw_error_at(m, r, msg)?;
    unreachable!("throwErrorAt returns no value")
}

/// `for stx in stx.topDown (firstChoiceOnly := true)`: the nodes in pre-order, a choice node's
/// first alternative only.
fn top_down_first_choice(stx: &Syntax, out: &mut Vec<Syntax>) {
    out.push(stx.clone());
    if let SyntaxView::Node { kind, args: a, .. } = stx.view() {
        if lean_calls::init::prelude::name_beq(kind, CHOICE.get()) {
            // `args[0]!`
            let first = a.iter().next().cloned().unwrap_or_else(Syntax::missing);
            top_down_first_choice(&first, out);
        } else {
            for c in a.iter() {
                top_down_first_choice(c, out);
            }
        }
    }
}

/// `getAntiquotationIds stx`: the identifiers of the antiquotations of `stx`.
pub fn get_antiquotation_ids(m: &mut TermM<'_>, stx: Syntax) -> Result<LArray<TSyntax>, Exception> {
    let mut ids = Vec::new();
    let mut nodes = Vec::new();
    top_down_first_choice(&stx, &mut nodes);
    for s in nodes {
        if (lean_calls::lean::syntax::is_antiquot(&s)
            || lean_calls::lean::syntax::is_token_antiquot(s.clone()))
            && !lean_calls::lean::syntax::is_escaped_antiquot(&s)
        {
            let anti = lean_calls::lean::syntax::get_antiquot_term(&s);
            if lean_calls::init::prelude::is_ident(&anti) {
                ids.push(TSyntax::from_obj(lean_obj::Value::into_obj(anti)));
            } else if is_of_kind(&anti, HOLE.get()) {
            } else {
                return fail(m, &s, text("complex antiquotation not allowed here"));
            }
        }
    }
    Ok(LArray::from_vec(ids))
}

/// `getPatternVars stx`: the pattern variables (as identifiers) of a syntax pattern.
pub fn get_pattern_vars(m: &mut TermM<'_>, stx: Syntax) -> Result<LArray<Syntax>, Exception> {
    if lean_calls::lean::syntax::is_quot(&stx) {
        let ids = get_antiquotation_ids(m, stx)?;
        return Ok(LArray::from_vec(
            ids.iter()
                .map(|i| Syntax::from_obj(lean_obj::Value::into_obj(i.clone())))
                .collect(),
        ));
    }
    // `(_)`
    if is_of_kind(&stx, HOLE.get()) {
        return Ok(LArray::new());
    }
    // `($id:ident)`
    if is_of_kind(&stx, IDENT.get()) {
        return Ok(LArray::from_vec(vec![stx]));
    }
    // `($id:ident@$e)`
    if is_of_kind(&stx, NAMED_PATTERN.get())
        && is_of_kind(&arg(&stx, 0), IDENT.get())
        && matches_null(&arg(&stx, 2), 0)
    {
        let id = arg(&stx, 0);
        let vars = get_pattern_vars(m, arg(&stx, 3))?;
        return Ok(vars.push(id));
    }
    let msg = MessageData::compose(
        text("unsupported pattern in syntax match"),
        lean_calls::lean::message::indent_d(lean_calls::lean::message::of_syntax(stx.clone())),
    );
    fail(m, &stx, msg)
}

/// `getPatternsVars pats`.
pub fn get_patterns_vars(
    m: &mut TermM<'_>,
    pats: &LArray<Syntax>,
) -> Result<LArray<Syntax>, Exception> {
    let mut vars: Vec<Syntax> = Vec::new();
    for pat in pats.iter() {
        vars.extend(get_pattern_vars(m, pat.clone())?.iter().cloned());
    }
    Ok(LArray::from_vec(vars))
}

/// `getAntiquotKindSpec? antiquot`: the `"term"` atom of `$e:term`, if present.
pub fn get_antiquot_kind_spec_q(antiquot: &Syntax) -> LOption<Syntax> {
    let n = arg(&arg(antiquot, 3), 1);
    if lean_calls::init::prelude::is_missing(&n) {
        LOption::none()
    } else {
        LOption::some(n)
    }
}
