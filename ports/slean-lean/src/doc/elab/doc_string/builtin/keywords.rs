//! Port of Lean v4.36.0's `src/Lean/Elab/DocString/Builtin/Keywords.lean` (Copyright Lean FRO,
//! LLC; Apache 2.0) on the safe API: finding the syntax kinds whose parsers contain or start with
//! given atoms, for the `kw` roles and their code suggestions.
//!
//! The roles' argument wrappers, `namedParserHasAtomPrefixUnsafe` and
//! `parserDescrNameHasAtomsUnsafe` (`evalConst`) stay compiled.

use crate::doc::elab::doc_string as ds;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::ParserDescr;
use lean_types::init::prelude::{
    Name, NameApi, Syntax, SyntaxApi, SyntaxView, TSyntax, TSyntaxApi,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprApi, ExprView, LiteralView};
use lean_types::monad::{MetaM, TermM};
use lean_types::prelude::*;
use lean_types::{List, ListApi, Option as LOption, OptionApi, Prod, ProdApi};

type R<T> = Result<T, Exception>;

names! {
    PD_NODE = "Lean.ParserDescr.node";
    PD_TRAILING_NODE = "Lean.ParserDescr.trailingNode";
    PD_UNARY = "Lean.ParserDescr.unary";
    PD_BINARY = "Lean.ParserDescr.binary";
    PD_NON_RESERVED_SYMBOL = "Lean.ParserDescr.nonReservedSymbol";
    PD_SYMBOL = "Lean.ParserDescr.symbol";
    PD_CONST = "Lean.ParserDescr.const";
    P_WITH_ANTIQUOT = "Lean.Parser.withAntiquot";
    P_LEADING_NODE = "Lean.Parser.leadingNode";
    H_AND_THEN = "HAndThen.hAndThen";
    P_NON_RESERVED_SYMBOL = "Lean.Parser.nonReservedSymbol";
    P_SYMBOL = "Lean.Parser.symbol";
    P_WITH_CACHE = "Lean.Parser.withCache";
    P_SKIP = "Lean.Parser.skip";
    P_ANDTHEN = "Lean.Parser.andthen";
    P_ORELSE = "Lean.Parser.orelse";
    P_OPTIONAL = "Lean.Parser.optional";
    P_MANY = "Lean.Parser.many";
    P_PP_SPACE = "Lean.Parser.ppSpace";
    P_PP_LINE = "Lean.Parser.ppLine";
    P_PP_HARD_SPACE = "Lean.Parser.ppHardSpace";
}

/// `e.getAppFnArgs`.
fn app_fn_args(e: &Expr) -> (Name, Vec<Expr>) {
    let p = crate::data::vocab::expr::get_app_fn_args(e.clone());
    (p.fst().clone(), p.snd().iter().cloned().collect())
}

/// `.lit (.strVal s)`'s string.
fn str_lit(e: &Expr) -> Option<&LString> {
    match e.view() {
        ExprView::Lit { a0 } => match a0.view() {
            LiteralView::StrVal { val } => Some(val),
            _ => None,
        },
        _ => None,
    }
}

/// `.app _ (.lit (.strVal s))`'s string.
fn app_str_lit(e: &Expr) -> Option<&LString> {
    match e.view() {
        ExprView::App { arg, .. } => str_lit(arg),
        _ => None,
    }
}

/// `Char.isWhitespace` (ASCII space, tab, carriage return and newline).
fn is_ws(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\r' | '\n')
}

/// `tk.trimAscii == atom.toSlice`.
fn trim_eq(tk: &str, atom: &str) -> bool {
    tk.trim_matches(is_ws) == atom
}

fn is(f: &Name, n: &'static lean_obj::LeanLazy<Name>, args: &[Expr], arity: usize) -> bool {
    args.len() == arity && *f == *n.get()
}

/// `Meta.whnf e`.
fn whnf(m: &mut MetaM<'_>, e: Expr) -> R<Expr> {
    crate::meta::whnf::exports::whnf_imp(m, e)
}

/// `.app (.const ``ParserDescr.const []) (toExpr ``Parser.skip)`.
fn skip_descr_expr() -> Expr {
    Expr::app(
        Expr::r#const(PD_CONST.get().clone(), List::nil()),
        crate::data::vocab::to_expr::name_to_expr_aux(P_SKIP.get().clone()),
    )
}

/// `mkApp3 (.const ``ParserDescr.binary []) (toExpr ``Parser.andthen) r p2`.
fn andthen_descr_expr(r: Expr, p2: Expr) -> Expr {
    let f = Expr::r#const(PD_BINARY.get().clone(), List::nil());
    let f = Expr::app(
        f,
        crate::data::vocab::to_expr::name_to_expr_aux(P_ANDTHEN.get().clone()),
    );
    Expr::app(Expr::app(f, r), p2)
}

/// `containsAtom e atom`: the syntax descriptor's value contains the atom.
pub fn contains_atom_r(m: &mut MetaM<'_>, e: Expr, atom: &LString) -> R<bool> {
    contains_atom_attempt_r(m, atom, e, true)
}

/// `containsAtom.attempt atom p tryWhnf`.
pub fn contains_atom_attempt_r(
    m: &mut MetaM<'_>,
    atom: &LString,
    p: Expr,
    try_whnf: bool,
) -> R<bool> {
    let (f, a) = app_fn_args(&p);
    let atom_s = atom.as_str();
    if is(&f, &PD_NODE, &a, 3) {
        return contains_atom_r(m, a[2].clone(), atom);
    }
    if is(&f, &PD_TRAILING_NODE, &a, 4) {
        return contains_atom_r(m, a[3].clone(), atom);
    }
    if is(&f, &PD_UNARY, &a, 2) && app_str_lit(&a[0]).is_some() {
        return contains_atom_r(m, a[1].clone(), atom);
    }
    if is(&f, &PD_BINARY, &a, 3) && app_str_lit(&a[0]).is_some_and(|s| s.as_str() == "andthen") {
        return contains_atom_r(m, a[1].clone(), atom);
    }
    if is(&f, &PD_NON_RESERVED_SYMBOL, &a, 2) {
        if let Some(tk) = str_lit(&a[0]) {
            return Ok(trim_eq(tk.as_str(), atom_s));
        }
    }
    if is(&f, &PD_SYMBOL, &a, 1) {
        if let Some(tk) = str_lit(&a[0]) {
            return Ok(trim_eq(tk.as_str(), atom_s));
        }
    }
    if is(&f, &P_WITH_ANTIQUOT, &a, 2) {
        return contains_atom_r(m, a[1].clone(), atom);
    }
    if is(&f, &P_LEADING_NODE, &a, 3) {
        return contains_atom_r(m, a[2].clone(), atom);
    }
    if is(&f, &H_AND_THEN, &a, 6) {
        if contains_atom_r(m, a[4].clone(), atom)? {
            return Ok(true);
        }
        return contains_atom_r(m, a[5].clone(), atom);
    }
    if is(&f, &P_NON_RESERVED_SYMBOL, &a, 2) {
        if let Some(tk) = str_lit(&a[0]) {
            return Ok(trim_eq(tk.as_str(), atom_s));
        }
    }
    if is(&f, &P_SYMBOL, &a, 1) {
        if let Some(tk) = str_lit(&a[0]) {
            return Ok(trim_eq(tk.as_str(), atom_s));
        }
        return Ok(false);
    }
    if is(&f, &P_WITH_CACHE, &a, 2) {
        return contains_atom_r(m, a[1].clone(), atom);
    }
    if try_whnf {
        let p = whnf(m, p)?;
        contains_atom_attempt_r(m, atom, p, false)
    } else {
        Ok(false)
    }
}

/// `containsAtom' e atom`: when the descriptor's value contains the atom, the residual value after
/// it.
pub fn contains_atom_prime_r(m: &mut MetaM<'_>, e: Expr, atom: &LString) -> R<Option<Expr>> {
    contains_atom_prime_attempt_r(m, atom, e, true)
}

/// `containsAtom'.attempt atom p tryWhnf`.
pub fn contains_atom_prime_attempt_r(
    m: &mut MetaM<'_>,
    atom: &LString,
    p: Expr,
    try_whnf: bool,
) -> R<Option<Expr>> {
    let (f, a) = app_fn_args(&p);
    let atom_s = atom.as_str();
    if is(&f, &PD_NODE, &a, 3) {
        return contains_atom_prime_r(m, a[2].clone(), atom);
    }
    if is(&f, &PD_TRAILING_NODE, &a, 4) {
        return contains_atom_prime_r(m, a[3].clone(), atom);
    }
    if is(&f, &PD_UNARY, &a, 2) && app_str_lit(&a[0]).is_some() {
        return contains_atom_prime_r(m, a[1].clone(), atom);
    }
    let tk = if is(&f, &PD_NON_RESERVED_SYMBOL, &a, 2) || is(&f, &P_NON_RESERVED_SYMBOL, &a, 2) {
        str_lit(&a[0])
    } else if is(&f, &PD_SYMBOL, &a, 1) || is(&f, &P_SYMBOL, &a, 1) {
        str_lit(&a[0])
    } else {
        None
    };
    if let Some(tk) = tk {
        return Ok(trim_eq(tk.as_str(), atom_s).then(skip_descr_expr));
    }
    if is(&f, &P_WITH_ANTIQUOT, &a, 2) {
        return contains_atom_prime_r(m, a[1].clone(), atom);
    }
    if is(&f, &P_LEADING_NODE, &a, 3) {
        return contains_atom_prime_r(m, a[2].clone(), atom);
    }
    let pair = if is(&f, &H_AND_THEN, &a, 6) {
        Some((a[4].clone(), a[5].clone()))
    } else if is(&f, &PD_BINARY, &a, 3)
        && app_str_lit(&a[0]).is_some_and(|s| s.as_str() == "andthen")
    {
        Some((a[1].clone(), a[2].clone()))
    } else {
        None
    };
    if let Some((p1, p2)) = pair {
        if let Some(r) = contains_atom_prime_r(m, p1, atom)? {
            return Ok(Some(andthen_descr_expr(r, p2)));
        }
        return contains_atom_prime_r(m, p2, atom);
    }
    if is(&f, &P_SYMBOL, &a, 1) {
        return Ok(None);
    }
    if is(&f, &P_WITH_CACHE, &a, 2) {
        return contains_atom_prime_r(m, a[1].clone(), atom);
    }
    if try_whnf {
        let p = whnf(m, p)?;
        contains_atom_prime_attempt_r(m, atom, p, false)
    } else {
        Ok(None)
    }
}

/// `canEpsilon e`: the descriptor's value may parse no input (conservatively false).
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Keywords.0.Lean.Doc.canEpsilon",
    boxed
)]
pub fn can_epsilon(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
    can_epsilon_attempt(m, e, true)
}

/// `canEpsilon.attempt p tryWhnf`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Keywords.0.Lean.Doc.canEpsilon.attempt",
    boxed
)]
pub fn can_epsilon_attempt(m: &mut MetaM<'_>, p: Expr, try_whnf: bool) -> R<bool> {
    let (f, a) = app_fn_args(&p);
    if is(&f, &PD_NODE, &a, 3) {
        return can_epsilon(m, a[2].clone());
    }
    if is(&f, &PD_TRAILING_NODE, &a, 4) {
        return can_epsilon(m, a[3].clone());
    }
    if is(&f, &PD_UNARY, &a, 2) && app_str_lit(&a[0]).is_some() {
        return can_epsilon(m, a[1].clone());
    }
    if (is(&f, &PD_NON_RESERVED_SYMBOL, &a, 2) && str_lit(&a[0]).is_some())
        || is(&f, &PD_SYMBOL, &a, 1)
        || is(&f, &P_SYMBOL, &a, 1)
        || is(&f, &P_NON_RESERVED_SYMBOL, &a, 2)
    {
        return Ok(false);
    }
    if is(&f, &P_WITH_ANTIQUOT, &a, 2) {
        return can_epsilon(m, a[1].clone());
    }
    if is(&f, &P_LEADING_NODE, &a, 3) {
        return can_epsilon(m, a[2].clone());
    }
    let pair = if is(&f, &H_AND_THEN, &a, 6) {
        Some((a[4].clone(), a[5].clone()))
    } else if is(&f, &PD_BINARY, &a, 3)
        && app_str_lit(&a[0]).is_some_and(|s| s.as_str() == "andthen")
    {
        Some((a[1].clone(), a[2].clone()))
    } else {
        None
    };
    if let Some((p1, p2)) = pair {
        if !can_epsilon(m, p1)? {
            return Ok(false);
        }
        return can_epsilon(m, p2);
    }
    if is(&f, &P_WITH_CACHE, &a, 2) {
        return can_epsilon(m, a[1].clone());
    }
    if try_whnf {
        let p = whnf(m, p)?;
        can_epsilon_attempt(m, p, false)
    } else {
        Ok(false)
    }
}

/// `startsWithAtom? e atom`: when the descriptor's value begins with the atom, the residual value
/// after it.
pub fn starts_with_atom_q_r(m: &mut MetaM<'_>, e: Expr, atom: &LString) -> R<Option<Expr>> {
    starts_with_atom_q_attempt_r(m, atom, e, true)
}

/// `startsWithAtom?.attempt atom p tryWhnf`.
pub fn starts_with_atom_q_attempt_r(
    m: &mut MetaM<'_>,
    atom: &LString,
    p: Expr,
    try_whnf: bool,
) -> R<Option<Expr>> {
    let (f, a) = app_fn_args(&p);
    let atom_s = atom.as_str();
    if is(&f, &PD_NODE, &a, 3) {
        return starts_with_atom_q_r(m, a[2].clone(), atom);
    }
    if is(&f, &PD_TRAILING_NODE, &a, 4) {
        return starts_with_atom_q_r(m, a[3].clone(), atom);
    }
    if is(&f, &PD_UNARY, &a, 2) && app_str_lit(&a[0]).is_some() {
        return starts_with_atom_q_r(m, a[1].clone(), atom);
    }
    let tk = if is(&f, &PD_NON_RESERVED_SYMBOL, &a, 2) || is(&f, &P_NON_RESERVED_SYMBOL, &a, 2) {
        str_lit(&a[0])
    } else if is(&f, &PD_SYMBOL, &a, 1) || is(&f, &P_SYMBOL, &a, 1) {
        str_lit(&a[0])
    } else {
        None
    };
    if let Some(tk) = tk {
        return Ok(trim_eq(tk.as_str(), atom_s).then(skip_descr_expr));
    }
    if is(&f, &P_WITH_ANTIQUOT, &a, 2) {
        return starts_with_atom_q_r(m, a[1].clone(), atom);
    }
    if is(&f, &P_LEADING_NODE, &a, 3) {
        return starts_with_atom_q_r(m, a[2].clone(), atom);
    }
    let pair = if is(&f, &H_AND_THEN, &a, 6) {
        Some((a[4].clone(), a[5].clone()))
    } else if is(&f, &PD_BINARY, &a, 3)
        && app_str_lit(&a[0]).is_some_and(|s| s.as_str() == "andthen")
    {
        Some((a[1].clone(), a[2].clone()))
    } else {
        None
    };
    if let Some((p1, p2)) = pair {
        if let Some(r) = starts_with_atom_q_r(m, p1.clone(), atom)? {
            return Ok(Some(andthen_descr_expr(r, p2)));
        }
        if can_epsilon(m, p1)? {
            return starts_with_atom_q_r(m, p2, atom);
        }
        return Ok(None);
    }
    if is(&f, &P_SYMBOL, &a, 1) {
        return Ok(None);
    }
    if is(&f, &P_WITH_CACHE, &a, 2) {
        return starts_with_atom_q_r(m, a[1].clone(), atom);
    }
    if try_whnf {
        let p = whnf(m, p)?;
        starts_with_atom_q_attempt_r(m, atom, p, false)
    } else {
        Ok(None)
    }
}

/// `startsWithAtoms? e atoms`: the residual value after the atoms when it begins with them.
pub fn starts_with_atoms_q_r(m: &mut MetaM<'_>, e: Expr, atoms: &[LString]) -> R<Option<Expr>> {
    match atoms.split_first() {
        None => Ok(Some(e)),
        Some((a, rest)) => match starts_with_atom_q_r(m, e, a)? {
            Some(e2) => starts_with_atoms_q_r(m, e2, rest),
            None => Ok(None),
        },
    }
}

/// `exprContainsAtoms e atoms`: the value contains the atoms in sequence.
pub fn expr_contains_atoms_r(m: &mut MetaM<'_>, e: Expr, atoms: &[LString]) -> R<bool> {
    match atoms.split_first() {
        None => Ok(true),
        Some((a, rest)) => match contains_atom_prime_r(m, e, a)? {
            Some(e2) => {
                if starts_with_atoms_q_r(m, e2.clone(), rest)?.is_some() {
                    return Ok(true);
                }
                expr_contains_atoms_r(m, e2, atoms)
            }
            None => Ok(false),
        },
    }
}

/// The atoms of a list-of-strings object.
fn list_strings(l: &List<LString>) -> Vec<LString> {
    l.iter().cloned().collect()
}

/// `isAtoms atoms stx`: the syntax's atoms, ignoring missing nodes, start with `atoms`.
pub fn is_atoms_r(atoms: &[LString], stx: &Syntax) -> bool {
    let mut st: Vec<LString> = atoms.to_vec();
    st.reverse();
    is_atoms_go(&mut st, vec![stx.clone()])
}

/// `isAtoms.go stxs`, the remaining atoms in `st` (reversed, the next one last).
fn is_atoms_go(st: &mut Vec<LString>, stxs: Vec<Syntax>) -> bool {
    let mut stack: std::collections::VecDeque<Syntax> = stxs.into();
    loop {
        let Some(a) = st.last().cloned() else {
            return true;
        };
        let Some(s) = stack.pop_front() else {
            return false;
        };
        match s.view() {
            SyntaxView::Ident { .. } => return false,
            SyntaxView::Atom { val, .. } => {
                if a.as_str().trim_matches(is_ws) == val.as_str().trim_matches(is_ws) {
                    st.pop();
                } else {
                    return false;
                }
            }
            SyntaxView::Missing => {}
            SyntaxView::Node { args, .. } => {
                let args: Vec<Syntax> = args.iter().cloned().collect();
                for x in args.into_iter().rev() {
                    stack.push_front(x);
                }
            }
            SyntaxView::_Phantom(..) => unreachable!(),
        }
    }
}

/// `parserDescrCanEps p`: the descriptor may parse no input.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Keywords.0.Lean.Doc.parserDescrCanEps",
    boxed
)]
pub fn parser_descr_can_eps(p: &ParserDescr) -> bool {
    use lean_types::init::prelude::ParserDescrView as V;
    match p.view() {
        V::Node { p, .. } | V::TrailingNode { p, .. } => parser_descr_can_eps(p),
        V::Binary { name, p1, p2 } if *name == *P_ANDTHEN.get() => {
            parser_descr_can_eps(p1) && parser_descr_can_eps(p2)
        }
        V::Binary { name, p1, p2 } if *name == *P_ORELSE.get() => {
            parser_descr_can_eps(p1) || parser_descr_can_eps(p2)
        }
        V::Const { name } => {
            *name == *P_SKIP.get()
                || *name == *P_PP_SPACE.get()
                || *name == *P_PP_LINE.get()
                || *name == *P_PP_HARD_SPACE.get()
        }
        V::Unary { name, .. } => *name == *P_OPTIONAL.get() || *name == *P_MANY.get(),
        _ => false,
    }
}

/// `parserHasAtomPrefix atoms p`: the parser, run on the atoms joined by spaces, produces syntax
/// that starts with them.
pub fn parser_has_atom_prefix_r(
    t: &mut TermM<'_>,
    atoms: &List<LString>,
    p: &lean_types::lean::parser::types::Parser,
) -> R<bool> {
    use crate::core::rt::CoreOps;
    use lean_types::lean::parser::types::{
        InputContext, InputContextApi, ParserApi, ParserModuleContext, ParserModuleContextApi,
        ParserStateApi,
    };
    let atoms_v = list_strings(atoms);
    let joined = atoms_v
        .iter()
        .map(|a| a.as_str())
        .collect::<Vec<_>>()
        .join(" ");
    let s_str = LString::new(&joined);
    let env = t.inner().inner().env();
    let options = ds::term_get_options(t);
    let s = crate::parser::safe::entries2::mk_parser_state(&s_str);
    let s = crate::parser::safe::entries::parser_state_push_syntax(s, Syntax::missing());
    let ictx = InputContext::mk(
        s_str.clone(),
        LString::new(""),
        crate::data::data::position::of_string(s_str.clone()),
        lean_types::init::prelude::PosRaw::mk(Nat::small(joined.len())),
    );
    let pmctx = ParserModuleContext::mk(env.clone(), options, Name::anonymous(), List::nil());
    let s = crate::parser::safe::entries::parser_fn_run(
        p.r#fn().clone(),
        ictx,
        pmctx,
        crate::parser::safe::entries2::get_token_table(env),
        s,
    );
    let stack = s.stx_stack();
    let size = crate::parser::safe::entries::syntax_stack_size(stack);
    let args = crate::parser::safe::entries::syntax_stack_extract(stack, &Nat::small(1), &size);
    let node = slean_init::core_data::init::prelude::mk_null_node(args);
    Ok(is_atoms_r(&atoms_v, &node))
}

/// `.const ``Parser.skip`.
fn skip_descr() -> ParserDescr {
    use lean_types::init::prelude::ParserDescrApi;
    ParserDescr::r#const(P_SKIP.get().clone())
}

/// `parserDescrHasAtom atom p`: when the descriptor contains the atom, the residual descriptor after
/// it.
pub fn parser_descr_has_atom_r(
    t: &mut TermM<'_>,
    atom: &LString,
    p: &ParserDescr,
) -> R<LOption<ParserDescr>> {
    use lean_types::init::prelude::{ParserDescrApi, ParserDescrView as V};
    match p.view() {
        V::Node { p, .. } | V::TrailingNode { p, .. } | V::Unary { p, .. } => {
            parser_descr_has_atom_r(t, atom, p)
        }
        V::NonReservedSymbol { val: tk, .. } | V::Symbol { val: tk } => {
            Ok(if trim_eq(tk.as_str(), atom.as_str()) {
                LOption::some(skip_descr())
            } else {
                LOption::none()
            })
        }
        V::Binary { name, p1, p2 } if *name == *P_ANDTHEN.get() => {
            if let Some(p1q) = parser_descr_has_atom_r(t, atom, p1)?.get().cloned() {
                Ok(LOption::some(ParserDescr::binary(
                    P_ANDTHEN.get().clone(),
                    p1q,
                    p2.clone(),
                )))
            } else {
                parser_descr_has_atom_r(t, atom, p2)
            }
        }
        V::Binary { name, p1, p2 } if *name == *P_ORELSE.get() => {
            let p1q = parser_descr_has_atom_r(t, atom, p1)?;
            let p2q = parser_descr_has_atom_r(t, atom, p2)?;
            Ok(match (p1q.get(), p2q.get()) {
                (Some(x), Some(y)) => LOption::some(ParserDescr::binary(
                    P_ORELSE.get().clone(),
                    x.clone(),
                    y.clone(),
                )),
                (Some(_), None) => p1q,
                (None, Some(_)) => p2q,
                (None, None) => LOption::none(),
            })
        }
        _ => Ok(LOption::none()),
    }
}

/// `parserDescrStartsWithAtom atom p`: when the descriptor begins with the atom, the residual
/// descriptor after it.
pub fn parser_descr_starts_with_atom_r(
    t: &mut TermM<'_>,
    atom: &LString,
    p: &ParserDescr,
) -> R<LOption<ParserDescr>> {
    use lean_types::init::prelude::{ParserDescrApi, ParserDescrView as V};
    match p.view() {
        V::Node { p, .. } | V::TrailingNode { p, .. } | V::Unary { p, .. } => {
            parser_descr_starts_with_atom_r(t, atom, p)
        }
        V::NonReservedSymbol { val: tk, .. } | V::Symbol { val: tk } => {
            Ok(if trim_eq(tk.as_str(), atom.as_str()) {
                LOption::some(skip_descr())
            } else {
                LOption::none()
            })
        }
        V::Binary { name, p1, p2 } if *name == *P_ANDTHEN.get() => {
            if let Some(p1q) = parser_descr_starts_with_atom_r(t, atom, p1)?.get().cloned() {
                Ok(LOption::some(ParserDescr::binary(
                    P_ANDTHEN.get().clone(),
                    p1q,
                    p2.clone(),
                )))
            } else if parser_descr_can_eps(p1) {
                parser_descr_starts_with_atom_r(t, atom, p2)
            } else {
                Ok(LOption::none())
            }
        }
        V::Binary { name, p1, p2 } if *name == *P_ORELSE.get() => {
            let p1q = parser_descr_has_atom_r(t, atom, p1)?;
            let p2q = parser_descr_has_atom_r(t, atom, p2)?;
            Ok(match (p1q.get(), p2q.get()) {
                (Some(x), Some(y)) => LOption::some(ParserDescr::binary(
                    P_ORELSE.get().clone(),
                    x.clone(),
                    y.clone(),
                )),
                (Some(_), None) => p1q,
                (None, Some(_)) => p2q,
                (None, None) => LOption::none(),
            })
        }
        _ => Ok(LOption::none()),
    }
}

/// `parserDescrStartsWithAtoms atoms p`.
pub fn parser_descr_starts_with_atoms_r(
    t: &mut TermM<'_>,
    atoms: &List<LString>,
    p: &ParserDescr,
) -> R<bool> {
    let atoms_v = list_strings(atoms);
    let mut p = p.clone();
    for a in atoms_v.iter() {
        match parser_descr_starts_with_atom_r(t, a, &p)?.get().cloned() {
            Some(p2) => p = p2,
            None => return Ok(false),
        }
    }
    Ok(true)
}

/// `parserDescrHasAtoms atoms p`: the descriptor contains the atoms in sequence.
pub fn parser_descr_has_atoms_r(
    t: &mut TermM<'_>,
    atoms: &List<LString>,
    p: &ParserDescr,
) -> R<bool> {
    let atoms_v = list_strings(atoms);
    let Some((a, _)) = atoms_v.split_first() else {
        return Ok(true);
    };
    let rest = list_tail(atoms);
    match parser_descr_has_atom_r(t, a, p)?.get().cloned() {
        Some(p2) => {
            if parser_descr_starts_with_atoms_r(t, &rest, &p2)? {
                Ok(true)
            } else {
                parser_descr_has_atoms_r(t, atoms, &p2)
            }
        }
        None => Ok(false),
    }
}

/// The list without its head.
fn list_tail(l: &List<LString>) -> List<LString> {
    List::from_vec(l.iter().skip(1).cloned().collect())
}

/// `kindHasAtoms k atoms`: the syntax kind's parser contains the atoms in sequence.
pub fn kind_has_atoms_r(t: &mut TermM<'_>, k: Name, atoms: &List<LString>) -> R<bool> {
    use crate::core::rt::CoreOps;
    names! {
        PARSER_T = "Lean.Parser.Parser";
        PARSER_DESCR_T = "Lean.ParserDescr";
    }
    let env = t.inner().inner().env();
    let Some(ci) = crate::env::environment::find_q(env, k.clone(), false)
        .get()
        .cloned()
    else {
        return Ok(false);
    };
    if let Some(d) = crate::data::vocab::declaration::value_q(ci.clone(), false)
        .get()
        .cloned()
    {
        let atoms_v = list_strings(atoms);
        if expr_contains_atoms_r(t.inner_mut(), d, &atoms_v)? {
            return Ok(true);
        }
    } else {
        let ty = crate::data::vocab::declaration::ci_type(&ci);
        if ty == Expr::r#const(PARSER_T.get().clone(), List::nil()) {
            if named_parser_has_atom_prefix_unsafe(t, atoms.clone(), k)? {
                return Ok(true);
            }
        } else if ty == Expr::r#const(PARSER_DESCR_T.get().clone(), List::nil()) {
            if parser_descr_name_has_atoms_unsafe(t, atoms.clone(), k)? {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// The kinds of a syntax category, in `for (k, _) in kinds` order.
fn category_kinds(cat: &lean_types::lean::parser::basic::ParserCategory) -> Vec<Name> {
    use lean_types::lean::parser::basic::ParserCategoryApi;
    use slean_rt::containers::PersistentHashMapExt;
    cat.kinds().foldl(Vec::new(), |mut acc, k, _| {
        acc.push(k.clone());
        acc
    })
}

/// `withAtoms cat atoms`: the kinds of the category whose parsers contain the atoms in sequence.
pub fn with_atoms_r(t: &mut TermM<'_>, cat: &Name, atoms: &List<LString>) -> R<LArray<Name>> {
    use crate::core::rt::CoreOps;
    use lean_types::lean::parser::extension::StateApi;
    use slean_rt::containers::PersistentHashMapExt;
    let env = t.inner().inner().env();
    let st = crate::parser::safe::extension::ext_state(&env);
    let Some(cat_contents) = st.categories().find(cat).cloned() else {
        return Ok(LArray::new());
    };
    let mut found = Vec::new();
    for k in category_kinds(&cat_contents) {
        if kind_has_atoms_r(t, k.clone(), atoms)? {
            found.push(k);
        }
    }
    Ok(LArray::from_vec(found))
}

/// `withAtom cat atom`: the kinds of the category whose values contain the atom.
pub fn with_atom_r(
    m: &mut lean_types::monad::DocM<'_>,
    cat: &Name,
    atom: &LString,
) -> R<LArray<Name>> {
    use lean_types::lean::parser::extension::StateApi;
    use slean_rt::containers::PersistentHashMapExt;
    let env = ds::get_env(m);
    let st = crate::parser::safe::extension::ext_state(&env);
    let Some(cat_contents) = st.categories().find(cat).cloned() else {
        return Ok(LArray::new());
    };
    let mut found = Vec::new();
    for k in category_kinds(&cat_contents) {
        let d = crate::env::environment::find_q(env.clone(), k.clone(), false)
            .get()
            .cloned()
            .and_then(|ci| {
                crate::data::vocab::declaration::value_q(ci, false)
                    .get()
                    .cloned()
            });
        if let Some(d) = d {
            let atom = atom.clone();
            if ds::lift(m, |t| contains_atom_r(t.inner_mut(), d, &atom))? {
                found.push(k);
            }
        }
    }
    Ok(LArray::from_vec(found))
}

/// `suggestKw code`: a `kw` suggestion for each kind, in any category, whose parser contains the
/// code's whitespace-separated atoms.
pub fn suggest_kw_r(m: &mut lean_types::monad::DocM<'_>, code: &TSyntax) -> R<LArray<Obj>> {
    use lean_types::lean::elab::doc_string::{CodeSuggestion, CodeSuggestionApi};
    use lean_types::lean::parser::extension::StateApi;
    use slean_rt::containers::PersistentHashMapExt;
    names! {
        KW = "Lean.Doc.kw";
    }
    let text = crate::parser::safe::doc_syntax::entries::get_verso_code(code);
    let atoms = split_whitespace_list(&text);
    let env = ds::get_env(m);
    let st = crate::parser::safe::extension::ext_state(&env);
    let cats: Vec<Name> = st.categories().foldl(Vec::new(), |mut acc, k, _| {
        acc.push(k.clone());
        acc
    });
    let mut candidates: Vec<(Name, Name)> = Vec::new();
    for cat_name in cats {
        let which = {
            let (cat_name, atoms) = (cat_name.clone(), atoms.clone());
            ds::lift(m, |t| with_atoms_r(t, &cat_name, &atoms))?
        };
        candidates.extend(which.iter().map(|k| (cat_name.clone(), k.clone())));
    }
    let out = candidates
        .into_iter()
        .map(|(cat, of)| {
            let args = format!("(of := {})", ds::name_to_string(&of).as_str());
            let more = format!("(in `{}`)", ds::name_to_string(&cat).as_str());
            CodeSuggestion::mk(
                KW.get().clone(),
                LOption::some(LString::new(&args)),
                LOption::some(LString::new(&more)),
            )
            .into_obj()
        })
        .collect();
    Ok(LArray::from_vec(out))
}

/// `s.split Char.isWhitespace |>.toStringList`: the pieces between whitespace characters, empty
/// ones included.
pub fn split_whitespace_list(s: &LString) -> List<LString> {
    List::from_vec(s.as_str().split(is_ws).map(LString::new).collect())
}

/// `" ".intercalate atoms`.
fn join_atoms(atoms: &[LString]) -> String {
    atoms
        .iter()
        .map(|a| a.as_str())
        .collect::<Vec<_>>()
        .join(" ")
}

/// `kwImpl cat of suggest s`: the code element `s` as a reference to the single syntax kind (in
/// `cat`, or `of` itself) whose parser contains its atoms; an error when none or several do.
pub fn kw_impl_r(
    t: &mut TermM<'_>,
    cat: TSyntax,
    of: TSyntax,
    suggest: bool,
    s: TSyntax,
) -> R<ds::Inl> {
    use crate::core::rt::CoreOps;
    use crate::core::rt::message as msg;
    use crate::m;
    use lean_types::lean::doc_string::types::InlineApi;
    use lean_types::lean::parser::basic::ParserCategoryApi;
    use lean_types::lean::parser::extension::StateApi;
    use slean_rt::containers::PersistentHashMapExt;
    let text = crate::parser::safe::doc_syntax::entries::get_verso_code(&s);
    let atoms = split_whitespace_list(&text);
    let atoms_v = list_strings(&atoms);
    let env = t.inner().inner().env();
    let parsers = crate::parser::safe::extension::ext_state(&env);
    let cat_q = slean_init::core_data::init::prelude::syntax_get_id(cat.raw());
    let of_q = {
        let x = slean_init::core_data::init::prelude::syntax_get_id(of.raw());
        if matches!(x.view(), lean_types::init::prelude::NameView::Anonymous) {
            x
        } else {
            crate::elab::info_tree::main::realize_global_const_no_overload_with_info_entry(
                t.inner_mut().inner_mut(),
                of.raw().clone(),
                LOption::none(),
            )?
        }
    };
    let anonymous = |n: &Name| matches!(n.view(), lean_types::init::prelude::NameView::Anonymous);
    let cats: Vec<(Name, lean_types::lean::parser::basic::ParserCategory)> = if anonymous(&cat_q) {
        parsers.categories().foldl(Vec::new(), |mut acc, k, v| {
            acc.push((k.clone(), v.clone()));
            acc
        })
    } else if let Some(cat_impl) = parsers.categories().find(&cat_q) {
        vec![(cat_q.clone(), cat_impl.clone())]
    } else {
        let msg = m!("Syntax category `", msg::of_name(&cat_q), "` not found");
        return crate::doc::log::throw_error(t, msg);
    };
    let mut candidates: Vec<(Name, Name)> = Vec::new();
    for (cat_name, category) in cats {
        if !anonymous(&of_q) {
            if category.kinds().contains(&of_q) && kind_has_atoms_r(t, of_q.clone(), &atoms)? {
                candidates.push((cat_name, of_q.clone()));
            }
        } else {
            let which = with_atoms_r(t, &cat_name, &atoms)?;
            candidates.extend(which.iter().map(|k| (cat_name.clone(), k.clone())));
        }
    }
    let code = |s: &str| ds::Inl::code(LString::new(s));
    if candidates.is_empty() {
        let joined = join_atoms(&atoms_v);
        let msg = m!(
            "No syntax found with atoms `",
            ds::str_msg(LString::new(&joined)),
            "`"
        );
        crate::doc::log::log_error_at(t, s.raw(), msg)?;
        return Ok(code(&joined));
    }
    if candidates.len() > 1 {
        let choices = crate::data::vocab::message::message_and_list(List::from_vec(
            candidates
                .iter()
                .map(|(c, k)| {
                    m!(
                        crate::data::vocab::message_format::of_const_name_port(k.clone(), false),
                        " : ",
                        msg::of_name(c)
                    )
                })
                .collect(),
        ));
        let cat_suggs = kw_impl_category_suggestions_r(&cat_q, &candidates);
        let of_suggs = kw_impl_of_suggestions_r(t, &of_q, &candidates)?;
        let hint_text = if cat_suggs.is_empty() {
            if of_suggs.is_empty() {
                msg::of_str("")
            } else {
                msg::of_str("Specify the syntax kind:")
            }
        } else if of_suggs.is_empty() {
            msg::of_str("Specify the category:")
        } else {
            msg::of_str("Specify the category or syntax kind:")
        };
        let mut suggs = of_suggs;
        suggs.extend(cat_suggs);
        let hint = kw_impl_make_hint_r(t, hint_text, suggs)?;
        let joined = join_atoms(&atoms_v);
        let msg = m!(
            "Multiple syntax entries found with atoms `",
            ds::str_msg(LString::new(&joined)),
            "`: ",
            choices,
            hint.unwrap_or_else(|| msg::of_str(""))
        );
        crate::doc::log::log_error_at(t, s.raw(), msg)?;
        return Ok(ds::Inl::code(text));
    }
    let (cat_name, k) = candidates.swap_remove(0);
    crate::doc::elab::doc_string::add_const_info(
        t,
        |t| t,
        s.raw().clone(),
        k.clone(),
        LOption::none(),
    )?;
    if anonymous(&of_q) && suggest {
        let k2 =
            crate::env::resolve_name::direct::unresolve_name_global_avoiding_locals(t, &k, false)?;
        let sugg = format!(" (of := {})", ds::name_to_string(&k2).as_str());
        if let Some(h) = kw_impl_make_hint_r(
            t,
            msg::of_str("Specify the syntax kind:"),
            vec![LString::new(&sugg)],
        )? {
            crate::doc::log::log_info(t, h)?;
        }
    }
    use lean_types::lean::elab::doc_string::builtin::keywords::{Atom, AtomApi};
    let inst =
        crate::lean_globals::lean::elab::doc_string::builtin::keywords::INST_TYPE_NAME_ATOM.get();
    let val = ds::dynamic_mk(inst.data(), Atom::mk(k, cat_name).into_obj());
    Ok(ds::Inl::other(
        lean_types::lean::doc_string::extension::ElabInline::custom(val),
        LArray::from_vec(vec![ds::Inl::code(text)]),
    ))
}

/// `kwImpl.categorySuggestions c candidates`: when no category was given, ` (cat := c)` for each
/// category with exactly one candidate, sorted by name.
pub fn kw_impl_category_suggestions_r(c: &Name, candidates: &[(Name, Name)]) -> Vec<LString> {
    if !matches!(c.view(), lean_types::init::prelude::NameView::Anonymous) {
        return Vec::new();
    }
    let mut counts: Vec<(Name, usize)> = Vec::new();
    for (cat, _) in candidates {
        match counts.iter_mut().find(|(n, _)| n == cat) {
            Some((_, k)) => *k += 1,
            None => counts.push((cat.clone(), 1)),
        }
    }
    // `counts.keys` in the map's key order (`Name.quickCmp`), then `qsort` by `toString`.
    let mut keys: Vec<Name> = counts
        .into_iter()
        .filter(|(_, k)| *k == 1)
        .map(|(n, _)| n)
        .collect();
    keys.sort_by(|a, b| slean_rt::containers::name::quick_cmp(a, b));
    let mut keyed: Vec<(LString, Name)> = keys
        .into_iter()
        .map(|n| (ds::name_to_string(&n), n))
        .collect();
    ds::qsort(&mut keyed, &mut |x, y| x.0.as_str() < y.0.as_str());
    keyed
        .into_iter()
        .map(|(s, _)| LString::new(&format!(" (cat := {})", s.as_str())))
        .collect()
}

/// `kwImpl.ofSuggestions o candidates`: when no kind was given, ` (of := k)` for each candidate kind,
/// sorted by name and unresolved against the scope.
pub fn kw_impl_of_suggestions_r(
    t: &mut TermM<'_>,
    o: &Name,
    candidates: &[(Name, Name)],
) -> R<Vec<LString>> {
    if !matches!(o.view(), lean_types::init::prelude::NameView::Anonymous) {
        return Ok(Vec::new());
    }
    let mut keyed: Vec<(LString, Name)> = candidates
        .iter()
        .map(|(_, k)| (ds::name_to_string(k), k.clone()))
        .collect();
    ds::qsort(&mut keyed, &mut |x, y| x.0.as_str() < y.0.as_str());
    let mut out = Vec::new();
    for (_, k) in keyed {
        let k =
            crate::env::resolve_name::direct::unresolve_name_global_avoiding_locals(t, &k, false)?;
        out.push(LString::new(&format!(
            " (of := {})",
            ds::name_to_string(&k).as_str()
        )));
    }
    Ok(out)
}

/// `kwImpl.makeHint hintText suggestions`: a hint replacing the role's name and arguments (the
/// current reference, a role of one content element) with each suggestion appended.
pub fn kw_impl_make_hint_r(
    t: &mut TermM<'_>,
    hint_text: lean_types::lean::message::MessageData,
    suggestions: Vec<LString>,
) -> R<Option<lean_types::lean::message::MessageData>> {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    use lean_types::lean::data::position::FileMapApi;
    use lean_types::lean::doc_string::view::{InlineViewView, RoleViewApi};
    let r = t.inner().inner().ctx().r#ref().clone();
    let range = match crate::parser::safe::view::inline_view_of(&r)
        .as_ref()
        .map(|v| v.view())
    {
        Some(InlineViewView::Role { view_ })
            if LArray::<TSyntax>::cast_ref(view_.content()).len() == 1 =>
        {
            let mut parts = vec![view_.name().raw().clone()];
            parts.extend(
                LArray::<TSyntax>::cast_ref(view_.args())
                    .iter()
                    .map(|a| a.raw().clone()),
            );
            ds::get_range(&slean_init::core_data::init::prelude::mk_null_node(
                LArray::from_vec(parts),
            ))
        }
        _ => None,
    };
    let Some((b, e)) = range else {
        return Ok(None);
    };
    let file_map = t.inner().inner().ctx().to_cold().file_map().clone();
    let str = ds::extract(file_map.source(), &b, &e);
    let str = match str.as_str().strip_prefix("kw?") {
        Some(rest) => LString::new(&format!("kw{rest}")),
        None => str,
    };
    use lean_types::init::prelude::{PosRaw, PosRawApi, SourceInfo, SourceInfoApi};
    let info = SourceInfo::synthetic(PosRaw::mk(b), PosRaw::mk(e), true);
    let stx = slean_init::core_data::init::meta::defs::syntax_mk_str_lit(str.clone(), info);
    let suggs = suggestions
        .into_iter()
        .map(|s| ds::hint_suggestion(LString::new(&format!("{}{}", str.as_str(), s.as_str()))))
        .collect();
    ds::message_hint(t, hint_text, suggs, Some(stx.raw().clone())).map(Some)
}

/// `kw cat of xs`: the role's single code element as a reference to a syntax kind.
#[lean_obj::builtin_registrar(
    "Lean.Doc.addBuiltinRoleExpander",
    names = "Lean.Doc.kw Lean.Doc.kw.getArgs",
    arity = "12",
    value = "Lean.Doc.kw.getArgs",
    decl = "Lean.Doc.kw",
    lean_src = "Lean/Elab/DocString/Builtin/Keywords.lean:424"
)]
#[lean_obj::lean_export("Lean.Doc.kw", boxed)]
pub fn kw(m: &mut lean_types::monad::DocM<'_>, cat: &TSyntax, of: TSyntax, xs: Obj) -> R<ds::Inl> {
    let s = super::parsing::only_code(m, &lean_obj::LArray::from_obj(xs))?;
    let cat = cat.clone();
    ds::lift(m, |t| kw_impl_r(t, cat, of, false, s))
}

/// `kw? cat of xs`: `kw`, with a suggestion of the kind found.
#[lean_obj::builtin_registrar(
    "Lean.Doc.addBuiltinRoleExpander",
    names = "Lean.Doc.kw? Lean.Doc.kw?.getArgs",
    arity = "12",
    value = "Lean.Doc.kw?.getArgs",
    decl = "Lean.Doc.kw?",
    lean_src = "Lean/Elab/DocString/Builtin/Keywords.lean:430"
)]
#[lean_obj::lean_export("Lean.Doc.kw?", boxed)]
pub fn kw_q(
    m: &mut lean_types::monad::DocM<'_>,
    cat: &TSyntax,
    of: TSyntax,
    xs: Obj,
) -> R<ds::Inl> {
    let s = super::parsing::only_code(m, &lean_obj::LArray::from_obj(xs))?;
    let cat = cat.clone();
    ds::lift(m, |t| kw_impl_r(t, cat, of, true, s))
}

/// `checkKindExists d`: the deferred check that a `PostponedKind`'s name is a syntax kind.
pub fn check_kind_exists_r(core: &mut lean_types::monad::CoreM<'_>, d: Obj) -> R<()> {
    use crate::core::rt::CoreOps;
    use crate::m;
    use lean_types::lean::elab::doc_string::builtin::postponed::{PostponedKind, PostponedKindApi};
    use lean_types::lean::parser::extension::StateApi;
    use slean_rt::containers::PersistentHashMapExt;
    names! {
        POSTPONED_KIND = "Lean.Doc.PostponedKind";
    }
    let inst =
        crate::lean_globals::lean::elab::doc_string::builtin::postponed::INST_TYPE_NAME_POSTPONED_KIND.get();
    let Some(v) = ds::dynamic_get(&d, inst.data()) else {
        let msg = m!(
            "internal error: expected a `",
            crate::data::vocab::message_format::of_const_name_port(
                POSTPONED_KIND.get().clone(),
                false
            ),
            "`"
        );
        return crate::doc::log::throw_error(core, msg);
    };
    let kind_name = PostponedKind::cast_ref(v).name().clone();
    let id = slean_init::core_data::init::meta::defs::mk_ident(kind_name);
    let k = crate::meta::reserved_name_action::realize_global_const_no_overload(
        core,
        id.raw().clone(),
    )?;
    let env = core.env();
    let parsers = crate::parser::safe::extension::ext_state(&env);
    if !parsers.kinds().contains(&k) {
        let msg = m!(
            "Not a syntax kind: `",
            crate::data::vocab::message_format::of_const_name_port(k, false),
            "`"
        );
        return crate::doc::log::throw_error(core, msg);
    }
    Ok(())
}

/// `kw! of scope xs`: the code element as a reference to the syntax kind `of`, checked now or, with
/// an import scope, deferred.
pub fn kw_bang_r(
    m: &mut lean_types::monad::DocM<'_>,
    of: LOption<TSyntax>,
    scope: Obj,
    xs: Obj,
) -> R<ds::Inl> {
    use crate::core::rt::message as msg;
    use crate::m;
    use lean_types::lean::doc_string::types::InlineApi;
    use lean_types::lean::doc_string::view::{InlineViewView, RoleViewApi};
    use lean_types::lean::elab::doc_string::builtin::postponed::{PostponedKind, PostponedKindApi};
    use lean_types::lean::elab::doc_string::builtin::scopes::{DocScope, DocScopeView};
    use lean_types::lean::meta::hint::{Suggestion as HintSuggestion, SuggestionApi as _};
    use lean_types::lean::meta::try_this::{SuggestionText, SuggestionTextApi};
    use lean_types::lean::parser::extension::StateApi;
    use slean_rt::containers::PersistentHashMapExt;
    names! {
        KW = "Lean.Doc.kw";
        KW_Q = "Lean.Doc.kw?";
        KW_BANG = "Lean.Doc.kw!";
    }
    let s = super::parsing::only_code(m, &lean_obj::LArray::from_obj(xs))?;
    let text = crate::parser::safe::doc_syntax::entries::get_verso_code(&s);
    let Some(of_q) = of.get().cloned() else {
        let r = ds::get_ref(m);
        let h = match crate::parser::safe::view::inline_view_of(&r)
            .as_ref()
            .map(|v| v.view())
        {
            Some(InlineViewView::Role { view_ }) => {
                let name = view_.name().clone();
                let kw_name =
                    crate::env::resolve_name::direct::unresolve_name_global_avoiding_locals(
                        crate::doc::elab::doc_string::term(m),
                        &KW.get(),
                        false,
                    )?;
                let kw_q_name =
                    crate::env::resolve_name::direct::unresolve_name_global_avoiding_locals(
                        crate::doc::elab::doc_string::term(m),
                        &KW_Q.get(),
                        false,
                    )?;
                let sugg = |s: &Name, post: &str| {
                    let base = ds::hint_suggestion(ds::name_to_string(s));
                    let tt = base.to_try_this_suggestion().clone();
                    let tt = lean_types::lean::meta::try_this::SuggestionApi::with_post_info_q(
                        tt,
                        LOption::some(LString::new(post)),
                    );
                    base.with_to_try_this_suggestion(tt)
                };
                let ss = vec![
                    sugg(&kw_name, "for automatic resolution"),
                    sugg(&kw_q_name, "for automatic resolution with suggestions"),
                ];
                let r = name.raw().clone();
                ds::lift(m, |t| {
                    ds::message_hint(
                        t,
                        msg::of_str("Use one of the other keyword roles."),
                        ss,
                        Some(r),
                    )
                })?
            }
            _ => msg::of_str(""),
        };
        let msg = m!(
            "No syntax kind specified. The named argument `of` is required for `",
            crate::data::vocab::message_format::of_const_name_port(KW_BANG.get().clone(), false),
            "`.",
            h
        );
        crate::doc::log::log_error_at(m, s.raw(), msg)?;
        return Ok(ds::Inl::code(text));
    };
    let _ = (HintSuggestion::from_obj, SuggestionText::string);
    match DocScope::cast_ref(&scope).view() {
        DocScopeView::Local => {
            let id = of_q.raw().clone();
            let k = ds::lift(m, |t| {
                crate::elab::info_tree::main::realize_global_const_no_overload_with_info_entry(
                    t.inner_mut().inner_mut(),
                    id,
                    LOption::none(),
                )
            })?;
            let env = ds::get_env(m);
            let parsers = crate::parser::safe::extension::ext_state(&env);
            if !parsers.kinds().contains(&k) {
                let msg = m!(
                    "Not a syntax kind: `",
                    crate::data::vocab::message_format::of_const_name_port(k, false),
                    "`"
                );
                crate::doc::log::log_error_at(m, s.raw(), msg)?;
            }
        }
        DocScopeView::Import { mods } => {
            let mods = mods.clone();
            let inst = crate::lean_globals::lean::elab::doc_string::builtin::postponed::INST_TYPE_NAME_POSTPONED_KIND.get();
            let id = slean_init::core_data::init::prelude::syntax_get_id(of_q.raw());
            let check = ds::dynamic_mk(inst.data(), PostponedKind::mk(id).into_obj());
            let r = ds::get_ref(m);
            let index = ds::add_deferred_check(m, check, mods, &r)?;
            return Ok(ds::Inl::other(
                lean_types::lean::doc_string::extension::ElabInline::deferred(index),
                LArray::from_vec(vec![ds::Inl::code(text)]),
            ));
        }
        DocScopeView::_Phantom(..) => unreachable!(),
    }
    Ok(ds::Inl::code(text))
}

/// `onlyCode xs` at `DocM`: the role's single code element.
pub fn only_code(m: &mut lean_types::monad::DocM<'_>, xs: Obj) -> R<TSyntax> {
    super::parsing::only_code(m, &lean_obj::LArray::from_obj(xs))
}

// ---------------------------------------------------------------------------------------------
// The port entries, with abi-gen's signatures.

/// `containsAtom`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Keywords.0.Lean.Doc.containsAtom",
    boxed
)]
pub fn contains_atom(m: &mut MetaM<'_>, e: Expr, atom: LString) -> R<bool> {
    contains_atom_r(m, e, &atom)
}
/// `containsAtom.attempt`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Keywords.0.Lean.Doc.containsAtom.attempt",
    boxed
)]
pub fn contains_atom_attempt(m: &mut MetaM<'_>, atom: LString, p: Expr, try_whnf: bool) -> R<bool> {
    contains_atom_attempt_r(m, &atom, p, try_whnf)
}
/// `containsAtom'`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Keywords.0.Lean.Doc.containsAtom'",
    boxed
)]
pub fn contains_atom_prime(m: &mut MetaM<'_>, e: Expr, atom: LString) -> R<LOption<Expr>> {
    contains_atom_prime_r(m, e, &atom).map(LOption::from_option)
}
/// `containsAtom'.attempt`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Keywords.0.Lean.Doc.containsAtom'.attempt",
    boxed
)]
pub fn contains_atom_prime_attempt(
    m: &mut MetaM<'_>,
    atom: LString,
    p: Expr,
    try_whnf: bool,
) -> R<LOption<Expr>> {
    contains_atom_prime_attempt_r(m, &atom, p, try_whnf).map(LOption::from_option)
}
/// `startsWithAtom?`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Keywords.0.Lean.Doc.startsWithAtom?",
    boxed
)]
pub fn starts_with_atom_q(m: &mut MetaM<'_>, e: Expr, atom: LString) -> R<LOption<Expr>> {
    starts_with_atom_q_r(m, e, &atom).map(LOption::from_option)
}
/// `startsWithAtom?.attempt`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Keywords.0.Lean.Doc.startsWithAtom?.attempt",
    boxed
)]
pub fn starts_with_atom_q_attempt(
    m: &mut MetaM<'_>,
    atom: LString,
    p: Expr,
    try_whnf: bool,
) -> R<LOption<Expr>> {
    starts_with_atom_q_attempt_r(m, &atom, p, try_whnf).map(LOption::from_option)
}
/// `startsWithAtoms?`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Keywords.0.Lean.Doc.startsWithAtoms?",
    boxed
)]
pub fn starts_with_atoms_q(m: &mut MetaM<'_>, e: Expr, atoms: List<LString>) -> R<LOption<Expr>> {
    starts_with_atoms_q_r(m, e, &list_strings(&atoms)).map(LOption::from_option)
}
/// `exprContainsAtoms`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Keywords.0.Lean.Doc.exprContainsAtoms",
    boxed
)]
pub fn expr_contains_atoms(m: &mut MetaM<'_>, e: Expr, atoms: List<LString>) -> R<bool> {
    expr_contains_atoms_r(m, e, &list_strings(&atoms))
}
/// `withAtom`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Keywords.0.Lean.Doc.withAtom",
    boxed
)]
pub fn with_atom(
    m: &mut lean_types::monad::DocM<'_>,
    cat: &Name,
    atom: LString,
) -> R<LArray<Name>> {
    with_atom_r(m, cat, &atom)
}
/// `isAtoms`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Keywords.0.Lean.Doc.isAtoms",
    boxed
)]
pub fn is_atoms(atoms: List<LString>, stx: Syntax) -> bool {
    is_atoms_r(&list_strings(&atoms), &stx)
}
/// `parserHasAtomPrefix`.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.Builtin.Keywords.0.Lean.Doc.parserHasAtomPrefix", boxed, red_arg(x0, x1, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn parser_has_atom_prefix(
    t: &mut TermM<'_>,
    atoms: List<LString>,
    p: lean_types::lean::parser::types::Parser,
) -> R<bool> {
    parser_has_atom_prefix_r(t, &atoms, &p)
}
/// `parserDescrHasAtom`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Keywords.0.Lean.Doc.parserDescrHasAtom",
    boxed,
    red_arg(x0, x1, void),
    red_arg_boxed
)]
pub fn parser_descr_has_atom(
    t: &mut TermM<'_>,
    atom: LString,
    p: ParserDescr,
) -> R<LOption<ParserDescr>> {
    parser_descr_has_atom_r(t, &atom, &p)
}
/// `parserDescrStartsWithAtom`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Keywords.0.Lean.Doc.parserDescrStartsWithAtom",
    boxed,
    red_arg(x0, x1, void),
    red_arg_boxed
)]
pub fn parser_descr_starts_with_atom(
    t: &mut TermM<'_>,
    atom: LString,
    p: ParserDescr,
) -> R<LOption<ParserDescr>> {
    parser_descr_starts_with_atom_r(t, &atom, &p)
}
/// `parserDescrStartsWithAtoms`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Keywords.0.Lean.Doc.parserDescrStartsWithAtoms",
    boxed,
    red_arg(x0, x1, void),
    red_arg_boxed
)]
pub fn parser_descr_starts_with_atoms(
    t: &mut TermM<'_>,
    atoms: List<LString>,
    p: ParserDescr,
) -> R<bool> {
    parser_descr_starts_with_atoms_r(t, &atoms, &p)
}
/// `parserDescrHasAtoms`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Keywords.0.Lean.Doc.parserDescrHasAtoms",
    boxed,
    red_arg(x0, x1, void),
    red_arg_boxed
)]
pub fn parser_descr_has_atoms(t: &mut TermM<'_>, atoms: List<LString>, p: ParserDescr) -> R<bool> {
    parser_descr_has_atoms_r(t, &atoms, &p)
}
/// `kindHasAtoms`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Keywords.0.Lean.Doc.kindHasAtoms",
    boxed
)]
pub fn kind_has_atoms(t: &mut TermM<'_>, k: Name, atoms: List<LString>) -> R<bool> {
    kind_has_atoms_r(t, k, &atoms)
}
/// `withAtoms`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Keywords.0.Lean.Doc.withAtoms",
    boxed
)]
pub fn with_atoms(t: &mut TermM<'_>, cat: &Name, atoms: List<LString>) -> R<LArray<Name>> {
    with_atoms_r(t, cat, &atoms)
}
/// `kwImpl`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Keywords.0.Lean.Doc.kwImpl",
    boxed
)]
pub fn kw_impl(
    t: &mut TermM<'_>,
    cat: &TSyntax,
    of: TSyntax,
    suggest: bool,
    s: TSyntax,
) -> R<ds::Inl> {
    // version-diff 4.35..4.36 (V4_36): v4.36 rewrites Verso doc-string elaboration over its new
    // Verso parser; opt-in Verso doc strings (`doc.verso`) on v4.35 and older run this v4.36 code
    // through the ports-compat trampolines (DIFFERENCES.md).
    kw_impl_r(t, cat.clone(), of, suggest, s)
}
fn pairs(candidates: &LArray<Prod<Name, Name>>) -> Vec<(Name, Name)> {
    candidates
        .iter()
        .map(|p| (p.fst().clone(), p.snd().clone()))
        .collect()
}
/// `kwImpl.categorySuggestions`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Keywords.0.Lean.Doc.kwImpl.categorySuggestions",
    boxed
)]
pub fn kw_impl_category_suggestions(
    c: &Name,
    candidates: &LArray<Prod<Name, Name>>,
) -> LArray<LString> {
    LArray::from_vec(kw_impl_category_suggestions_r(c, &pairs(candidates)))
}
/// `kwImpl.ofSuggestions`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Keywords.0.Lean.Doc.kwImpl.ofSuggestions",
    boxed
)]
pub fn kw_impl_of_suggestions(
    t: &mut TermM<'_>,
    o: &Name,
    candidates: LArray<Prod<Name, Name>>,
) -> R<LArray<LString>> {
    kw_impl_of_suggestions_r(t, o, &pairs(&candidates)).map(LArray::from_vec)
}
/// `kwImpl.makeHint`.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.Builtin.Keywords.0.Lean.Doc.kwImpl.makeHint", boxed, red_arg(x0, x1, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn kw_impl_make_hint(
    t: &mut TermM<'_>,
    hint_text: lean_types::lean::message::MessageData,
    suggestions: LArray<LString>,
) -> R<LOption<lean_types::lean::message::MessageData>> {
    // version-diff 4.35..4.36 (V4_36): v4.36 rewrites Verso doc-string elaboration over its new
    // Verso parser; opt-in Verso doc strings (`doc.verso`) on v4.35 and older run this v4.36 code
    // through the ports-compat trampolines (DIFFERENCES.md).
    kw_impl_make_hint_r(t, hint_text, suggestions.iter().cloned().collect())
        .map(LOption::from_option)
}
/// `checkKindExists`.
#[lean_obj::lean_export("Lean.Doc.checkKindExists", boxed)]
pub fn check_kind_exists(core: &mut lean_types::monad::CoreM<'_>, d: &Obj) -> R<()> {
    check_kind_exists_r(core, d.clone())
}
/// `kw!`.
#[lean_obj::builtin_registrar(
    "Lean.Doc.addBuiltinRoleExpander",
    names = "Lean.Doc.kw! Lean.Doc.kw!.getArgs",
    arity = "12",
    value = "Lean.Doc.kw!.getArgs",
    decl = "Lean.Doc.kw!",
    lean_src = "Lean/Elab/DocString/Builtin/Keywords.lean:454"
)]
#[lean_obj::lean_export("Lean.Doc.kw!", boxed)]
pub fn kw_bang(
    m: &mut lean_types::monad::DocM<'_>,
    of: LOption<TSyntax>,
    scope: lean_types::lean::elab::doc_string::builtin::scopes::DocScope,
    xs: Obj,
) -> R<ds::Inl> {
    kw_bang_r(m, of, scope.into_obj(), xs)
}
/// `suggestKw`.
#[lean_obj::builtin_registrar(
    "Lean.Doc.addBuiltinCodeSuggester",
    names = "Lean.Doc.suggestKw",
    arity = "11",
    decl = "Lean.Doc.suggestKw",
    lean_src = "Lean/Elab/DocString/Builtin/Keywords.lean:489"
)]
#[lean_obj::lean_export("Lean.Doc.suggestKw", boxed)]
pub fn suggest_kw(
    m: &mut lean_types::monad::DocM<'_>,
    code: &TSyntax,
) -> R<LArray<lean_types::lean::elab::doc_string::CodeSuggestion>> {
    // version-diff 4.35..4.36 (V4_36): v4.36 rewrites Verso doc-string elaboration over its new
    // Verso parser; opt-in Verso doc strings (`doc.verso`) on v4.35 and older run this v4.36 code
    // through the ports-compat trampolines (DIFFERENCES.md).
    let v = suggest_kw_r(m, code)?;
    Ok(LArray::from_vec(
        v.iter().map(|o| Value::from_obj(o.clone())).collect(),
    ))
}

/// `` ``Parser `` and `` ``ParserDescr ``.
static PARSER_TY: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| dotted(&["Lean", "Parser", "Parser"]));
static PARSER_DESCR_TY: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| dotted(&["Lean", "ParserDescr"]));

fn dotted(parts: &[&str]) -> Name {
    use lean_types::init::prelude::NameApi as _;
    parts
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}

/// `evalConstCheck α typeName constName` in `TermElabM` (MonadEnv's): an abort for a declaration
/// with a compile error, else `Environment.evalConstCheck`'s value or its error thrown.
pub(crate) fn eval_const_check_term(
    t: &mut TermM<'_>,
    type_name: Name,
    const_name: Name,
) -> R<Obj> {
    use lean_types::init::prelude::{Except, ExceptView};
    use lean_types::lean::core_m::StateApi as _;
    let env = t.inner().inner().with_state(|s| s.env().clone());
    if crate::compiler_ir::compiler::ir::compiler_m::has_compile_error(
        env.clone(),
        const_name.clone(),
    ) {
        return Err(crate::elab::exception::abort_command_exception());
    }
    let opts = crate::core::rt::compat::core_ctx_checked_options(t.inner().inner().ctx());
    let r = Except::<LString, Obj>::from_obj(crate::env::environment::eval_const_check(
        env, &opts, type_name, const_name,
    ));
    let err = match r.view() {
        ExceptView::Ok { a0 } => return Ok(a0.clone()),
        ExceptView::Error { a0 } => a0.clone(),
        _ => unreachable!(),
    };
    crate::doc::log::throw_error::<_, ()>(
        t,
        crate::data::vocab::message_format::string_to_message_data_port(err),
    )?;
    unreachable!("throwError returned")
}

/// `namedParserHasAtomPrefixUnsafe atoms parserName`: whether the named parser starts with the
/// atoms (false when it cannot be evaluated).
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Keywords.0.Lean.Doc.namedParserHasAtomPrefixUnsafe",
    boxed
)]
pub fn named_parser_has_atom_prefix_unsafe(
    t: &mut TermM<'_>,
    atoms: List<LString>,
    parser_name: Name,
) -> R<bool> {
    let r = (|| -> R<bool> {
        let p = eval_const_check_term(t, PARSER_TY.get().clone(), parser_name)?;
        parser_has_atom_prefix(
            t,
            atoms,
            lean_types::lean::parser::types::Parser::from_obj(p),
        )
    })();
    match r {
        Err(e)
            if !crate::env::exception::is_interrupt(&e)
                && !crate::env::core_m::is_runtime(e.clone()) =>
        {
            Ok(false)
        }
        r => r,
    }
}

/// `parserDescrNameHasAtomsUnsafe atoms p`: whether the named parser description has the atoms
/// (false when it cannot be evaluated).
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Keywords.0.Lean.Doc.parserDescrNameHasAtomsUnsafe",
    boxed
)]
pub fn parser_descr_name_has_atoms_unsafe(
    t: &mut TermM<'_>,
    atoms: List<LString>,
    p: Name,
) -> R<bool> {
    let r = (|| -> R<bool> {
        let d = eval_const_check_term(t, PARSER_DESCR_TY.get().clone(), p)?;
        parser_descr_has_atoms(
            t,
            atoms,
            lean_types::init::prelude::ParserDescr::from_obj(d),
        )
    })();
    match r {
        Err(e)
            if !crate::env::exception::is_interrupt(&e)
                && !crate::env::core_m::is_runtime(e.clone()) =>
        {
            Ok(false)
        }
        r => r,
    }
}

/// `throwError msg` in `CoreM` (its message context the environment and options).
pub(crate) fn core_throw_error(
    core: &mut lean_types::monad::CoreM<'_>,
    msg: lean_types::lean::message::MessageData,
) -> R<Obj> {
    crate::doc::log::throw_error(core, msg)
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::s;
    lean_obj::import! {
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Data.instTypeNameAtom", module = "Lean.Elab.DocString.Builtin.Keywords")] pub c_l_lean_doc_data_insttypenameatom "Lean.Doc.Data.instTypeNameAtom" = {
        let v177_x_1 = s("Atom");
        let v177_x_2 = s("Data");
        let v177_x_3 = s("Doc");
        let v177_x_4 = s("Lean");
        f_l_lean_name_mkstr4(v177_x_4.clone(), v177_x_3.clone(), v177_x_2.clone(), v177_x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.Keywords.1640796728._hygCtx._hyg.10", module = "Lean.Elab.DocString.Builtin.Keywords")] pub c_lean_doc_data_instimpl_lean_elab_docstring_builtin_keywords_1640796728_hygctx_hyg_10 "Lean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.Keywords.1640796728._hygCtx._hyg.10" = { lean_obj::Value::into_obj(crate::data::names::printed_name("Lean.Doc.Data.Atom")) } }
}
