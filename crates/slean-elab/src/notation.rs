//! Port of Lean v4.36.0's `src/Lean/Elab/Notation.lean` (Copyright Microsoft Corporation, Apache
//! 2.0) on lean-obj's safe API: the `notation` command's helpers (antiquoting the right-hand
//! side, the syntax items and pattern elements of the left-hand side, the unexpander's
//! parenthesis removal).

#![forbid(unsafe_code)]

use crate::macro_m::{MResult, MacroM};
use crate::quot::{Quot, arg, get_id, is_none, is_of_kind, matches_null, name};
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::{
    Context, Exception as MacroException, Name, Result as EResult, SourceInfo, SourceInfoView,
    State, Syntax, SyntaxApi, SyntaxView,
};
use lean_types::prelude::*;

fn cmd(k: &str) -> Name {
    name(&["Lean", "Parser", "Command", k])
}

fn term_kind(k: &str) -> Name {
    name(&["Lean", "Parser", "Term", k])
}

fn ident_kind() -> Name {
    name(&["ident"])
}

/// `mkAntiquotNode term (kind := `term) (isPseudoKind := true)`.
fn antiquot_term(t: Syntax) -> Syntax {
    lean_calls::lean::syntax::mk_antiquot_node(
        name(&["term"]),
        t,
        Nat::small(0),
        lean_types::Option::none(),
        true,
    )
}

/// `antiquote vars stx` (private): every identifier of `vars` in `stx` wrapped in an
/// antiquotation.
pub fn antiquote(vars: &[Syntax], stx: &Syntax) -> Syntax {
    if is_of_kind(stx, &ident_kind()) {
        let id = get_id(stx);
        if vars.iter().any(|v| get_id(v) == id) {
            return antiquot_term(stx.clone());
        }
        return stx.clone();
    }
    match stx.view() {
        SyntaxView::Node { info, kind, args } => {
            let a: Vec<Syntax> = args.iter().map(|a| antiquote(vars, a)).collect();
            Syntax::node(info.clone(), kind.clone(), LArray::from_vec(a))
        }
        _ => stx.clone(),
    }
}

/// `Unhygienic.run`'s quotation context: no source information, the first frontend macro scope.
fn unhygienic() -> Quot {
    Quot {
        info: SourceInfo::none(),
        main_module: name(&["UnhygienicMain"]),
        scp: lean_calls::init::prelude::FIRST_FRONTEND_MACRO_SCOPE
            .get()
            .clone(),
    }
}

/// `addInheritDocDefault rhs attrs?`: when `rhs` applies a constant `f`, every bare
/// `inherit_doc` attribute gets `f` as its argument.
pub fn add_inherit_doc_default(rhs: &Syntax, attrs: Option<Vec<Syntax>>) -> Option<Vec<Syntax>> {
    let attrs = attrs?;
    let f = if is_of_kind(rhs, &term_kind("app")) && is_of_kind(&arg(rhs, 0), &ident_kind()) {
        arg(rhs, 0)
    } else if is_of_kind(rhs, &ident_kind()) {
        rhs.clone()
    } else {
        return Some(attrs);
    };
    let q = unhygienic();
    let simple = name(&["Lean", "Parser", "Attr", "simple"]);
    let elems: Vec<Syntax> = attrs
        .into_iter()
        .step_by(2)
        .map(|stx| {
            let ak = arg(&stx, 0);
            let a = arg(&stx, 1);
            let bare = is_of_kind(&stx, &term_kind("attrInstance"))
                && is_of_kind(&ak, &term_kind("attrKind"))
                && matches_null(&arg(&ak, 0), 0)
                && is_of_kind(&a, &simple)
                && is_of_kind(&arg(&a, 0), &ident_kind())
                && matches_null(&arg(&a, 1), 0);
            if bare {
                let attr = arg(&a, 0);
                let n = lean_calls::init::prelude::erase_macro_scopes(&get_id(&attr));
                if n == name(&["inherit_doc"]) {
                    return q.node(
                        term_kind("attrInstance"),
                        vec![
                            q.node(term_kind("attrKind"), vec![q.null(vec![])]),
                            q.node(simple.clone(), vec![attr, q.null(vec![f.clone()])]),
                        ],
                    );
                }
            }
            stx
        })
        .collect();
    // the coercion of the array to a separated array (`SepArray.ofElems`): `mkAtom ","` separators
    let mut out = Vec::new();
    for (i, e) in elems.into_iter().enumerate() {
        if i > 0 {
            out.push(lean_calls::init::prelude::mk_atom(lean_obj::LString::new(
                ",",
            )));
        }
        out.push(e);
    }
    Some(out)
}

/// `expandNotationItemIntoSyntaxItem stx`: `x:prec` becomes `term:prec`, a string stays an atom,
/// a unicode atom stays itself.
pub fn expand_notation_item_into_syntax_item(m: &mut MacroM, stx: &Syntax) -> MResult<Syntax> {
    let stx_cat = name(&["Lean", "Parser", "Syntax", "cat"]);
    if is_of_kind(stx, &cmd("identPrec")) && is_of_kind(&arg(stx, 0), &ident_kind()) {
        let p = arg(stx, 1);
        let prec = if is_none(&p) {
            Some(None)
        } else if matches_null(&p, 1)
            && is_of_kind(&arg(&p, 0), &name(&["Lean", "Parser", "precedence"]))
        {
            Some(Some(arg(&arg(&p, 0), 1)))
        } else {
            None
        };
        if let Some(prec) = prec {
            let q = m.quot();
            let opt = match prec {
                Some(prec) => q.null(vec![q.node(
                    name(&["Lean", "Parser", "precedence"]),
                    vec![q.atom(":"), prec],
                )]),
                None => q.null(vec![]),
            };
            return Ok(q.node(stx_cat, vec![q.ident("term"), opt]));
        }
    }
    if is_of_kind(stx, &name(&["str"])) {
        let q = m.quot();
        return Ok(q.node(
            name(&["Lean", "Parser", "Syntax", "atom"]),
            vec![stx.clone()],
        ));
    }
    if is_of_kind(stx, &name(&["Lean", "Parser", "Syntax", "unicodeAtom"])) {
        return Ok(stx.clone());
    }
    m.throw_unsupported()
}

/// `expandNotationItemIntoPattern stx`.
pub fn expand_notation_item_into_pattern(m: &mut MacroM, stx: &Syntax) -> MResult<Syntax> {
    let k = lean_calls::init::prelude::get_kind(stx.clone());
    if k == cmd("identPrec") {
        return Ok(antiquot_term(arg(stx, 0)));
    }
    if k == name(&["str"]) {
        return crate::syntax::str_lit_to_pattern(m, stx);
    }
    if k == name(&["Lean", "Parser", "Syntax", "unicodeAtom"]) {
        let preserve_for_pp = !is_none(&arg(stx, 4));
        return crate::syntax::str_lit_to_pattern(
            m,
            &arg(stx, if preserve_for_pp { 3 } else { 1 }),
        );
    }
    m.throw_unsupported()
}

/// `removeParenthesesAux parens body`: `body` with the parentheses' outer whitespace when both
/// carry original source information.
pub fn remove_parentheses_aux(parens: &Syntax, body: &Syntax) -> Syntax {
    let ph = lean_calls::init::prelude::get_head_info(parens);
    let bh = lean_calls::init::prelude::get_head_info(body);
    let bt = lean_calls::init::meta::defs::get_tail_info(body);
    let pt = lean_calls::init::meta::defs::get_tail_info(parens);
    match (ph.view(), bh.view(), bt.view(), pt.view()) {
        (
            SourceInfoView::Original { leading: lead, .. },
            SourceInfoView::Original {
                pos,
                trailing: trail,
                end_pos: pos2,
                ..
            },
            SourceInfoView::Original {
                leading: end_lead,
                pos: end_pos,
                end_pos: end_pos2,
                ..
            },
            SourceInfoView::Original {
                trailing: end_trail,
                ..
            },
        ) => {
            let head = SourceInfo::original(lead.clone(), pos.clone(), trail.clone(), pos2.clone());
            let tail = SourceInfo::original(
                end_lead.clone(),
                end_pos.clone(),
                end_trail.clone(),
                end_pos2.clone(),
            );
            let b = lean_calls::init::meta::defs::set_head_info(body.clone(), head);
            lean_calls::init::meta::defs::set_tail_info(b, tail)
        }
        _ => body.clone(),
    }
}

lean_obj::import! {
    /// `Term.expandCDot? stx hygieneInfo?` (MacroM).
    fn expand_c_dot_q(stx: lean_types::init::prelude::TSyntax, hyg: &lean_types::Option<Name>, ctx: &Context, st: State) -> EResult<MacroException, State, lean_types::Option<Syntax>> =
        "l_Lean_Elab_Term_expandCDot_x3f";
}

/// `removeParentheses stx`: parentheses removed (cdot functions expanded) throughout.
pub fn remove_parentheses(m: &mut MacroM, stx: &Syntax) -> MResult<Syntax> {
    let lp = arg(stx, 0);
    let hi = arg(&lp, 1);
    if is_of_kind(stx, &term_kind("paren"))
        && is_of_kind(&lp, &term_kind("hygienicLParen"))
        && is_of_kind(&hi, &term_kind("hygieneInfo"))
    {
        let e = arg(stx, 1);
        let hyg = lean_calls::init::meta::defs::get_hygiene_info(
            &lean_types::init::prelude::TSyntax::from_obj(hi.into_obj()),
        );
        let te = lean_types::init::prelude::TSyntax::from_obj(e.clone().into_obj());
        let expanded = m.call(|c, s| expand_c_dot_q(te, &lean_types::Option::some(hyg), c, s))?;
        let inner = expanded.get().cloned().unwrap_or(e);
        let body = remove_parentheses(m, &inner)?;
        return Ok(remove_parentheses_aux(stx, &body));
    }
    match stx.view() {
        SyntaxView::Node { info, kind, args } => {
            let mut a = Vec::with_capacity(args.len());
            for x in args.iter() {
                a.push(remove_parentheses(m, x)?);
            }
            Ok(Syntax::node(
                info.clone(),
                kind.clone(),
                LArray::from_vec(a),
            ))
        }
        _ => Ok(stx.clone()),
    }
}

/// `Syntax.topDown stx firstChoiceOnly` traversal: `f` on every node before its children, until
/// it answers `true` (stop).
fn top_down(stx: &Syntax, first_choice_only: bool, f: &mut dyn FnMut(&Syntax) -> bool) -> bool {
    if f(stx) {
        return true;
    }
    if let SyntaxView::Node { kind, args, .. } = stx.view() {
        if first_choice_only && *kind == name(&["choice"]) {
            return top_down(
                &args.iter().next().cloned().unwrap_or_else(Syntax::missing),
                first_choice_only,
                f,
            );
        }
        for a in args.iter() {
            if top_down(a, first_choice_only, f) {
                return true;
            }
        }
    }
    false
}

/// `hasDuplicateAntiquot stxs`: some antiquotation's identifier occurs twice.
pub fn has_duplicate_antiquot(stxs: &[Syntax]) -> bool {
    let mut seen: Vec<Name> = Vec::new();
    for stx in stxs {
        let dup = top_down(stx, true, &mut |node| {
            if lean_calls::lean::syntax::is_antiquot(node) {
                let id = get_id(&lean_calls::lean::syntax::get_antiquot_term(node));
                if seen.contains(&id) {
                    return true;
                }
                seen.push(id);
            }
            false
        });
        if dup {
            return true;
        }
    }
    false
}

/// Port entries of the `notation` helpers.
pub mod entries {
    use super::*;

    /// `antiquote` (private).
    pub fn antiquote(vars: &LArray<Syntax>, stx: Syntax) -> Syntax {
        let v: Vec<Syntax> = vars.iter().cloned().collect();
        super::antiquote(&v, &stx)
    }
    /// `addInheritDocDefault`.
    pub fn add_inherit_doc_default(
        rhs: lean_types::init::prelude::TSyntax,
        attrs: lean_types::Option<lean_types::init::prelude::TSepArray>,
    ) -> lean_types::Option<lean_types::init::prelude::TSepArray> {
        use lean_types::init::prelude::{TSepArray, TSepArrayApi as _};
        let a = attrs
            .get()
            .map(|a| a.elems_and_seps().iter().cloned().collect::<Vec<_>>());
        let r = super::add_inherit_doc_default(&Syntax::from_obj(rhs.into_obj()), a);
        lean_types::Option::from_option(r.map(|v| TSepArray::mk(LArray::from_vec(v))))
    }
    /// `expandNotationItemIntoSyntaxItem`.
    pub fn expand_notation_item_into_syntax_item(
        stx: lean_types::init::prelude::TSyntax,
        ctx: &Context,
        st: State,
    ) -> EResult<MacroException, State, lean_types::init::prelude::TSyntax> {
        let mut m = MacroM::new(ctx, st);
        let r =
            super::expand_notation_item_into_syntax_item(&mut m, &Syntax::from_obj(stx.into_obj()))
                .map(|s| lean_types::init::prelude::TSyntax::from_obj(s.into_obj()));
        m.finish(r)
    }
    /// `expandNotationItemIntoPattern`.
    pub fn expand_notation_item_into_pattern(
        stx: Syntax,
        ctx: &Context,
        st: State,
    ) -> EResult<MacroException, State, Syntax> {
        let mut m = MacroM::new(ctx, st);
        let r = super::expand_notation_item_into_pattern(&mut m, &stx);
        m.finish(r)
    }
    /// `removeParenthesesAux`.
    pub fn remove_parentheses_aux(parens: &Syntax, body: Syntax) -> Syntax {
        super::remove_parentheses_aux(parens, &body)
    }
    /// `removeParentheses`.
    pub fn remove_parentheses(
        stx: Syntax,
        ctx: &Context,
        st: State,
    ) -> EResult<MacroException, State, Syntax> {
        let mut m = MacroM::new(ctx, st);
        let r = super::remove_parentheses(&mut m, &stx);
        m.finish(r)
    }
    /// `hasDuplicateAntiquot`.
    pub fn has_duplicate_antiquot(stxs: &LArray<Syntax>) -> bool {
        let v: Vec<Syntax> = stxs.iter().cloned().collect();
        super::has_duplicate_antiquot(&v)
    }
}
