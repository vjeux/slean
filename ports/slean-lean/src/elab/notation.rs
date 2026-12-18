//! Port of Lean v4.37.0's `src/Lean/Elab/Notation.lean` (Copyright Microsoft Corporation, Apache
//! 2.0) on lean-obj's safe API: the `notation` command's helpers (antiquoting the right-hand
//! side, the syntax items and pattern elements of the left-hand side, the unexpander's
//! parenthesis removal).

#![forbid(unsafe_code)]

use crate::elab::macro_m::{MResult, MacroM};
use crate::elab::quot::{Quot, arg, get_id, is_none, is_of_kind, matches_null, name};
use lean_obj::{LArray, Nat, Value};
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
    crate::data::vocab::syntax::mk_antiquot_node(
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
        scp: slean_init::lean_globals::init::prelude::FIRST_FRONTEND_MACRO_SCOPE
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
                let n =
                    slean_init::core_data::init::prelude::name_erase_macro_scopes(&get_id(&attr));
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
            out.push(slean_init::core_data::init::prelude::mk_atom(
                lean_obj::LString::new(","),
            ));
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
    let k = slean_init::core_data::init::prelude::syntax_get_kind(stx.clone());
    if k == cmd("identPrec") {
        return Ok(antiquot_term(arg(stx, 0)));
    }
    if k == name(&["str"]) {
        return crate::elab::syntax::str_lit_to_pattern(m, stx);
    }
    if k == name(&["Lean", "Parser", "Syntax", "unicodeAtom"]) {
        let preserve_for_pp = !is_none(&arg(stx, 4));
        return crate::elab::syntax::str_lit_to_pattern(
            m,
            &arg(stx, if preserve_for_pp { 3 } else { 1 }),
        );
    }
    m.throw_unsupported()
}

/// `removeParenthesesAux parens body`: `body` with the parentheses' outer whitespace when both
/// carry original source information.
pub fn remove_parentheses_aux(parens: &Syntax, body: &Syntax) -> Syntax {
    let ph = slean_init::core_data::init::prelude::syntax_get_head_info(parens);
    let bh = slean_init::core_data::init::prelude::syntax_get_head_info(body);
    let bt = slean_init::core_data::init::meta::defs::syntax_get_tail_info(body);
    let pt = slean_init::core_data::init::meta::defs::syntax_get_tail_info(parens);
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
            let b =
                slean_init::core_data::init::meta::defs::syntax_set_head_info(body.clone(), head);
            slean_init::core_data::init::meta::defs::syntax_set_tail_info(b, tail)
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
        && is_of_kind(&hi, &name(&["hygieneInfo"]))
    {
        let e = arg(stx, 1);
        let hyg = slean_init::core_data::init::meta::defs::tsyntax_get_hygiene_info(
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
            if crate::data::vocab::syntax::is_antiquot(node) {
                let id = get_id(&crate::data::vocab::syntax::get_antiquot_term(node));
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
    #[lean_obj::lean_export("_private.Lean.Elab.Notation.0.Lean.Elab.Command.antiquote", boxed)]
    pub fn antiquote(vars: &LArray<Syntax>, stx: Syntax) -> Syntax {
        let v: Vec<Syntax> = vars.iter().cloned().collect();
        super::antiquote(&v, &stx)
    }
    /// `addInheritDocDefault`.
    #[lean_obj::lean_export("Lean.Elab.Command.addInheritDocDefault")]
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
    #[lean_obj::lean_export("Lean.Elab.Command.expandNotationItemIntoSyntaxItem", boxed)]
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
    #[lean_obj::lean_export(
        "Lean.Elab.Command.expandNotationItemIntoPattern",
        boxed,
        red_arg(x0, x2)
    )]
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
    #[lean_obj::lean_export("Lean.Elab.Command.removeParenthesesAux", boxed)]
    pub fn remove_parentheses_aux(parens: &Syntax, body: Syntax) -> Syntax {
        super::remove_parentheses_aux(parens, &body)
    }
    /// `removeParentheses`.
    #[lean_obj::lean_export("Lean.Elab.Command.removeParentheses", boxed)]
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
    #[lean_obj::lean_export("Lean.Elab.Command.hasDuplicateAntiquot", boxed)]
    pub fn has_duplicate_antiquot(stxs: &LArray<Syntax>) -> bool {
        let v: Vec<Syntax> = stxs.iter().cloned().collect();
        super::has_duplicate_antiquot(&v)
    }
}

// ---------------------------------------------------------------------------------------------
// The unexpander (Notation.lean: mkUnexpander)

/// The namespaces open at `Lean/Elab/Notation.lean`'s quotations (their `hygieneInfo`).
const OPENS: &[&[&str]] = &[
    &["Lean", "Elab", "Command"],
    &["Lean", "Parser", "Command"],
    &["Lean", "Parser", "Term"],
    &["Lean", "Syntax"],
];

/// `mkUnexpander attrKind pat qrhs` (OptionT MacroM): for `notation … => c args`, an
/// `app_unexpander` for `c` matching `args` back to the notation (`None` when it does not apply).
pub fn mk_unexpander(
    m: &mut MacroM,
    attr_kind: &Syntax,
    pat: &Syntax,
    qrhs: &Syntax,
) -> MResult<Option<Syntax>> {
    use lean_types::List;
    use lean_types::init::prelude::{Preresolved, PreresolvedApi};
    let (c, fargs) =
        if is_of_kind(qrhs, &term_kind("app")) && is_of_kind(&arg(qrhs, 0), &ident_kind()) {
            (arg(qrhs, 0), crate::elab::quot::args(&arg(qrhs, 1)))
        } else if is_of_kind(qrhs, &ident_kind()) {
            (qrhs.clone(), Vec::new())
        } else {
            return Ok(None);
        };
    let cid = get_id(&c);
    let res = m.call(|ctx, st| {
        slean_init::core_data::init::prelude::macro_resolve_global_name(cid, ctx, st)
    })?;
    let rs: Vec<lean_types::Prod<Name, List<lean_obj::LString>>> = res.iter().cloned().collect();
    let c = match rs.as_slice() {
        [p] if p.snd().iter().next().is_none() => p.fst().clone(),
        _ => return Ok(None),
    };
    let mut args2 = Vec::with_capacity(fargs.len());
    for a in &fargs {
        args2.push(remove_parentheses(m, a)?);
    }
    if has_duplicate_antiquot(&args2) {
        return Ok(None);
    }
    let q = m.quot();
    let f = q.ident("f");
    let lhs_head = q.node(
        name(&["ident", "antiquot"]),
        vec![
            q.atom("$"),
            q.null(vec![]),
            f.clone(),
            q.node(name(&["antiquotName"]), vec![q.atom(":"), q.atom("ident")]),
        ],
    );
    let lhs = slean_init::core_data::init::meta::defs::syntax_mk_app(
        lean_types::init::prelude::TSyntax::from_obj(lhs_head.into_obj()),
        LArray::from_vec(args2).into_obj(),
    )
    .raw()
    .clone();
    let vis = crate::elab::command::visibility_of_attr_kind(
        lean_types::init::prelude::TSyntax::from_obj(attr_kind.clone().into_obj()),
    )
    .raw()
    .clone();
    let cident = slean_init::core_data::init::meta::defs::mk_ident(c)
        .raw()
        .clone();
    let attrs = q.node(
        term_kind("attributes"),
        vec![
            q.atom("@["),
            q.null(vec![q.node(
                term_kind("attrInstance"),
                vec![
                    attr_kind.clone(),
                    q.node(
                        name(&["Lean", "Parser", "Attr", "simple"]),
                        vec![q.ident("app_unexpander"), q.null(vec![cident.clone()])],
                    ),
                ],
            )]),
            q.atom("]"),
        ],
    );
    let unexpander_ty = q.ident_pre(
        "Lean.PrettyPrinter.Unexpander",
        name(&["Lean", "PrettyPrinter", "Unexpander"]),
        vec![Preresolved::decl(
            name(&["Lean", "PrettyPrinter", "Unexpander"]),
            List::nil(),
        )],
    );
    let quot = |t: Syntax| q.node(term_kind("quot"), vec![q.atom("`("), t, q.atom(")")]);
    let with_ref = q.ident_pre(
        "withRef",
        name(&["withRef"]),
        vec![Preresolved::decl(name(&["Lean", "withRef"]), List::nil())],
    );
    let alt1 = q.node(
        term_kind("matchAlt"),
        vec![
            q.atom("|"),
            q.null(vec![q.null(vec![quot(lhs)])]),
            q.atom("=>"),
            q.node(
                term_kind("app"),
                vec![with_ref, q.null(vec![f, quot(pat.clone())])],
            ),
        ],
    );
    let throw_id = q.ident_pre(
        "throw",
        name(&["throw"]),
        vec![Preresolved::decl(
            name(&["MonadExcept", "throw"]),
            List::nil(),
        )],
    );
    let unit = q.node(
        term_kind("tuple"),
        vec![
            q.node(
                term_kind("hygienicLParen"),
                vec![
                    q.atom("("),
                    q.node(name(&["hygieneInfo"]), vec![q.hygiene_ident(OPENS)]),
                ],
            ),
            q.null(vec![]),
            q.atom(")"),
        ],
    );
    let alt2 = q.node(
        term_kind("matchAlt"),
        vec![
            q.atom("|"),
            q.null(vec![
                q.null(vec![q.node(term_kind("hole"), vec![q.atom("_")])]),
            ]),
            q.atom("=>"),
            q.node(term_kind("app"), vec![throw_id, q.null(vec![unit])]),
        ],
    );
    let fun = q.node(
        term_kind("fun"),
        vec![
            q.atom("fun"),
            q.node(term_kind("matchAlts"), vec![q.null(vec![alt1, alt2])]),
        ],
    );
    Ok(Some(q.node(
        name(&["Lean", "Elab", "Command", "aux_def"]),
        vec![
            q.null(vec![]),
            q.null(vec![attrs]),
            vis,
            q.atom("aux_def"),
            q.null(vec![q.ident("unexpand"), cident]),
            q.atom(":"),
            unexpander_ty,
            q.atom(":="),
            fun,
        ],
    )))
}

/// Port entry of `mkUnexpander`.
pub mod unexpander_entries {
    use super::*;
    type TS = lean_types::init::prelude::TSyntax;

    /// `mkUnexpander` (OptionT MacroM).
    #[lean_obj::lean_export("Lean.Elab.Command.mkUnexpander", boxed)]
    pub fn mk_unexpander(
        attr_kind: TS,
        pat: TS,
        qrhs: TS,
        ctx: &Context,
        st: State,
    ) -> EResult<MacroException, State, lean_types::Option<Syntax>> {
        let mut m = MacroM::new(ctx, st);
        let r = super::mk_unexpander(&mut m, attr_kind.raw(), pat.raw(), qrhs.raw())
            .map(lean_types::Option::from_option);
        m.finish(r)
    }
}

// ---------------------------------------------------------------------------------------------
// The `notation` command (Notation.lean: elabNotation)

use lean_types::lean::exception::Exception;
use lean_types::monad::CommandM;

mod en_imports {
    lean_obj::import! {
        /// `expandNotationItemIntoSyntaxItem item`, as a MacroM closure.
        pub pap fn syntax_item_pap(item: lean_types::init::prelude::Syntax) -> lean_obj::closure::Closure =
            "l_Lean_Elab_Command_expandNotationItemIntoSyntaxItem___boxed" / 3;
        /// `expandNotationItemIntoPattern item`, as a MacroM closure.
        pub pap fn pattern_pap(item: lean_types::init::prelude::Syntax) -> lean_obj::closure::Closure =
            "l_Lean_Elab_Command_expandNotationItemIntoPattern___boxed" / 3;
        /// `mkUnexpander attrKind pat qrhs`, as a MacroM closure (OptionT).
        pub pap fn mk_unexpander_pap(attr_kind: lean_types::init::prelude::Syntax, pat: lean_types::init::prelude::Syntax, qrhs: lean_types::init::prelude::Syntax) -> lean_obj::closure::Closure =
            "l_Lean_Elab_Command_mkUnexpander___boxed" / 5;
        /// `evalOptPrio prio?`, as a MacroM closure.
        pub pap fn eval_opt_prio_pap(prio: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_evalOptPrio___boxed" / 3;
    }
}

fn cmd_unsupported<T>() -> Result<T, Exception> {
    Err(crate::elab::exception::unsupported_syntax_exception())
}

/// `elabNotation stx`: the notation's `syntax` declaration, its `macro_rules` (local notations
/// allowing section variables in the quotation precheck) and, when derivable, its unexpander.
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.notation",
    decl = "Lean.Elab.Command.elabNotation",
    lean_src = "Lean/Elab/Notation.lean:135"
)]
pub fn elab_notation(m: &mut CommandM<'_>, stx: &Syntax) -> Result<(), Exception> {
    // version-diff 4.36..4.37 (V4_37): a builtin command elaborator: its table entry is the C symbol, held on
    // v4.37, so v4.37 runs its compiled original.
    use crate::elab::macro_arg_util::imports::lift_macro_m;
    let opt_node = |s: &Syntax, k: &Name| -> Option<Option<Syntax>> {
        if is_none(s) {
            Some(None)
        } else if matches_null(s, 1) && is_of_kind(&arg(s, 0), k) {
            Some(Some(arg(s, 0)))
        } else {
            None
        }
    };
    if !is_of_kind(stx, &cmd("notation")) {
        return cmd_unsupported();
    }
    let Some(doc) = opt_node(&arg(stx, 0), &cmd("docComment")) else {
        return cmd_unsupported();
    };
    let Some(attrs) = opt_node(&arg(stx, 1), &term_kind("attributes")) else {
        return cmd_unsupported();
    };
    let attrs: Option<Vec<Syntax>> = attrs.map(|a| crate::elab::quot::args(&arg(&a, 1)));
    let attr_kind = arg(stx, 2);
    if !is_of_kind(&attr_kind, &term_kind("attrKind")) {
        return cmd_unsupported();
    }
    let Some(prec) = opt_node(&arg(stx, 4), &name(&["Lean", "Parser", "precedence"])) else {
        return cmd_unsupported();
    };
    let prec = prec.map(|p| arg(&p, 1));
    let Some(name_q) = opt_node(&arg(stx, 5), &cmd("namedName")) else {
        return cmd_unsupported();
    };
    let name_q = name_q.map(|n| arg(&n, 3));
    let Some(prio_q) = opt_node(&arg(stx, 6), &cmd("namedPrio")) else {
        return cmd_unsupported();
    };
    let prio_q = prio_q.map(|n| arg(&n, 3));
    let items = crate::elab::quot::args(&arg(stx, 7));
    let rhs = arg(stx, 9);
    let attrs = add_inherit_doc_default(&rhs, attrs);
    let prio_obj = lean_types::Option::from_option(
        prio_q.map(|p| lean_types::init::prelude::TSyntax::from_obj(p.into_obj())),
    )
    .into_obj();
    let prio = Nat::from_obj(lift_macro_m(
        m,
        en_imports::eval_opt_prio_pap(prio_obj).into_obj(),
    )?);
    let mut syntax_parts = Vec::with_capacity(items.len());
    for it in &items {
        syntax_parts.push(Syntax::from_obj(lift_macro_m(
            m,
            en_imports::syntax_item_pap(it.clone()).into_obj(),
        )?));
    }
    let cat = slean_init::core_data::init::meta::defs::mk_ident_from(stx, name(&["term"]), false)
        .raw()
        .clone();
    let q = crate::elab::macro_arg_util::command_quot(m);
    let opt = |x: Option<Syntax>| q.null(x.into_iter().collect());
    let attrs_part = match &attrs {
        Some(a) => q.null(vec![q.node(
            term_kind("attributes"),
            vec![q.atom("@["), q.null(a.clone()), q.atom("]")],
        )]),
        None => q.null(vec![]),
    };
    let syntax_cmd = q.node(
        cmd("syntax"),
        vec![
            opt(doc.clone()),
            attrs_part,
            attr_kind.clone(),
            q.atom("syntax"),
            opt(prec.map(|p| {
                q.node(
                    name(&["Lean", "Parser", "precedence"]),
                    vec![q.atom(":"), p],
                )
            })),
            opt(name_q.map(|n| {
                q.node(
                    cmd("namedName"),
                    vec![q.atom("("), q.atom("name"), q.atom(":="), n, q.atom(")")],
                )
            })),
            q.null(vec![q.node(
                cmd("namedPrio"),
                vec![
                    q.atom("("),
                    q.atom("priority"),
                    q.atom(":="),
                    crate::elab::quot::quote_nat(&prio),
                    q.atom(")"),
                ],
            )]),
            q.null(syntax_parts),
            q.atom(":"),
            cat,
        ],
    );
    let kind = crate::elab::syntax::elab_syntax(m, &syntax_cmd)?;
    let vars: Vec<Syntax> = items
        .iter()
        .filter(|it| {
            slean_init::core_data::init::prelude::syntax_get_kind((*it).clone()) == cmd("identPrec")
        })
        .map(|it| arg(it, 0))
        .collect();
    let qrhs = antiquote(&vars, &rhs);
    let mut pat_args = Vec::with_capacity(items.len());
    for it in &items {
        pat_args.push(Syntax::from_obj(lift_macro_m(
            m,
            en_imports::pattern_pap(it.clone()).into_obj(),
        )?));
    }
    let pat = slean_init::core_data::init::prelude::mk_node(kind, LArray::from_vec(pat_args))
        .raw()
        .clone();
    let q = crate::elab::macro_arg_util::command_quot(m);
    let quot = |t: Syntax| q.node(term_kind("quot"), vec![q.atom("`("), t, q.atom(")")]);
    let alt = q.node(
        term_kind("matchAlt"),
        vec![
            q.atom("|"),
            q.null(vec![q.null(vec![quot(pat.clone())])]),
            q.atom("=>"),
            q.node(
                term_kind("precheckedQuot"),
                vec![q.atom("`"), quot(qrhs.clone())],
            ),
        ],
    );
    let macro_decl = q.node(
        cmd("macro_rules"),
        vec![
            q.null(vec![]),
            q.null(vec![]),
            attr_kind.clone(),
            q.atom("macro_rules"),
            q.null(vec![]),
            q.node(term_kind("matchAlts"), vec![q.null(vec![alt])]),
        ],
    );
    if crate::elab::syntax::is_local_attr_kind(&attr_kind) {
        use lean_types::lean::elab::command::StateApi as _;
        use lean_types::lean::elab::command::scope::ScopeApi as _;
        let opts = crate::elab::command::get_scope(m)?.opts().clone();
        let opts = crate::data::data::options::set_bool(
            opts,
            name(&["quotPrecheck", "allowSectionVars"]),
            true,
        );
        // `withScope (fun sc => { sc with opts }) do elabCommand macroDecl`
        let scopes: Vec<lean_types::lean::elab::command::scope::Scope> =
            m.with_state(|s| s.scopes().iter().cloned().collect());
        match scopes.first().cloned() {
            None => {
                crate::elab::command::elab_command(m, macro_decl)?;
            }
            Some(h) => {
                let tail = lean_types::List::from_vec(scopes[1..].to_vec());
                lean_obj::except::try_finally(
                    m,
                    |m| {
                        let new_scopes =
                            lean_types::List::cons(h.clone().with_opts(opts), tail.clone());
                        m.state().update(|s| s.with_scopes(new_scopes));
                        crate::elab::command::elab_command(m, macro_decl.clone()).map(|_| ())
                    },
                    |m| {
                        let old = lean_types::List::cons(h.clone(), tail.clone());
                        m.state().update(|s| s.with_scopes(old));
                        Ok(())
                    },
                )?;
            }
        }
    } else {
        crate::elab::command::elab_command(m, macro_decl)?;
    }
    let r = lift_macro_m(
        m,
        en_imports::mk_unexpander_pap(attr_kind.clone(), pat, qrhs).into_obj(),
    )?;
    let delab: lean_types::Option<Syntax> = lean_types::Option::from_obj(r);
    if let Some(d) = delab.get() {
        // Deprecated constants on the right-hand side were reported by the quotation precheck.
        let d = d.clone();
        crate::elab::command::without_check_deprecated(m, |m| {
            crate::elab::command::elab_command(m, d)
        })?;
    }
    Ok(())
}

/// Port entry of `elabNotation`.
pub mod en_entries {
    use super::*;

    /// `elabNotation` (a `CommandElab`).
    #[lean_obj::lean_export("Lean.Elab.Command.elabNotation", boxed)]
    pub fn elab_notation(m: &mut CommandM<'_>, stx: Syntax) -> Result<(), Exception> {
        super::elab_notation(m, &stx)
    }
}
