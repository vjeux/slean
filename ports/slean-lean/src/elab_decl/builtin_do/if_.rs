//! Port of Lean v4.37.0's `src/Lean/Elab/BuiltinDo/If.lean` (Copyright (c) 2025 Lean FRO LLC,
//! Apache 2.0; author Sebastian Graf): `if` elements (the quotations build their syntax through
//! [`crate::elab_decl::quote`]).

use crate::elab_decl::dm::text;
use crate::elab_decl::dm::{DoElabM, R, name_of};
use crate::elab_decl::do_::basic::{
    arg, do_elab_to_syntax_r, elab_do_seq, mk_monad_app, throw_unsupported_syntax,
    with_duplicable_cont_r,
};
use crate::elab_decl::do_::infer_control_info::{control_info_alternative, infer_control_info_seq};
use crate::elab_decl::do_::pattern_var::is_kind;
use crate::elab_decl::quote::{Q, tk_atom};
use lean_obj::{LeanLazy, Nat, Value};
use lean_types::init::prelude::{Name, Syntax, SyntaxApi, TSyntax};
use lean_types::lean::elab::r#do::basic::ContextApi;
use lean_types::lean::elab::r#do::basic::DoElemCont;
use lean_types::lean::expr::Expr;
use lean_types::{Option as LOption, OptionApi};

static K_DO_IF: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doIf"]));
static K_DO_IF_PROP: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doIfProp"]));

fn t(s: Syntax) -> TSyntax {
    TSyntax::from_obj(s.into_obj())
}

fn matches_null(s: &Syntax, n: usize) -> bool {
    slean_init::core_data::init::prelude::syntax_matches_null(s.clone(), &Nat::small(n))
}

/// `elabDoIf`: an `if c then t else e` element (`expandDoIf` has removed `else if` and
/// `if let`), its continuation shared by both branches.
#[lean_obj::builtin_do_elem_elab(
    "Lean.Parser.Term.doIf",
    decl = "Lean.Elab.Do.elabDoIf",
    lean_src = "Lean/Elab/BuiltinDo/If.lean:43"
)]
#[lean_obj::lean_export("Lean.Elab.Do.elabDoIf", boxed)]
pub fn elab_do_if(m: &mut DoElabM<'_>, stx: TSyntax, dec: DoElemCont) -> R<Expr> {
    // `(doIf|if $cond:doIfCond then $thenSeq else $elseSeq)`
    let s = Syntax::cast_ref(stx.as_obj()).clone();
    if !(is_kind(&s, &K_DO_IF) && matches_null(&arg(&s, 4), 0) && matches_null(&arg(&s, 5), 2)) {
        return throw_unsupported_syntax();
    }
    let cond = arg(&s, 1);
    let then_seq = t(arg(&s, 3));
    let else_seq = t(arg(&arg(&s, 5), 1));
    let then_info = infer_control_info_seq(crate::elab_decl::dm::term(m), then_seq.clone())?;
    let else_info = infer_control_info_seq(crate::elab_decl::dm::term(m), else_seq.clone())?;
    let info = control_info_alternative(then_info, else_info);
    with_duplicable_cont_r(
        m,
        dec,
        info,
        std::rc::Rc::new(move |m, dec| {
            if is_kind(&cond, &K_DO_IF_PROP) {
                let h = arg(&cond, 0);
                // `(doIfCond|$cond)`
                if matches_null(&h, 0) {
                    return elab_do_if_elab_ite(
                        m,
                        t(arg(&cond, 1)),
                        then_seq.clone(),
                        else_seq.clone(),
                        dec,
                    );
                }
                // `(doIfCond|$h : $cond)`
                if matches_null(&h, 2) {
                    return elab_do_if_elab_dite(
                        m,
                        t(arg(&h, 0)),
                        t(arg(&cond, 1)),
                        then_seq.clone(),
                        else_seq.clone(),
                        dec,
                    );
                }
            }
            throw_unsupported_syntax()
        }),
    )
}

static K_TERM_IF_THEN_ELSE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["termIfThenElse"]));
static K_TERM_DEP_IF_THEN_ELSE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["termDepIfThenElse"]));
static K_BINDER_IDENT: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "binderIdent"]));
static K_HOLE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "hole"]));
static K_IDENT: LeanLazy<Name> = LeanLazy::new(|| name_of(&["ident"]));

/// The two branches of an `if`, elaborated to syntax, then `mk` builds the term and it is
/// elaborated against `m γ`.
fn elab_if_branches(
    m: &mut DoElabM<'_>,
    cond: &TSyntax,
    then_seq: TSyntax,
    else_seq: TSyntax,
    dec: DoElemCont,
    mk: std::rc::Rc<dyn Fn(&Q, Syntax, Syntax) -> R<Syntax>>,
) -> R<Expr> {
    let _ = cond;
    let (dec1, dec2) = (dec.clone(), dec);
    let r = do_elab_to_syntax_r(
        m,
        text("then branch of if with condition {cond}"),
        move |m| elab_do_seq(m, then_seq.clone(), dec1.clone(), true),
        move |m, then_| {
            let (else_seq, dec2, mk) = (else_seq.clone(), dec2.clone(), mk.clone());
            let then_ = Syntax::from_obj(then_.into_obj());
            do_elab_to_syntax_r(
                m,
                text("else branch of if with condition {cond}"),
                move |m| elab_do_seq(m, else_seq.clone(), dec2.clone(), true),
                move |m, else_| {
                    let rt = crate::elab_decl::dm::ctx(m).do_block_result_type().clone();
                    let m_gamma = mk_monad_app(m, rt)?;
                    let q = Q::of_core(crate::elab_decl::dm::core_ctx(m));
                    let stx = mk(&q, then_.clone(), Syntax::from_obj(else_.into_obj()))?;
                    Ok(crate::elab::term::term_elab_m::elab_term_ensuring_type(
                        crate::elab_decl::dm::term(m),
                        stx,
                        LOption::some(m_gamma),
                        true,
                        true,
                        LOption::none(),
                    )?
                    .into_obj())
                },
                &Syntax::missing(),
            )
        },
        &Syntax::missing(),
    )?;
    Ok(Expr::from_obj(r))
}

/// `elabDoIf.elabIte cond thenSeq elseSeq dec`: `if cond then … else …` on syntax.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinDo.If.0.Lean.Elab.Do.elabDoIf.elabIte",
    boxed
)]
pub fn elab_do_if_elab_ite(
    m: &mut DoElabM<'_>,
    cond: TSyntax,
    then_seq: TSyntax,
    else_seq: TSyntax,
    dec: DoElemCont,
) -> R<Expr> {
    let c = Syntax::from_obj(cond.clone().into_obj());
    elab_if_branches(
        m,
        &cond,
        then_seq,
        else_seq,
        dec,
        std::rc::Rc::new(move |q, then_, else_| {
            // `(if $cond then $then_ else $else_)`
            Ok(q.node(
                K_TERM_IF_THEN_ELSE.get(),
                vec![
                    q.atom("if"),
                    c.clone(),
                    q.atom("then"),
                    then_,
                    q.atom("else"),
                    else_,
                ],
            ))
        }),
    )
}

/// `elabDoIf.elabDite h cond thenSeq elseSeq dec`: `if h : cond then … else …` on syntax.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinDo.If.0.Lean.Elab.Do.elabDoIf.elabDite",
    boxed
)]
pub fn elab_do_if_elab_dite(
    m: &mut DoElabM<'_>,
    h: TSyntax,
    cond: TSyntax,
    then_seq: TSyntax,
    else_seq: TSyntax,
    dec: DoElemCont,
) -> R<Expr> {
    let (h, c) = (
        Syntax::from_obj(h.into_obj()),
        Syntax::from_obj(cond.clone().into_obj()),
    );
    if matches!(
        h.view(),
        lean_types::init::prelude::SyntaxView::Ident { .. }
    ) {
        crate::elab_decl::do_::basic::check_mut_vars_for_shadowing(
            m,
            &lean_obj::LArray::new().push(t(h.clone())),
        )?;
    }
    elab_if_branches(
        m,
        &cond,
        then_seq,
        else_seq,
        dec,
        std::rc::Rc::new(move |q, then_, else_| {
            let binder = if is_kind(&h, &K_HOLE) {
                // `(_%$tk)`, then `(if _%$tk : $cond then $then_ else $else_)`
                let tk = arg(&h, 0);
                q.node(K_HOLE.get(), vec![tk_atom(&tk, "_")])
            } else if is_kind(&h, &K_IDENT) {
                // `($h:ident)`, then `(if $h:ident : $cond then $then_ else $else_)`
                h.clone()
            } else {
                return throw_unsupported_syntax();
            };
            Ok(q.node(
                K_TERM_DEP_IF_THEN_ELSE.get(),
                vec![
                    q.atom("if"),
                    q.node(K_BINDER_IDENT.get(), vec![binder]),
                    q.atom(":"),
                    c.clone(),
                    q.atom("then"),
                    then_,
                    q.atom("else"),
                    else_,
                ],
            ))
        }),
    )
}

static K_GROUP: LeanLazy<Name> = LeanLazy::new(|| name_of(&["group"]));
static K_DO_IF_LET: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doIfLet"]));
static K_DO_IF_LET_PURE: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doIfLetPure"]));
static K_DO_IF_LET_BIND: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doIfLetBind"]));
static K_DO_SKIP: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "InternalSyntax", "doSkip"]));
static K_DO_SEQ_INDENT: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doSeqIndent"]));
static K_DO_SEQ_ITEM: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doSeqItem"]));
static K_DO_MATCH: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doMatch"]));
static K_MATCH_DISCR: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "matchDiscr"]));
static K_MATCH_ALTS: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "matchAlts"]));
static K_MATCH_ALT: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "matchAlt"]));
static K_NESTED_ACTION: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "nestedAction"]));
static K_DO_EXPR: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doExpr"]));

type MacroResult = lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    Syntax,
>;

/// `(doSeq|$e:doElem)`.
pub(crate) fn seq_of_elem(q: &Q, e: Syntax) -> Syntax {
    q.node(
        K_DO_SEQ_INDENT.get(),
        vec![q.null(vec![q.node(K_DO_SEQ_ITEM.get(), vec![e, q.null(vec![])])])],
    )
}

/// `(doElem| match $discr with | $pat:term => $t | _ => $e)`.
pub(crate) fn match_else(q: &Q, discr: Syntax, pat: Syntax, t: Syntax, e: Syntax) -> Syntax {
    let alt = |p: Syntax, rhs: Syntax| {
        q.node(
            K_MATCH_ALT.get(),
            vec![
                q.atom("|"),
                q.null(vec![q.null(vec![p])]),
                q.atom("=>"),
                rhs,
            ],
        )
    };
    let hole = q.node(K_HOLE.get(), vec![q.atom("_")]);
    q.node(
        K_DO_MATCH.get(),
        vec![
            q.atom("match"),
            q.null(vec![]),
            q.null(vec![]),
            q.null(vec![]),
            q.null(vec![
                q.node(K_MATCH_DISCR.get(), vec![q.null(vec![]), discr]),
            ]),
            q.atom("with"),
            q.node(
                K_MATCH_ALTS.get(),
                vec![q.null(vec![alt(pat, t), alt(hole, e)])],
            ),
        ],
    )
}

/// If the given syntax is a `doIf`, return an equivalent `doIf` that has an `else` but no `else if`s or
/// `if let`s.
#[lean_obj::builtin_macro(
    "Lean.Parser.Term.doIf",
    decl = "Lean.Elab.Do.expandDoIf",
    lean_src = "Lean/Elab/BuiltinDo/If.lean:25",
    doc
)]
#[lean_obj::lean_export("Lean.Elab.Do.expandDoIf", boxed)]
pub fn expand_do_if(
    stx: Syntax,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> MacroResult {
    use lean_types::init::prelude::{ExceptionApi, ResultApi};
    let unsupported = |st| {
        MacroResult::error(
            lean_types::init::prelude::Exception::unsupported_syntax(),
            st,
        )
    };
    if !is_kind(&stx, &K_DO_IF) {
        return unsupported(st);
    }
    let (tk, cond) = (arg(&stx, 0), arg(&stx, 1));
    // `(doElem|if $_:doIfProp then $_ else $_)`
    if is_kind(&cond, &K_DO_IF_PROP)
        && matches_null(&arg(&stx, 4), 0)
        && matches_null(&arg(&stx, 5), 2)
    {
        return unsupported(st);
    }
    // `(doElem|if%$tk $cond:doIfCond then $t $[else if%$tks $conds:doIfCond then $ts]* $[else $e?]?)`
    let mut conds = Vec::new();
    let mut ts = Vec::new();
    for v in slean_init::core_data::init::prelude::syntax_get_args(&arg(&stx, 4)).iter() {
        if !(is_kind(v, &K_GROUP) && is_kind(&arg(v, 0), &K_GROUP)) {
            return unsupported(st);
        }
        conds.push(arg(v, 1));
        ts.push(arg(v, 3));
    }
    let t = arg(&stx, 3);
    let opt = arg(&stx, 5);
    let e_q = if slean_init::core_data::init::meta::defs::syntax_is_none(&opt) {
        None
    } else if matches_null(&opt, 2) {
        Some(arg(&opt, 1))
    } else {
        return unsupported(st);
    };
    let q = Q::of_macro(ctx);
    // `(doSeq| skip%$tk)`
    let mut e =
        e_q.unwrap_or_else(|| seq_of_elem(&q, q.node(K_DO_SKIP.get(), vec![tk_atom(&tk, "skip")])));
    let mut e_is_seq = true;
    conds.reverse();
    conds.push(cond);
    ts.reverse();
    ts.push(t);
    for (cond, t) in conds.into_iter().zip(ts) {
        if !e_is_seq {
            e = seq_of_elem(&q, e);
        }
        e = if is_kind(&cond, &K_DO_IF_LET) && is_kind(&arg(&cond, 2), &K_DO_IF_LET_PURE) {
            // `(doIfCond|let $pat := $d)`, then `(doElem| match $d:term with | $pat:term => $t | _ => $e)`
            let (pat, d) = (arg(&cond, 1), arg(&arg(&cond, 2), 1));
            match_else(&q, d, pat, t, e)
        } else if is_kind(&cond, &K_DO_IF_LET) && is_kind(&arg(&cond, 2), &K_DO_IF_LET_BIND) {
            // `(doIfCond|let $pat ← $d)`, then `(doElem| match ← $d:term with | $pat:term => $t | _ => $e)`
            let (pat, d) = (arg(&cond, 1), arg(&arg(&cond, 2), 1));
            let discr = q.node(
                K_NESTED_ACTION.get(),
                vec![q.atom("←"), q.node(K_DO_EXPR.get(), vec![d])],
            );
            match_else(&q, discr, pat, t, e)
        } else if is_kind(&cond, &K_DO_IF_PROP) {
            // `(doElem| if $cond:doIfProp then $t else $e)`
            q.node(
                K_DO_IF.get(),
                vec![
                    q.atom("if"),
                    cond,
                    q.atom("then"),
                    t,
                    q.null(vec![]),
                    q.null(vec![q.atom("else"), e]),
                ],
            )
        } else {
            return unsupported(st);
        };
        e_is_seq = false;
    }
    MacroResult::ok(e, st)
}
