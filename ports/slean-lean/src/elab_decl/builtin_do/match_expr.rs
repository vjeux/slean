//! Port of Lean v4.35.0's `src/Lean/Elab/BuiltinDo/MatchExpr.lean` (Copyright (c) 2025 Lean FRO
//! LLC, Apache 2.0; author Sebastian Graf): `match_expr` and `let_expr` elements (the quotations
//! build their syntax through [`crate::elab_decl::quote`]).

use crate::elab_decl::dm::{self, DoElabM, R, name_of, text};
use crate::elab_decl::do_::basic::{
    arg, do_elab_to_syntax_r, elab_do_seq, mk_monad_app, throw_unsupported_syntax,
    with_duplicable_cont_r,
};
use crate::elab_decl::do_::pattern_var::is_kind;
use crate::elab_decl::quote::{Q, pre_decl};
use lean_obj::{LeanLazy, Nat, Value};
use lean_types::init::prelude::{
    Context as MacroContext, Exception as MacroException, ExceptionApi, Name, ResultApi,
    State as MacroState, Syntax, TSyntax,
};
use lean_types::lean::elab::r#do::basic::{ContextApi, DoElemCont, DoElemContKind};
use lean_types::lean::elab::r#do::infer_control_info::ControlInfo;
use lean_types::lean::expr::Expr;
use lean_types::{Option as LOption, OptionApi};

type MacroResult = lean_types::init::prelude::Result<MacroException, MacroState, Syntax>;

static K_DO_LET_EXPR: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doLetExpr"]));
static K_DO_LET_META_EXPR: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doLetMetaExpr"]));
static K_DO_MATCH_EXPR: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doMatchExpr"]));
static K_MATCH_EXPR: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "matchExpr"]));
static K_MATCH_EXPR_PAT: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "matchExprPat"]));
static K_MATCH_EXPR_ALTS: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "matchExprAlts"]));
static K_MATCH_EXPR_ALT: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "matchExprAlt"]));
static K_MATCH_EXPR_ELSE_ALT: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "matchExprElseAlt"]));
static K_HOLE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "hole"]));
static K_DO_EXPR: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doExpr"]));
static K_APP: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "app"]));

fn matches_null(s: &Syntax, n: usize) -> bool {
    slean_init::core_data::init::prelude::syntax_matches_null(s.clone(), &Nat::small(n))
}

fn t(s: Syntax) -> TSyntax {
    TSyntax::from_obj(s.into_obj())
}

/// `(doElem| match_expr $[(meta := false)]? $discr:term with | $pat:matchExprPat => $then | _ => $else)`.
pub(crate) fn q_match_expr(
    q: &Q,
    meta_false: bool,
    discr: Syntax,
    pat: Syntax,
    then_branch: Syntax,
    else_branch: Syntax,
) -> Syntax {
    let meta = if meta_false {
        q.null(vec![
            q.atom("("),
            q.atom("meta"),
            q.atom(":="),
            q.atom("false"),
            q.atom(")"),
        ])
    } else {
        q.null(vec![])
    };
    let alt = q.node(
        K_MATCH_EXPR_ALT.get(),
        vec![q.atom("|"), pat, q.atom("=>"), then_branch],
    );
    let else_alt = q.node(
        K_MATCH_EXPR_ELSE_ALT.get(),
        vec![
            q.atom("|"),
            q.node(K_HOLE.get(), vec![q.atom("_")]),
            q.atom("=>"),
            else_branch,
        ],
    );
    q.node(
        K_DO_MATCH_EXPR.get(),
        vec![
            q.atom("match_expr"),
            meta,
            discr,
            q.atom("with"),
            q.node(K_MATCH_EXPR_ALTS.get(), vec![q.null(vec![alt]), else_alt]),
        ],
    )
}

/// The two `let_expr` expanders: `let_expr pat := discr | else; then` (and `←`) as `match_expr`.
fn expand_let_expr(
    stx: Syntax,
    ctx: &MacroContext,
    st: MacroState,
    k: &'static LeanLazy<Name>,
    meta_false: bool,
) -> MacroResult {
    // `(doElem| let_expr $pat:matchExprPat := $discr:term | $elseBranch $thenBranch)`
    if !(is_kind(&stx, k)
        && is_kind(&arg(&stx, 1), &K_MATCH_EXPR_PAT)
        && matches_null(&arg(&stx, 6), 1))
    {
        return MacroResult::error(MacroException::unsupported_syntax(), st);
    }
    let (pat, discr, else_branch, then_branch) = (
        arg(&stx, 1),
        arg(&stx, 3),
        arg(&stx, 5),
        arg(&arg(&stx, 6), 0),
    );
    let q = Q::of_macro(ctx);
    MacroResult::ok(
        q_match_expr(&q, meta_false, discr, pat, then_branch, else_branch),
        st,
    )
}

/// `expandDoLetExpr` (private): `let_expr pat := discr | else; then`.
#[lean_obj::builtin_macro(
    "Lean.Parser.Term.doLetExpr",
    decl = "_private.Lean.Elab.BuiltinDo.MatchExpr.0.Lean.Elab.Do.expandDoLetExpr",
    lean_src = "Lean/Elab/BuiltinDo/MatchExpr.lean:20"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinDo.MatchExpr.0.Lean.Elab.Do.expandDoLetExpr",
    boxed
)]
pub fn expand_do_let_expr(stx: Syntax, ctx: &MacroContext, st: MacroState) -> MacroResult {
    expand_let_expr(stx, ctx, st, &K_DO_LET_EXPR, true)
}

/// `expandDoLetMetaExpr` (private): `let_expr pat ← discr | else; then`.
#[lean_obj::builtin_macro(
    "Lean.Parser.Term.doLetMetaExpr",
    decl = "_private.Lean.Elab.BuiltinDo.MatchExpr.0.Lean.Elab.Do.expandDoLetMetaExpr",
    lean_src = "Lean/Elab/BuiltinDo/MatchExpr.lean:29"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinDo.MatchExpr.0.Lean.Elab.Do.expandDoLetMetaExpr",
    boxed
)]
pub fn expand_do_let_meta_expr(stx: Syntax, ctx: &MacroContext, st: MacroState) -> MacroResult {
    expand_let_expr(stx, ctx, st, &K_DO_LET_META_EXPR, false)
}

/// `elabDoMatchExpr` (private): a `match_expr` element; without `(meta := false)` the
/// discriminant is first bound through `instantiateMVarsIfMVarApp`.
#[lean_obj::builtin_do_elem_elab(
    "Lean.Parser.Term.doMatchExpr",
    decl = "_private.Lean.Elab.BuiltinDo.MatchExpr.0.Lean.Elab.Do.elabDoMatchExpr",
    lean_src = "Lean/Elab/BuiltinDo/MatchExpr.lean:38"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinDo.MatchExpr.0.Lean.Elab.Do.elabDoMatchExpr",
    boxed
)]
pub fn elab_do_match_expr(m: &mut DoElabM<'_>, stx: TSyntax, dec: DoElemCont) -> R<Expr> {
    // `(doMatchExpr| match_expr $[(meta := false)%$metaFalseTk?]? $discr with $alts)`
    let s = Syntax::from_obj(stx.clone().into_obj());
    if !is_kind(&s, &K_DO_MATCH_EXPR) {
        return throw_unsupported_syntax();
    }
    let opt = arg(&s, 1);
    let meta_false = if slean_init::core_data::init::meta::defs::syntax_is_none(&opt) {
        false
    } else if matches_null(&opt, 5) {
        true
    } else {
        return throw_unsupported_syntax();
    };
    let (discr, alts) = (arg(&s, 2), arg(&s, 4));
    let info =
        crate::elab_decl::do_::infer_control_info::infer_control_info_elem(dm::term(m), stx)?;
    if !meta_false {
        // i.e., implicitly (meta := true)
        let n = crate::elab_decl::do_::basic::mk_fresh_user_name(m, name_of(&["__x"]))?;
        let x = slean_init::core_data::init::meta::defs::mk_ident_from(&discr, n, false);
        // `(doElem| instantiateMVarsIfMVarApp $discr)`
        let q = Q::of_core(dm::core_ctx(m));
        let f = q.ident(
            "instantiateMVarsIfMVarApp",
            name_of(&["instantiateMVarsIfMVarApp"]),
            vec![pre_decl(name!("Lean.Meta.instantiateMVarsIfMVarApp"))],
        );
        let rhs = q.node(
            K_DO_EXPR.get(),
            vec![q.node(K_APP.get(), vec![f, q.null(vec![discr])])],
        );
        let x2 = Syntax::from_obj(x.clone().into_obj());
        let k = dm::do_fn(0, move |m, _| {
            Ok(elab_do_match_expr_no_meta(
                m,
                info.clone(),
                t(x2.clone()),
                t(alts.clone()),
                dec.clone(),
            )?
            .into_obj())
        });
        return crate::elab_decl::builtin_do::basic::elab_do_id_decl(
            m,
            x,
            LOption::none(),
            t(rhs),
            k.into_obj(),
            DoElemContKind::NonDuplicable,
        );
    }
    elab_do_match_expr_no_meta(m, info, t(discr), t(alts), dec)
}

/// `elabDoMatchExpr.elabDoMatchExprNoMeta info discr alts dec` (private).
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinDo.MatchExpr.0.Lean.Elab.Do.elabDoMatchExpr.elabDoMatchExprNoMeta",
    boxed
)]
pub fn elab_do_match_expr_no_meta(
    m: &mut DoElabM<'_>,
    info: ControlInfo,
    discr: TSyntax,
    alts: TSyntax,
    dec: DoElemCont,
) -> R<Expr> {
    let (discr, alts) = (
        Syntax::from_obj(discr.into_obj()),
        Syntax::from_obj(alts.into_obj()),
    );
    with_duplicable_cont_r(
        m,
        dec,
        info,
        std::rc::Rc::new(move |m, dec| {
            let alts_arr: Vec<Syntax> =
                slean_init::core_data::init::prelude::syntax_get_args(&arg(&alts, 0))
                    .iter()
                    .cloned()
                    .collect();
            elab_match(m, discr.clone(), alts.clone(), dec, 0, alts_arr)
        }),
    )
}

/// `elabDoMatchExprNoMeta.elabMatch i altsArr`: each alternative's right-hand side elaborated to
/// syntax, then the else alternative's and the term `match_expr`.
fn elab_match(
    m: &mut DoElabM<'_>,
    discr: Syntax,
    alts: Syntax,
    dec: DoElemCont,
    i: usize,
    alts_arr: Vec<Syntax>,
) -> R<Expr> {
    if i < alts_arr.len() {
        // `(matchExprAltExpr| | $pattern => $seq)`
        let alt = &alts_arr[i];
        if !is_kind(alt, &K_MATCH_EXPR_ALT) {
            return throw_unsupported_syntax();
        }
        let (pattern, seq) = (arg(alt, 1), arg(alt, 3));
        let vars = crate::elab_decl::do_::pattern_var::get_expr_pattern_vars_ex(
            dm::term(m),
            t(pattern.clone()),
        )?;
        crate::elab_decl::do_::basic::check_mut_vars_for_shadowing(m, &vars)?;
        let (seq2, dec2) = (seq.clone(), dec.clone());
        let r = do_elab_to_syntax_r(
            m,
            dm::msg(vec![
                text("match_expr alternative "),
                dm::of_syntax(&pattern),
            ]),
            move |m| elab_do_seq(m, t(seq2.clone()), dec2.clone(), true),
            move |m, rhs| {
                // `(matchExprAltExpr| | $pattern => $rhs)`
                let q = Q::of_core(dm::core_ctx(m));
                let new_alt = q.node(
                    K_MATCH_EXPR_ALT.get(),
                    vec![
                        q.atom("|"),
                        pattern.clone(),
                        q.atom("=>"),
                        Syntax::from_obj(rhs.into_obj()),
                    ],
                );
                let mut arr = alts_arr.clone();
                arr[i] = new_alt;
                Ok(elab_match(m, discr.clone(), alts.clone(), dec.clone(), i + 1, arr)?.into_obj())
            },
            &seq,
        )?;
        return Ok(Expr::from_obj(r));
    }
    let else_seq = arg(&arg(&alts, 1), 3);
    let es = else_seq.clone();
    let dec2 = dec.clone();
    let r = do_elab_to_syntax_r(
        m,
        text("match_expr else alternative"),
        move |m| elab_do_seq(m, t(es.clone()), dec2.clone(), true),
        move |m, rhs| {
            let rhs = Syntax::from_obj(rhs.into_obj());
            let alts0 = slean_init::core_data::init::syntax::syntax_set_args(
                arg(&alts, 0),
                lean_obj::LArray::from_vec(alts_arr.clone()),
            );
            let alts = slean_init::core_data::init::syntax::syntax_set_arg(
                alts.clone(),
                &Nat::small(0),
                alts0,
            );
            let alts1 = slean_init::core_data::init::syntax::syntax_set_arg(
                arg(&alts, 1),
                &Nat::small(3),
                rhs,
            );
            let alts =
                slean_init::core_data::init::syntax::syntax_set_arg(alts, &Nat::small(1), alts1);
            let rt = dm::ctx(m).do_block_result_type().clone();
            let m_gamma = mk_monad_app(m, rt)?;
            // `(match_expr $discr with $alts)`
            let q = Q::of_core(dm::core_ctx(m));
            let term = q.node(
                K_MATCH_EXPR.get(),
                vec![q.atom("match_expr"), discr.clone(), q.atom("with"), alts],
            );
            Ok(crate::elab::term::term_elab_m::elab_term(
                dm::term(m),
                term,
                LOption::some(m_gamma),
                true,
                true,
            )?
            .into_obj())
        },
        &else_seq,
    )?;
    Ok(Expr::from_obj(r))
}
