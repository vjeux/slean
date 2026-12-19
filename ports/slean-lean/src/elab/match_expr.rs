//! Port of Lean v4.36.0's `src/Lean/Elab/MatchExpr.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on lean-obj's safe API: `match_expr`'s alternatives and the helpers of the
//! `if-then-else` tree it expands to.

#![forbid(unsafe_code)]

use crate::elab::macro_m::{MResult, MacroM};
use crate::elab::quot::{Quot, arg, args, get_id, is_none, is_of_kind, matches_null, name};
use lean_obj::{LArray, LString};
use lean_types::List;
use lean_types::init::prelude::{
    Context, Exception as MacroException, Name, Preresolved, PreresolvedApi, Result as EResult,
    SourceInfo, State, Syntax, SyntaxApi, TSyntax,
};
use lean_types::lean::elab::match_expr::{Alt, AltApi, ElseAlt, ElseAltApi};
use lean_types::prelude::*;

fn term(k: &str) -> Name {
    name(&["Lean", "Parser", "Term", k])
}

fn tsyntax(s: Syntax) -> TSyntax {
    TSyntax::from_obj(s.into_obj())
}

fn raw(s: &TSyntax) -> Syntax {
    s.raw().clone()
}

/// The namespaces open at `Lean/Elab/MatchExpr.lean`'s quotations (their `hygieneInfo`).
pub(crate) const OPENS: &[&[&str]] = &[
    &["Lean", "Elab", "Term", "MatchExpr"],
    &["Lean", "Parser", "Term"],
    &["Lean", "Elab", "Term"],
    &["Lean", "Parser"],
];

/// `toElseAlt? stx`: a `match_expr` else-alternative `| _ => rhs`.
pub fn to_else_alt_q(stx: &Syntax) -> Option<ElseAlt> {
    if !is_of_kind(stx, &term("matchExprElseAlt")) {
        return None;
    }
    Some(ElseAlt::mk(arg(stx, 3)))
}

/// `toAlt? stx`: a `match_expr` alternative `| $[$var? @]? $funName:ident $pvars* => rhs` (its
/// pattern variables reversed, `_` as `none`).
pub fn to_alt_q(stx: &Syntax) -> Option<Alt> {
    if !is_of_kind(stx, &term("matchExprAlt")) {
        return None;
    }
    let pat = arg(stx, 1);
    if !is_of_kind(&pat, &term("matchExprPat")) {
        return None;
    }
    let v = arg(&pat, 0);
    let var = if is_none(&v) {
        None
    } else if matches_null(&v, 2) {
        Some(tsyntax(arg(&v, 0)))
    } else {
        return None;
    };
    let fun_name = arg(&pat, 1);
    if !is_of_kind(&fun_name, &name(&["ident"])) {
        return None;
    }
    let pvars: Vec<lean_types::Option<TSyntax>> = args(&arg(&pat, 2))
        .into_iter()
        .rev()
        .map(|a| {
            lean_types::Option::from_option(if is_of_kind(&a, &term("hole")) {
                None
            } else {
                Some(tsyntax(a))
            })
        })
        .collect();
    Some(Alt::mk(
        lean_types::Option::from_option(var),
        tsyntax(fun_name),
        List::from_vec(pvars),
        arg(stx, 3),
        tsyntax(Syntax::missing()),
        List::nil(),
    ))
}

fn pvars_empty(alt: &Alt) -> bool {
    alt.pvars().iter().next().is_none()
}

/// `getFunNamesToMatch alts`: the function names of the alternatives with no pattern variable
/// left (each name once, in order).
pub fn get_fun_names_to_match(alts: &List<Alt>) -> Vec<TSyntax> {
    let mut fun_names: Vec<TSyntax> = Vec::new();
    for alt in alts.iter() {
        if pvars_empty(alt) {
            let id = get_id(&raw(alt.fun_name()));
            if !fun_names.iter().any(|f| get_id(&raw(f)) == id) {
                fun_names.push(alt.fun_name().clone());
            }
        }
    }
    fun_names
}

/// `shouldSaveActual alts`: whether an alternative's next pattern variable is not `_`.
pub fn should_save_actual(alts: &List<Alt>) -> bool {
    alts.iter()
        .any(|alt| alt.pvars().iter().next().is_some_and(|p| p.get().is_some()))
}

/// `getAltFor? alts funName`: the first alternative for `funName` with no pattern variable left.
pub fn get_alt_for_q(alts: &List<Alt>, fun_name: &TSyntax) -> Option<Alt> {
    let id = get_id(&raw(fun_name));
    alts.iter()
        .find(|alt| get_id(&raw(alt.fun_name())) == id && pvars_empty(alt))
        .cloned()
}

/// `next alts actual`: the alternatives with pattern variables left, the first one removed
/// (`actual` saved if it was not `_`).
pub fn next(alts: &List<Alt>, actual: &TSyntax) -> Vec<Alt> {
    let mut out = Vec::new();
    for alt in alts.iter() {
        let pvars: Vec<lean_types::Option<TSyntax>> = alt.pvars().iter().cloned().collect();
        let Some((first, rest)) = pvars.split_first() else {
            continue;
        };
        let rest = List::from_vec(rest.to_vec());
        if first.get().is_some() {
            let actuals = List::cons(actual.clone(), alt.actuals().clone());
            out.push(alt.clone().with_pvars(rest).with_actuals(actuals));
        } else {
            out.push(alt.clone().with_pvars(rest));
        }
    }
    out
}

/// `initK alt`: the alternative with a fresh `__do_jp` as its continuation `k`.
pub fn init_k(m: &mut MacroM, alt: Alt) -> MResult<Alt> {
    let k = m.with_fresh_macro_scope(|m| Ok(m.quot().ident("__do_jp")))?;
    Ok(alt.with_k(tsyntax(k)))
}

/// `(bracketedBinderF| ($x : $ty))`.
fn explicit_binder(q: &Quot, x: Syntax, ty: Syntax) -> Syntax {
    q.node(
        term("explicitBinder"),
        vec![
            q.atom("("),
            q.null(vec![x]),
            q.null(vec![q.atom(":"), ty]),
            q.null(vec![]),
            q.atom(")"),
        ],
    )
}

/// A quoted identifier naming both a declaration and a namespace.
fn decl_ns_ident(q: &Quot, raw: &str, n: Name) -> Syntax {
    q.ident_pre(
        raw,
        slean_init::core_data::init::meta::defs::string_to_name(LString::new(raw)),
        vec![
            Preresolved::decl(n.clone(), List::nil()),
            Preresolved::namespace(n),
        ],
    )
}

/// `getParams alt`: the continuation's binders `($var : Expr)` and `($x : Expr)` for the pattern
/// variables, or `(_ : Unit)`.
pub fn get_params(m: &mut MacroM, alt: &Alt) -> MResult<Vec<Syntax>> {
    let q = m.quot();
    let expr = || decl_ns_ident(&q, "Expr", name(&["Lean", "Expr"]));
    let mut params = Vec::new();
    if let Some(var) = alt.var_q().get() {
        params.push(explicit_binder(&q, raw(var), expr()));
    }
    let pvars: Vec<lean_types::Option<TSyntax>> = alt.pvars().iter().cloned().collect();
    for p in pvars.iter().rev() {
        if let Some(x) = p.get() {
            params.push(explicit_binder(&q, raw(x), expr()));
        }
    }
    if params.is_empty() {
        let hole = q.node(term("hole"), vec![q.atom("_")]);
        let unit = decl_ns_ident(&q, "Unit", name(&["Unit"]));
        return Ok(vec![explicit_binder(&q, hole, unit)]);
    }
    Ok(params)
}

/// `()` quoted: `tuple` with its hygienic `(`.
fn unit_tuple(q: &Quot) -> Syntax {
    let lp = q.node(
        term("hygienicLParen"),
        vec![
            q.atom("("),
            q.node(name(&["hygieneInfo"]), vec![q.hygiene_ident(OPENS)]),
        ],
    );
    q.node(term("tuple"), vec![lp, q.null(vec![]), q.atom(")")])
}

/// `getActuals discr alt`: the continuation's arguments (`discr` if the alternative binds it,
/// then the saved actuals), or `()`.
pub fn get_actuals(m: &mut MacroM, discr: &TSyntax, alt: &Alt) -> MResult<Vec<Syntax>> {
    let mut actuals = Vec::new();
    if alt.var_q().get().is_some() {
        actuals.push(raw(discr));
    }
    actuals.extend(alt.actuals().iter().map(raw));
    if actuals.is_empty() {
        let q = m.quot();
        return Ok(vec![unit_tuple(&q)]);
    }
    Ok(actuals)
}

/// `toDoubleQuotedName ident`: ``` ``ident ``` (atoms without position).
pub fn to_double_quoted_name(ident: &TSyntax) -> Syntax {
    let atom = || Syntax::atom(SourceInfo::none(), LString::new("`"));
    slean_init::core_data::init::prelude::mk_node(
        term("doubleQuotedName"),
        LArray::from_vec(vec![atom(), atom(), raw(ident)]),
    )
    .raw()
    .clone()
}

/// `f a*`.
fn app(q: &Quot, f: Syntax, args: Vec<Syntax>) -> Syntax {
    q.node(term("app"), vec![f, q.null(args)])
}

/// `($x).$field` (the parenthesis hygienic).
fn paren_proj(q: &Quot, x: Syntax, field: &str) -> Syntax {
    let lp = q.node(
        term("hygienicLParen"),
        vec![
            q.atom("("),
            q.node(name(&["hygieneInfo"]), vec![q.hygiene_ident(OPENS)]),
        ],
    );
    let paren = q.node(term("paren"), vec![lp, x, q.atom(")")]);
    q.node(term("proj"), vec![paren, q.atom("."), q.ident(field)])
}

/// `$id $binders* := $rhs` (a `letDecl`).
fn let_decl(q: &Quot, id: Syntax, binders: Vec<Syntax>, rhs: Syntax) -> Syntax {
    q.node(
        term("letDecl"),
        vec![q.node(
            term("letIdDecl"),
            vec![
                q.node(term("letId"), vec![id]),
                q.null(binders),
                q.null(vec![]),
                q.atom(":="),
                rhs,
            ],
        )],
    )
}

/// `let $id := $rhs; $body`.
fn let_in(q: &Quot, id: Syntax, rhs: Syntax, body: Syntax) -> Syntax {
    q.node(
        term("let"),
        vec![
            q.atom("let"),
            q.node(term("letConfig"), vec![q.null(vec![])]),
            let_decl(q, id, vec![], rhs),
            q.atom(";"),
            body,
        ],
    )
}

/// `let_delayed $id $binders* := $rhs; $body`.
fn let_delayed(q: &Quot, id: Syntax, binders: Vec<Syntax>, rhs: Syntax, body: Syntax) -> Syntax {
    q.node(
        term("let_delayed"),
        vec![
            q.atom("let_delayed"),
            let_decl(q, id, binders, rhs),
            q.atom(";"),
            body,
        ],
    )
}

/// `Expr.<f>` as quoted in this file (`open Lean`): its declaration preresolved.
fn expr_fn(q: &Quot, f: &str, also_namespace: bool) -> Syntax {
    let raw = format!("Expr.{f}");
    let n = name(&["Lean", "Expr", f]);
    let mut pre = vec![Preresolved::decl(n.clone(), List::nil())];
    if also_namespace {
        pre.push(Preresolved::namespace(n));
    }
    q.ident_pre(
        &raw,
        slean_init::core_data::init::meta::defs::string_to_name(LString::new(&raw)),
        pre,
    )
}

/// `generate.loop kElse discr alts`: the `if-then-else` tree matching `discr`'s applications
/// against the alternatives (each step in a fresh macro scope).
pub fn generate_loop(
    m: &mut MacroM,
    k_else: &Syntax,
    discr: &Syntax,
    alts: &List<Alt>,
) -> MResult<Syntax> {
    m.with_fresh_macro_scope(|m| {
        let fun_names = get_fun_names_to_match(alts);
        let save_actual = should_save_actual(alts);
        let actual = {
            let q = m.quot();
            if save_actual {
                q.ident("a")
            } else {
                q.node(term("hole"), vec![q.atom("_")])
            }
        };
        let alts_next = next(alts, &tsyntax(actual));
        let body = if alts_next.is_empty() {
            let q = m.quot();
            app(&q, k_else.clone(), vec![unit_tuple(&q)])
        } else {
            let discr2 = m.quot().ident("__discr");
            let body = generate_loop(m, k_else, &discr2, &List::from_vec(alts_next))?;
            let q = m.quot();
            let h = q.ident("h");
            let mut then = let_in(
                &q,
                q.ident("__discr"),
                app(
                    &q,
                    expr_fn(&q, "appFnCleanup", false),
                    vec![discr.clone(), h.clone()],
                ),
                body,
            );
            if save_actual {
                then = let_in(
                    &q,
                    q.ident("a"),
                    app(
                        &q,
                        expr_fn(&q, "appArg", true),
                        vec![discr.clone(), h.clone()],
                    ),
                    then,
                );
            }
            q.node(
                name(&["termDepIfThenElse"]),
                vec![
                    q.atom("if"),
                    q.node(name(&["Lean", "binderIdent"]), vec![h]),
                    q.atom(":"),
                    paren_proj(&q, discr.clone(), "isApp"),
                    q.atom("then"),
                    then,
                    q.atom("else"),
                    app(&q, k_else.clone(), vec![unit_tuple(&q)]),
                ],
            )
        };
        let mut result = body;
        for fun_name in &fun_names {
            if let Some(alt) = get_alt_for_q(alts, fun_name) {
                let actuals = get_actuals(m, &tsyntax(discr.clone()), &alt)?;
                let q = m.quot();
                let cond = app(
                    &q,
                    paren_proj(&q, discr.clone(), "isConstOf"),
                    vec![to_double_quoted_name(fun_name)],
                );
                result = q.node(
                    name(&["termIfThenElse"]),
                    vec![
                        q.atom("if"),
                        cond,
                        q.atom("then"),
                        app(&q, raw(alt.k()), actuals),
                        q.atom("else"),
                        result,
                    ],
                );
            }
        }
        Ok(result)
    })
}

/// `generate discr alts elseAlt`: the alternatives' continuations as `let_delayed`s around the
/// `if-then-else` tree (`generate.loop`).
pub fn generate(
    m: &mut MacroM,
    discr: &Syntax,
    alts: &List<Alt>,
    else_alt: &ElseAlt,
) -> MResult<Syntax> {
    let mut alts2 = Vec::new();
    for alt in alts.iter() {
        alts2.push(init_k(m, alt.clone())?);
    }
    let alts = List::from_vec(alts2);
    let discr2 = m.quot().ident("__discr");
    let k_else = m.quot().ident("__do_jp");
    let body = generate_loop(m, &k_else, &discr2, &alts)?;
    let q = m.quot();
    let unit_binder = {
        let hole = q.node(term("hole"), vec![q.atom("_")]);
        explicit_binder(&q, hole, decl_ns_ident(&q, "Unit", name(&["Unit"])))
    };
    let mut result = let_delayed(
        &q,
        q.ident("__do_jp"),
        vec![unit_binder],
        else_alt.rhs().clone(),
        let_in(
            &q,
            q.ident("__discr"),
            app(
                &q,
                expr_fn(&q, "cleanupAnnotations", false),
                vec![discr.clone()],
            ),
            body,
        ),
    );
    for alt in alts.iter() {
        let params = get_params(m, alt)?;
        let q = m.quot();
        result = let_delayed(&q, raw(alt.k()), params, alt.rhs().clone(), result);
    }
    Ok(result)
}

/// `main discr alts elseAlt`: the alternatives and the else-alternative read, then `generate`.
pub fn main(m: &mut MacroM, discr: &Syntax, alts: &[Syntax], else_alt: &Syntax) -> MResult<Syntax> {
    let mut parsed = Vec::with_capacity(alts.len());
    for alt in alts {
        match to_alt_q(alt) {
            Some(a) => parsed.push(a),
            None => return m.throw_error_at(alt, "unexpected `match_expr` alternative"),
        }
    }
    let Some(else_alt2) = to_else_alt_q(else_alt) else {
        return m.throw_error_at(else_alt, "unexpected `match_expr` else-alternative");
    };
    generate(m, discr, &List::from_vec(parsed), &else_alt2)
}

/// `expandMatchExpr stx`: `match_expr $discr with $alts` as its `if-then-else` tree.
pub fn expand_match_expr(m: &mut MacroM, stx: &Syntax) -> MResult<Syntax> {
    if !is_of_kind(stx, &term("matchExpr")) {
        return m.throw_unsupported();
    }
    let alts = arg(stx, 3);
    main(m, &arg(stx, 1), &args(&arg(&alts, 0)), &arg(&alts, 1))
}

/// `expandLetExpr stx`: `let_expr $pat := $discr | $elseBranch; $body` as a `match_expr`.
pub fn expand_let_expr(m: &mut MacroM, stx: &Syntax) -> MResult<Syntax> {
    if !is_of_kind(stx, &term("letExpr")) {
        return m.throw_unsupported();
    }
    let pat = arg(stx, 1);
    if !is_of_kind(&pat, &term("matchExprPat")) {
        return m.throw_unsupported();
    }
    let (discr, else_branch, body) = (arg(stx, 3), arg(stx, 5), arg(stx, 7));
    let q = m.quot();
    let alt = q.node(
        term("matchExprAlt"),
        vec![q.atom("|"), pat, q.atom("=>"), body],
    );
    let else_alt = q.node(
        term("matchExprElseAlt"),
        vec![
            q.atom("|"),
            q.node(term("hole"), vec![q.atom("_")]),
            q.atom("=>"),
            else_branch,
        ],
    );
    Ok(q.node(
        term("matchExpr"),
        vec![
            q.atom("match_expr"),
            discr,
            q.atom("with"),
            q.node(term("matchExprAlts"), vec![q.null(vec![alt]), else_alt]),
        ],
    ))
}

/// Port entries of `MatchExpr`.
pub mod entries {
    use super::*;

    /// `toElseAlt?`.
    #[lean_obj::lean_export("Lean.Elab.Term.MatchExpr.toElseAlt?")]
    pub fn to_else_alt_q(stx: Syntax) -> lean_types::Option<ElseAlt> {
        lean_types::Option::from_option(super::to_else_alt_q(&stx))
    }

    /// `toAlt?`.
    #[lean_obj::lean_export("Lean.Elab.Term.MatchExpr.toAlt?")]
    pub fn to_alt_q(stx: Syntax) -> lean_types::Option<Alt> {
        lean_types::Option::from_option(super::to_alt_q(&stx))
    }

    /// `getFunNamesToMatch`.
    #[lean_obj::lean_export("Lean.Elab.Term.MatchExpr.getFunNamesToMatch", boxed)]
    pub fn get_fun_names_to_match(alts: &List<Alt>) -> List<TSyntax> {
        List::from_vec(super::get_fun_names_to_match(alts))
    }

    /// `shouldSaveActual`.
    #[lean_obj::lean_export("Lean.Elab.Term.MatchExpr.shouldSaveActual", boxed)]
    pub fn should_save_actual(alts: &List<Alt>) -> bool {
        super::should_save_actual(alts)
    }

    /// `getAltFor?`.
    #[lean_obj::lean_export("Lean.Elab.Term.MatchExpr.getAltFor?", boxed)]
    pub fn get_alt_for_q(alts: &List<Alt>, fun_name: &TSyntax) -> lean_types::Option<Alt> {
        lean_types::Option::from_option(super::get_alt_for_q(alts, fun_name))
    }

    /// `next`.
    #[lean_obj::lean_export("Lean.Elab.Term.MatchExpr.next")]
    pub fn next(alts: List<Alt>, actual: TSyntax) -> List<Alt> {
        List::from_vec(super::next(&alts, &actual))
    }

    /// `initK` (MacroM).
    #[lean_obj::lean_export("Lean.Elab.Term.MatchExpr.initK", boxed)]
    pub fn init_k(alt: Alt, ctx: &Context, st: State) -> EResult<MacroException, State, Alt> {
        let mut m = MacroM::new(ctx, st);
        let r = super::init_k(&mut m, alt);
        m.finish(r)
    }

    /// `getParams` (MacroM).
    #[lean_obj::lean_export("Lean.Elab.Term.MatchExpr.getParams", boxed)]
    pub fn get_params(
        alt: Alt,
        ctx: &Context,
        st: State,
    ) -> EResult<MacroException, State, LArray<TSyntax>> {
        let mut m = MacroM::new(ctx, st);
        let r = super::get_params(&mut m, &alt)
            .map(|v| LArray::from_vec(v.into_iter().map(tsyntax).collect()));
        m.finish(r)
    }

    /// `getActuals` (MacroM).
    #[lean_obj::lean_export("Lean.Elab.Term.MatchExpr.getActuals", boxed)]
    pub fn get_actuals(
        discr: TSyntax,
        alt: Alt,
        ctx: &Context,
        st: State,
    ) -> EResult<MacroException, State, LArray<TSyntax>> {
        let mut m = MacroM::new(ctx, st);
        let r = super::get_actuals(&mut m, &discr, &alt)
            .map(|v| LArray::from_vec(v.into_iter().map(tsyntax).collect()));
        m.finish(r)
    }

    /// `toDoubleQuotedName`.
    #[lean_obj::lean_export("Lean.Elab.Term.MatchExpr.toDoubleQuotedName")]
    pub fn to_double_quoted_name(ident: TSyntax) -> TSyntax {
        tsyntax(super::to_double_quoted_name(&ident))
    }
}

/// Port entries of `MatchExpr`'s expansion.
pub mod gen_entries {
    use super::*;

    /// `generate.loop` (MacroM).
    #[lean_obj::lean_export(
        "_private.Lean.Elab.MatchExpr.0.Lean.Elab.Term.MatchExpr.generate.loop",
        boxed
    )]
    pub fn generate_loop(
        k_else: TSyntax,
        discr: TSyntax,
        alts: List<Alt>,
        ctx: &Context,
        st: State,
    ) -> EResult<MacroException, State, TSyntax> {
        let mut m = MacroM::new(ctx, st);
        let r = super::generate_loop(&mut m, &raw(&k_else), &raw(&discr), &alts).map(tsyntax);
        m.finish(r)
    }

    /// `generate` (MacroM).
    #[lean_obj::lean_export("Lean.Elab.Term.MatchExpr.generate", boxed)]
    pub fn generate(
        discr: TSyntax,
        alts: List<Alt>,
        else_alt: ElseAlt,
        ctx: &Context,
        st: State,
    ) -> EResult<MacroException, State, Syntax> {
        let mut m = MacroM::new(ctx, st);
        let r = super::generate(&mut m, &raw(&discr), &alts, &else_alt);
        m.finish(r)
    }

    /// `main` (MacroM).
    #[lean_obj::lean_export("Lean.Elab.Term.MatchExpr.main", boxed)]
    pub fn main(
        discr: TSyntax,
        alts: LArray<Syntax>,
        else_alt: Syntax,
        ctx: &Context,
        st: State,
    ) -> EResult<MacroException, State, Syntax> {
        let mut m = MacroM::new(ctx, st);
        let alts: Vec<Syntax> = alts.iter().cloned().collect();
        let r = super::main(&mut m, &raw(&discr), &alts, &else_alt);
        m.finish(r)
    }

    /// `expandMatchExpr` (a `Macro`).
    #[lean_obj::builtin_macro(
        "Lean.Parser.Term.matchExpr",
        decl = "Lean.Elab.Term.expandMatchExpr",
        lean_src = "Lean/Elab/MatchExpr.lean:203",
        range = "203:44-207:31",
        selection = "203:48-203:63"
    )]
    #[lean_obj::lean_export("Lean.Elab.Term.expandMatchExpr", boxed)]
    pub fn expand_match_expr(
        stx: Syntax,
        ctx: &Context,
        st: State,
    ) -> EResult<MacroException, State, Syntax> {
        let mut m = MacroM::new(ctx, st);
        let r = super::expand_match_expr(&mut m, &stx);
        m.finish(r)
    }

    /// `expandLetExpr` (a `Macro`).
    #[lean_obj::builtin_macro(
        "Lean.Parser.Term.letExpr",
        decl = "Lean.Elab.Term.expandLetExpr",
        lean_src = "Lean/Elab/MatchExpr.lean:209",
        range = "209:42-215:31",
        selection = "209:46-209:59"
    )]
    #[lean_obj::lean_export("Lean.Elab.Term.expandLetExpr", boxed)]
    pub fn expand_let_expr(
        stx: Syntax,
        ctx: &Context,
        st: State,
    ) -> EResult<MacroException, State, Syntax> {
        let mut m = MacroM::new(ctx, st);
        let r = super::expand_let_expr(&mut m, &stx);
        m.finish(r)
    }
}
