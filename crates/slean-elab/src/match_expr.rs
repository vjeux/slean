//! Port of Lean v4.36.0's `src/Lean/Elab/MatchExpr.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on lean-obj's safe API: `match_expr`'s alternatives and the helpers of the
//! `if-then-else` tree it expands to.

#![forbid(unsafe_code)]

use crate::macro_m::{MResult, MacroM};
use crate::quot::{Quot, arg, args, get_id, is_none, is_of_kind, matches_null, name};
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
        lean_calls::init::meta::defs::string_to_name(LString::new(raw)),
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
    lean_calls::init::prelude::mk_node(
        term("doubleQuotedName"),
        LArray::from_vec(vec![atom(), atom(), raw(ident)]),
    )
    .raw()
    .clone()
}

/// Port entries of `MatchExpr`.
pub mod entries {
    use super::*;

    /// `toElseAlt?`.
    pub fn to_else_alt_q(stx: Syntax) -> lean_types::Option<ElseAlt> {
        lean_types::Option::from_option(super::to_else_alt_q(&stx))
    }

    /// `toAlt?`.
    pub fn to_alt_q(stx: Syntax) -> lean_types::Option<Alt> {
        lean_types::Option::from_option(super::to_alt_q(&stx))
    }

    /// `getFunNamesToMatch`.
    pub fn get_fun_names_to_match(alts: &List<Alt>) -> List<TSyntax> {
        List::from_vec(super::get_fun_names_to_match(alts))
    }

    /// `shouldSaveActual`.
    pub fn should_save_actual(alts: &List<Alt>) -> bool {
        super::should_save_actual(alts)
    }

    /// `getAltFor?`.
    pub fn get_alt_for_q(alts: &List<Alt>, fun_name: &TSyntax) -> lean_types::Option<Alt> {
        lean_types::Option::from_option(super::get_alt_for_q(alts, fun_name))
    }

    /// `next`.
    pub fn next(alts: List<Alt>, actual: TSyntax) -> List<Alt> {
        List::from_vec(super::next(&alts, &actual))
    }

    /// `initK` (MacroM).
    pub fn init_k(alt: Alt, ctx: &Context, st: State) -> EResult<MacroException, State, Alt> {
        let mut m = MacroM::new(ctx, st);
        let r = super::init_k(&mut m, alt);
        m.finish(r)
    }

    /// `getParams` (MacroM).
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
    pub fn to_double_quoted_name(ident: TSyntax) -> TSyntax {
        tsyntax(super::to_double_quoted_name(&ident))
    }
}
