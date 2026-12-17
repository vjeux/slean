//! Port of Lean v4.36.0's `src/Lean/Elab/Mixfix.lean` (Copyright Microsoft Corporation, Apache
//! 2.0) on lean-obj's safe API: `expandMixfix`, the macro turning `infixl`/`infix`/`infixr`/
//! `prefix`/`postfix` declarations into `notation` declarations.

#![forbid(unsafe_code)]

use crate::elab::macro_m::{MResult, MacroM};
use crate::elab::quot::{Quot, arg, is_none, is_of_kind, matches_null, name, quote_nat, set_arg};
use lean_obj::Nat;
use lean_types::init::prelude::{
    Context, Exception as MacroException, Result as EResult, State, Syntax,
};

lean_obj::import! {
    /// `evalPrec stx` (MacroM).
    fn eval_prec(stx: Syntax, ctx: &Context, st: State) -> EResult<MacroException, State, Nat> = "l_Lean_evalPrec";
}

lean_obj::global! {
    /// `Lean.Elab.mkAttrKindGlobal`.
    pub static MK_ATTR_KIND_GLOBAL: Syntax = "l_Lean_Elab_mkAttrKindGlobal";
}

fn cmd(k: &str) -> lean_types::init::prelude::Name {
    name(&["Lean", "Parser", "Command", k])
}

fn term(k: &str) -> lean_types::init::prelude::Name {
    name(&["Lean", "Parser", "Term", k])
}

/// The parts of a `mixfix` command its quotation pattern binds.
struct Mixfix {
    doc: Option<Syntax>,
    /// The attributes' `,`-separated contents.
    attrs: Option<Syntax>,
    prec: Syntax,
    name: Option<Syntax>,
    prio: Option<Syntax>,
    op: Syntax,
    f: Syntax,
}

/// `$[$x:k]?`-style optional splice: `None` for an empty node, `Some(None)` when it does not match.
fn opt_splice(stx: &Syntax, k: &lean_types::init::prelude::Name) -> Option<Option<Syntax>> {
    if is_none(stx) {
        return Some(None);
    }
    if matches_null(stx, 1) && is_of_kind(&arg(stx, 0), k) {
        return Some(Some(arg(stx, 0)));
    }
    None
}

/// The pattern `$[$doc?:docComment]? $[@[$attrs?,*]]? <kind>:$prec $[(name := $name)]?
/// $[(priority := $prio)]? $op => $f` (with a global `attrKind`).
fn match_mixfix(stx: &Syntax, kind: &str) -> Option<Mixfix> {
    if !is_of_kind(stx, &cmd("mixfix")) {
        return None;
    }
    let doc = opt_splice(&arg(stx, 0), &cmd("docComment"))?;
    let attrs = opt_splice(&arg(stx, 1), &term("attributes"))?.map(|a| arg(&a, 1));
    let ak = arg(stx, 2);
    if !is_of_kind(&ak, &term("attrKind")) || !matches_null(&arg(&ak, 0), 0) {
        return None;
    }
    if !is_of_kind(&arg(stx, 3), &cmd(kind)) {
        return None;
    }
    let p = arg(stx, 4);
    if !is_of_kind(&p, &name(&["Lean", "Parser", "precedence"])) {
        return None;
    }
    let nm = opt_splice(&arg(stx, 5), &cmd("namedName"))?.map(|n| arg(&n, 3));
    let prio = opt_splice(&arg(stx, 6), &cmd("namedPrio"))?.map(|n| arg(&n, 3));
    Some(Mixfix {
        doc,
        attrs,
        prec: arg(&p, 1),
        name: nm,
        prio,
        op: arg(stx, 7),
        f: arg(stx, 9),
    })
}

/// `$[$doc?:docComment]? $[@[$attrs?,*]]? notation:$prec $[(name := $name)]?
/// $[(priority := $prio)]? <items> => <rhs>`.
fn notation(q: &Quot, mx: &Mixfix, items: Vec<Syntax>, rhs: Syntax) -> Syntax {
    let opt = |x: Option<Syntax>| q.null(x.into_iter().collect());
    let attrs = mx.attrs.as_ref().map(|a| {
        q.node(
            term("attributes"),
            vec![
                q.atom("@["),
                q.null(crate::elab::quot::args(a)),
                q.atom("]"),
            ],
        )
    });
    let named = |k: &str, kw: &str, v: &Option<Syntax>| {
        v.as_ref().map(|v| {
            q.node(
                cmd(k),
                vec![
                    q.atom("("),
                    q.atom(kw),
                    q.atom(":="),
                    v.clone(),
                    q.atom(")"),
                ],
            )
        })
    };
    q.node(
        cmd("notation"),
        vec![
            opt(mx.doc.clone()),
            opt(attrs),
            q.node(term("attrKind"), vec![q.null(vec![])]),
            q.atom("notation"),
            q.null(vec![precedence(q, mx.prec.clone())]),
            opt(named("namedName", "name", &mx.name)),
            opt(named("namedPrio", "priority", &mx.prio)),
            q.null(items),
            q.atom("=>"),
            rhs,
        ],
    )
}

/// `:prec`.
fn precedence(q: &Quot, prec: Syntax) -> Syntax {
    q.node(
        name(&["Lean", "Parser", "precedence"]),
        vec![q.atom(":"), prec],
    )
}

/// `x:prec` (an `identPrec` notation item).
fn ident_prec(q: &Quot, x: &str, prec: Syntax) -> Syntax {
    q.node(
        cmd("identPrec"),
        vec![q.ident(x), q.null(vec![precedence(q, prec)])],
    )
}

/// `f a…`.
fn app(q: &Quot, f: Syntax, xs: &[&str]) -> Syntax {
    q.node(
        term("app"),
        vec![f, q.null(xs.iter().map(|x| q.ident(x)).collect())],
    )
}

/// `quote ((← evalPrec prec) + 1)`.
fn prec_plus_one(m: &mut MacroM, prec: &Syntax) -> MResult<Syntax> {
    let n = m.call(|c, s| eval_prec(prec.clone(), c, s))?;
    let n1 = Nat::small(n.to_small().expect("precedence") + 1);
    Ok(quote_nat(&n1))
}

fn expand(m: &mut MacroM, stx: &Syntax) -> MResult<Syntax> {
    if let Some(mx) = match_mixfix(stx, "infixl") {
        let prec1 = prec_plus_one(m, &mx.prec)?;
        let q = m.quot();
        let items = vec![
            ident_prec(&q, "lhs", mx.prec.clone()),
            mx.op.clone(),
            ident_prec(&q, "rhs", prec1),
        ];
        let rhs = app(&q, mx.f.clone(), &["lhs", "rhs"]);
        return Ok(notation(&q, &mx, items, rhs));
    }
    if let Some(mx) = match_mixfix(stx, "infix") {
        let prec1 = prec_plus_one(m, &mx.prec)?;
        let q = m.quot();
        let items = vec![
            ident_prec(&q, "lhs", prec1.clone()),
            mx.op.clone(),
            ident_prec(&q, "rhs", prec1),
        ];
        let rhs = app(&q, mx.f.clone(), &["lhs", "rhs"]);
        return Ok(notation(&q, &mx, items, rhs));
    }
    if let Some(mx) = match_mixfix(stx, "infixr") {
        let prec1 = prec_plus_one(m, &mx.prec)?;
        let q = m.quot();
        let items = vec![
            ident_prec(&q, "lhs", prec1),
            mx.op.clone(),
            ident_prec(&q, "rhs", mx.prec.clone()),
        ];
        let rhs = app(&q, mx.f.clone(), &["lhs", "rhs"]);
        return Ok(notation(&q, &mx, items, rhs));
    }
    if let Some(mx) = match_mixfix(stx, "prefix") {
        let q = m.quot();
        let items = vec![mx.op.clone(), ident_prec(&q, "arg", mx.prec.clone())];
        let rhs = app(&q, mx.f.clone(), &["arg"]);
        return Ok(notation(&q, &mx, items, rhs));
    }
    if let Some(mx) = match_mixfix(stx, "postfix") {
        let q = m.quot();
        let items = vec![ident_prec(&q, "arg", mx.prec.clone()), mx.op.clone()];
        let rhs = app(&q, mx.f.clone(), &["arg"]);
        return Ok(notation(&q, &mx, items, rhs));
    }
    m.throw_unsupported()
}

/// `expandMixfix stx`: the `notation` command a mixfix declaration stands for, its `attrKind`
/// (`local`/`scoped`) carried over (`withAttrKindGlobal`).
#[lean_obj::builtin_macro(
    "Lean.Parser.Command.mixfix",
    decl = "Lean.Elab.Command.expandMixfix",
    lean_src = "Lean/Elab/Mixfix.lean:16",
    range = "11:44-34:36",
    selection = "11:48-11:60"
)]
pub fn expand_mixfix(m: &mut MacroM, stx: Syntax) -> MResult<Syntax> {
    let attr_kind = arg(&stx, 2);
    let stx = set_arg(stx, 2, MK_ATTR_KIND_GLOBAL.get().clone());
    let r = expand(m, &stx)?;
    Ok(set_arg(r, 2, attr_kind))
}

/// Port entry of `expandMixfix`.
pub mod entries {
    use super::*;

    /// `expandMixfix` (a `Macro`).
    #[lean_obj::lean_export("Lean.Elab.Command.expandMixfix", boxed)]
    pub fn expand_mixfix(
        stx: Syntax,
        ctx: &Context,
        st: State,
    ) -> EResult<MacroException, State, Syntax> {
        let mut m = MacroM::new(ctx, st);
        let r = super::expand_mixfix(&mut m, stx);
        m.finish(r)
    }
}
