//! Signatures of compiled functions in Lean's types: each IR parameter matched with a binder of the
//! declaration's type, the binders a monad adds found by unfolding its definition
//! (`MetaM α := ReaderT Meta.Context (StateRefT Meta.State CoreM) α`, `ReaderT ρ m α := ρ → m α`,
//! `EStateM ε σ α := σ → EStateM.Result ε σ α`, ...), and the result's type.

use slean_term::{ExprId, ExprView, Local, NameId, Terms, TermsMut};

/// A parameter: its binder name, its type, and the number of binders above it.
#[derive(Clone, Copy, Debug)]
pub struct Param {
    pub name: NameId,
    pub ty: ExprId,
    pub depth: u32,
    /// Added by unfolding the codomain (a monad's context, state cell or world).
    pub from_monad: bool,
}

/// A compiled function's signature in Lean's types (terms of the overlay it was computed in).
#[derive(Clone, Debug)]
pub struct Signature {
    pub params: Vec<Param>,
    /// The type of the result, under `params.len()` binders.
    pub result: ExprId,
    /// The head constant of the codomain left after the declaration's own binders, when the IR
    /// takes more parameters than the type has binders (the monad, or a function type alias).
    pub monad: Option<NameId>,
    /// spec 016: an unnamed `StateRefT σ m` over a monad `m` with a handle, keyed
    /// `StateRefT <σ> <m>` by the names of their head constants, so that a row of the handle
    /// tables can name the stack.
    pub anon_monad: Option<String>,
}

impl Signature {
    /// The monad's name as the handle tables key it: an unnamed stack's key (spec 016), or
    /// the head constant's name.
    pub fn monad_name(&self, tdb: &crate::abi::types::TypeDb) -> Option<String> {
        self.anon_monad
            .clone()
            .or_else(|| self.monad.map(|m| tdb.name(m)))
    }
}

/// Lifts the loose bound variables `>= s` of `e` by `n`.
fn lift(st: &mut Local, e: ExprId, s: u32, n: u32) -> ExprId {
    if n == 0 || st.expr(e).loose_bvar_range() <= s {
        return e;
    }
    let v = match st.expr_view(e) {
        ExprView::BVar(i) if i >= s => ExprView::BVar(i + n),
        ExprView::App(f, a) => ExprView::App(lift(st, f, s, n), lift(st, a, s, n)),
        ExprView::Lam(b, t, x, bi) => {
            ExprView::Lam(b, lift(st, t, s, n), lift(st, x, s + 1, n), bi)
        }
        ExprView::Pi(b, t, x, bi) => ExprView::Pi(b, lift(st, t, s, n), lift(st, x, s + 1, n), bi),
        ExprView::Let(b, t, v, x, nd) => ExprView::Let(
            b,
            lift(st, t, s, n),
            lift(st, v, s, n),
            lift(st, x, s + 1, n),
            nd,
        ),
        ExprView::MData(m, x) => ExprView::MData(m, lift(st, x, s, n)),
        ExprView::Proj(sn, i, x) => ExprView::Proj(sn, i, lift(st, x, s, n)),
        _ => return e,
    };
    st.intern_expr(v)
}

/// Lean's `instantiate_rev`: loose bound variable `off + i` becomes `subst[n - 1 - i]` (lifted
/// under the binders crossed), and those above `off + n` are lowered by `n`.
fn instantiate_rev(st: &mut Local, e: ExprId, off: u32, subst: &[ExprId]) -> ExprId {
    let n = subst.len() as u32;
    if n == 0 || st.expr(e).loose_bvar_range() <= off {
        return e;
    }
    let v = match st.expr_view(e) {
        ExprView::BVar(i) if i >= off => {
            return if i - off < n {
                let x = subst[(n - 1 - (i - off)) as usize];
                lift(st, x, 0, off)
            } else {
                st.intern_expr(ExprView::BVar(i - n))
            };
        }
        ExprView::App(f, a) => ExprView::App(
            instantiate_rev(st, f, off, subst),
            instantiate_rev(st, a, off, subst),
        ),
        ExprView::Lam(b, t, x, bi) => ExprView::Lam(
            b,
            instantiate_rev(st, t, off, subst),
            instantiate_rev(st, x, off + 1, subst),
            bi,
        ),
        ExprView::Pi(b, t, x, bi) => ExprView::Pi(
            b,
            instantiate_rev(st, t, off, subst),
            instantiate_rev(st, x, off + 1, subst),
            bi,
        ),
        ExprView::Let(b, t, v, x, nd) => ExprView::Let(
            b,
            instantiate_rev(st, t, off, subst),
            instantiate_rev(st, v, off, subst),
            instantiate_rev(st, x, off + 1, subst),
            nd,
        ),
        ExprView::MData(m, x) => ExprView::MData(m, instantiate_rev(st, x, off, subst)),
        ExprView::Proj(sn, i, x) => ExprView::Proj(sn, i, instantiate_rev(st, x, off, subst)),
        _ => return e,
    };
    st.intern_expr(v)
}

/// One step of weak-head unfolding of a type: beta-reduces a `fun` head, or replaces a
/// definition at the head by its value applied to the arguments. `None` when the head is
/// neither (an inductive type, an opaque constant, a variable).
pub(crate) fn unfold(
    tdb: &crate::abi::types::TypeDb,
    st: &mut Local,
    e: ExprId,
) -> Option<ExprId> {
    unfold_step(tdb, st, e)
}

fn unfold_step(tdb: &crate::abi::types::TypeDb, st: &mut Local, e: ExprId) -> Option<ExprId> {
    let mut head = e;
    let mut args = Vec::new();
    loop {
        match st.expr_view(head) {
            ExprView::App(f, a) => {
                args.push(a);
                head = f;
            }
            ExprView::MData(_, x) => head = x,
            _ => break,
        }
    }
    args.reverse();
    let mut f = match st.expr_view(head) {
        ExprView::Lam(..) => head,
        ExprView::Const(c, _) => {
            let rec = tdb.record(&tdb.name(c))?;
            let r = tdb.db.consts()[rec as usize];
            if r.kind != slean_pack::format::const_kind::DEFN {
                return None;
            }
            *tdb.db.constant(rec).ok()?.value()?
        }
        _ => return None,
    };
    // Beta: as many of the value's `fun`s as there are arguments.
    let mut used = 0;
    let mut bound = Vec::new();
    while used < args.len() {
        match st.expr_view(f) {
            ExprView::Lam(_, _, body, _) => {
                bound.push(args[used]);
                used += 1;
                f = body;
            }
            _ => break,
        }
    }
    let mut out = instantiate_rev(st, f, 0, &bound);
    for &a in &args[used..] {
        out = st.intern_expr(ExprView::App(out, a));
    }
    Some(out)
}

/// Whether the monad `n` has a handle (a row of `HANDLES` or `IMPORT_HANDLES`).
fn has_handle(n: &str) -> bool {
    super::skeleton::HANDLES.iter().any(|(m, _, _)| *m == n)
        || super::skeleton::IMPORT_HANDLES
            .iter()
            .any(|(m, _, _, _)| *m == n)
}

/// spec 016: a type as an unnamed stack's key spells it: a constant by its name, an
/// application in parentheses with its arguments (instance arguments included), anything else
/// (a bound variable, a lambda, a literal) as `_`.
fn spell(tdb: &crate::abi::types::TypeDb, st: &Local, e: ExprId, depth: u32) -> String {
    match st.expr_view(e) {
        ExprView::Const(n, _) => tdb.name(n),
        ExprView::MData(_, x) => spell(tdb, st, x, depth),
        ExprView::App(..) if depth < 8 => {
            let mut args = Vec::new();
            let mut f = e;
            while let ExprView::App(g, a) = st.expr_view(f) {
                args.push(a);
                f = g;
            }
            let mut s = format!("({}", spell(tdb, st, f, depth + 1));
            for &a in args.iter().rev() {
                s.push(' ');
                s.push_str(&spell(tdb, st, a, depth + 1));
            }
            s.push(')');
            s
        }
        _ => "_".into(),
    }
}

/// Whether the constant `n` is a monad (one with a handle) or a monad's building block, whose
/// unfolding's binders are the monad's (context, state cell, world), not a function's own.
fn is_monad(n: &str) -> bool {
    has_handle(n)
        || matches!(
            n,
            "ReaderT"
                | "StateT"
                | "StateRefT'"
                | "EStateM"
                | "EIO"
                | "IO"
                | "BaseIO"
                | "ST"
                | "EST"
                | "StateM"
                | "ReaderM"
                | "StateCpsT"
                | "ExceptCpsT"
                | "Id"
        )
}

/// The signature of a compiled function of type `ty` (a term of `st`) whose IR takes `arity`
/// parameters: the type's binders, then those its codomain unfolds to, until there are `arity`.
/// `None` when the codomain stops unfolding before (an opaque or ill-typed signature).
pub fn signature(
    tdb: &crate::abi::types::TypeDb,
    st: &mut Local,
    ty: ExprId,
    arity: usize,
) -> Option<Signature> {
    let mut e = ty;
    let mut params = Vec::new();
    let mut monad = None;
    let mut anon_monad = None;
    let mut unfolded = false;
    while params.len() < arity {
        match st.expr_view(e) {
            ExprView::Pi(name, dom, body, _) => {
                params.push(Param {
                    name,
                    ty: dom,
                    depth: params.len() as u32,
                    from_monad: unfolded,
                });
                e = body;
            }
            ExprView::MData(_, x) => e = x,
            _ => {
                if !unfolded {
                    let h = crate::abi::calls::head_const(st, e);
                    let name = h.map(|n| tdb.name(n));
                    // A transformer adding no binders (`OptionT m α := m (Option α)`,
                    // `ExceptT ε m α := m (Except ε α)`): the monad is the one it transforms, so
                    // that its handle applies, with the transformed result.
                    if matches!(name.as_deref(), Some("OptionT" | "ExceptT")) {
                        e = unfold_step(tdb, st, e)?;
                        continue;
                    }
                    // `StateT σ m α` over a monad with a handle (`StructElabM := StateT State
                    // TermElabM`): the state is the declaration's own argument and its result is
                    // `m (α × σ)`, so that `m`'s handle applies (spec 016).
                    if name.as_deref() == Some("StateT") {
                        let (_, args) = super::skeleton::spine(tdb, st, e);
                        let base = args
                            .get(1)
                            .and_then(|&m| crate::abi::calls::head_const(st, m))
                            .map(|m| tdb.name(m));
                        if base.as_deref().is_some_and(has_handle) {
                            e = unfold_step(tdb, st, e)?;
                            continue;
                        }
                    }
                    // An abbreviation of a function type (`Tactic := Syntax → TacticM Unit`,
                    // `TermElab`, `CommandElab`), whose binders are the declaration's own and the
                    // monad comes after them, or of a monad's application (`Formatter :=
                    // FormatterM Unit`). A known monad, or a monad's building block, is not one
                    // (`ReaderT ρ m α` unfolds to a function type too). The abbreviation may name
                    // another one first (`InlineMdRenderer := InlineMdRendererOf Dynamic`, which is
                    // the function type ending in `MarkdownM`): the chain is followed, a few steps
                    // at most, through abbreviations that are not monads.
                    if let Some(n) = name.as_deref()
                        && !is_monad(n)
                    {
                        let mut next = unfold_step(tdb, st, e);
                        let mut steps = 0;
                        while let Some(x) = next {
                            let head = crate::abi::calls::head_const(st, x).map(|m| tdb.name(m));
                            if matches!(st.expr_view(x), ExprView::Pi(..))
                                || head.as_deref().is_some_and(is_monad)
                            {
                                break;
                            }
                            next = match head {
                                Some(h) if steps < 8 && !is_monad(&h) => {
                                    steps += 1;
                                    unfold_step(tdb, st, x)
                                }
                                _ => None,
                            };
                        }
                        if let Some(x) = next {
                            e = x;
                            continue;
                        }
                    }
                    // spec 016: `StateRefT' ω σ m α` or `ReaderT ρ m α` over a monad
                    // with a handle, keyed by the spelled state or context type and `m`
                    // (`StateRefT Lean.CollectMVars.State Lean.Meta.MetaM`,
                    // `ReaderT (Std.TreeSet Lean.FVarId _) Lean.Compiler.LCNF.CompilerM`).
                    let stack = match name.as_deref() {
                        Some("StateRefT'") => Some(("StateRefT", 1, 2)),
                        Some("ReaderT") => Some(("ReaderT", 0, 1)),
                        _ => None,
                    };
                    if let Some((kind, si, mi)) = stack {
                        let (_, args) = super::skeleton::spine(tdb, st, e);
                        let m = args
                            .get(mi)
                            .and_then(|&x| crate::abi::calls::head_const(st, x))
                            .map(|x| tdb.name(x));
                        if let (Some(&s), Some(m)) = (args.get(si), m)
                            && has_handle(&m)
                        {
                            anon_monad = Some(format!("{kind} {} {m}", spell(tdb, st, s, 0)));
                        }
                    }
                    monad = h;
                    unfolded = true;
                    continue;
                }
                e = unfold_step(tdb, st, e)?;
            }
        }
    }
    Some(Signature {
        params,
        result: e,
        monad,
        anon_monad,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use slean_term::{BinderInfo, Store};

    #[test]
    fn instantiate_lifts_under_binders_and_lowers_outer_variables() {
        let base = Store::new().freeze();
        let mut st = Local::new(&base);
        let y = st.mk_name_from_dotted("y");
        let b0 = st.intern_expr(ExprView::BVar(0));
        let b1 = st.intern_expr(ExprView::BVar(1));
        let b3 = st.intern_expr(ExprView::BVar(3));
        let v = st.intern_expr(ExprView::BVar(5));
        // `(y : #0) → #1`, with #0 (and #1 under the binder) the variable being instantiated.
        let pi = st.intern_expr(ExprView::Pi(y, b0, b1, BinderInfo::Default));
        let got = instantiate_rev(&mut st, pi, 0, &[v]);
        let b6 = st.intern_expr(ExprView::BVar(6));
        let want = st.intern_expr(ExprView::Pi(y, v, b6, BinderInfo::Default));
        assert_eq!(got, want);
        // A variable above the instantiated ones is lowered.
        let b2 = st.intern_expr(ExprView::BVar(2));
        assert_eq!(instantiate_rev(&mut st, b3, 0, &[v]), b2);
        // `instantiate_rev` takes the last value for #0.
        let c = st.intern_expr(ExprView::BVar(7));
        assert_eq!(instantiate_rev(&mut st, b0, 0, &[c, v]), v);
        assert_eq!(instantiate_rev(&mut st, b1, 0, &[c, v]), c);
    }
}
