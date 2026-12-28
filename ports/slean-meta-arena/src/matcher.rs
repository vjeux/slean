//! `reduceMatcher?` (Lean/Meta/WHNF.lean): which alternative of a `match` its discriminants choose.
//!
//! The matcher's value is applied to its parameters, motive and discriminants, then to a variable for each alternative, and reduced
//! (`whnfMatcher`). A result headed by an alternative's variable selects it.

use crate::infer::{has_plain_levels, matcher_alternatives};
use crate::{ArenaCtx, Below, Checker, Config, R, Throw, Transparency, Vars};
use slean_base::name;
use slean_kernel::error::LocalDecl;
use slean_kernel::expr::{instantiate_lparams, replace};
use slean_kernel::walk;
use slean_term::{BinderInfo, ExprId, ExprView, LevelsId, NameId, Terms, TermsMut as _};
use std::cell::Cell;
use std::rc::Rc;

/// What a matcher takes, as its `MatcherInfo` says.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shape {
    /// The place of the first alternative: how many parameters, motives and discriminants there are.
    pub first_alt: usize,
    /// How many alternatives.
    pub num_alts: usize,
}

/// `ReduceMatcherResult`, `E` a term
pub enum Matched<E = ExprId> {
    /// What the alternative that's chosen gives.
    Reduced(E),
    /// The matcher's value applied, in weak head normal form.
    Stuck(E),
    /// No matcher.
    Not,
    /// Applied to fewer than its parameters, motive, discriminants and alternatives.
    Partial,
}

/// A matcher, whatever levels it's at: each `simp` step on a `match` tries its equations at new ones, one after the other.
pub struct Matcher {
    params: Vec<NameId>,
    /// Its value, with nested `dite`s unfolded (`unfoldNestedDIte`) where it's asked for below `default`.
    value: AtLevels,
    shape: Shape,
    /// `None` when the value isn't a `fun` of as many binders as it has arguments up to the last alternative.
    body: Option<Body>,
    /// What's below the `fun`s of the term that's reduced, [`Body::lam`] or the value.
    below: Option<Below>,
}

/// A term with a matcher's universe parameters, and what it was with the levels that it was last asked for at in their places: most
/// matchers are always at the same ones.
pub(crate) struct AtLevels {
    term: ExprId,
    last: Cell<Option<(LevelsId, ExprId)>>,
}

impl AtLevels {
    fn of(term: ExprId) -> Self {
        let last = Cell::new(None);
        AtLevels { term, last }
    }

    /// `term`, `us` in the places of `params`.
    fn at<C: ArenaCtx>(&self, chk: &mut Checker<'_, C>, params: &[NameId], us: LevelsId) -> ExprId {
        if params.is_empty() {
            return self.term;
        }
        if let Some((_, e)) = self.last.get().filter(|l| l.0 == us) {
            return e;
        }
        let levels = chk.st.levels(us).to_vec();
        let e = chk.instantiate_level_params(self.term, params, &levels);
        self.last.set(Some((us, e)));
        e
    }
}

/// A matcher's value with its alternatives' variables in place: `fun params motive discrs => body[alts := alts]`, the alternatives
/// being placeholder variables ([`Vars::Placeholder`]) that live as long as the overlay. `whnf` of it applied to its parameters,
/// motive and discriminants instantiates only the subterms that mention these (the `casesOn` tree's spine and motives), not the
/// alternatives' leaves; a result headed by a placeholder selects that alternative. Nothing in `whnf`'s iota path infers an
/// alternative's type: a placeholder's is a constant no environment has, so a use of it declines.
struct Body {
    lam: AtLevels,
    alts: Vec<ExprId>,
}

/// What the host holds for the matchers of its overlay.
#[derive(Default)]
pub struct Placeholders {
    /// How many variables were made so far.
    made: usize,
    /// Their declaration, all of them the same.
    pub decl: Option<LocalDecl>,
}

/// `reduceMatcher? e`, `e` the application of the matcher `f` to `args`, as many as it takes or more. With `faithful`, a stuck
/// matcher's term is Meta's: the alternatives' variables are the telescope's own (named by the generator, outside any local context,
/// as Meta's escape `forallBoundedTelescope`).
pub fn reduce_matcher<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    f: ExprId,
    args: &[ExprId],
    shape: Shape,
    faithful: bool,
) -> R<Matched> {
    let (prefix, num_alts) = (shape.first_alt, shape.num_alts);
    let ExprView::Const(c, us) = chk.st.expr_view(f) else {
        return Ok(Matched::Not);
    };
    let cfg = chk.ctx.config();
    let reducible = matches!(
        cfg.transparency,
        Transparency::Reducible | Transparency::Instances | Transparency::Implicit
    );
    let Some(matcher) = matcher(chk, c, us, shape, reducible)? else {
        return Ok(Matched::Not);
    };
    let params = &*matcher.params;
    // `forallBoundedTelescope (← inferType auxApp) numAlts`, `auxApp` the value applied to the prefix: a variable for each
    // alternative.
    let value = |chk: &mut Checker<'_, C>| matcher.value.at(chk, params, us);
    let at_params = (matcher.value.term, params);
    let hs = matcher_alternatives(chk, at_params, us, value, &args[..prefix], num_alts)?;
    let body = matcher.body.as_ref();
    let alts = body.map_or(&hs, |b| &b.alts);
    let at_matcher = Config {
        can_unfold_at_matcher: cfg.can_unfold_at_matcher || reducible,
        ..cfg
    };
    let r = C::with_config(chk, at_matcher, |chk| {
        let (f, more): (_, &[ExprId]) = body.map_or((&matcher.value, &hs), |b| (&b.lam, &[]));
        let has_mvar = |&a: &ExprId| chk.st.expr(a).has_expr_mvar();
        if args[..prefix].iter().any(has_mvar)
            && matcher
                .below
                .is_some_and(|b| b.is_wide(chk, prefix + more.len()))
        {
            let levels = match params {
                [] => Vec::new(),
                _ => chk.st.levels(us).to_vec(),
            };
            let args = [&args[..prefix], more].concat();
            return chk.whnf_applied(f.term, (params.to_vec(), levels), &args);
        }
        let f = f.at(chk, params, us);
        let e = chk.st.mk_apps(f, &args[..prefix]);
        let e = chk.st.mk_apps(e, more);
        chk.whnf(e)
    })?;
    let mut rargs = Vec::new();
    let rf = chk.st.app_spine(r, &mut rargs);
    if let Some(j) = alts.iter().position(|&h| h == rf) {
        let res = chk.st.mk_apps(args[prefix + j], &rargs);
        let res = chk.st.mk_apps(res, &args[prefix + num_alts..]);
        return Ok(Matched::Reduced(crate::assign::head_beta(chk, res)));
    }
    // `.stuck auxApp`: who asks by name sees it with the telescope's own variables.
    Ok(Matched::Stuck(match body {
        Some(body) if faithful && body.alts.len() == hs.len() => {
            let r = chk.abstract_fvars(r, &body.alts);
            chk.instantiate_rev(r, &hs)
        }
        _ => r,
    }))
}

/// The matcher `c`, which has as many universe parameters as `us` are; kept from one question to the next. It has none where it's a
/// matcher at these levels alone.
fn matcher<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    c: NameId,
    us: LevelsId,
    shape: Shape,
    reducible: bool,
) -> R<Option<Rc<Matcher>>> {
    if let Some(known) = C::known_matcher(chk, c, reducible)
        && known.shape == shape
    {
        return Ok(Some(known).filter(|m| m.params.len() == chk.st.levels(us).len()));
    }
    let Some(ci) = chk.find_or_load_const(c) else {
        return Ok(None);
    };
    let mut params = ci.cval().level_params.clone();
    let us = chk.st.levels(us).to_vec();
    if params.len() != us.len() {
        return Ok(None);
    }
    let Some(mut value) = chk.constant_value(c) else {
        return crate::error::throw(chk, Throw::NoValue(c));
    };
    // Lean puts the levels in first. After that it's the same, as Lean's `dite` has its universe nowhere in a sum. A `dite` of a
    // file's own may: such a matcher is one of these levels alone.
    let dite = reducible.then(|| C::static_name(chk, name!("dite")));
    let dites_value = dite.and_then(|d| chk.constant_value(d));
    let shared = dites_value.is_none_or(|d| has_plain_levels(chk, d));
    if !shared {
        value = chk.instantiate_level_params(value, &params, &us);
        params.clear();
    }
    if let Some(dite) = dite {
        value = unfold_nested_dite(chk, dite, value);
    }
    let body = shared.then(|| body(chk, value, shape)).flatten();
    let below = Below::of(&chk.st, body.as_ref().map_or(value, |b| b.lam.term));
    let matcher = Rc::new(Matcher {
        params,
        value: AtLevels::of(value),
        shape,
        body,
        below,
    });
    if shared {
        C::keep_matcher(chk, c, reducible, matcher.clone());
    }
    Ok(Some(matcher))
}

/// [`Body`] of the matcher value `value`.
fn body<C: ArenaCtx>(chk: &mut Checker<'_, C>, value: ExprId, shape: Shape) -> Option<Body> {
    let mut binders = Vec::with_capacity(shape.first_alt);
    let mut e = value;
    for i in 0..shape.first_alt + shape.num_alts {
        let ExprView::Lam(n, t, b, bi) = chk.st.expr_view(e) else {
            return None;
        };
        if i < shape.first_alt {
            binders.push((n, t, bi));
        }
        e = b;
    }
    let name = C::static_name(chk, name!("_slean.matcherAlternative"));
    let ls = chk.st.intern_levels(&[]);
    let ty = chk.st.mk_const(name, ls);
    let first = chk.ctx.placeholders(|p| {
        p.decl = Some(LocalDecl {
            name,
            ty,
            value: None,
            bi: BinderInfo::Default,
        });
        p.made += shape.num_alts;
        p.made - shape.num_alts
    });
    let alts: Vec<ExprId> = (first..first + shape.num_alts)
        .map(|i| chk.st.mk_fvar(Vars::Placeholder.nth(i)))
        .collect();
    let mut lam = chk.instantiate_rev(e, &alts);
    for &(n, t, bi) in binders.iter().rev() {
        lam = chk.st.mk_lam(n, t, lam, bi);
    }
    let lam = AtLevels::of(lam);
    Some(Body { lam, alts })
}

/// `unfoldNestedDIte e`: if `e` contains any application of `dite`, each constant `dite` (outside of those put in) replaced by its
/// value at its levels; otherwise `e`.
fn unfold_nested_dite<C: ArenaCtx>(chk: &mut Checker<'_, C>, dite: NameId, e: ExprId) -> ExprId {
    let st = &chk.st;
    let applied = |x| {
        matches!(st.expr_view(x), ExprView::App(..))
            && matches!(st.expr_view(st.app_head(x)), ExprView::Const(c, _) if c == dite)
    };
    if !walk::find(st, e, |_, _| true, applied) {
        return e;
    }
    let Some(ci) = chk.find_or_load_const(dite) else {
        return e;
    };
    let params = ci.cval().level_params.clone();
    let Some(value) = chk.constant_value(dite) else {
        return e;
    };
    let mut its_value = |st: &mut _, x, _| match Terms::expr_view(st, x) {
        ExprView::Const(c, us) if c == dite && Terms::levels(st, us).len() == params.len() => {
            let us = Terms::levels(st, us).to_vec();
            Some(instantiate_lparams(st, value, &params, &us, C::META_LEVELS))
        }
        _ => None,
    };
    replace(&mut chk.st, e, 0, &mut its_value)
}
