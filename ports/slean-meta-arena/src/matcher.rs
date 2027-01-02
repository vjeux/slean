//! `reduceMatcher?` (Lean/Meta/WHNF.lean): which alternative of a `match` its discriminants choose.
//!
//! The matcher's value is applied to its parameters, motive and discriminants, then to a variable for each alternative, and reduced
//! (`whnfMatcher`). A result headed by an alternative's variable selects it.

use crate::assign::{forall_bounded_telescope, of_lctx_code};
use crate::infer::{has_plain_levels, matcher_type};
use crate::synth::{Unmade, in_unmade};
use crate::{ArenaCtx, Below, Checker, Config, FxHashMap, FxHashSet, R, Throw, Transparency, Vars};
use slean_base::name;
use slean_kernel::error::LocalDecl;
use slean_kernel::expr::{instantiate_lparams, replace};
use slean_kernel::walk;
use slean_term::{
    BinderInfo, ExprId, ExprView, LevelId, LevelView, LevelsId, NameId, Terms, TermsMut as _,
};
use std::cell::{Cell, RefCell};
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
    /// The value before that, where it has a `dite` in it.
    dites: Option<Dites>,
}

/// A matcher's value with an application of `dite` in it. Lean goes through all of it again for each reduction below `default` (`unfoldNestedDIte`, a `Core.transform`), and each part that isn't like one before is a
/// frame of Meta's recursion. What comes of it is kept here, but as many frames have to be free.
struct Dites {
    value: ExprId,
    /// How many it takes where each level is a name by itself. It's then the same whatever the names are.
    at_names: Cell<Option<u32>>,
    /// And at other levels: two parts can be the same there that aren't by their names.
    at_others: RefCell<FxHashMap<LevelsId, u32>>,
}

impl Dites {
    fn of(value: ExprId) -> Dites {
        Dites {
            value,
            at_names: Cell::new(None),
            at_others: Default::default(),
        }
    }

    /// How many frames Lean takes at the levels `us`, in the places of `params`.
    fn frames<C: ArenaCtx>(
        &self,
        chk: &mut Checker<'_, C>,
        params: &[NameId],
        us: LevelsId,
    ) -> u32 {
        let levels = chk.st.levels(us).to_vec();
        let is_name = |&l: &LevelId| {
            let l = chk.st.level_view(l);
            matches!(l, LevelView::Param(_) | LevelView::MVar(_))
        };
        let twice = (1..levels.len()).any(|i| levels[..i].contains(&levels[i]));
        let at_names = !twice && levels.iter().all(is_name);
        let known = match at_names {
            true => self.at_names.get(),
            false => self.at_others.borrow().get(&us).copied(),
        };
        if let Some(n) = known {
            return n;
        }
        // (with the levels in it also where they're names: they're simplified as they're put in, and `max w w` is a `w` like others then)
        let value = chk.instantiate_level_params(self.value, params, &levels);
        let n = frames_of_a_walk(chk, value);
        match at_names {
            true => self.at_names.set(Some(n)),
            false => _ = self.at_others.borrow_mut().insert(us, n),
        }
        n
    }
}

/// How many frames of Meta's recursion `Core.transform` takes at the most as it goes through `e`: into an application's head and its arguments, a binder's type and body, a `let`'s value between these, and what's
/// below metadata or a projection, in this order. A part that's like one before takes none.
fn frames_of_a_walk<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> u32 {
    // (as `ExprStructEq` has it)
    let e = crate::structural_key_of(chk, e);
    let st = &chk.st;
    let mut seen = FxHashSet::default();
    let mut next = vec![(e, 1)];
    let mut most = 0;
    while let Some((e, frames)) = next.pop() {
        if !seen.insert(e) {
            continue;
        }
        most = most.max(frames);
        // (the last of them first: what's on top is next)
        let mut into = |parts: &[ExprId]| next.extend(parts.iter().map(|&p| (p, frames + 1)));
        match st.expr_view(e) {
            ExprView::App(mut f, last) => {
                into(&[last]);
                while let ExprView::App(g, a) = st.expr_view(f) {
                    into(&[a]);
                    f = g;
                }
                into(&[f]);
            }
            ExprView::Lam(_, t, b, _) | ExprView::Pi(_, t, b, _) => into(&[b, t]),
            ExprView::Let(_, t, v, b, _) => into(&[b, v, t]),
            ExprView::MData(_, b) | ExprView::Proj(_, _, b) => into(&[b]),
            _ => {}
        }
    }
    most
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
    if let Some(dites) = &matcher.dites {
        let frames = dites.frames(chk, params, us);
        chk.has_frames(frames)?;
    }
    let body = matcher.body.as_ref();
    let value = |chk: &mut Checker<'_, C>| matcher.value.at(chk, params, us);
    let at_params = (matcher.value.term, params);
    let ty = matcher_type(chk, at_params, us, value, &args[..prefix])?;
    // What `reduceMatcher?` does with the variables `hs` for the alternatives, which a value with placeholders for them doesn't need.
    let reduce = |chk: &mut Checker<'_, C>, hs: &[ExprId]| -> R<Matched> {
        let at_matcher = Config {
            can_unfold_at_matcher: cfg.can_unfold_at_matcher || reducible,
            ..cfg
        };
        let (f, alts, more): (_, _, &[ExprId]) = match body {
            None => (&matcher.value, hs, hs),
            Some(b) => (&b.lam, &*b.alts, &[]),
        };
        let r = C::with_config(chk, at_matcher, |chk| {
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
        let Some(j) = alts.iter().position(|&h| h == rf) else {
            return Ok(Matched::Stuck(r));
        };
        let res = chk.st.mk_apps(args[prefix + j], &rargs);
        let res = chk.st.mk_apps(res, &args[prefix + num_alts..]);
        Ok(Matched::Reduced(crate::assign::head_beta(chk, res)))
    };
    // `.stuck auxApp`: who asks by name sees it with the telescope's own variables.
    let shown = |chk: &mut Checker<'_, C>, r, hs: &[ExprId]| match (r, body) {
        (Matched::Stuck(r), Some(body)) if body.alts.len() == hs.len() => {
            let r = chk.abstract_fvars(r, &body.alts);
            Matched::Stuck(chk.instantiate_rev(r, hs))
        }
        (r, _) => r,
    };
    // `forallBoundedTelescope (← inferType auxApp) numAlts`, `auxApp` the value applied to the prefix. Where the value has placeholders its variables are
    // there for whoever looks at the local context.
    if body.is_some()
        && let Some(alternatives) = Unmade::of(chk, ty, num_alts)
    {
        return in_unmade(chk, alternatives, |chk| {
            let r = reduce(chk, &[])?;
            if !faithful || !matches!(r, Matched::Stuck(_)) {
                return Ok(r);
            }
            let open = chk.open_now().locals();
            let hs = open[open.len() - num_alts..].to_vec();
            let hs: Vec<ExprId> = hs.into_iter().map(|k| of_lctx_code(chk, k)).collect();
            Ok(shown(chk, r, &hs))
        });
    }
    forall_bounded_telescope(chk, ty, num_alts, |chk, hs, _| {
        let r = reduce(chk, hs)?;
        Ok(if faithful { shown(chk, r, hs) } else { r })
    })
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
    let before = value;
    if let Some(dite) = dite {
        value = unfold_nested_dite(chk, dite, value);
    }
    let dites = (value != before).then(|| Dites::of(before));
    let body = shared.then(|| body(chk, value, shape)).flatten();
    let below = Below::of(&chk.st, body.as_ref().map_or(value, |b| b.lam.term));
    let matcher = Rc::new(Matcher {
        params,
        value: AtLevels::of(value),
        shape,
        body,
        below,
        dites,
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
