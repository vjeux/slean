//! What `Meta`'s engine remembers of Lean's terms as they go into its arena and come back out of it, and what a
//! variable, a metavariable and metadata are on the way ([`slean_kernel_lean::codec`], spec 014 FR95).

use super::*;
use lean_obj::{LString, Nat};
use lean_types::lean::data::kv_map::KVMap as LKVMap;
use lean_types::lean::level::Level;
use slean_kernel::level::LevelOps as _;
use slean_kernel_lean::codec::{self, Carry};
use slean_kernel_lean::nbe_bridge::{meta_field, meta_field_number};
use slean_leanobj::form::{Kept, Objects, Term};
use slean_term::form::{Form as _, View, ViewOf};
use slean_term::{MDataId, StrId};

/// A name, a string or a number that no store holds: only unsafe code makes such a one. The process stops, since taken
/// for another it would mean what that one means.
fn unfit<T>(why: slean_kernel_lean::names::Unfit) -> T {
    panic!("{}", why.reason())
}

impl Dec {
    /// The term `root`. Every term of Lean's has one here: a variable the local context lacks is a
    /// variable without a declaration.
    pub(in crate::meta) fn expr(&mut self, st: &mut Local<'_>, root: &Obj) -> ExprId {
        self.expr_within(st, root, usize::MAX).expect("no limit")
    }

    /// The term; `None` when the question has more than `limit` new ones.
    pub(super) fn expr_within(
        &mut self,
        st: &mut Local<'_>,
        root: &Obj,
        limit: usize,
    ) -> Option<ExprId> {
        self.asked.get_mut().read(root);
        if let Some(&id) = self.exprs.get(&root.addr()) {
            self.record_rev(id, root);
            return Some(id);
        }
        self.roots.push(root.clone());
        self.fresh_limit = limit;
        let (mut kept, root) = (Kept::default(), Term(Expr::cast_ref(root)));
        codec::new_expr(&Objects::new(&mut kept), st, root, self).ok()
    }

    pub(super) fn level(&mut self, st: &mut Local<'_>, l: &Level) -> LevelId {
        let mut kept = Kept::default();
        codec::level(&Objects::new(&mut kept), st, l, self).expect("a level is never left out")
    }
}

impl<'o> Carry<Objects<'o>, Local<'_>> for Dec {
    /// The question has more new terms than it may ([`Dec::fresh_limit`]).
    type Stop = TooMany;

    #[inline]
    fn known(&mut self, _: &Objects<'o>, _: &mut Local<'_>, e: Term<'o>) -> Option<ExprId> {
        let o = e.0.as_obj();
        let id = *self.exprs.get(&o.addr())?;
        self.record_rev(id, o);
        Some(id)
    }

    #[inline]
    fn found(&mut self, _: &Local<'_>, e: Term<'o>, id: ExprId) -> Result<(), TooMany> {
        self.fresh += 1;
        if self.fresh > self.fresh_limit {
            return Err(TooMany);
        }
        let o = e.0.as_obj();
        self.exprs.insert(o.addr(), id);
        self.record_rev(id, o);
        Ok(())
    }

    fn known_level(&mut self, _: &mut Local<'_>, l: &'o Level) -> Option<LevelId> {
        let o = l.as_obj();
        if o.is_scalar() {
            return Some(LevelId::ZERO);
        }
        if let Some(&(_, id)) = self.levels.get(&o.addr()) {
            return Some(id);
        }
        // At universe levels ([`Dec::lsubst`]: `instantiateValueLevelParams`).
        if self.lsubst.is_empty() {
            return None;
        }
        let LevelView::Param { a0 } = l.view() else {
            return None;
        };
        let &(_, id) = self.lsubst.iter().find(|(n, _)| n == a0)?;
        self.found_level(l, id);
        Some(id)
    }

    fn found_level(&mut self, l: &'o Level, id: LevelId) {
        let o = l.as_obj();
        self.levels.insert(o.addr(), (o.clone(), id));
    }

    /// At universe levels, a `max` or `imax` with a parameter is made as `Level.substParams` does (`mkLevelMax'`).
    fn make_level(&mut self, st: &mut Local<'_>, l: &'o Level, v: TLevelView) -> LevelId {
        match v {
            TLevelView::Max(a, b) if !self.lsubst.is_empty() && l.has_param() => {
                st.mk_level_max_prime(a, b)
            }
            TLevelView::IMax(a, b) if !self.lsubst.is_empty() && l.has_param() => {
                st.mk_level_imax_prime(a, b)
            }
            v => st.intern_level(v),
        }
    }

    #[inline]
    fn name(
        &mut self,
        _: &Objects<'o>,
        st: &mut Local<'_>,
        n: &'o Name,
    ) -> Result<NameId, TooMany> {
        Ok(self.name(st, n.as_obj()))
    }

    fn bvar(&mut self, _: &mut Local<'_>, i: &'o Nat) -> Result<u32, TooMany> {
        // (`Expr.mkData` ends the process for one past 2^20)
        Ok(codec::index(i).expect("a bound variable of Lean's"))
    }

    fn field(&mut self, _: &mut Local<'_>, i: &'o Nat) -> Result<u32, TooMany> {
        // (spec 027 FR41: every check of a field from 2^31 on fails as Lean's does, as no structure has it)
        Ok(meta_field(i).expect("fewer big fields than memory"))
    }

    fn nat(
        &mut self,
        _: &Objects<'o>,
        st: &mut Local<'_>,
        _: Term<'o>,
        n: &'o Nat,
    ) -> Result<TExprView, TooMany> {
        Ok(TExprView::Nat(
            codec::nat_value(st, n).unwrap_or_else(unfit),
        ))
    }

    fn text(
        &mut self,
        _: &Objects<'o>,
        st: &mut Local<'_>,
        s: &'o LString,
    ) -> Result<StrId, TooMany> {
        Ok(codec::str_id(st, s).unwrap_or_else(unfit))
    }

    fn fvar(
        &mut self,
        _: &Objects<'o>,
        st: &mut Local<'_>,
        _: Term<'o>,
        x: &'o Name,
    ) -> Result<TExprView, TooMany> {
        let k = self.fvar_ordinal(st, x.as_obj());
        Ok(TExprView::FVar(FVarId(FOREIGN_FVAR | k)))
    }

    fn mvar(
        &mut self,
        _: &Objects<'o>,
        st: &mut Local<'_>,
        _: Term<'o>,
        m: &'o Name,
    ) -> Result<TExprView, TooMany> {
        let n = store_name(st, m, &mut self.names);
        self.mvar_ids
            .entry(n)
            .or_insert_with(|| lean_obj::retype(m.clone()));
        Ok(TExprView::MVar(n))
    }

    fn level_mvar(
        &mut self,
        _: &Objects<'o>,
        st: &mut Local<'_>,
        m: &'o Name,
    ) -> Result<NameId, TooMany> {
        let n = store_name(st, m, &mut self.names);
        self.lmvar_ids
            .entry(n)
            .or_insert_with(|| lean_obj::retype(m.clone()));
        Ok(n)
    }

    fn mdata(
        &mut self,
        _: &Objects<'o>,
        st: &mut Local<'_>,
        e: Term<'o>,
        m: &'o LKVMap,
    ) -> Result<Option<MDataId>, TooMany> {
        Ok(Some(self.decode_mdata_kv(st, e.0, m.as_obj())))
    }
}

/// The term `x`, where a free variable that `named` knows is what it says.
pub(super) fn decode_with(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    named: &dyn Fn(NameId) -> Option<ExprId>,
    x: &Expr,
) -> ExprId {
    let (st, dec) = (&mut chk.st, &mut chk.ctx.dec);
    let (mut kept, done) = (Kept::default(), FxHashMap::default());
    let mut to = Named { dec, named, done };
    codec::expr(&Objects::new(&mut kept), st, Term(x), &mut to).expect("no limit")
}

/// [`decode_with`]: what has no free variable is the decoder's, and so is everything about the rest but those
/// variables.
struct Named<'d> {
    dec: &'d mut Dec,
    named: &'d dyn Fn(NameId) -> Option<ExprId>,
    /// The terms with a free variable, by their address: here one may be another than it's to the decoder.
    done: FxHashMap<usize, ExprId>,
}

impl<'o> Carry<Objects<'o>, Local<'_>> for Named<'_> {
    type Stop = TooMany;

    fn known(&mut self, _: &Objects<'o>, st: &mut Local<'_>, e: Term<'o>) -> Option<ExprId> {
        use lean_types::expr_data::ExprDataApi as _;
        let o = e.0.as_obj();
        match e.0.has_fvar() {
            true => self.done.get(&o.addr()).copied(),
            false => Some(self.dec.expr(st, o)),
        }
    }
    fn found(&mut self, _: &Local<'_>, e: Term<'o>, id: ExprId) -> Result<(), TooMany> {
        self.done.insert(e.0.as_obj().addr(), id);
        Ok(())
    }
    fn fvar(
        &mut self,
        f: &Objects<'o>,
        st: &mut Local<'_>,
        e: Term<'o>,
        x: &'o Name,
    ) -> Result<TExprView, TooMany> {
        let n = self.dec.name(st, x.as_obj());
        match (self.named)(n) {
            Some(v) => Ok(st.expr_view(v)),
            None => self.dec.fvar(f, st, e, x),
        }
    }

    fn known_level(&mut self, st: &mut Local<'_>, l: &'o Level) -> Option<LevelId> {
        self.dec.known_level(st, l)
    }
    fn found_level(&mut self, l: &'o Level, id: LevelId) {
        Carry::<Objects<'o>, Local<'_>>::found_level(self.dec, l, id);
    }
    fn make_level(&mut self, st: &mut Local<'_>, l: &'o Level, v: TLevelView) -> LevelId {
        self.dec.make_level(st, l, v)
    }
    fn name(
        &mut self,
        _: &Objects<'o>,
        st: &mut Local<'_>,
        n: &'o Name,
    ) -> Result<NameId, TooMany> {
        Ok(self.dec.name(st, n.as_obj()))
    }
    fn bvar(&mut self, st: &mut Local<'_>, i: &'o Nat) -> Result<u32, TooMany> {
        self.dec.bvar(st, i)
    }
    fn field(&mut self, st: &mut Local<'_>, i: &'o Nat) -> Result<u32, TooMany> {
        self.dec.field(st, i)
    }
    fn nat(
        &mut self,
        f: &Objects<'o>,
        st: &mut Local<'_>,
        e: Term<'o>,
        n: &'o Nat,
    ) -> Result<TExprView, TooMany> {
        self.dec.nat(f, st, e, n)
    }
    fn text(
        &mut self,
        f: &Objects<'o>,
        st: &mut Local<'_>,
        s: &'o LString,
    ) -> Result<StrId, TooMany> {
        self.dec.text(f, st, s)
    }
    fn mvar(
        &mut self,
        f: &Objects<'o>,
        st: &mut Local<'_>,
        e: Term<'o>,
        m: &'o Name,
    ) -> Result<TExprView, TooMany> {
        self.dec.mvar(f, st, e, m)
    }
    fn level_mvar(
        &mut self,
        f: &Objects<'o>,
        st: &mut Local<'_>,
        m: &'o Name,
    ) -> Result<NameId, TooMany> {
        self.dec.level_mvar(f, st, m)
    }
    fn mdata(
        &mut self,
        f: &Objects<'o>,
        st: &mut Local<'_>,
        e: Term<'o>,
        m: &'o LKVMap,
    ) -> Result<Option<MDataId>, TooMany> {
        self.dec.mdata(f, st, e, m)
    }
}

/// More new terms than a question may have.
#[derive(Debug)]
pub(super) struct TooMany;

/// What a free variable of the arena's is in Lean, beside those that Lean's terms brought.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Fresh {
    /// The variable that Meta's `mkFreshFVarId` makes for the binder that the engine opened, if it opened one; and the one
    /// that stands for any (`synth::WILD_FVAR`).
    Named,
    /// One with a name of the trace's own; and a place or metadata that has no object is left as it is, or out.
    Traced,
}

/// The arena's terms as Lean's.
struct Out<'c, 'm, 'a> {
    chk: &'c slean_meta_arena::Checker<'a, MetaCtx<'a>>,
    /// The objects made so far, but for those of closed terms, which [`ImportedMemo::encoded`] has.
    memo: &'m mut FxHashMap<ExprId, Expr>,
    fresh: Fresh,
    own: Option<&'m mut Own<'c>>,
}

/// The objects of the term `asked`, a question's, for an answer that is this term made anew, `simp`'s or `rw`'s (spec 027 FR47).
///
/// Lean goes from part to part and leaves each as it stands. Here equal parts are one term, and [`Dec::original`] is the object that
/// one was last met as: a hypothesis's for a variable by itself, and the question's, with its own variables, for the part beside
/// it. Whoever goes by addresses then has two variables for one.
pub(super) struct Own<'x> {
    asked: &'x Expr,
    /// Equal parts become one, the first of them, as in what `simp` makes with its cache. Else each is as it stands.
    once: bool,
    /// The first object in `asked` for each term of its parts, once they're asked for; and the objects made of other ones.
    first: Option<FxHashMap<ExprId, Expr>>,
    /// The parts of the answer that are being made, from the outermost one in, each beside what stands there in `asked`.
    places: Vec<Place<'x>>,
    /// What was made for a term, beside the object that stood there.
    made: FxHashMap<(Option<usize>, ExprId), Expr>,
}

/// A part of the answer that is being made, beside the part of the question that stands there.
struct Place<'x> {
    there: Option<&'x Expr>,
    /// What `there` is made of, where the answer's part is a term of the same kind; the first `next` are gone through.
    parts: [Option<&'x Expr>; 3],
    next: usize,
}

impl<'x> Own<'x> {
    fn of(asked: &'x Expr, once: bool) -> Own<'x> {
        Own {
            asked,
            once,
            first: None,
            places: Vec::new(),
            made: FxHashMap::default(),
        }
    }

    /// What stands in `asked` where the next part of the answer goes ([`codec::expr`] asks for each once, in their order).
    fn there(&mut self) -> Option<&'x Expr> {
        let Some(at) = self.places.last_mut() else {
            return Some(self.asked);
        };
        at.next += 1;
        at.parts[at.next - 1]
    }

    /// The object for `e`, where `there` stands; `None`: it's to be made of its parts.
    fn known(
        &mut self,
        dec: &Dec,
        st: &Local<'_>,
        there: Option<&'x Expr>,
        e: ExprId,
    ) -> Option<Expr> {
        if !self.once {
            if let Some(o) = there
                && dec.met_as(o) == Some(e)
            {
                return Some(o.clone());
            }
            let place = there.map(|o| o.as_obj().addr());
            if let Some(o) = self.made.get(&(place, e)) {
                return Some(o.clone());
            }
            let alike = there.is_some_and(|o| alike(o, st.expr_view(e)));
            // (One that a place was taken out of isn't in the question.)
            if alike && st.expr(e).loose_bvar_range() > 0 {
                return None;
            }
            if let Some(o) = self.first(dec, e) {
                return Some(o);
            }
            if alike && !is_closed(st, e) {
                return None;
            }
        }
        if let Some(o) = self.first(dec, e) {
            return Some(o);
        }
        // (What has no variable is as it stands in the theorem that it comes from, as in Lean.)
        match is_closed(st, e) {
            true => None,
            false => dec.original(e).map(|o| self.take(dec, o)),
        }
    }

    /// The first object that `asked` has for `e`.
    fn first(&mut self, dec: &Dec, e: ExprId) -> Option<Expr> {
        if self.first.is_none() {
            self.first = Some(FxHashMap::default());
            self.take(dec, self.asked);
        }
        self.first.as_ref()?.get(&e).cloned()
    }

    /// `e` is made of its parts now, where `there` stands.
    fn enter(&mut self, st: &Local<'_>, there: Option<&'x Expr>, e: ExprId) {
        let like = there.filter(|o| alike(o, st.expr_view(e)));
        self.places.push(Place {
            there,
            parts: like.map_or([None; 3], parts_of),
            next: 0,
        });
    }

    /// `e`, the innermost of the parts that were being made, is `o`.
    fn leave(&mut self, e: ExprId, o: &Expr) {
        let at = self.places.pop().expect("a part that was entered");
        match (self.once, &mut self.first) {
            (true, Some(first)) => first.insert(e, o.clone()),
            _ => {
                let place = at.there.map(|o| o.as_obj().addr());
                self.made.insert((place, e), o.clone())
            }
        };
    }

    /// The object for `root`'s term: `root` itself, or a new one where a part of it has another.
    fn take(&mut self, dec: &Dec, root: &Expr) -> Expr {
        let first = self.first.get_or_insert_default();
        let mut todo = vec![(root, false)];
        while let Some((e, parts_done)) = todo.pop() {
            let Some(at) = dec.met_as(e) else {
                continue;
            };
            if first.contains_key(&at) {
                continue;
            }
            let parts = parts_of(e);
            if !parts_done {
                todo.push((e, true));
                // (The first one is the next.)
                todo.extend(parts.iter().rev().flatten().map(|&x| (x, false)));
                continue;
            }
            let of = |x: &Expr| {
                let own = dec.met_as(x).and_then(|x| first.get(&x));
                own.unwrap_or(x).clone()
            };
            let new = parts.map(|x| x.map(of));
            let same = |(x, new): (&Option<&Expr>, &Option<Expr>)| {
                x.is_none_or(|x| new.as_ref().is_some_and(|new| new.ptr_eq(x)))
            };
            let made = match parts.iter().zip(&new).all(same) {
                true => e.clone(),
                false => with_parts(e, new),
            };
            first.insert(at, made);
        }
        let own = dec.met_as(root).and_then(|at| first.get(&at));
        own.unwrap_or(root).clone()
    }
}

/// What a question is about, and which of its objects its answer has for a term that was met as another one, too ([`Dec::twice`]).
#[derive(Default)]
pub(super) struct Asked {
    /// The terms that it was given and that it has read since, as Lean holds them, in that order: a variable's type, a
    /// metavariable's type or value.
    terms: Vec<Obj>,
    /// The first two are the sides of an `isDefEq`.
    two_sides: bool,
    /// The parts that were looked at so far, each with the first object that it is there; what comes next, from the top of a
    /// term down; and how many of the terms were gone through.
    first: FxHashMap<ExprId, Expr>,
    next: std::collections::VecDeque<Expr>,
    begun: usize,
    seen: FxHashSet<usize>,
    /// For the metavariables of an `isDefEq`'s two sides what stands opposite them, in the order in which it's compared.
    opposite: Option<FxHashMap<ExprId, Vec<Expr>>>,
}

impl Asked {
    /// The question has read the declaration `d`, which was known.
    pub(super) fn read_decl(&mut self, d: &lean_types::lean::local_context::LocalDecl) {
        match d.view() {
            LocalDeclView::Cdecl { r#type, .. } => self.read(r#type.as_obj()),
            LocalDeclView::Ldecl { r#type, value, .. } => {
                self.read(r#type.as_obj());
                self.read(value.as_obj());
            }
            LocalDeclView::_Phantom(..) => unreachable!(),
        }
    }

    /// The question has read `e`.
    #[inline]
    pub(super) fn read(&mut self, e: &Obj) {
        if !self.terms.last().is_some_and(|x| x.ptr_eq(e)) {
            self.terms.push(e.clone());
        }
    }

    /// What it has read so far are the two sides of an `isDefEq`.
    pub(super) fn are_two_sides(&mut self) {
        self.two_sides = self.terms.len() == 2;
    }

    /// The first of its terms comes last from here on. Answers what it was.
    pub(super) fn put_first_one_last(&mut self) -> Asked {
        let mut terms = self.terms.clone();
        if !terms.is_empty() {
            terms.rotate_left(1);
        }
        let last = Asked {
            terms,
            ..Asked::default()
        };
        std::mem::replace(self, last)
    }

    /// The object that `e` is in the question's terms: the first in the order in which they were read, in each from the top down.
    fn own(&mut self, dec: &Dec, e: ExprId) -> Option<Expr> {
        if let Some(o) = self.first.get(&e) {
            return Some(o.clone());
        }
        loop {
            let Some(x) = self.next.pop_front() else {
                let x = self.terms.get(self.begun)?;
                self.begun += 1;
                self.next.push_back(<Expr as Value>::cast_ref(x).clone());
                continue;
            };
            let Some(at) = dec.met_as(&x) else {
                continue;
            };
            if !self.seen.insert(x.as_obj().addr()) {
                continue;
            }
            self.next
                .extend(parts_of(&x).into_iter().flatten().cloned());
            let own = self.first.entry(at).or_insert(x);
            if at == e {
                return Some(own.clone());
            }
        }
    }

    /// The object of the term `v` that stands opposite the metavariable `m`, where the two terms of an `isDefEq` are built alike
    /// down to there: Lean assigns it that one. `None` where nothing does, or another term (behind a definition, for one).
    fn opposite(&mut self, dec: &Dec, m: ExprId, v: ExprId) -> Option<Expr> {
        let sides = match &self.terms[..] {
            [a, b, ..] if self.two_sides => [a, b].map(<Expr as Value>::cast_ref),
            _ => return None,
        };
        let all = self.opposite.get_or_insert_with(|| opposites(dec, sides));
        let of_m = all.get(&m)?.iter();
        let mut of_m = of_m.filter(|x| dec.met_as(x) == Some(v));
        of_m.next().cloned()
    }
}

/// What stands opposite each metavariable of `a` and `b`.
fn opposites(dec: &Dec, [a, b]: [&Expr; 2]) -> FxHashMap<ExprId, Vec<Expr>> {
    let mut all: FxHashMap<ExprId, Vec<Expr>> = FxHashMap::default();
    let mut seen = FxHashSet::default();
    // (The last one is the next: `isDefEqArgs` goes from left to right.)
    let mut open = vec![(a, b)];
    while let Some((a, b)) = open.pop() {
        if dec.met_as(a) == dec.met_as(b) || !seen.insert((a.as_obj().addr(), b.as_obj().addr())) {
            continue;
        }
        for (x, y) in [(a, b), (b, a)] {
            if let (ExprView::Mvar { .. }, Some(m)) = (x.view(), dec.met_as(x)) {
                all.entry(m).or_default().push(y.clone());
            }
        }
        if std::mem::discriminant(&a.view()) == std::mem::discriminant(&b.view()) {
            let parts = parts_of(a).into_iter().zip(parts_of(b)).rev();
            open.extend(parts.filter_map(|(x, y)| x.zip(y)));
        }
    }
    all
}

impl Dec {
    /// The term of the object `e`, if it was met.
    #[inline]
    fn met_as(&self, e: &Expr) -> Option<ExprId> {
        self.exprs.get(&e.as_obj().addr()).copied()
    }

    /// The object that a question's own terms have for `e`, where another one was met, too. `None`: any that was met is as good,
    /// or the question has none.
    fn own(&self, e: ExprId) -> Option<Expr> {
        let twice = self.twice.contains(&e);
        twice.then(|| self.asked.borrow_mut().own(self, e))?
    }
}

/// Lean's term for the value `v` that the metavariable `m` got in the question.
pub(super) fn encode_value(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    m: ExprId,
    v: ExprId,
    memo: &mut FxHashMap<ExprId, Expr>,
) -> Option<Expr> {
    let dec = &chk.ctx.dec;
    let twice = dec.twice.contains(&v);
    let opposite = twice.then(|| dec.asked.borrow_mut().opposite(dec, m, v));
    opposite.flatten().or_else(|| encode(chk, v, memo))
}

/// Whether `e` is made of as many parts as `v`, and in the same way.
fn alike(e: &Expr, v: TExprView) -> bool {
    matches!(
        (e.view(), v),
        (ExprView::App { .. }, TExprView::App(..))
            | (ExprView::Lam { .. }, TExprView::Lam(..))
            | (ExprView::ForallE { .. }, TExprView::Pi(..))
            | (ExprView::LetE { .. }, TExprView::Let(..))
            | (ExprView::Mdata { .. }, TExprView::MData(..))
            | (ExprView::Proj { .. }, TExprView::Proj(..))
    )
}

/// The terms that `e` is made of, in the order in which they stand.
fn parts_of(e: &Expr) -> [Option<&Expr>; 3] {
    match e.view() {
        ExprView::App { r#fn, arg } => [Some(r#fn), Some(arg), None],
        ExprView::Lam {
            binder_type, body, ..
        }
        | ExprView::ForallE {
            binder_type, body, ..
        } => [Some(binder_type), Some(body), None],
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => [Some(r#type), Some(value), Some(body)],
        ExprView::Mdata { expr, .. } => [Some(expr), None, None],
        ExprView::Proj { r#struct, .. } => [Some(r#struct), None, None],
        _ => [None; 3],
    }
}

/// `e` with other `parts` ([`parts_of`]).
fn with_parts(e: &Expr, parts: [Option<Expr>; 3]) -> Expr {
    let mut kept = Kept::default();
    let mut objects = Objects::new(&mut kept);
    let parts = parts.map(|x| x.map(|x| objects.term(x)));
    let part = |i: usize| parts[i].expect("as many parts");
    let new = match objects.view(Term(e)) {
        View::App(..) => View::App(part(0), part(1)),
        View::Lam(n, _, _, bi) => View::Lam(n, part(0), part(1), bi),
        View::Pi(n, _, _, bi) => View::Pi(n, part(0), part(1), bi),
        View::Let(n, _, _, _, nondep) => View::Let(n, part(0), part(1), part(2), nondep),
        View::MData(m, _) => View::MData(m, part(0)),
        View::Proj(s, i, _) => View::Proj(s, i, part(0)),
        whole => whole,
    };
    objects.mk(new).0.clone()
}

impl Out<'_, '_, '_> {
    /// The object made for `e` before.
    fn made(&self, e: ExprId) -> Option<Expr> {
        self.memo.get(&e).cloned().or_else(|| {
            let closed = is_closed(&self.chk.st, e).then(|| self.chk.ctx.imported.borrow());
            closed?.encoded.get(&e).cloned()
        })
    }

    /// The object for `e`: the question's own, else one that it was decoded from ([`Dec::original`]), else one made before.
    fn object(&self, e: ExprId) -> Option<Expr> {
        let dec = &self.chk.ctx.dec;
        let met = dec.own(e).or_else(|| dec.original(e).cloned());
        met.or_else(|| self.made(e))
    }
}

/// A term that no object of Lean's is.
struct NoObject;

impl<'o, 'c: 'o> Carry<Local<'_>, Objects<'o>> for Out<'c, '_, '_> {
    type Stop = NoObject;

    #[inline]
    fn known(&mut self, st: &Local<'_>, g: &mut Objects<'o>, e: ExprId) -> Option<Term<'o>> {
        let Some(own) = self.own.as_deref_mut() else {
            return self.object(e).map(|o| g.term(o));
        };
        let there = own.there();
        let mut o = own.known(&self.chk.ctx.dec, st, there, e);
        if o.is_none() && is_closed(st, e) {
            o = self.object(e);
        }
        if o.is_none() {
            let own = self.own.as_deref_mut();
            own.expect("as above").enter(st, there, e);
        }
        o.map(|o| g.term(o))
    }

    fn found(&mut self, _: &Objects<'o>, e: ExprId, x: Term<'o>) -> Result<(), NoObject> {
        if let Some(own) = self.own.as_deref_mut() {
            own.leave(e, x.0);
        }
        // (In one table: they are as many as the terms that a long evaluation goes through. And a trace's may be without metadata
        // that the term has.)
        if self.fresh != Fresh::Traced && is_closed(&self.chk.st, e) {
            let mut imported = self.chk.ctx.imported.borrow_mut();
            imported.encoded.insert(e, x.0.clone());
        } else {
            self.memo.insert(e, x.0.clone());
        }
        Ok(())
    }

    fn known_level(&mut self, _: &mut Objects<'o>, _: LevelId) -> Option<&'o Level> {
        None
    }

    fn found_level(&mut self, _: LevelId, _: &'o Level) {}

    fn name(
        &mut self,
        st: &Local<'_>,
        g: &mut Objects<'o>,
        n: NameId,
    ) -> Result<&'o Name, NoObject> {
        Ok(g.keep(self.chk.ctx.name_obj(st, n)))
    }

    fn bvar(&mut self, g: &mut Objects<'o>, i: u32) -> Result<&'o Nat, NoObject> {
        Ok(g.mk_index(i))
    }

    fn field(&mut self, g: &mut Objects<'o>, i: u32) -> Result<&'o Nat, NoObject> {
        Ok(g.keep(meta_field_number(i).ok_or(NoObject)?))
    }

    fn nat(
        &mut self,
        st: &Local<'_>,
        g: &mut Objects<'o>,
        _: ExprId,
        n: NatValue,
    ) -> Result<ViewOf<Objects<'o>>, NoObject> {
        Ok(View::Nat(g.keep(codec::nat_obj(st, n))))
    }

    fn text(
        &mut self,
        st: &Local<'_>,
        g: &mut Objects<'o>,
        s: StrId,
    ) -> Result<&'o LString, NoObject> {
        Ok(g.mk_str(st.str(s)))
    }

    fn fvar(
        &mut self,
        _: &Local<'_>,
        g: &mut Objects<'o>,
        _: ExprId,
        FVarId(i): FVarId,
    ) -> Result<ViewOf<Objects<'o>>, NoObject> {
        let ctx = &self.chk.ctx;
        let known = |o: &Obj| Name::from_obj(o.clone());
        let n = if i & FOREIGN_FVAR != 0 {
            let decoded = ctx.dec.fvar_objs.get((i & !FOREIGN_FVAR) as usize);
            decoded.map(known)
        } else {
            match self.fresh {
                Fresh::Named => ctx.native_locals.borrow().get(&i).map(known).or_else(|| {
                    // A binder the engine opened under the name Meta's `mkFreshFVarId` gives it (noted
                    // in `fvar_ngen`): a term that outlives it (an assignment `elimMVarDeps` made)
                    // names it as Meta's state does.
                    if i == slean_meta_arena::synth::WILD_FVAR {
                        return Some(Name::str(Name::anonymous(), LString::new("__wild__")));
                    }
                    synth_shadow::taken_fvar_name(self.chk, i)
                }),
                Fresh::Traced => synth_shadow::taken_fvar_name(self.chk, i),
            }
        };
        let traced = || (self.fresh == Fresh::Traced).then(|| synth_shadow::own_fvar_name(i));
        let n = n.or_else(traced).ok_or(NoObject)?;
        Ok(View::FVar(g.keep(n)))
    }

    fn mvar(
        &mut self,
        st: &Local<'_>,
        g: &mut Objects<'o>,
        _: ExprId,
        m: NameId,
    ) -> Result<ViewOf<Objects<'o>>, NoObject> {
        Ok(View::MVar(self.name(st, g, m)?))
    }

    fn level_mvar(
        &mut self,
        st: &Local<'_>,
        g: &mut Objects<'o>,
        m: NameId,
    ) -> Result<&'o Name, NoObject> {
        self.name(st, g, m)
    }

    fn mdata(
        &mut self,
        _: &Local<'_>,
        g: &mut Objects<'o>,
        _: ExprId,
        m: MDataId,
    ) -> Result<Option<&'o LKVMap>, NoObject> {
        match encode_mdata(self.chk, m) {
            Some(m) => Ok(Some(g.keep(m))),
            None if self.fresh == Fresh::Traced => Ok(None),
            None => Err(NoObject),
        }
    }
}

/// Whether `e` has no variable and no metavariable: its object is the same for every question.
fn is_closed(st: &Local<'_>, e: ExprId) -> bool {
    let x = st.expr(e);
    !x.has_fvar() && !x.has_mvar()
}

fn out(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    memo: &mut FxHashMap<ExprId, Expr>,
    fresh: Fresh,
) -> Option<Expr> {
    let mut out = Out {
        chk,
        memo,
        fresh,
        own: None,
    };
    // (most of the time it's there: nothing is set up for it)
    out.object(e).or_else(|| {
        let mut kept = Kept::default();
        let x = codec::new_expr(&chk.st, &mut Objects::new(&mut kept), e, &mut out);
        x.ok().map(|x| x.0.clone())
    })
}

/// Lean's term for `e`, the answer to a question that is the question's term `asked` made anew ([`Own`]), with equal parts as one if
/// `once`.
pub(super) fn encode_made_of(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    asked: &Expr,
    once: bool,
    e: ExprId,
    memo: &mut FxHashMap<ExprId, Expr>,
) -> Option<Expr> {
    if chk.ctx.dec.met_as(asked) == Some(e) {
        return Some(asked.clone());
    }
    let mut out = Out {
        chk,
        memo,
        fresh: Fresh::Named,
        own: Some(&mut Own::of(asked, once)),
    };
    let mut kept = Kept::default();
    let x = codec::expr(&chk.st, &mut Objects::new(&mut kept), e, &mut out);
    x.ok().map(|x| x.0.clone())
}

/// Lean's term for `e`: the object it was decoded from when it was ([`Dec::rev`]), else built
/// from its parts (a free variable of the question's by its object, a metavariable by its
/// name). `None`: a variable of the checker's, or metadata the decoder did not keep whole.
pub(super) fn encode(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    memo: &mut FxHashMap<ExprId, Expr>,
) -> Option<Expr> {
    out(chk, e, memo, Fresh::Named)
}

/// Lean's term for `e`, to print in a trace.
pub(super) fn encode_trace_expr(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    memo: &mut FxHashMap<ExprId, Expr>,
) -> Expr {
    out(chk, e, memo, Fresh::Traced).expect("a trace has an object for everything")
}

/// Lean's universe for `l` (a metavariable by its name).
pub(super) fn encode_level(chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>, l: LevelId) -> Level {
    let (mut kept, memo) = (Kept::default(), &mut FxHashMap::default());
    let mut objects = Objects::new(&mut kept);
    let mut out = Out {
        chk,
        memo,
        fresh: Fresh::Named,
        own: None,
    };
    let Ok(l) = codec::level(&chk.st, &mut objects, l, &mut out) else {
        unreachable!("a level has nothing that Lean's lack")
    };
    l.clone()
}
