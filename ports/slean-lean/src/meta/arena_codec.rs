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
use slean_term::{EpochTable, MDataId, Shape, StrId};
use smallvec::{SmallVec, smallvec};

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
        // (At other universe levels it's another term.)
        if self.lsubst.is_empty() {
            self.asked.get_mut().read(root);
        }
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
struct Out<'c, 'm, 'a, 'b> {
    chk: &'c slean_meta_arena::Checker<'a, MetaCtx<'b>>,
    fresh: Fresh,
    of: Of<'c, 'm>,
    /// The universe levels that it has made, each of two parts, one of which has two itself. (A level can have such a one several times, and
    /// that one another, and so on.)
    levels: FxHashMap<LevelId, Level>,
}

/// Whose object a term gets that has several.
enum Of<'c, 'm> {
    /// The question's ([`Asked`]).
    Question,
    /// That of the term which this one is made of, place by place.
    Made(&'m mut Own<'c>),
    /// A new one for the term given and for each that [`Out::is_made`] in it, those made so far; the question's for the others.
    Anew(ExprId, FxHashMap<ExprId, Expr>),
    /// Anybody's: it's only compared with others, or printed. Those made for that, but for the closed ones ([`Dec::objects`]).
    Anybody(&'m mut FxHashMap<ExprId, Expr>),
}

/// The objects of the term `asked`, a question's, for an answer that is this term made anew, `simp`'s or `rw`'s (spec 027 FR47).
///
/// Lean goes from part to part and leaves each as it stands. Here equal parts are one term, and [`Dec::before`] is the object that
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
            false => (dec.before(e, Expr::clone)).map(|o| self.take(dec, &o)),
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

/// What a question is about, and which objects its answer has.
///
/// Lean's answer has the question's own objects, and what it makes is made of these. So a term of the answer's is the question's own
/// object, if the question has the term ([`Asked::own`]); else one from before, if that is made of the answer's objects; else it's
/// made ([`Asked::settle`]). Each term is looked at once for a question, and has one object in all that the question answers and
/// files.
#[derive(Default)]
pub(super) struct Asked {
    /// The terms that it was given and that it has read since, as Lean holds them, in that order: a variable's type, a
    /// metavariable's type or value.
    terms: Vec<Obj>,
    /// The first two are the sides of an `isDefEq`.
    two_sides: bool,
    /// These and their parts, in the order in which they're met: from the top of all of them down, level by level. (Those from
    /// `begun` on aren't there yet, nor are the parts of those from `opened` on.)
    parts: Vec<Part>,
    begun: usize,
    opened: usize,
    /// What's known of a term, by its number.
    of_terms: EpochTable<Known>,
    /// The question's own objects that the answer has, and those from before that aren't the last one of their term any more.
    kept: Vec<Expr>,
    /// The objects that were made for the question, each with its term.
    made: Vec<(ExprId, Expr)>,
    /// For the metavariables of an `isDefEq`'s two sides what stands opposite them, in the order in which it's compared.
    opposite: Option<FxHashMap<ExprId, Vec<Expr>>>,
}

/// One of a question's terms, or a part of one. The question looks at a hundred terms, most of the time to find that they aren't the
/// one it's asked for: so its object is only looked up ([`Asked::object_at`]) if it is.
#[derive(Clone, Copy)]
struct Part {
    term: ExprId,
    /// The place of the one that it's a part of; `None` for one of [`Asked::terms`].
    of: Option<u32>,
    /// Which part of that one it is ([`parts_of`]), or which of the terms.
    nth: u32,
}

/// What a question knows of a term.
#[derive(Clone, Copy, Default)]
struct Known {
    /// Its place in [`Asked::parts`], and one more.
    place: u32,
    /// The object that the answer has.
    object: Settled,
}

/// So many parts of a question's terms are looked at for each of them, at most: a proof that's made step by step is given to each
/// step whole, and gone through each time that would take the square of its size. A part below isn't found, so the answer can have an
/// earlier question's object for it, though the same one everywhere.
const PARTS_OF_A_TERM: usize = 128;

/// So many are looked at where it decides whether a type's names are taken again ([`Asked::may_have`]). With as few as for an object
/// `Std.Time.Format.Basic` has other names from run to run; all of them take the square of a long proof's length.
const PARTS_FOR_A_NAME: usize = 1024;

/// So many for a term that was met as one object only, once this many of its own parts were looked at.
const FIRST_PARTS: usize = 32;

/// So many parts of a term that the question hasn't are looked at, at most, to see whether the object from before is made of the
/// answer's. A larger one is that object: in Lean, too, it's nearly always one from before, a constant's type or value. But not one with
/// copies ([`Asked::has_copies`]).
const PARTS_OF_ANOTHER: usize = 1024;

/// The object that an answer has for a term.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
enum Settled {
    /// Nobody has asked.
    #[default]
    Open,
    /// It's to be made of its parts.
    New,
    /// The one from before ([`Dec::before`]).
    Before,
    /// By its place in [`Asked::kept`].
    Kept(u32),
    /// By its place in [`Asked::made`].
    Made(u32),
}

impl Asked {
    /// A new question.
    pub(super) fn next_question(&mut self) {
        self.terms.clear();
        self.two_sides = false;
        self.made.clear();
        self.anew();
    }

    /// Forgets what was found in the terms. What was made stays.
    fn anew(&mut self) {
        self.parts.clear();
        (self.begun, self.opened) = (0, 0);
        self.of_terms.clear();
        self.kept.clear();
        self.opposite = None;
        for i in 0..self.made.len() {
            self.settle_as(self.made[i].0, Settled::Made(i as u32));
        }
    }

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

    /// `f`, for which the first of the terms comes after the others.
    pub(super) fn with_first_one_last<T>(asked: &RefCell<Asked>, f: impl FnOnce() -> T) -> T {
        let turn = |by: fn(&mut [Obj])| {
            let mut asked = asked.borrow_mut();
            by(&mut asked.terms);
            asked.anew();
        };
        turn(|terms| terms.rotate_left(usize::from(!terms.is_empty())));
        let r = f();
        turn(|terms| terms.rotate_right(usize::from(!terms.is_empty())));
        r
    }

    /// `o` was the last object that `e` was met as, and isn't any more: what's settled stays so.
    pub(super) fn is_last_no_more(&mut self, e: ExprId, o: &Expr) {
        if self.settled(e) == Settled::Before {
            self.keep(e, o);
        }
    }

    /// The bytes that it holds.
    pub(super) fn bytes(&self) -> usize {
        self.of_terms.bytes()
            + self.parts.capacity() * size_of::<Part>()
            + self.kept.capacity() * size_of::<Expr>()
            + self.made.capacity() * size_of::<(ExprId, Expr)>()
    }

    /// The answer has `o` for `e`.
    fn keep(&mut self, e: ExprId, o: &Expr) {
        let object = Settled::Kept(self.kept.len() as u32);
        self.kept.push(o.clone());
        self.settle_as(e, object);
    }

    /// `o` was made for `e`.
    fn keep_made(&mut self, e: ExprId, o: &Expr) {
        let object = Settled::Made(self.made.len() as u32);
        self.made.push((e, o.clone()));
        self.settle_as(e, object);
    }

    fn known(&self, e: ExprId) -> Known {
        self.of_terms.get(e.raw()).unwrap_or_default()
    }

    fn settled(&self, e: ExprId) -> Settled {
        self.known(e).object
    }

    fn settle_as(&mut self, e: ExprId, object: Settled) {
        self.of_terms.entry(e.raw()).object = object;
    }

    /// The question has `part`.
    #[inline(always)]
    fn meet(&mut self, part: Part) {
        let known = self.of_terms.entry(part.term.raw());
        if known.place == 0 {
            self.parts.push(part);
            known.place = self.parts.len() as u32;
        }
    }

    /// The question has the terms that it was given and that it has read.
    fn begin(&mut self, chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>) {
        while let Some(x) = self.terms.get(self.begun) {
            let (of, nth) = (None, self.begun as u32);
            self.begun += 1;
            if let Some(term) = chk.ctx.dec.met_as(<Expr as Value>::cast_ref(x)) {
                self.meet(Part { term, of, nth });
            }
        }
    }

    /// The place of the question's own object for `e`, if that's among the first `most` parts for each of its terms: of several the
    /// uppermost, and the first of these.
    fn own(
        &mut self,
        chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
        e: ExprId,
        most: usize,
    ) -> Option<u32> {
        self.begin(chk);
        let most = most.saturating_mul(self.terms.len());
        let mut place = self.known(e).place;
        while place == 0 && self.opened < most {
            let of = Some(self.opened as u32);
            let term = self.parts.get(self.opened)?.term;
            self.opened += 1;
            // (No loop: this is what a question does most.)
            let [first, second, third] = parts_of_term(&chk.st, term);
            if let Some(term) = first {
                self.meet(Part { term, of, nth: 0 });
            }
            if let Some(term) = second {
                self.meet(Part { term, of, nth: 1 });
            }
            if let Some(term) = third {
                self.meet(Part { term, of, nth: 2 });
            }
            if [first, second, third].contains(&Some(e)) {
                place = self.known(e).place;
            }
        }
        place.checked_sub(1)
    }

    /// The question's object at `place` of its parts: from the term of the question's that it's in, down to it.
    fn object_at(&self, place: u32) -> Option<&Expr> {
        let mut part = self.parts[place as usize];
        let mut down: SmallVec<[u32; 16]> = smallvec![];
        while let Some(of) = part.of {
            down.push(part.nth);
            part = self.parts[of as usize];
        }
        let term = <Expr as Value>::cast_ref(&self.terms[part.nth as usize]);
        let mut down = down.into_iter().rev();
        down.try_fold(term, |x, nth| parts_of(x)[nth as usize])
    }

    /// Whether the question has `e`, or may have it: past [`PARTS_FOR_A_NAME`] for each of its terms nobody looks.
    pub(super) fn may_have(
        &mut self,
        chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
        e: ExprId,
    ) -> bool {
        self.own(chk, e, PARTS_FOR_A_NAME).is_some() || self.opened < self.parts.len()
    }

    /// The object that the answer has for `e`. `None`: it's to be made of its parts.
    fn object(
        &mut self,
        chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
        e: ExprId,
    ) -> Option<Expr> {
        if self.settled(e) == Settled::Open {
            self.settle(chk, e);
        }
        match self.settled(e) {
            Settled::Open | Settled::New => None,
            Settled::Before => chk.ctx.dec.before(e, Expr::clone),
            Settled::Kept(i) => Some(self.kept[i as usize].clone()),
            Settled::Made(i) => Some(self.made[i as usize].1.clone()),
        }
    }

    /// The answer has the object from before for `e`, if there is one.
    fn keep_before(&mut self, chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>, e: ExprId) -> bool {
        if chk.ctx.dec.is_met(e) {
            self.settle_as(e, Settled::Before);
            return true;
        }
        // (It was only made so far: once one is met, that's the one from before.)
        chk.ctx.dec.before(e, |made| self.keep(e, made)).is_some()
    }

    /// Whether the object from before for `e` has copies: more than twice as many objects as terms, among the first ones that one gets to
    /// part by part, each part whole before the next. Lean makes such objects, the type of a `match`'s alternative for one, since equal
    /// parts are one object only where they were made as one. In the answer to a question that hasn't got it, `whnf`'s about a definition,
    /// it would be far larger than what Lean answers, and each step that goes on with it would go through all the copies. (Twice: making the
    /// term anew then takes less than going through that object once.)
    fn has_copies(chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>, e: ExprId) -> bool {
        let Some(object) = chk.ctx.dec.before(e, Expr::clone) else {
            return false;
        };
        let (mut terms, mut objects) = (FxHashSet::default(), FxHashSet::default());
        let mut open = vec![(e, &object)];
        while let Some((x, o)) = open.pop()
            && objects.len() <= 2 * PARTS_OF_ANOTHER
        {
            if objects.insert(o.as_obj().addr()) {
                terms.insert(x);
                let parts = parts_of_term(&chk.st, x).into_iter().zip(parts_of(o));
                open.extend(parts.rev().filter_map(|(x, o)| x.zip(o)));
            }
        }
        objects.len() > 2 * terms.len()
    }

    /// Says which object the answer has for `e`, and for its parts where that needs it.
    fn settle(&mut self, chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>, e: ExprId) {
        self.begin(chk);
        let mut open: SmallVec<[ExprId; 16]> = smallvec![e];
        // How many were looked at, and how many of those that wait were asked for among the question's first parts.
        let (mut looked_at, mut asked_for) = (0, 0);
        while let Some(&at) = open.last() {
            if self.settled(at) != Settled::Open {
                open.pop();
                continue;
            }
            looked_at += 1;
            if looked_at % FIRST_PARTS == 0 {
                // (Something large: it may be a part of the question as a whole.)
                asked_for = open.len().min(asked_for);
                let mut waiting = open[asked_for..].iter();
                let found = waiting.position(|&x| self.own(chk, x, FIRST_PARTS).is_some());
                if let Some(i) = found {
                    open.truncate(asked_for + i + 1);
                    continue;
                }
                asked_for = open.len();
            }
            if looked_at == PARTS_OF_ANOTHER + 1 {
                // (One with copies can still be the question's own: then it's the answer's, too.)
                let done = match Self::has_copies(chk, e) {
                    true => {
                        let own = self.own(chk, e, usize::MAX);
                        self.keep_own(e, own)
                    }
                    false => self.keep_before(chk, e),
                };
                if done {
                    return;
                }
            }
            // The question's own: known as such, or asked for, if the term was met as several objects. One that was met as one
            // is asked for only if that object won't do.
            let own = match chk.ctx.dec.is_met_twice(at) {
                true => self.own(chk, at, PARTS_OF_A_TERM),
                false => self.known(at).place.checked_sub(1),
            };
            if self.keep_own(at, own) {
                continue;
            }
            let parts = parts_of_term(&chk.st, at);
            let waits = open.len();
            let of_answer = chk.ctx.dec.before(at, |object| {
                let mut all = true;
                for (x, o) in parts.into_iter().zip(parts_of(object)) {
                    let Some(x) = x else {
                        continue;
                    };
                    match (self.settled(x), o) {
                        (Settled::Open, _) => open.push(x),
                        (object, Some(o)) => all &= self.is(chk, x, object, o),
                        (_, None) => all = false,
                    }
                }
                all
            });
            if open.len() > waits {
                continue;
            }
            let settled = match of_answer {
                Some(true) => self.keep_before(chk, at),
                // (Nobody ever had it: then it's not in the question.)
                None => false,
                Some(false) => {
                    let own = self.own(chk, at, PARTS_OF_A_TERM);
                    self.keep_own(at, own)
                }
            };
            if !settled {
                self.settle_as(at, Settled::New);
            }
        }
    }

    /// The answer has the question's own object for `e`, which is at the place `own`, if there is one.
    fn keep_own(&mut self, e: ExprId, own: Option<u32>) -> bool {
        let object = own.and_then(|i| self.object_at(i)).cloned();
        object.inspect(|o| self.keep(e, o)).is_some()
    }

    /// Whether `object`, the answer's for `x`, is `o`.
    fn is(
        &self,
        chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
        x: ExprId,
        object: Settled,
        o: &Expr,
    ) -> bool {
        match object {
            Settled::Open | Settled::New => false,
            Settled::Before => chk.ctx.dec.before(x, |last| last.ptr_eq(o)) == Some(true),
            Settled::Kept(i) => self.kept[i as usize].ptr_eq(o),
            Settled::Made(i) => self.made[i as usize].1.ptr_eq(o),
        }
    }

    /// The object of the term `v` that stands opposite the metavariable `m`, where the two terms of an `isDefEq` are built alike
    /// down to there: Lean assigns it that one. `None` where nothing does, or another term (behind a definition, for one).
    fn opposite(
        &mut self,
        chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
        m: ExprId,
        v: ExprId,
    ) -> Option<Expr> {
        let sides = match &self.terms[..] {
            [a, b, ..] if self.two_sides => [a, b].map(<Expr as Value>::cast_ref),
            _ => return None,
        };
        let all = (self.opposite).get_or_insert_with(|| opposites(chk, sides).unwrap_or_default());
        let of_m = all.get(&m)?.iter();
        let mut of_m = of_m.filter(|x| chk.ctx.dec.met_as(x) == Some(v));
        of_m.next().cloned()
    }
}

/// What stands opposite each metavariable of `a` and `b`.
fn opposites(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    [a, b]: [&Expr; 2],
) -> Option<FxHashMap<ExprId, Vec<Expr>>> {
    let (st, dec) = (&chk.st, &chk.ctx.dec);
    let mut all: FxHashMap<ExprId, Vec<Expr>> = FxHashMap::default();
    let mut seen = FxHashSet::default();
    // (The last one is the next: `isDefEqArgs` goes from left to right.)
    let mut open = vec![((a, dec.met_as(a)?), (b, dec.met_as(b)?))];
    while let Some((a, b)) = open.pop() {
        if a.1 == b.1 || !seen.insert((a.0.as_obj().addr(), b.0.as_obj().addr())) {
            continue;
        }
        let views = [a.1, b.1].map(|x| st.expr_view(x));
        for (x, y, view) in [(a, b, views[0]), (b, a, views[1])] {
            if matches!(view, TExprView::MVar(_)) {
                all.entry(x.1).or_default().push(y.0.clone());
            }
        }
        if std::mem::discriminant(&views[0]) == std::mem::discriminant(&views[1]) {
            let parts = |(object, term)| {
                let terms = parts_of_term(st, term);
                std::array::from_fn::<_, 3, _>(|k| parts_of(object)[k].zip(terms[k]))
            };
            let parts = parts(a).into_iter().zip(parts(b)).rev();
            open.extend(parts.filter_map(|(x, y)| x.zip(y)));
        }
    }
    Some(all)
}

impl Dec {
    /// The term of the object `e`, if it was met.
    #[inline]
    fn met_as(&self, e: &Expr) -> Option<ExprId> {
        self.exprs.get(&e.as_obj().addr()).copied()
    }
}

/// Lean's term for the value `v` that the metavariable `m` got in the question.
pub(super) fn encode_value(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    m: ExprId,
    v: ExprId,
) -> Option<Expr> {
    if chk.ctx.arena.is_made_anew(m) {
        let anew = Of::Anew(v, FxHashMap::default());
        return counted_once(chk, || out(chk, v, Fresh::Named, anew));
    }
    // (The question's own, and only one was met: that's what stands there.)
    if chk.ctx.dec.is_met_twice(v) {
        let opposite = chk.ctx.dec.asked.borrow_mut().opposite(chk, m, v);
        if opposite.is_some() {
            return opposite;
        }
    }
    encode(chk, v)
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

/// The terms that the term `e` is made of, as [`parts_of`] its object.
#[inline(always)]
fn parts_of_term(st: &Local<'_>, e: ExprId) -> [Option<ExprId>; 3] {
    match st.expr(e).shape() {
        Shape::App(f, a) => [Some(f), Some(a), None],
        Shape::Lam(t, b) | Shape::Pi(t, b) => [Some(t), Some(b), None],
        Shape::Let(t, v) => [Some(t), Some(v), Some(st.let_body(e))],
        Shape::MData(_, x) | Shape::Proj(_, x) => [Some(x), None, None],
        _ => [None; 3],
    }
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

impl Out<'_, '_, '_, '_> {
    /// The object for `e`, if it isn't to be made.
    fn object(&self, e: ExprId) -> Option<Expr> {
        let dec = &self.chk.ctx.dec;
        match &self.of {
            Of::Anybody(made) => {
                return dec.before(e, Expr::clone).or_else(|| made.get(&e).cloned());
            }
            Of::Anew(_, made) => {
                let made = made.get(&e).cloned();
                if made.is_some() || self.is_made(e) {
                    return made;
                }
            }
            Of::Question | Of::Made(_) => {}
        }
        dec.asked.borrow_mut().object(self.chk, e)
    }

    /// Whether `e`, a part of a value of [`Of::Anew`], is a new term of `CheckAssignment.check`'s: it makes each application anew
    /// that has a variable or a metavariable, and what holds one. (A variable that the value binds is a loose one here. `check`
    /// leaves a part alone that has only variables bound within what it was given; once the value binds more, nothing tells the
    /// two apart, and both count as made.) Every other term stays as it is. One that takes long to go through counts as made.
    fn is_made(&self, e: ExprId) -> bool {
        let Of::Anew(value, _) = self.of else {
            return false;
        };
        let st = &self.chk.st;
        if e == value && parts_of_term(st, e)[0].is_some() {
            return true;
        }
        let open = |n: &slean_term::ExprNode| {
            n.has_expr_mvar() || n.has_fvar() || n.loose_bvar_range() != 0
        };
        let mut walk: Walk = Walk::new(e);
        let mut looked_at = 0;
        while let Some(x) = walk.next(st, |_, n| open(n)) {
            looked_at += 1;
            if matches!(st.expr_view(x), TExprView::App(..)) || looked_at > PARTS_OF_A_TERM {
                return true;
            }
        }
        false
    }
}

/// A term that no object of Lean's is.
struct NoObject;

impl<'o, 'c: 'o> Carry<Local<'_>, Objects<'o>> for Out<'c, '_, '_, '_> {
    type Stop = NoObject;

    #[inline]
    fn known(&mut self, st: &Local<'_>, g: &mut Objects<'o>, e: ExprId) -> Option<Term<'o>> {
        let Of::Made(own) = &mut self.of else {
            return self.object(e).map(|o| g.term(o));
        };
        let there = own.there();
        let mut o = own.known(&self.chk.ctx.dec, st, there, e);
        if o.is_none() && is_closed(st, e) {
            o = self.object(e);
        }
        if let (None, Of::Made(own)) = (&o, &mut self.of) {
            own.enter(st, there, e);
        }
        o.map(|o| g.term(o))
    }

    fn found(&mut self, _: &Objects<'o>, e: ExprId, x: Term<'o>) -> Result<(), NoObject> {
        let dec = &self.chk.ctx.dec;
        let is_made = self.is_made(e);
        // (What's made anew is this value's alone, also where a variable of the value's own is all that it names: that's a term
        // without a free one. And a trace's may be without metadata that the term has.)
        let of_anybody = !is_made && self.fresh != Fresh::Traced && is_closed(&self.chk.st, e);
        match &mut self.of {
            Of::Question => dec.asked.borrow_mut().keep_made(e, x.0),
            Of::Made(own) => {
                own.leave(e, x.0);
                // (Not a closed one, which can be a part that a place was taken out of: Lean makes that anew wherever it stands.)
                if !of_anybody {
                    dec.asked.borrow_mut().keep_made(e, x.0);
                }
            }
            Of::Anew(_, made) => {
                if is_made {
                    made.insert(e, x.0.clone());
                }
                // (It's what another value has that names this one, unless the question has the term itself.)
                let mut asked = dec.asked.borrow_mut();
                if !is_made || asked.own(self.chk, e, PARTS_OF_A_TERM).is_none() {
                    asked.keep_made(e, x.0);
                }
            }
            Of::Anybody(made) => {
                if !of_anybody {
                    made.insert(e, x.0.clone());
                }
            }
        }
        if of_anybody {
            dec.record_made(e, x.0);
        }
        Ok(())
    }

    fn known_level(&mut self, g: &mut Objects<'o>, l: LevelId) -> Option<&'o Level> {
        self.levels.get(&l).map(|l| g.keep(l.clone()))
    }

    fn found_level(&mut self, l: LevelId, x: &'o Level) {
        use crate::data::vocab::level::get_level_offset;
        let of_two = |x: &Level| {
            let x = get_level_offset(x);
            matches!(x.view(), LevelView::Max { .. } | LevelView::Imax { .. })
        };
        if let LevelView::Max { a0, a1 } | LevelView::Imax { a0, a1 } = x.view()
            && (of_two(a0) || of_two(a1))
        {
            self.levels.insert(l, x.clone());
        }
    }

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
                Fresh::Named if i == slean_meta_arena::synth::WILD_FVAR => {
                    Some(Name::str(Name::anonymous(), LString::new("__wild__")))
                }
                // A binder the engine opened under the name Meta's `mkFreshFVarId` gives it (noted
                // in `fvar_ngen`): a term that outlives it (an assignment `elimMVarDeps` made)
                // names it as Meta's state does.
                _ => synth_shadow::taken_fvar_name(self.chk, i),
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

fn out<'c, 'm>(
    chk: &'c slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    fresh: Fresh,
    of: Of<'c, 'm>,
) -> Option<Expr> {
    let mut out = Out {
        chk,
        fresh,
        of,
        levels: FxHashMap::default(),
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
) -> Option<Expr> {
    if chk.ctx.dec.met_as(asked) == Some(e) {
        return Some(asked.clone());
    }
    let mut out = Out {
        chk,
        fresh: Fresh::Named,
        of: Of::Made(&mut Own::of(asked, once)),
        levels: FxHashMap::default(),
    };
    counted_once(chk, || {
        let mut kept = Kept::default();
        let x = codec::expr(&chk.st, &mut Objects::new(&mut kept), e, &mut out);
        x.ok().map(|x| x.0.clone())
    })
}

/// A term of Lean's that `make` makes for a question's answer. The question was charged for the terms that it made (spec 001 FR5), so
/// as many of these objects don't count.
fn counted_once(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    make: impl FnOnce() -> Option<Expr>,
) -> Option<Expr> {
    use slean_leanobj::abi::{heartbeats, set_heartbeats};
    let before = heartbeats();
    let r = make();
    let objects = heartbeats().saturating_sub(before);
    let counted = chk.ctx.terms_counted.get();
    let again = counted.min(objects);
    if again > 0 {
        chk.ctx.terms_counted.set(counted - again);
        set_heartbeats(before + objects - again);
    }
    r
}

/// Lean's term for `e`: the object that the question's answer has for it ([`Asked`]), else built
/// from its parts (a free variable of the question's by its object, a metavariable by its
/// name). `None`: a variable of the checker's, or metadata the decoder did not keep whole.
pub(super) fn encode(chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>, e: ExprId) -> Option<Expr> {
    counted_once(chk, || out(chk, e, Fresh::Named, Of::Question))
}

/// Lean's term for `e`, to look it up by, among keys that are compared by what they say: the parts can be other questions' objects.
/// (Lean has the term, which counted where it was made.)
pub(super) fn encode_key(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    keys: &mut FxHashMap<ExprId, Expr>,
) -> Option<Expr> {
    let _off = super::OffTheCount::from_here();
    out(chk, e, Fresh::Named, Of::Anybody(keys))
}

/// The same as the question's own object ([`encode`]), for a cache that compares objects.
pub(super) fn encode_own_key(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
) -> Option<Expr> {
    let _off = super::OffTheCount::from_here();
    out(chk, e, Fresh::Named, Of::Question)
}

/// Lean's term for `e`, to print in a trace.
pub(super) fn encode_trace_expr(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    memo: &mut FxHashMap<ExprId, Expr>,
) -> Expr {
    let e = out(chk, e, Fresh::Traced, Of::Anybody(memo));
    e.expect("a trace has an object for everything")
}

/// Lean's universe for `l` (a metavariable by its name).
pub(super) fn encode_level(chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>, l: LevelId) -> Level {
    let mut kept = Kept::default();
    let mut objects = Objects::new(&mut kept);
    let mut out = Out {
        chk,
        fresh: Fresh::Named,
        of: Of::Question,
        levels: FxHashMap::default(),
    };
    let Ok(l) = codec::level(&chk.st, &mut objects, l, &mut out) else {
        unreachable!("a level has nothing that Lean's lack")
    };
    l.clone()
}
