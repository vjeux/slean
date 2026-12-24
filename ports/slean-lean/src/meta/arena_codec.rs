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
    /// The variable that Meta's `mkFreshFVarId` makes for the binder that the engine opened, if it opened one.
    Named,
    /// None: a term with one is not for Lean's caches. But the variable that stands for any (`synth::WILD_FVAR`).
    None,
    /// One with a name of the trace's own; and a place or metadata that has no object is left as it is, or out.
    Traced,
}

/// The arena's terms as Lean's.
struct Out<'c, 'm, 'a> {
    chk: &'c slean_meta_arena::Checker<'a, MetaCtx<'a>>,
    /// The objects made so far.
    memo: &'m mut FxHashMap<ExprId, Expr>,
    fresh: Fresh,
}

impl Out<'_, '_, '_> {
    /// The object made for `e` before.
    fn made(&self, e: ExprId) -> Option<Expr> {
        if let Some(x) = self.memo.get(&e) {
            return Some(x.clone());
        }
        if !is_closed(&self.chk.st, e) {
            return None;
        }
        self.chk.ctx.imported.borrow().encoded.get(&e).cloned()
    }
}

/// A term that no object of Lean's is.
struct NoObject;

impl<'o, 'c: 'o> Carry<Local<'_>, Objects<'o>> for Out<'c, '_, '_> {
    type Stop = NoObject;

    /// The object that `e` was decoded from ([`Dec::original`]), else one made before.
    #[inline]
    fn known(&mut self, _: &Local<'_>, g: &mut Objects<'o>, e: ExprId) -> Option<Term<'o>> {
        match self.chk.ctx.dec.original(e) {
            Some(o) => Some(Term(o)),
            None => self.made(e).map(|o| g.term(o)),
        }
    }

    fn found(&mut self, _: &Objects<'o>, e: ExprId, x: Term<'o>) -> Result<(), NoObject> {
        self.memo.insert(e, x.0.clone());
        // (a trace's may be without metadata that the term has)
        if self.fresh != Fresh::Traced && is_closed(&self.chk.st, e) {
            let mut imported = self.chk.ctx.imported.borrow_mut();
            imported.encoded.insert(e, x.0.clone());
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
        st: &Local<'_>,
        g: &mut Objects<'o>,
        _: ExprId,
        FVarId(i): FVarId,
    ) -> Result<ViewOf<Objects<'o>>, NoObject> {
        use slean_meta_arena::ArenaCtx as _;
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
                    let idx = ctx.mctx().fvar_ngen.get(&i)?;
                    let prefix = ctx.name_obj(st, ctx.arena.ngen.prefix);
                    Some(Name::num(prefix, idx.into()))
                }),
                Fresh::None => (i == slean_meta_arena::synth::WILD_FVAR)
                    .then(|| Name::str(Name::anonymous(), LString::new("__wild__"))),
                Fresh::Traced => None,
            }
        };
        let traced = || (self.fresh == Fresh::Traced).then(|| synth_shadow::trace_fvar_name(i));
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
    let mut out = Out { chk, memo, fresh };
    // (most of the time it's there: nothing is set up for it)
    let known = chk.ctx.dec.original(e).cloned();
    known.or_else(|| out.made(e)).or_else(|| {
        let mut kept = Kept::default();
        let x = codec::new_expr(&chk.st, &mut Objects::new(&mut kept), e, &mut out);
        x.ok().map(|x| x.0.clone())
    })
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

/// Lean's term for `e`, for a cache of Lean's: `None` where one of the checker's own variables is in it.
pub(super) fn encode_for_cache(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    memo: &mut FxHashMap<ExprId, Expr>,
) -> Option<Expr> {
    out(chk, e, memo, Fresh::None)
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
    };
    let Ok(l) = codec::level(&chk.st, &mut objects, l, &mut out) else {
        unreachable!("a level has nothing that Lean's lack")
    };
    l.clone()
}
