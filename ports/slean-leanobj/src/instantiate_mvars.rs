//! `instantiateMVars` on Lean's own terms (`slean_term::form::instantiate_mvars`): the metavariable context as
//! C++ reads and writes it (Lean v4.37.0's `src/library/instantiate_mvars.cpp`), and the C entry points'
//! functions.

use crate::form::{Kept, Objects, Term};
use crate::instantiate::apply_beta;
use crate::obj::*;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::List;
use lean_types::init::prelude::{Name, NameApi};
use slean_base::hash::table::FxHashMap;
use slean_base::names::NameLit;
use slean_term::form::instantiate_mvars::{
    Assignments, Delayed, Pass, first, instantiate_level, second,
};
use slean_term::form::{Form, View};
use smallvec::SmallVec;
use std::cell::RefCell;

lean_obj::import! {
    // `src/Lean/MetavarContext.lean` exports; arguments owned.
    fn lean_get_lmvar_assignment(mctx: ObjRef, mid: ObjRef) -> ObjRef = "lean_get_lmvar_assignment";
    fn lean_assign_lmvar(mctx: ObjRef, mid: ObjRef, val: Level) -> ObjRef = "lean_assign_lmvar";
    fn lean_get_mvar_assignment(mctx: ObjRef, mid: ObjRef) -> ObjRef = "lean_get_mvar_assignment";
    fn lean_get_delayed_mvar_assignment(mctx: ObjRef, mid: ObjRef) -> ObjRef = "lean_get_delayed_mvar_assignment";
    fn lean_delayed_mvar_assignment_fvars(d: ObjRef) -> ObjRef = "lean_delayed_mvar_assignment_fvars";
    fn lean_delayed_mvar_assignment_mvar_id_pending(d: ObjRef) -> ObjRef = "lean_delayed_mvar_assignment_mvar_id_pending";
    fn lean_assign_mvar(mctx: ObjRef, mid: ObjRef, val: Expr) -> ObjRef = "lean_assign_mvar";
}

/// Lean's terms, with a `MetavarContext`.
struct Context<'a> {
    terms: Objects<'a>,
    mctx: ObjRef,
    /// What the first pass made of the terms that others can name too, and of such levels, by address.
    made: FxHashMap<Term<'a>, Term<'a>>,
    made_levels: FxHashMap<usize, Option<&'a Level>>,
    /// The values that others took the place of.
    replaced: Vec<Term<'a>>,
}

slean_term::forward_form! {
    impl['a] for Context<'a> => terms: Objects<'a>;

    fn known(&mut self, name: NameLit) -> &'a Name {
        self.terms.known(name)
    }
}

impl<'a> Context<'a> {
    fn new(kept: &'a mut Kept, mctx: ObjRef) -> Self {
        Context {
            terms: Objects::new(kept),
            mctx,
            made: FxHashMap::default(),
            made_levels: FxHashMap::default(),
            replaced: Vec::new(),
        }
    }

    /// The context changed by `f`, which gets the only reference to it: Lean changes it in place.
    fn change(&mut self, f: impl FnOnce(ObjRef) -> ObjRef) {
        self.mctx = f(std::mem::replace(&mut self.mctx, ObjRef::boxed(0)));
    }
}

/// The value of an `Option`.
fn some(o: &ObjRef) -> Option<ObjRef> {
    (!o.is_scalar()).then(|| o.field(0).clone())
}

impl<'a> Assignments for Context<'a> {
    type MVar = &'a Name;

    fn mvar(&self, e: Term<'a>) -> &'a Name {
        match self.view(e) {
            View::MVar(m) => m,
            _ => unreachable!("a metavariable"),
        }
    }

    fn value(&mut self, m: &'a Name) -> Option<Term<'a>> {
        let v = lean_get_mvar_assignment(self.mctx.clone(), m.obj().clone());
        some(&v).map(|v| self.terms.term(Expr::from_obj(v)))
    }

    fn save(&mut self, m: &'a Name, was: Term<'a>, v: Term<'a>) {
        self.replaced.push(was);
        self.change(|c| lean_assign_mvar(c, m.obj().clone(), v.0.clone()));
    }

    fn delayed(&mut self, m: &'a Name) -> Option<Delayed<Self>> {
        let d = some(&lean_get_delayed_mvar_assignment(
            self.mctx.clone(),
            m.obj().clone(),
        ))?;
        let vars = LArray::<Expr>::from_obj(lean_delayed_mvar_assignment_fvars(d.clone()));
        let pending = Name::from_obj(lean_delayed_mvar_assignment_mvar_id_pending(d));
        let (vars, pending) = (self.terms.keep(vars), self.terms.keep(pending));
        let mut of = SmallVec::new();
        for x in vars.iter() {
            of.push(match self.view(Term(x)) {
                View::FVar(x) => x,
                // (Only a program's own `assignDelayedMVar` can name anything else: no variable's name.)
                _ => self.terms.keep(<Name as NameApi>::anonymous()),
            });
        }
        Some(Delayed { vars: of, pending })
    }

    fn pending(&mut self, m: &'a Name) -> Option<&'a Name> {
        let d = lean_get_delayed_mvar_assignment(self.mctx.clone(), m.obj().clone());
        let pending = lean_delayed_mvar_assignment_mvar_id_pending(some(&d)?);
        Some(self.terms.keep(Name::from_obj(pending)))
    }

    fn level_value(&mut self, l: &'a Level) -> Option<&'a Level> {
        let v = lean_get_lmvar_assignment(self.mctx.clone(), l.id().clone());
        some(&v).map(|v| self.terms.keep(Level::from_obj(v)))
    }

    fn save_level(&mut self, l: &'a Level, v: &'a Level) {
        self.change(|c| lean_assign_lmvar(c, l.id().clone(), v.clone()));
    }

    fn beta_rev(&mut self, f: Term<'a>, args: &[Term<'a>]) -> Term<'a> {
        let args: Vec<Expr> = args.iter().map(|a| a.0.clone()).collect();
        self.terms.term(apply_beta(f.0.clone(), &args, false, true))
    }

    fn raise(&mut self, i: &'a Nat, n: u32) -> &'a Nat {
        self.terms.keep(Nat::add(i, &Nat::from_u64(n.into())))
    }

    /// (What follows the last one that changed stays the same list.)
    fn map_levels(
        &mut self,
        ls: &'a List<Level>,
        of: fn(&mut Self, &'a Level) -> Option<&'a Level>,
    ) -> Option<&'a List<Level>> {
        let mut cells: SmallVec<[&'a ObjRef; 8]> = SmallVec::new();
        let mut at = ls.obj();
        while !at.is_scalar() {
            cells.push(at);
            at = at.field(1);
        }
        let mut new: Option<ObjRef> = None;
        for cell in cells.into_iter().rev() {
            let l = Level::of(cell.field(0));
            let r = of(self, l);
            if r.is_some() || new.is_some() {
                let rest = new.unwrap_or_else(|| cell.field(1).clone());
                let l = r.unwrap_or(l).obj().clone();
                new = Some(Obj::new_ctor(1, [l, rest], 0).finish());
            }
        }
        Some(self.terms.keep(List::from_obj(new?)))
    }

    fn shared(&self, e: Term<'a>) -> bool {
        e.0.is_shared()
    }

    fn made(&mut self, pass: Pass, e: Term<'a>) -> Option<(Term<'a>, bool)> {
        if pass != Pass::First || e.0.kind() == ExprKind::MVar {
            return None;
        }
        // (whether there is something for the second pass is known from the first time)
        self.made.get(&e).map(|&r| (r, false))
    }

    fn note(&mut self, pass: Pass, e: Term<'a>, r: Term<'a>, _: bool) -> bool {
        // (C++ keeps nothing for a metavariable: it asks for its value each time, which allocates)
        if pass == Pass::First && e.0.kind() != ExprKind::MVar {
            self.made.insert(e, r);
        }
        pass == Pass::First
    }

    fn made_level(&mut self, l: &'a Level) -> Option<Option<&'a Level>> {
        if !l.obj().is_shared() {
            return None;
        }
        self.made_levels.get(&l.obj().addr()).copied()
    }

    fn note_level(&mut self, l: &'a Level, r: Option<&'a Level>) {
        if l.obj().is_shared() {
            self.made_levels.insert(l.obj().addr(), r);
        }
    }
}

/// `(mctx, value)`, C++ `alloc_cnstr(0, 2, 0)`.
fn mk_pair(a: ObjRef, b: ObjRef) -> ObjRef {
    Obj::new_ctor(0, [a, b], 0).finish()
}

/// A recorded run of [`run_instantiate_all`] that left the metavariable context as it was: the
/// level and delayed assignment maps it ran under, its result and the heartbeats it counted.
type Recorded = Option<(ObjRef, ObjRef, Expr, u64)>;

thread_local! {
    /// [`run_instantiate_all`]'s runs, by the identities of the expression assignment map and of
    /// the expression.
    static INSTANTIATED: RefCell<
        slean_rt::containers::id_memo::IdMemo<std::rc::Rc<RefCell<Recorded>>>,
    > = const { RefCell::new(slean_rt::containers::id_memo::IdMemo::new()) };
}

/// `instantiateExprMVars`'s kernel (`lean_instantiate_expr_mvars`, C++ `run_instantiate_all`):
/// `(mctx, e)` with the assigned metavariables of `e` instantiated.
///
/// Elaboration instantiates the same expression under the same assignments again and again:
/// `isExprDefEqAuxImpl` instantiates both sides before its cache lookup (Lean's own TODO asks
/// whether that is a bottleneck), simp's `theoremTelescope` its lemma's type, and failed
/// unifications restore the same assignments. What a run computes depends only on the
/// expression and the three assignment maps (expression, level, delayed), never on the
/// declarations, counters or depths, all of them immutable objects while referenced. A run
/// that left the context unchanged (no normalized assignment written back) is recorded by the
/// identities of the expression assignment map and the expression (lean_containers' IdMemo, which
/// holds both: spec 010 FR24, spec 003 FR17), with the level and delayed maps (held too) and its
/// result. The same expression under the same three maps gets that result back, with the current
/// context unchanged, and the heartbeats the run counted (spec 001 FR5).
pub fn run_instantiate_all(m: ObjRef, e: Expr) -> ObjRef {
    use lean_types::lean::metavar_context::{MetavarContext, MetavarContextApi as _};
    // Shallow expressions are cheaper to instantiate again than to look up.
    if slean_base::term_data::expr_depth(ExprNode::of(&e).data) < MEMO_MIN_DEPTH {
        return run_instantiate_all_uncached(m, e);
    }
    let mc = <MetavarContext as Value>::cast_ref(&m);
    let (la, da) = (
        mc.l_assignment().as_obj().clone(),
        mc.d_assignment().as_obj().clone(),
    );
    let rec = slean_rt::containers::id_memo::id_memoized(
        &INSTANTIATED,
        mc.e_assignment().as_obj(),
        e.obj(),
        || std::rc::Rc::new(RefCell::new(None)),
    );
    if let Some((l, d, r, cost)) = rec.borrow().as_ref()
        && l.ptr_eq(&la)
        && d.ptr_eq(&da)
    {
        crate::abi::add_heartbeats(*cost);
        return mk_pair(m, r.clone().into_obj());
    }
    let h0 = crate::abi::heartbeats();
    let m_in = m.clone();
    let out = run_instantiate_all_uncached(m, e);
    if out.field(0).ptr_eq(&m_in) {
        let cost = crate::abi::heartbeats().saturating_sub(h0);
        *rec.borrow_mut() = Some((la, da, Expr::cast_ref(out.field(1)).clone(), cost));
    }
    out
}

/// The `approxDepth` from which [`run_instantiate_all`] memoizes.
const MEMO_MIN_DEPTH: u64 = 8;

/// [`run_instantiate_all`] without the memo.
fn run_instantiate_all_uncached(m: ObjRef, e: Expr) -> ObjRef {
    let mut kept = Kept::default();
    let mut c = Context::new(&mut kept, m);
    let (r, more) = first(&mut c, Term(&e));
    let (mut m, mut r) = (c.mctx, r.0.clone());
    if more {
        // C++ holds on to these until the second pass is done, which so takes their parts for shared; the first
        // pass's other terms go.
        let held = c.made.values().chain(&c.replaced);
        let _held: Vec<Expr> = held.map(|t| t.0.clone()).collect();
        drop(e);
        let first = r;
        let mut c = Context::new(&mut kept, m);
        r = second(&mut c, Term(&first)).0.clone();
        m = c.mctx;
    }
    mk_pair(m, r.into_obj())
}

/// `instantiateLevelMVars`'s kernel (`lean_instantiate_level_mvars`): `(mctx, l)` with the
/// assigned level metavariables of `l` instantiated.
pub fn run_instantiate_level(m: ObjRef, l: Level) -> ObjRef {
    let mut kept = Kept::default();
    let mut c = Context::new(&mut kept, m);
    let r = instantiate_level(&mut c, &l).clone();
    mk_pair(c.mctx, r.into_obj())
}
