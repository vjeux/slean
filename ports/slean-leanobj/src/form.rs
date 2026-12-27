//! Lean's own terms as a [`Form`] (spec 027 FR66): the object side of an algorithm written once for both of
//! slean's forms of a term.

use crate::instantiate::{apply_beta, instantiate_core};
use crate::loose_bvars::lift_loose_bvars;
use crate::obj::{Expr, ExprExt, ExprKind, Level, LevelExt};
use lean_obj::{LString, LeanLazyWith, Nat, Obj, Value};
use lean_types::init::prelude::{Name, NameApi as _, NameView as LName};
use lean_types::lean::data::kv_map::KVMap;
use lean_types::lean::expr::{
    BinderInfo as LBinderInfo, ExprApi as _, ExprView as LExpr, FVarId, FVarIdApi as _, Literal,
    LiteralApi as _, LiteralView, MVarId, MVarIdApi as _,
};
use lean_types::lean::level::{
    LevelApi as _, LevelMVarId, LevelMVarIdApi as _, LevelView as LLevel,
};
use lean_types::{List, ListApi as _, expr_data::ExprDataApi as _};
use slean_base::names::NameLit;
use slean_base::sync::{OnceLock, RwLock};
use slean_term::form::instantiate::Instantiate;
use slean_term::form::{Form, LevelView, NameView, View, ViewOf};
use slean_term::{BinderInfo, Natural};
use std::cell::OnceCell;
use std::cmp::Ordering;
use std::hash::{Hash, Hasher};

/// The objects that an algorithm made, or was given, and that nobody else may hold: its terms are
/// references to them. They go when it is done. (Most algorithms make few.)
#[derive(Default)]
pub struct Kept {
    first: [OnceCell<Obj>; 3],
    next: Next,
}

type Next = OnceCell<Box<Chunk>>;

#[derive(Default)]
struct Chunk {
    objs: [OnceCell<Obj>; 15],
    next: Next,
}

impl Drop for Kept {
    /// (One chunk after the other: dropped as they are, each inside the one before, a million objects
    /// would need a deep stack.)
    fn drop(&mut self) {
        let mut next = self.next.take();
        while let Some(mut c) = next {
            next = c.next.take();
        }
    }
}

/// One of Lean's terms: equal to another where both are the same object.
#[derive(Clone, Copy, Debug)]
pub struct Term<'a>(pub &'a Expr);

impl PartialEq for Term<'_> {
    #[inline(always)]
    fn eq(&self, other: &Self) -> bool {
        self.0.ptr_eq(other.0)
    }
}

impl Eq for Term<'_> {}

impl Hash for Term<'_> {
    #[inline(always)]
    fn hash<H: Hasher>(&self, h: &mut H) {
        self.0.obj().addr().hash(h);
    }
}

/// A term as Lean's `ExprStructEq`: equal to another where they're the same, binders' names included.
#[derive(Clone, Copy, Debug)]
pub struct StructEq<'a>(Term<'a>);

impl PartialEq for StructEq<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0 || crate::expr_eq::expr_equal(self.0.0, other.0.0)
    }
}

impl Eq for StructEq<'_> {}

impl Hash for StructEq<'_> {
    fn hash<H: Hasher>(&self, h: &mut H) {
        h.write_u32(ExprExt::hash(self.0.0));
    }
}

impl crate::instantiate::SubstEntry for Term<'_> {
    fn expr(&self) -> &Expr {
        self.0
    }
}

/// Lean's terms. It keeps what an algorithm makes, in a [`Kept`] of its own.
pub struct Objects<'a> {
    /// Where the next objects go.
    free: std::slice::Iter<'a, OnceCell<Obj>>,
    /// Where the chunk after those goes.
    next: &'a Next,
}

impl<'a> Objects<'a> {
    /// Terms that last as long as `kept`, which holds nothing yet.
    pub fn new(kept: &'a mut Kept) -> Objects<'a> {
        *kept = Kept::default();
        Objects {
            free: kept.first.iter(),
            next: &kept.next,
        }
    }

    /// `v`, kept.
    #[inline]
    pub fn keep<T: Value>(&mut self, v: T) -> &'a T {
        let at = self.free.next().unwrap_or_else(|| {
            let chunk = self.next.get_or_init(Box::default);
            (self.free, self.next) = (chunk.objs.iter(), &chunk.next);
            self.free.next().expect("a new chunk is empty")
        });
        T::cast_ref(at.get_or_init(|| v.into_obj()))
    }

    /// The name `n`, kept, as [`Objects::term`] does.
    pub fn name(&mut self, n: Name) -> &'a Name {
        self.keep(n)
    }

    /// The term `e`, kept: a result of code that isn't written over [`Form`].
    pub fn term(&mut self, e: Expr) -> Term<'a> {
        Term(self.keep(e))
    }

    /// The level `l`, kept, as [`Objects::term`]'s.
    pub fn level(&mut self, l: Level) -> &'a Level {
        self.keep(l)
    }
}

impl<'a> Instantiate for Objects<'a> {
    type Structural = StructEq<'a>;

    fn structural(&mut self, e: Term<'a>) -> StructEq<'a> {
        StructEq(e)
    }

    fn instantiate_rev(&mut self, e: Term<'a>, xs: &[Term<'a>]) -> Term<'a> {
        if !self.has_loose_bvars(e) {
            return e;
        }
        self.term(instantiate_core(e.0, xs, true))
    }

    fn lift_loose_bvars(&mut self, e: Term<'a>, d: u32) -> Term<'a> {
        self.term(lift_loose_bvars(e.0, 0, d))
    }

    fn beta(&mut self, f: Term<'a>, args: &[Term<'a>]) -> Term<'a> {
        let rev: smallvec::SmallVec<[Expr; 8]> = args.iter().rev().map(|a| a.0.clone()).collect();
        self.term(apply_beta(f.0.clone(), &rev, false, false))
    }

    fn lower_index(&mut self, i: &'a Nat, n: u32) -> &'a Nat {
        self.keep(Nat::sub(i, &Nat::from_u64(n.into())))
    }

    /// (The terms are Lean's, which counted as they were made.)
    fn allocated(&mut self, _terms: u64, beside: u64) {
        lean_obj::charge(beside);
    }
}

/// `Name.cmp a b`
pub fn name_cmp(a: &Name, b: &Name) -> Ordering {
    slean_term::form::name_cmp(&Objects::new(&mut Kept::default()), a, b)
}

/// `Level.ctorToNat l`
pub fn level_ctor(l: &Level) -> u8 {
    slean_term::form::level_ctor(Objects::new(&mut Kept::default()).level_view(l))
}

/// `Level.normLtAux l₁ k₁ l₂ k₂`, where `offset_lt n₁ n₂` is `k₁ + n₁ < k₂ + n₂`.
pub fn level_norm_lt_aux(l1: &Level, l2: &Level, offset_lt: impl Fn(u64, u64) -> bool) -> bool {
    slean_term::form::level_norm_lt_aux(&Objects::new(&mut Kept::default()), l1, l2, offset_lt)
}

/// `Literal.lt a b`
pub fn literal_lt(a: &Literal, b: &Literal) -> bool {
    slean_term::form::literal_lt(&Objects::new(&mut Kept::default()), literal(a), literal(b))
}

/// The node of a term that is the literal `l`.
fn literal<'a>(l: &'a Literal) -> ViewOf<Objects<'a>> {
    match l.view() {
        LiteralView::NatVal { val } => View::Nat(val),
        LiteralView::StrVal { val } => View::Str(val),
    }
}

/// What's made once for the process of each `K` in the code, a name for one.
pub type Once<K, T> =
    OnceLock<RwLock<slean_base::hash::table::FxHashMap<K, &'static LeanLazyWith<K, T>>>>;

/// What `make` makes of `key`.
pub fn once<K: Copy + Eq + Hash, T: Value>(
    known: &'static Once<K, T>,
    key: K,
    make: fn(K) -> T,
) -> &'static T {
    let known = known.get_or_init(Default::default);
    let found = known.read().expect("no panic").get(&key).copied();
    let new = || {
        *known
            .write()
            .expect("no panic")
            .entry(key)
            .or_insert_with(|| Box::leak(Box::new(LeanLazyWith::new(make, key))))
    };
    found.unwrap_or_else(new).get()
}

/// The name `name`.
fn known_name(name: NameLit) -> &'static Name {
    static NAMES: Once<NameLit, Name> = OnceLock::new();
    once(&NAMES, name, lean_types::names::of)
}

/// The constant `name`, without levels, as Lean's compiled code has it: a closed term, made once.
fn known_const(name: NameLit) -> &'static Expr {
    static CONSTS: Once<NameLit, Expr> = OnceLock::new();
    once(&CONSTS, name, |name| {
        Expr::r#const(known_name(name).clone(), List::nil())
    })
}

/// A binder's info as Lean has it.
pub fn binder_info_obj(b: BinderInfo) -> LBinderInfo {
    match b {
        BinderInfo::Default => LBinderInfo::Default,
        BinderInfo::Implicit => LBinderInfo::Implicit,
        BinderInfo::StrictImplicit => LBinderInfo::StrictImplicit,
        BinderInfo::InstImplicit => LBinderInfo::InstImplicit,
    }
}

/// Lean's info of a binder as a store has it.
pub fn binder_info(b: LBinderInfo) -> BinderInfo {
    match b {
        LBinderInfo::Default => BinderInfo::Default,
        LBinderInfo::Implicit => BinderInfo::Implicit,
        LBinderInfo::StrictImplicit => BinderInfo::StrictImplicit,
        LBinderInfo::InstImplicit => BinderInfo::InstImplicit,
    }
}

impl<'a> Form for Objects<'a> {
    type Expr = Term<'a>;
    type Level = &'a Level;
    type Levels = &'a List<Level>;
    type Name = &'a Name;
    type FVar = &'a Name;
    type Index = &'a Nat;
    type Nat = &'a Nat;
    type NameNumber = &'a Nat;
    type Str = &'a LString;
    type MData = &'a KVMap;

    #[inline(always)]
    fn app(&self, e: Term<'a>) -> Option<(Term<'a>, Term<'a>)> {
        let app = ExprExt::kind(e.0) == ExprKind::App;
        app.then(|| (Term(e.0.app_fn()), Term(e.0.app_arg())))
    }

    /// (Inlined, so that what matches on it goes by the object's tag.)
    #[inline(always)]
    fn view(&self, e: Term<'a>) -> ViewOf<Self> {
        let e: &'a Expr = e.0;
        match e.view() {
            LExpr::Bvar { de_bruijn_index } => View::BVar(de_bruijn_index),
            LExpr::Fvar { fvar_id } => View::FVar(fvar_id.name()),
            LExpr::Mvar { mvar_id } => View::MVar(mvar_id.name()),
            LExpr::Sort { u } => View::Sort(u),
            LExpr::Const { decl_name, us } => View::Const(decl_name, us),
            LExpr::App { r#fn, arg } => View::App(Term(r#fn), Term(arg)),
            LExpr::Lam {
                binder_name: n,
                binder_type: t,
                body: b,
                binder_info: bi,
            } => View::Lam(n, Term(t), Term(b), binder_info(bi)),
            LExpr::ForallE {
                binder_name: n,
                binder_type: t,
                body: b,
                binder_info: bi,
            } => View::Pi(n, Term(t), Term(b), binder_info(bi)),
            LExpr::LetE {
                decl_name: n,
                r#type: t,
                value: v,
                body: b,
                nondep,
            } => View::Let(n, Term(t), Term(v), Term(b), nondep),
            LExpr::Lit { a0 } => literal(a0),
            LExpr::Mdata { data_0, expr } => View::MData(data_0, Term(expr)),
            LExpr::Proj {
                type_name,
                idx,
                r#struct,
            } => View::Proj(type_name, idx, Term(r#struct)),
        }
    }

    #[inline(always)]
    fn level_view(&self, l: &'a Level) -> LevelView<&'a Level, &'a Name> {
        match l.view() {
            LLevel::Zero => LevelView::Zero,
            LLevel::Succ { a0 } => LevelView::Succ(a0),
            LLevel::Max { a0, a1 } => LevelView::Max(a0, a1),
            LLevel::Imax { a0, a1 } => LevelView::IMax(a0, a1),
            LLevel::Param { a0 } => LevelView::Param(a0),
            LLevel::Mvar { a0 } => LevelView::MVar(a0.name()),
        }
    }

    fn name_view(&self, n: &'a Name) -> NameView<&'a Name, &'a LString, &'a Nat> {
        match n.view() {
            LName::Anonymous => NameView::Anonymous,
            LName::Str { pre, str } => NameView::Str(pre, str),
            LName::Num { pre, i } => NameView::Num(pre, i),
        }
    }

    fn cmp_name_number(&self, a: &'a Nat, b: &'a Nat) -> Ordering {
        a.cmp(b)
    }

    fn levels(&self, ls: &'a List<Level>) -> impl Iterator<Item = &'a Level> {
        ls.iter()
    }

    fn bytes(&self, s: &'a LString) -> &[u8] {
        s.as_bytes()
    }

    fn cmp_nat(&self, a: &'a Nat, b: &'a Nat) -> Ordering {
        a.cmp(b)
    }

    fn small_nat(&self, n: &'a Nat) -> Option<u64> {
        n.to_u64()
    }

    fn natural(&self, n: &'a Nat) -> Natural {
        n.into()
    }

    fn small_index(&self, i: &'a Nat) -> Option<u32> {
        i.to_u64()?.try_into().ok()
    }

    #[inline(always)]
    fn loose_bvar_range(&self, e: Term<'a>) -> u32 {
        ExprExt::loose_bvar_range(e.0)
    }

    #[inline(always)]
    fn has_fvar(&self, e: Term<'a>) -> bool {
        ExprExt::has_fvar(e.0)
    }

    #[inline(always)]
    fn has_expr_mvar(&self, e: Term<'a>) -> bool {
        ExprExt::has_expr_mvar(e.0)
    }

    #[inline(always)]
    fn depth_at_most(&self, e: Term<'a>, d: u32) -> bool {
        u32::from(e.0.approx_depth()) <= d
    }

    #[inline(always)]
    fn has_level_mvar(&self, e: Term<'a>) -> bool {
        e.0.has_level_mvar()
    }

    #[inline(always)]
    fn has_level_param(&self, e: Term<'a>) -> bool {
        e.0.has_level_param()
    }

    #[inline(always)]
    fn has_mvar(&self, e: Term<'a>) -> bool {
        ExprExt::has_mvar(e.0)
    }

    #[inline(always)]
    fn level_has_mvar(&self, l: &'a Level) -> bool {
        LevelExt::has_mvar(l)
    }

    /// (Inlined, as [`Form::view`] is: who calls it knows the kind of the node.)
    #[inline(always)]
    fn mk(&mut self, v: ViewOf<Self>) -> Term<'a> {
        let e = match v {
            View::BVar(i) => Expr::bvar(i.clone()),
            View::FVar(x) => Expr::fvar(FVarId::mk(x.clone())),
            View::MVar(m) => Expr::mvar(MVarId::mk(m.clone())),
            View::Sort(l) => Expr::sort(l.clone()),
            View::Const(n, ls) => Expr::r#const(n.clone(), ls.clone()),
            View::App(f, a) => Expr::app(f.0.clone(), a.0.clone()),
            View::Lam(n, t, b, bi) => {
                Expr::lam(n.clone(), t.0.clone(), b.0.clone(), binder_info_obj(bi))
            }
            View::Pi(n, t, b, bi) => {
                Expr::forall_e(n.clone(), t.0.clone(), b.0.clone(), binder_info_obj(bi))
            }
            View::Let(n, t, v, b, nondep) => {
                Expr::let_e(n.clone(), t.0.clone(), v.0.clone(), b.0.clone(), nondep)
            }
            View::Nat(n) => Expr::lit(Literal::nat_val(n.clone())),
            View::Str(s) => Expr::lit(Literal::str_val(s.clone())),
            View::MData(m, x) => Expr::mdata(m.clone(), x.0.clone()),
            View::Proj(s, i, x) => Expr::proj(s.clone(), i.clone(), x.0.clone()),
        };
        self.term(e)
    }

    #[inline(always)]
    fn mk_level(&mut self, v: LevelView<&'a Level, &'a Name>) -> &'a Level {
        let l = match v {
            LevelView::Zero => Level::zero(),
            LevelView::Succ(l) => Level::succ(l.clone()),
            LevelView::Max(a, b) => Level::max(a.clone(), b.clone()),
            LevelView::IMax(a, b) => Level::imax(a.clone(), b.clone()),
            LevelView::Param(n) => Level::param(n.clone()),
            LevelView::MVar(n) => Level::mvar(LevelMVarId::mk(n.clone())),
        };
        self.keep(l)
    }

    fn mk_levels(&mut self, ls: &[&'a Level]) -> &'a List<Level> {
        self.keep(List::from_vec(ls.iter().map(|&l| l.clone()).collect()))
    }

    fn mk_name(&mut self, v: NameView<&'a Name, &'a LString, &'a Nat>) -> &'a Name {
        self.keep(match v {
            NameView::Anonymous => Name::anonymous(),
            NameView::Str(p, s) => Name::str(p.clone(), s.clone()),
            NameView::Num(p, i) => Name::num(p.clone(), i.clone()),
        })
    }

    fn mk_name_number(&mut self, n: &Natural) -> &'a Nat {
        self.keep(Nat::from_limbs(n.limbs()))
    }

    fn mk_index(&mut self, i: u32) -> &'a Nat {
        self.keep(Nat::from_u64(i.into()))
    }

    fn mk_nat(&mut self, n: u64) -> &'a Nat {
        self.keep(Nat::from_u64(n))
    }

    fn mk_str(&mut self, s: &str) -> &'a LString {
        self.keep(LString::new(s))
    }

    fn known(&mut self, name: NameLit) -> &'a Name {
        known_name(name)
    }

    fn known_const(&mut self, name: NameLit) -> Term<'a> {
        Term(known_const(name))
    }
}
