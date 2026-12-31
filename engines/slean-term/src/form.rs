//! One source for an algorithm over Lean's terms (spec 027 FR66). slean holds terms in two forms: Lean's own
//! objects, on which Lean's code and the ports work, and ids in a store ([`crate::Terms`]), on which the
//! engines do. An algorithm written over [`Form`] takes terms of either apart and puts them together; what
//! it asks `Meta` on the way is a second trait over this one (`slean_meta_arena::form::MetaForm`).
//!
//! - A form hands out small `Copy` values: ids, or references to objects it keeps as long as the algorithm
//!   runs. Taking a term apart moves no reference count.
//! - [`View`] is the one node type, its parts of the form's own types.
//! - A form never makes the other's terms of its own: one codec does that.

pub mod instantiate;
pub mod instantiate_mvars;
pub mod linear;

use crate::{
    BinderInfo, ExprId, FVarId, LevelId, LevelsId, MDataId, NameId, NatValue, Natural, StrId,
    TermsMut,
};
use slean_base::names::NameLit;
use smallvec::SmallVec;
use std::cmp::Ordering;
use std::convert::Infallible;
use std::fmt::Debug;
use std::hash::Hash;

/// What stands for a part of a term.
pub trait Handle: Copy + Eq + Hash + Debug {}

impl<T: Copy + Eq + Hash + Debug> Handle for T {}

/// Terms that are read node by node, by whoever carries them into a form (`slean_kernel_lean::codec`): a form's own, or the
/// rows of a file, of which nobody makes another. Its types are what [`Form`]'s are by the same names.
#[allow(missing_docs)]
pub trait Nodes {
    type Expr: Copy;
    type Level: Copy;
    type Levels: Copy;
    type Name: Copy;
    type FVar: Copy;
    type Index: Copy;
    type Nat: Copy;
    type Str: Copy;
    type MData: Copy;
    /// Why a node can't be read; `Infallible` where each can be.
    type Unread;

    /// The node `e`.
    fn node(&self, e: Self::Expr) -> Result<NodeOf<Self>, Self::Unread>;
    /// The node `l`.
    #[allow(clippy::type_complexity)]
    fn level_node(
        &self,
        l: Self::Level,
    ) -> Result<LevelView<Self::Level, Self::Name>, Self::Unread>;
    /// The levels `ls`, in order.
    fn levels_of(
        &self,
        ls: Self::Levels,
    ) -> impl Iterator<Item = Result<Self::Level, Self::Unread>>;
}

/// The nodes of `N`'s terms.
pub type NodeOf<N> = View<
    <N as Nodes>::Expr,
    <N as Nodes>::Level,
    <N as Nodes>::Levels,
    <N as Nodes>::Name,
    <N as Nodes>::FVar,
    <N as Nodes>::Index,
    <N as Nodes>::Nat,
    <N as Nodes>::Str,
    <N as Nodes>::MData,
>;

impl<F: Form> Nodes for F {
    type Expr = F::Expr;
    type Level = F::Level;
    type Levels = F::Levels;
    type Name = F::Name;
    type FVar = F::FVar;
    type Index = F::Index;
    type Nat = F::Nat;
    type Str = F::Str;
    type MData = F::MData;
    type Unread = Infallible;

    #[inline(always)]
    fn node(&self, e: F::Expr) -> Result<ViewOf<F>, Infallible> {
        Ok(self.view(e))
    }

    #[inline(always)]
    fn level_node(&self, l: F::Level) -> Result<LevelView<F::Level, F::Name>, Infallible> {
        Ok(self.level_view(l))
    }

    #[inline(always)]
    fn levels_of(&self, ls: F::Levels) -> impl Iterator<Item = Result<F::Level, Infallible>> {
        self.levels(ls).map(Ok)
    }
}

/// A form of Lean's terms.
pub trait Form {
    /// A term. Two that are equal are the same object (or id), so a table can be keyed by them; two that
    /// aren't can still be `==` in Lean, where binders' names don't count.
    type Expr: Handle;
    /// A universe level, equal where Lean's `==` says so.
    type Level: Handle;
    /// A constant's levels.
    type Levels: Copy;
    /// A name, equal where Lean's `==` says so. A metavariable is its name.
    type Name: Handle;
    /// A free variable.
    type FVar: Handle;
    /// Which binder a bound variable names, or which field a projection.
    type Index: Copy + Ord;
    /// A natural number: a literal.
    type Nat: Copy;
    /// A number in a name.
    type NameNumber: Copy;
    /// A string: a literal, a part of a name.
    type Str: Copy;
    /// A term's metadata.
    type MData: Copy;

    /// The node `e`.
    fn view(&self, e: Self::Expr) -> ViewOf<Self>;
    /// The function and the argument of `e`, an application: [`Form::view`]'s answer that is asked for most.
    fn app(&self, e: Self::Expr) -> Option<(Self::Expr, Self::Expr)>;
    /// The node `l`.
    fn level_view(&self, l: Self::Level) -> LevelView<Self::Level, Self::Name>;
    /// The last part of the name `n`, and what is before it.
    fn name_view(&self, n: Self::Name) -> NameView<Self::Name, Self::Str, Self::NameNumber>;
    /// How the numbers `a` and `b` of names compare.
    fn cmp_name_number(&self, a: Self::NameNumber, b: Self::NameNumber) -> Ordering;
    /// The levels `ls`, in order.
    fn levels(&self, ls: Self::Levels) -> impl Iterator<Item = Self::Level>;
    /// The bytes of `s`, by which strings are compared, as in Lean (spec 010 FR84: they can be no text).
    fn bytes(&self, s: Self::Str) -> &[u8];
    /// How the numbers `a` and `b` compare.
    fn cmp_nat(&self, a: Self::Nat, b: Self::Nat) -> Ordering;
    /// The number `n`, below 2^64.
    fn small_nat(&self, n: Self::Nat) -> Option<u64>;
    /// The number `n`.
    fn natural(&self, n: Self::Nat) -> Natural;
    /// The index `i`, below 2^32.
    fn small_index(&self, i: Self::Index) -> Option<u32>;

    /// `e.looseBVarRange`; `u32::MAX` for one too large for the node to say.
    fn loose_bvar_range(&self, e: Self::Expr) -> u32;
    /// `e.hasFVar`
    fn has_fvar(&self, e: Self::Expr) -> bool;
    /// `e.hasExprMVar`
    fn has_expr_mvar(&self, e: Self::Expr) -> bool;
    /// `e.hasLevelMVar`
    fn has_level_mvar(&self, e: Self::Expr) -> bool;
    /// `e.hasLevelParam`
    fn has_level_param(&self, e: Self::Expr) -> bool;
    /// `e.hasMVar`
    fn has_mvar(&self, e: Self::Expr) -> bool;
    /// `l.hasMVar`
    fn level_has_mvar(&self, l: Self::Level) -> bool;

    /// The term `v`.
    fn mk(&mut self, v: ViewOf<Self>) -> Self::Expr;
    /// The level `v`.
    fn mk_level(&mut self, v: LevelView<Self::Level, Self::Name>) -> Self::Level;
    /// The levels `ls`.
    fn mk_levels(&mut self, ls: &[Self::Level]) -> Self::Levels;
    /// The name `v`.
    fn mk_name(&mut self, v: NameView<Self::Name, Self::Str, Self::NameNumber>) -> Self::Name;
    /// The number `n` for a name.
    fn mk_name_number(&mut self, n: &Natural) -> Self::NameNumber;
    /// The index `i`.
    fn mk_index(&mut self, i: u32) -> Self::Index;
    /// The number `n`.
    fn mk_nat(&mut self, n: u64) -> Self::Nat;
    /// The string `s`.
    fn mk_str(&mut self, s: &str) -> Self::Str;
    /// A name the algorithm knows, `name!("Nat.add")`.
    fn known(&mut self, name: NameLit) -> Self::Name;

    /// `e.hasLooseBVars`
    fn has_loose_bvars(&self, e: Self::Expr) -> bool {
        self.loose_bvar_range(e) > 0
    }

    /// `e.getAppFn` and `e.getAppNumArgs`.
    fn head(&self, mut e: Self::Expr) -> (Self::Expr, usize) {
        let mut n = 0;
        while let Some((f, _)) = self.app(e) {
            (e, n) = (f, n + 1);
        }
        (e, n)
    }

    /// `e.getAppFn` and `e.getAppArgs`.
    fn spine(&self, e: Self::Expr) -> (Self::Expr, SmallVec<[Self::Expr; 8]>) {
        let (mut f, mut args) = (e, SmallVec::new());
        while let View::App(g, a) = self.view(f) {
            args.push(a);
            f = g;
        }
        args.reverse();
        (f, args)
    }

    /// `e.approxDepth ≤ d`
    fn depth_at_most(&self, e: Self::Expr, d: u32) -> bool {
        let mut parts = self.view(e).subterms().into_iter().flatten().peekable();
        parts.peek().is_none() || d > 0 && parts.all(|e| self.depth_at_most(e, d - 1))
    }

    /// The node `v`, which is `e`'s but for its subterms: `e` itself where they are its own, so that what's
    /// shared stays so (`Expr.updateApp!` and the like).
    fn update(&mut self, e: Self::Expr, v: ViewOf<Self>) -> Self::Expr {
        if self.view(e).subterms() == v.subterms() {
            e
        } else {
            self.mk(v)
        }
    }

    /// `f args…`
    fn mk_apps(&mut self, f: Self::Expr, args: &[Self::Expr]) -> Self::Expr {
        args.iter().fold(f, |f, &a| self.mk(View::App(f, a)))
    }

    /// The constant `c`, without levels.
    fn known_const(&mut self, c: NameLit) -> Self::Expr {
        let (c, us) = (self.known(c), self.mk_levels(&[]));
        self.mk(View::Const(c, us))
    }

    /// `c args…`, of a constant without levels.
    fn mk_const_apps(&mut self, c: NameLit, args: &[Self::Expr]) -> Self::Expr {
        let c = self.known_const(c);
        self.mk_apps(c, args)
    }
}

/// A term's node: `E` its subterms, `L` and `Ls` a level and a constant's levels, `N` its names, `X` a free
/// variable, `J` an index, `I` a natural number, `S` a string, `M` metadata.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum View<E, L, Ls, N, X, J, I, S, M> {
    /// `#i`
    BVar(J),
    /// A free variable.
    FVar(X),
    /// A metavariable.
    MVar(N),
    /// `Sort u`
    Sort(L),
    /// A constant at its levels.
    Const(N, Ls),
    /// `f a`
    App(E, E),
    /// `fun (x : t) => b`
    Lam(N, E, E, BinderInfo),
    /// `(x : t) → b`
    Pi(N, E, E, BinderInfo),
    /// `let x : t := v; b`, and whether it is a `have` (`nonDep`).
    Let(N, E, E, E, bool),
    /// A natural number.
    Nat(I),
    /// A string.
    Str(S),
    /// A term with metadata.
    MData(M, E),
    /// The field of a structure: its type's name, the field's index, the structure.
    Proj(N, J, E),
}

impl<E, L, Ls, N, X, J, I, S, M> View<E, L, Ls, N, X, J, I, S, M> {
    /// The subterms, in order.
    pub fn subterms(self) -> [Option<E>; 3] {
        match self {
            View::App(a, b) | View::Lam(_, a, b, _) | View::Pi(_, a, b, _) => {
                [Some(a), Some(b), None]
            }
            View::Let(_, a, b, c, _) => [Some(a), Some(b), Some(c)],
            View::MData(_, a) | View::Proj(_, _, a) => [Some(a), None, None],
            _ => [None, None, None],
        }
    }
}

/// The nodes of `F`'s terms.
pub type ViewOf<F> = View<
    <F as Form>::Expr,
    <F as Form>::Level,
    <F as Form>::Levels,
    <F as Form>::Name,
    <F as Form>::FVar,
    <F as Form>::Index,
    <F as Form>::Nat,
    <F as Form>::Str,
    <F as Form>::MData,
>;

/// A universe level's node: `L` its parts, `N` its name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LevelView<L, N> {
    /// `0`
    Zero,
    /// `l + 1`
    Succ(L),
    /// `max a b`
    Max(L, L),
    /// `imax a b`
    IMax(L, L),
    /// A parameter.
    Param(N),
    /// A metavariable.
    MVar(N),
}

/// A name's node: `N` what is before its last part, `S` or `I` that part.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NameView<N, S, I> {
    /// The empty name.
    Anonymous,
    /// `p.s`
    Str(N, S),
    /// `p.n`
    Num(N, I),
}

/// Makes `$t` the [`Form`] that its field `$field` is, of type `$of`, but for `known`, which follows: a form
/// with something more than terms.
#[macro_export]
macro_rules! forward_form {
    (impl[$($g:tt)*] for $t:ty => $field:ident: $of:ty; $($own:tt)*) => {
        impl<$($g)*> $crate::form::Form for $t {
            type Expr = <$of as $crate::form::Form>::Expr;
            type Level = <$of as $crate::form::Form>::Level;
            type Levels = <$of as $crate::form::Form>::Levels;
            type Name = <$of as $crate::form::Form>::Name;
            type FVar = <$of as $crate::form::Form>::FVar;
            type Index = <$of as $crate::form::Form>::Index;
            type Nat = <$of as $crate::form::Form>::Nat;
            type NameNumber = <$of as $crate::form::Form>::NameNumber;
            type Str = <$of as $crate::form::Form>::Str;
            type MData = <$of as $crate::form::Form>::MData;
            $crate::forward_form!(@ $field, $of;
                fn view(&self, e: Self::Expr) -> $crate::form::ViewOf<Self>;
                fn app(&self, e: Self::Expr) -> Option<(Self::Expr, Self::Expr)>;
                fn level_view(&self, l: Self::Level) -> $crate::form::LevelView<Self::Level, Self::Name>;
                fn name_view(&self, n: Self::Name) -> $crate::form::NameView<Self::Name, Self::Str, Self::NameNumber>;
                fn cmp_name_number(&self, a: Self::NameNumber, b: Self::NameNumber) -> std::cmp::Ordering;
                fn levels(&self, ls: Self::Levels) -> impl Iterator<Item = Self::Level>;
                fn bytes(&self, s: Self::Str) -> &[u8];
                fn cmp_nat(&self, a: Self::Nat, b: Self::Nat) -> std::cmp::Ordering;
                fn small_nat(&self, n: Self::Nat) -> Option<u64>;
                fn natural(&self, n: Self::Nat) -> $crate::Natural;
                fn small_index(&self, i: Self::Index) -> Option<u32>;
                fn loose_bvar_range(&self, e: Self::Expr) -> u32;
                fn has_fvar(&self, e: Self::Expr) -> bool;
                fn has_expr_mvar(&self, e: Self::Expr) -> bool;
                fn has_level_mvar(&self, e: Self::Expr) -> bool;
                fn has_level_param(&self, e: Self::Expr) -> bool;
                fn has_mvar(&self, e: Self::Expr) -> bool;
                fn level_has_mvar(&self, l: Self::Level) -> bool;
                fn depth_at_most(&self, e: Self::Expr, d: u32) -> bool;
            );
            $crate::forward_form!(@mut $field, $of;
                fn mk(&mut self, v: $crate::form::ViewOf<Self>) -> Self::Expr;
                fn mk_level(&mut self, v: $crate::form::LevelView<Self::Level, Self::Name>) -> Self::Level;
                fn mk_levels(&mut self, ls: &[Self::Level]) -> Self::Levels;
                fn mk_name(&mut self, v: $crate::form::NameView<Self::Name, Self::Str, Self::NameNumber>) -> Self::Name;
                fn mk_name_number(&mut self, n: &$crate::Natural) -> Self::NameNumber;
                fn mk_index(&mut self, i: u32) -> Self::Index;
                fn mk_nat(&mut self, n: u64) -> Self::Nat;
                fn mk_str(&mut self, s: &str) -> Self::Str;
            );
            $($own)*
        }
    };
    (@ $field:ident, $of:ty; $(fn $f:ident(&self, $($x:ident: $t:ty),*) -> $r:ty;)*) => {$(
        #[inline(always)]
        fn $f(&self, $($x: $t),*) -> $r {
            <$of as $crate::form::Form>::$f(&self.$field, $($x),*)
        }
    )*};
    (@mut $field:ident, $of:ty; $(fn $f:ident(&mut self, $($x:ident: $t:ty),*) -> $r:ty;)*) => {$(
        #[inline(always)]
        fn $f(&mut self, $($x: $t),*) -> $r {
            <$of as $crate::form::Form>::$f(&mut self.$field, $($x),*)
        }
    )*};
}

/// The terms of a store.
impl<S: TermsMut> Form for S {
    type Expr = ExprId;
    type Level = LevelId;
    type Levels = LevelsId;
    type Name = NameId;
    type FVar = FVarId;
    type Index = u32;
    type Nat = NatValue;
    type NameNumber = crate::NameNumber;
    type Str = StrId;
    type MData = MDataId;

    #[inline(always)]
    fn app(&self, e: ExprId) -> Option<(ExprId, ExprId)> {
        let n = self.expr(e);
        let app = n.kind() == crate::ExprKind::App;
        app.then(|| (n.app_fn(), n.app_arg()))
    }

    #[inline(always)]
    fn view(&self, e: ExprId) -> ViewOf<Self> {
        self.expr_view(e)
    }

    #[inline(always)]
    fn level_view(&self, l: LevelId) -> LevelView<LevelId, NameId> {
        crate::Terms::level_view(self, l)
    }

    #[inline(always)]
    fn name_view(&self, n: NameId) -> crate::NameView {
        crate::Terms::name_view(self, n)
    }

    fn cmp_name_number(&self, a: crate::NameNumber, b: crate::NameNumber) -> Ordering {
        self.name_number_cmp(a, b)
    }

    fn levels(&self, ls: LevelsId) -> impl Iterator<Item = LevelId> {
        crate::Terms::levels(self, ls).iter().copied()
    }

    fn bytes(&self, s: StrId) -> &[u8] {
        self.str(s).as_bytes()
    }

    fn cmp_nat(&self, a: NatValue, b: NatValue) -> Ordering {
        match (a, b) {
            (NatValue::Small(a), NatValue::Small(b)) => a.cmp(&b),
            (NatValue::Small(_), NatValue::Big(_)) => Ordering::Less,
            (NatValue::Big(_), NatValue::Small(_)) => Ordering::Greater,
            (NatValue::Big(a), NatValue::Big(b)) => self.nat(a).cmp(self.nat(b)),
        }
    }

    fn small_nat(&self, n: NatValue) -> Option<u64> {
        match n {
            NatValue::Small(n) => Some(n),
            NatValue::Big(_) => None,
        }
    }

    fn natural(&self, n: NatValue) -> Natural {
        match n {
            NatValue::Small(n) => n.into(),
            NatValue::Big(n) => self.nat(n).clone(),
        }
    }

    #[inline(always)]
    fn small_index(&self, i: u32) -> Option<u32> {
        Some(i)
    }

    #[inline(always)]
    fn loose_bvar_range(&self, e: ExprId) -> u32 {
        self.expr(e).loose_bvar_range()
    }

    #[inline(always)]
    fn has_fvar(&self, e: ExprId) -> bool {
        self.expr(e).has_fvar()
    }

    #[inline(always)]
    fn has_expr_mvar(&self, e: ExprId) -> bool {
        self.expr(e).has_expr_mvar()
    }

    #[inline(always)]
    fn has_level_mvar(&self, e: ExprId) -> bool {
        self.expr(e).has_level_mvar()
    }

    #[inline(always)]
    fn has_level_param(&self, e: ExprId) -> bool {
        self.expr(e).has_level_param()
    }

    #[inline(always)]
    fn has_mvar(&self, e: ExprId) -> bool {
        self.expr(e).has_mvar()
    }

    #[inline(always)]
    fn level_has_mvar(&self, l: LevelId) -> bool {
        self.level(l).has_mvar()
    }

    #[inline(always)]
    fn mk(&mut self, v: ViewOf<Self>) -> ExprId {
        self.intern_expr(v)
    }

    #[inline(always)]
    fn mk_level(&mut self, v: LevelView<LevelId, NameId>) -> LevelId {
        self.intern_level(v)
    }

    fn mk_levels(&mut self, ls: &[LevelId]) -> LevelsId {
        self.intern_levels(ls)
    }

    fn mk_name(&mut self, v: crate::NameView) -> NameId {
        self.intern_name(v)
    }

    fn mk_name_number(&mut self, n: &Natural) -> crate::NameNumber {
        self.mk_name_number_of(n)
    }

    #[inline(always)]
    fn mk_index(&mut self, i: u32) -> u32 {
        i
    }

    fn mk_nat(&mut self, n: u64) -> NatValue {
        NatValue::Small(n)
    }

    fn mk_str(&mut self, s: &str) -> StrId {
        self.intern_str(s)
    }

    fn known(&mut self, name: NameLit) -> NameId {
        self.mk_name_lit(name)
    }
}

/// `Expr.ctorWeight` (Lean v4.36.0's `src/Lean/Meta/ACLt.lean`).
pub fn ctor_weight<F: Form>(f: &F, e: F::Expr) -> u8 {
    match f.view(e) {
        View::BVar(_) => 0,
        View::FVar(_) => 1,
        View::MVar(_) => 2,
        View::Sort(_) => 3,
        View::Const(..) => 4,
        View::Nat(_) | View::Str(_) => 5,
        View::MData(..) => 6,
        View::Proj(..) => 7,
        View::App(..) => 8,
        View::Lam(..) => 9,
        View::Pi(..) => 10,
        View::Let(..) => 11,
    }
}

/// `Name.cmp` (`src/Lean/Data/Name.lean`), from the last parts to the first: a name with fewer parts is
/// less, and so is one with a number where the other has a string; else the difference nearest to the root
/// decides.
pub fn name_cmp<F: Form>(f: &F, mut a: F::Name, mut b: F::Name) -> Ordering {
    let mut nearest = Ordering::Equal;
    loop {
        if a == b {
            return nearest;
        }
        let part;
        (a, b, part) = match (f.name_view(a), f.name_view(b)) {
            (NameView::Num(p, i), NameView::Num(q, j)) => (p, q, f.cmp_name_number(i, j)),
            (NameView::Str(p, s), NameView::Str(q, t)) => (p, q, f.bytes(s).cmp(f.bytes(t))),
            (NameView::Anonymous, _) | (NameView::Num(..), NameView::Str(..)) => {
                return Ordering::Less;
            }
            _ => return Ordering::Greater,
        };
        if part.is_ne() {
            nearest = part;
        }
    }
}

/// C++'s `name::cmp_core` (`src/util/name.cpp`), from the first parts to the last: a number is less than a string, and a name less
/// than one that goes on where it ends.
pub fn name_cmp_core<F: Form>(f: &F, a: F::Name, b: F::Name) -> Ordering {
    if a == b {
        return Ordering::Equal;
    }
    let parts = |mut n| {
        let mut parts = SmallVec::<[_; 8]>::new();
        while let part @ (NameView::Str(p, _) | NameView::Num(p, _)) = f.name_view(n) {
            parts.push(part);
            n = p;
        }
        parts
    };
    let (a, b) = (parts(a), parts(b));
    let differ = |(x, y)| match (x, y) {
        (NameView::Str(_, s), NameView::Str(_, t)) => f.bytes(s).cmp(f.bytes(t)),
        (NameView::Num(_, i), NameView::Num(_, j)) => f.cmp_name_number(i, j),
        (NameView::Str(..), _) => Ordering::Greater,
        _ => Ordering::Less,
    };
    let mut both = a.iter().rev().copied().zip(b.iter().rev().copied());
    let first = both.find_map(|both| Some(differ(both)).filter(|o| o.is_ne()));
    first.unwrap_or(a.len().cmp(&b.len()))
}

/// `Literal.lt` (`src/Lean/Expr.lean`): numbers and strings by value, a number before a string; `false`
/// where one of the terms is no literal.
pub fn literal_lt<F: Form>(f: &F, a: ViewOf<F>, b: ViewOf<F>) -> bool {
    match (a, b) {
        (View::Nat(m), View::Nat(n)) => f.cmp_nat(m, n).is_lt(),
        (View::Nat(_), View::Str(_)) => true,
        (View::Str(s), View::Str(t)) => f.bytes(s) < f.bytes(t),
        _ => false,
    }
}

/// `Level.ctorToNat` (`src/Lean/Level.lean`)
pub fn level_ctor<L, N>(l: LevelView<L, N>) -> u8 {
    match l {
        LevelView::Zero => 0,
        LevelView::Param(_) => 1,
        LevelView::MVar(_) => 2,
        LevelView::Succ(_) => 3,
        LevelView::Max(..) => 4,
        LevelView::IMax(..) => 5,
    }
}

/// `Level.normLtAux l₁ k₁ l₂ k₂` (`src/Lean/Level.lean`), where `offset_lt n₁ n₂` is `k₁ + n₁ < k₂ + n₂`:
/// it decides between two levels that are the same below their `n₁` and `n₂` `succ`s.
pub fn level_norm_lt_aux<F: Form>(
    f: &F,
    l1: F::Level,
    l2: F::Level,
    offset_lt: impl Fn(u64, u64) -> bool,
) -> bool {
    let below = |mut l: F::Level| {
        let mut n = 0u64;
        loop {
            match f.level_view(l) {
                LevelView::Succ(m) => (l, n) = (m, n + 1),
                v => return (l, n, v),
            }
        }
    };
    let ((l1, n1, v1), (l2, n2, v2)) = (below(l1), below(l2));
    if l1 == l2 {
        return offset_lt(n1, n2);
    }
    match (v1, v2) {
        (LevelView::Max(a1, b1), LevelView::Max(a2, b2))
        | (LevelView::IMax(a1, b1), LevelView::IMax(a2, b2)) => {
            if a1 != a2 {
                level_norm_lt(f, a1, a2)
            } else {
                level_norm_lt(f, b1, b2)
            }
        }
        (LevelView::Param(m), LevelView::Param(n)) | (LevelView::MVar(m), LevelView::MVar(n)) => {
            name_cmp(f, m, n).is_lt()
        }
        (v1, v2) => level_ctor(v1) < level_ctor(v2),
    }
}

/// `Level.normLt l₁ l₂`: the total order that `Level.normalize` sorts by.
pub fn level_norm_lt<F: Form>(f: &F, l1: F::Level, l2: F::Level) -> bool {
    level_norm_lt_aux(f, l1, l2, |n1, n2| n1 < n2)
}

/// What is below the `succ`s of `l`, and how many those are (C++ `to_offset`).
pub fn level_offset<F: Form>(f: &F, mut l: F::Level) -> (F::Level, u64) {
    let mut n = 0;
    while let LevelView::Succ(m) = f.level_view(l) {
        (l, n) = (m, n + 1);
    }
    (l, n)
}

/// C++ `is_not_zero` (`src/kernel/level.cpp`): `l` is more than 0 whatever its parameters are.
pub fn level_never_zero<F: Form>(f: &F, l: F::Level) -> bool {
    match f.level_view(l) {
        LevelView::Succ(_) => true,
        LevelView::Max(a, b) => level_never_zero(f, a) || level_never_zero(f, b),
        LevelView::IMax(_, b) => level_never_zero(f, b),
        _ => false,
    }
}

/// C++ `mk_max` (`src/kernel/level.cpp`): `max a b`, or one of the two where that is clear to see.
pub fn mk_max<F: Form>(f: &mut F, a: F::Level, b: F::Level) -> F::Level {
    let zero = |l| matches!(f.level_view(l), LevelView::Zero);
    let has = |l, part| matches!(f.level_view(l), LevelView::Max(x, y) if x == part || y == part);
    let ((below_a, m), (below_b, n)) = (level_offset(f, a), level_offset(f, b));
    if zero(below_a) && zero(below_b) {
        if m >= n { a } else { b }
    } else if a == b || zero(b) || has(a, b) {
        a
    } else if zero(a) || has(b, a) {
        b
    } else if below_a == below_b {
        if m > n { a } else { b }
    } else {
        f.mk_level(LevelView::Max(a, b))
    }
}

/// C++ `mk_imax` (`src/kernel/level.cpp`): `imax a b`, or what it is where that is clear to see.
pub fn mk_imax<F: Form>(f: &mut F, a: F::Level, b: F::Level) -> F::Level {
    if level_never_zero(f, b) {
        return mk_max(f, a, b);
    }
    let zero = |l| matches!(f.level_view(l), LevelView::Zero);
    let one = |l| matches!(f.level_view(l), LevelView::Succ(m) if zero(m));
    if zero(b) || zero(a) || one(a) {
        b
    } else if a == b {
        a
    } else {
        f.mk_level(LevelView::IMax(a, b))
    }
}
