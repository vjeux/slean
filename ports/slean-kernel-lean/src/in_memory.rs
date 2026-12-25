//! Constants that somebody has, held against what the kernel read of them ([`slean_kernel::said`], spec 014 FR98): Lean's objects here, and
//! the bytes of a module in [`crate::saved`].

use crate::codec;
use crate::records::name_of;
use lean_obj::{Nat, Shared, Value};
use lean_types::ListApi as _;
use lean_types::init::prelude::Name;
use lean_types::lean::declaration as obj;
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use slean_base::hash::Digest;
use slean_kernel::said::{ConstantIn, ExprIn, Heap, NameIn, Number, Said};
use slean_leanobj::form::{Kept, Objects, Term};
use slean_term::decl::Parts;
use slean_term::form::{Form as _, LevelView, View};
use smallvec::SmallVec;
use std::borrow::Cow;
use std::cmp::Ordering;
use std::hash::Hash;

/// One of Lean's objects: another one is the same if it lies there too.
pub(crate) struct At<'a, T>(&'a T);

impl<T> Clone for At<'_, T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for At<'_, T> {}

impl<T: Value> PartialEq for At<'_, T> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.0.as_obj().ptr_eq(other.0.as_obj())
    }
}

impl<T: Value> Eq for At<'_, T> {}

impl<T: Value> PartialOrd for At<'_, T> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl<T: Value> Ord for At<'_, T> {
    fn cmp(&self, other: &Self) -> Ordering {
        self.0.as_obj().addr().cmp(&other.0.as_obj().addr())
    }
}

/// The number `n`; `None` for one below zero, which no store holds.
pub(crate) fn number(n: &Nat) -> Option<Number<'_>> {
    if n.is_below_zero() {
        return None;
    }
    // (one from a file can have zeros above its digits)
    let limbs = n.limbs().unwrap_or_default();
    let digits = limbs.iter().rposition(|&l| l != 0).map_or(0, |i| i + 1);
    Some(match digits {
        0 | 1 => Number::Small(n.to_u64()?),
        _ => Number::Big(Cow::Borrowed(&limbs[..digits])),
    })
}

/// Lean's objects.
struct InMemory<'a>(Objects<'a>);

impl<'a> Heap<'a> for InMemory<'a> {
    type Name = At<'a, Name>;
    type Level = At<'a, Level>;
    type Expr = At<'a, Expr>;

    #[inline]
    fn name(&self, n: Self::Name) -> Option<NameIn<'a, Self::Name>> {
        crate::names::last_part(n.0, At)
    }

    #[inline]
    fn level(&self, l: Self::Level) -> Option<LevelView<Self::Level, Self::Name>> {
        Some(match self.0.level_view(l.0) {
            LevelView::Zero => LevelView::Zero,
            LevelView::Succ(a) => LevelView::Succ(At(a)),
            LevelView::Max(a, b) => LevelView::Max(At(a), At(b)),
            LevelView::IMax(a, b) => LevelView::IMax(At(a), At(b)),
            LevelView::Param(n) => LevelView::Param(At(n)),
            LevelView::MVar(n) => LevelView::MVar(At(n)),
        })
    }

    #[inline]
    fn expr(
        &self,
        e: Self::Expr,
    ) -> Option<ExprIn<'a, Self::Name, Self::Level, SmallVec<[Self::Level; 4]>, Self::Expr>> {
        Some(match self.0.view(Term(e.0)) {
            View::App(f, a) => View::App(At(f.0), At(a.0)),
            View::BVar(i) => View::BVar(codec::index(i)?),
            View::Const(n, ls) => View::Const(At(n), ls.iter().map(At).collect()),
            View::Lam(n, t, b, i) => View::Lam(At(n), At(t.0), At(b.0), i),
            View::Pi(n, t, b, i) => View::Pi(At(n), At(t.0), At(b.0), i),
            View::Let(n, t, v, b, i) => View::Let(At(n), At(t.0), At(v.0), At(b.0), i),
            View::Sort(l) => View::Sort(At(l)),
            View::Nat(n) => View::Nat(number(n)?),
            View::Str(s) => View::Str(s.as_bytes()),
            View::MData(_, e) => View::MData((), At(e.0)),
            // (what a store has for a field from 2^31 on isn't that number: such a one is in no text)
            View::Proj(s, i, e) => View::Proj(At(s), codec::field(i, |_| None)?, At(e.0)),
            View::MVar(n) => View::MVar(At(n)),
            View::FVar(_) => return None,
        })
    }
}

/// The names and terms of a constant of Lean's, and its counts, if they fit.
struct Places;

impl<'a> Parts<&'a Name, &'a Expr, &'a Nat> for Places {
    type Name = At<'a, Name>;
    type Expr = At<'a, Expr>;
    type Count = u32;
    type Error = ();
    fn name(&mut self, n: &'a Name) -> Result<Self::Name, ()> {
        Ok(At(n))
    }
    fn expr(&mut self, e: &'a Expr) -> Result<Self::Expr, ()> {
        Ok(At(e))
    }
    fn count(&mut self, c: &'a Nat, _: &'static str) -> Result<u32, ()> {
        codec::index(c).ok_or(())
    }
}

/// How a constant can be what the kernel read of one.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum As {
    /// It's the same one.
    Itself,
    /// It's the axiom that stands for that where its value isn't shown.
    Shown,
}

impl As {
    /// Whether `c` is so what `said` is.
    pub(crate) fn is<'a, H: Heap<'a>>(self, said: &Said, heap: &H, c: ConstantIn<'a, H>) -> bool {
        match self {
            As::Itself => said.is_said(heap, c),
            As::Shown => said.is_shown_by(heap, c),
        }
    }
}

/// Constants that somebody has, each at an `At`.
pub(crate) trait Somebodys: Sync {
    type At: Copy + Eq + Hash + Sync;
    /// What stands for the name of the one at `c` ([`slean_kernel::fingerprint::Fingerprint::name`]); `None` if it can't be read.
    fn name(&self, c: Self::At) -> Option<Digest>;
    /// Whether, and how, it's what the kernel read as `said`: a yes is right, and where it's no somebody else has to look.
    fn is(&self, c: Self::At, said: &Said, how: As) -> bool;
}

/// Each by its place.
impl Somebodys for [Shared<obj::ConstantInfo>] {
    type At = usize;
    fn name(&self, c: usize) -> Option<Digest> {
        Some(crate::names::says(name_of(self[c].get())))
    }
    fn is(&self, c: usize, said: &Said, how: As) -> bool {
        says(said, self[c].get(), how)
    }
}

/// Whether, and how, the constant `c` is what the kernel read as `said` ([`Somebodys::is`]).
pub(crate) fn says(said: &Said, c: &obj::ConstantInfo, how: As) -> bool {
    let c: Result<ConstantIn<'_, InMemory<'_>>, ()> =
        slean_leanobj::decl::constant(c).map(&mut Places);
    let mut kept = Kept::default();
    let heap = InMemory(Objects::new(&mut kept));
    c.is_ok_and(|c| how.is(said, &heap, c))
}
