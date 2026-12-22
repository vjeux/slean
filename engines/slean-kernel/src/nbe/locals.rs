//! The variables of a check: one for each binder it goes under, as Lean's kernel makes a free variable
//! of a new name for each (`mk_local_decl`, local_ctx.cpp and type_checker.cpp, v4.36.0).

use slean_term::{BinderInfo, NameId};

use super::value::{LocalDecl, V};

/// The variables opened since the session began, each numbered by its place among them.
///
/// **A number is given once** (spec 014 FR85). Closing a variable only takes it out of the local
/// context an exception shows: types already made, and what the check found equal or reduced, go on
/// naming it, so its number must mean no other binder's variable. Issue #30: a kernel that gave closed
/// variables out again closed one a line too early, took `fun _ => x` for `fun z => z`, and accepted a
/// proof of `False`. So nothing here gives a number back, whatever it would save: the list is private to
/// this module, only grows, and is emptied by [`Locals::restart`] alone, with every value of the session.
#[derive(Default)]
pub(super) struct Locals {
    all: Vec<LocalDecl>,
    /// Those not closed yet, innermost last.
    open: Vec<V>,
}

/// The number of a variable that has none before it: what [`super::Vk::mk_fvar`] makes a value of, once.
pub(super) struct New(u32);

impl New {
    pub(super) fn number(self) -> u32 {
        self.0
    }
}

impl Locals {
    /// A new variable of type `ty` (and value `val` for a `let`), below number `most`.
    pub(super) fn add(&mut self, ty: V, val: V, most: u32) -> New {
        let i = super::number_below(self.all.len(), most);
        self.all.push(LocalDecl {
            ty,
            val,
            name: NameId::ANONYMOUS,
            bi: BinderInfo::Default,
        });
        New(i)
    }

    /// The value `x` made of the variable last added: it is open.
    pub(super) fn open(&mut self, x: V) {
        self.open.push(x);
    }

    /// Closes `x`, the last one open.
    pub(super) fn close(&mut self, x: V) {
        let last = self.open.pop();
        debug_assert_eq!(last, Some(x), "locals close in order");
    }

    /// The variables not closed yet, innermost last.
    pub(super) fn opened(&self) -> &[V] {
        &self.open
    }

    /// Gives variable `i` the name and binder info of its binder, for the context of an exception.
    #[allow(clippy::indexing_slicing)] // a variable's number is its place
    pub(super) fn name(&mut self, i: usize, name: NameId, bi: BinderInfo) {
        let d = &mut self.all[i];
        (d.name, d.bi) = (name, bi);
    }

    /// Forgets every variable, for a session that forgets every value ([`super::Vk::start_session`]).
    pub(super) fn restart(&mut self) {
        self.all.clear();
        self.open.clear();
    }

    /// The bytes the list holds.
    pub(super) fn bytes(&self) -> usize {
        self.all.capacity() * std::mem::size_of::<LocalDecl>()
    }

    /// Gives back the room a large session left, past that of `keep` variables.
    pub(super) fn shrink(&mut self, keep: usize) {
        if self.all.capacity() > 4 * keep {
            self.all.shrink_to(keep);
            self.open.shrink_to(keep);
        }
    }

    /// How many variables were made: the number of the next one, which nothing names yet.
    pub(super) fn len(&self) -> usize {
        self.all.len()
    }

    /// Tests: more variables, up to `n` of them.
    #[cfg(test)]
    pub(super) fn fill(&mut self, n: u32) {
        while self.all.len() < n as usize {
            self.add(V::NONE, V::NONE, n);
        }
    }
}

/// Variable `i`: its type and value never change.
impl std::ops::Index<usize> for Locals {
    type Output = LocalDecl;

    #[inline(always)]
    #[allow(clippy::indexing_slicing)] // a variable's number is its place
    fn index(&self, i: usize) -> &LocalDecl {
        &self.all[i]
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 014 FR85: a variable's number is not given again once it is closed, nor to a variable of the
    /// same type and value (issue #30).
    #[test]
    fn a_number_is_given_once() {
        let mut l = Locals::default();
        for i in 0..4 {
            assert_eq!(l.add(V::NONE, V::NONE, 9).number(), i);
            let x = V::of_field(i);
            l.open(x);
            l.close(x);
        }
        assert!(l.opened().is_empty());
        assert_eq!(l.len(), 4);
        l.restart();
        assert_eq!(l.add(V::NONE, V::NONE, 9).number(), 0);
    }
}
