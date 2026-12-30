//! The rules of the kernel that supported Lean versions have differently, as Lean v4.35.0 has them, which are v4.36.0's too: native evaluation went in v4.35.0 and every
//! other rule here changed in v4.37.0. `main` and every version branch has its own version of this file and the same callers, so that merging `main` into a branch
//! cannot change one of them unseen (spec 036 FR13): a rule that starts to differ moves here, and gets a file in
//! slean-kernel-lean's `tests/data/kernel_rules/` with every version's answers (spec 036 FR12).

use slean_term::decl::{ConstructorVal, RecursorVal};
use slean_term::{ExprId, NameId};

use super::Vk;
use super::block::BlockTc;
use super::value::V;
use crate::error::{R, reject};
use crate::loader::EnvLoader;
use crate::names::Names;

impl<const OVERLAY: bool, const FLAT: bool, L: EnvLoader> Vk<'_, OVERLAY, FLAT, L> {
    /// `reduce_native` (src/kernel/type_checker.cpp), asked where v4.34.1's `whnf` and `lazy_delta_reduction`
    /// ask it: the value of `Lean.reduceBool c` or `Lean.reduceNat c`, from `c`'s compiled code. The kernel has
    /// no such rule since v4.35.0.
    #[inline(always)]
    pub(super) fn reduce_native(&mut self, _v: V) -> R<Option<V>> {
        Ok(None)
    }

    /// `inductive_reduce_rec` (src/kernel/inductive.h): what a recursor finds its rule by, of its major premise:
    /// `major` reduced.
    #[inline]
    pub(super) fn major_for_its_rule(&mut self, major: V) -> R<V> {
        self.whnf(major)
    }

    /// `to_cnstr_when_structure` (src/kernel/inductive.h): whether recursor `_r` takes its major premise, no
    /// constructor application and of the structure type `e_type`, for the constructor applied to its
    /// projections: when it is no proof.
    #[inline]
    pub(super) fn expands_major(&mut self, _r: &RecursorVal, e_type: V) -> R<bool> {
        Ok(!self.is_prop(e_type)?)
    }

    /// `is_def_eq_core` (src/kernel/type_checker.cpp): what decides two values before they are reduced, once
    /// they are not equal as they stand: nothing.
    #[inline(always)]
    pub(super) fn def_eq_unreduced(&mut self, _t: V, _s: V) -> R<Option<bool>> {
        Ok(None)
    }

    /// `is_def_eq_core`: what decides two values reduced as far as they are without unfolding a definition:
    /// that they are proofs of one proposition or of two.
    #[inline(always)]
    pub(super) fn def_eq_reduced(&mut self, t: V, s: V) -> R<Option<bool>> {
        self.proof_irrel(t, s)
    }

    /// `try_eta_struct_core` (src/kernel/type_checker.cpp) for `_s`, constructor `_c` of a structure applied to
    /// fewer arguments than its parameters and fields: it is no other value `_t`.
    #[inline(always)]
    pub(super) fn eta_struct_short(&mut self, _t: V, _s: V, _c: &ConstructorVal) -> R<bool> {
        Ok(false)
    }
}

/// spec 014 FR111: whether a check may leave a closed `Bool` to the machine that runs it as a program ([`crate::rules`]): yes, the machine's steps are v4.36.0's. (In v4.37.0 a
/// recursor asks what type its major premise has, and takes a proof as it stands. The machine goes by no type.)
pub const HAS_THE_MACHINES_STEPS: bool = true;

/// The names that this release's kernel has a rule for, whatever constant has one, beside those of all releases (`Quot.lift`, `Quot.ind`, the operations on `Nat`): none. (Up to
/// v4.34.1 `Lean.reduceBool` and `Lean.reduceNat`: [`Vk::reduce_native`].)
pub(crate) fn names_with_a_rule(_n: &Names) -> [NameId; 0] {
    []
}

/// `environment::add_inductive` (src/kernel/inductive.cpp): what each type of the block and of its constructors
/// must be before anything is checked, besides free of metavariables, free variables and the names of auxiliary
/// types: nothing.
#[inline(always)]
pub(super) fn check_block_type<const FLAT: bool, L: EnvLoader>(
    _tc: &mut BlockTc<'_, '_, FLAT, L>,
    _ty: ExprId,
) -> R<()> {
    Ok(())
}

/// `check_uniform_ind_occs`, `elim_nested_inductive_fn` and `add_inductive_fn` (src/kernel/inductive.cpp): the number of parameters that
/// the kernel goes by, for the `nparams` of a declaration. One that is no scalar is refused, and any other is read as an `unsigned`:
/// a declaration with 2^32 parameters is one with none.
pub(super) fn parameter_count(nparams: Option<usize>) -> R<usize> {
    match nparams {
        Some(n) => Ok(n & u32::MAX as usize),
        None => reject("invalid inductive datatype, number of parameters is too big"),
    }
}
