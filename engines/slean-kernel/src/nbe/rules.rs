//! The rules of the kernel that supported Lean versions have differently, as Lean v4.34.1 has them. `main` and every
//! version branch has its own version of this file and the same callers, so that merging `main` into a branch
//! cannot change one of them unseen (spec 036 FR13): a rule that starts to differ moves here, and gets a file in
//! slean-kernel-lean's `tests/data/kernel_rules/` with every version's answers (spec 036 FR12).

use slean_term::decl::{ConstructorVal, RecursorVal};
use slean_term::{ExprId, LevelsId, NameId};

use super::Vk;
use super::block::BlockTc;
use super::value::{Tag, V};
use crate::error::{R, decline, reject};
use crate::loader::{EnvLoader, NativeError, NativeValue};
use crate::names::Names;

impl<const OVERLAY: bool, const FLAT: bool, L: EnvLoader> Vk<'_, OVERLAY, FLAT, L> {
    /// `reduce_native` (src/kernel/type_checker.cpp), asked where `whnf` and `lazy_delta_reduction` ask it: the
    /// value of `Lean.reduceBool c` or `Lean.reduceNat c`, for a constant `c`, from `c`'s compiled code, which the
    /// loader runs ([`EnvLoader::eval_native`]). An error of the code, or a value of another kind, refuses
    /// the declaration with Lean's message; without compiled code to run, the check declines.
    pub(super) fn reduce_native(&mut self, v: V) -> R<Option<V>> {
        let n = self.node(v);
        if n.tag != Tag::App || n.c != 1 {
            return Ok(None);
        }
        let f = self.node(V::of_field(n.a));
        if f.tag != Tag::Const || f.b != LevelsId::EMPTY.0 {
            return Ok(None);
        }
        let nat = if NameId(f.a) == self.names.lean_reduce_bool {
            false
        } else if NameId(f.a) == self.names.lean_reduce_nat {
            true
        } else {
            return Ok(None);
        };
        let arg = self.node(self.arg(v, 0));
        if arg.tag != Tag::Const {
            return Ok(None);
        }
        // (spec 014 FR116) One whose answer is kept sees only what its digest is of, and a constant's code is no part of what the constant says: `implemented_by` changes it alone.
        if self.sees.is_some() {
            return decline("a check whose answer is kept runs no compiled code");
        }
        let Some(loading) = self.loading else {
            return decline("no compiled code to run for `Lean.reduceBool` or `Lean.reduceNat`");
        };
        match loading.loader().eval_native(NameId(arg.a), nat, &self.st) {
            Ok(NativeValue::Bool(true)) => Ok(Some(self.w.bool_true)),
            Ok(NativeValue::Bool(false)) => Ok(Some(self.w.bool_false)),
            Ok(NativeValue::Nat(x)) => Ok(Some(self.mk_nat(x))),
            Err(NativeError::Refused(m)) => reject(m),
            Err(NativeError::Unavailable(m)) => decline(m),
        }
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

/// spec 014 FR111: whether a check may leave a closed `Bool` to the machine that runs it as a program ([`crate::rules`]): yes, the machine's steps are v4.36.0's, and v4.34.1's, but for
/// what [`names_with_a_rule`] gives. (In v4.37.0 a recursor asks what type its major premise has, and takes a proof as it stands. The machine goes by no type.)
pub const HAS_THE_MACHINES_STEPS: bool = true;

/// The names that this release's kernel has a rule for, whatever constant has one, beside those of all releases (`Quot.lift`, `Quot.ind`, the operations on `Nat`):
/// `Lean.reduceBool` and `Lean.reduceNat`, whose argument's compiled code runs ([`Vk::reduce_native`]). (None from v4.35.0 on.)
pub(crate) fn names_with_a_rule(n: &Names) -> [NameId; 2] {
    [n.lean_reduce_bool, n.lean_reduce_nat]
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
