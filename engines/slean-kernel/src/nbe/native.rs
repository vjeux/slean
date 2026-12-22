//! spec 014 FR43: in-kernel native reduction, which Lean's kernel had up to v4.34.1 (`reduce_native`,
//! src/kernel/type_checker.cpp) and v4.35.0 deleted. The only part of slean-kernel that is this
//! Lean version's own: everything else is main's, whole. Its callers are the two places stock's
//! kernel calls it from: `whnf` before `reduce_nat` ([`Vk::whnf`]), and each step of the lazy delta
//! reduction before it unfolds ([`Vk::lazy_delta`]); [`crate::EnvLoader::eval_native`] runs the code.

use super::value::{Tag, V};
use super::{R, Vk};
use slean_term::{LevelsId, NameId};

/// What a constant's compiled code computed ([`crate::EnvLoader::eval_native`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NativeValue {
    /// The value of `Lean.reduceBool c`.
    Bool(bool),
    /// The value of `Lean.reduceNat c`.
    Nat(num_bigint::BigUint),
}

/// Why a native evaluation gave no value ([`crate::EnvLoader::eval_native`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NativeError {
    /// Lean's kernel refuses the declaration with this message (`Kernel.Exception.other`): the
    /// interpreter's error, or "type checker failure, unexpected result value for 'Lean.reduceBool'".
    Refused(String),
    /// No compiled code to run here: the check declines.
    Unavailable(String),
}

/// The answer of a loader with no compiled code to run (an export's check, the arena): no verdict.
pub(crate) fn unavailable() -> NativeError {
    NativeError::Unavailable(
        "no compiled code to run for `Lean.reduceBool` or `Lean.reduceNat`".into(),
    )
}

impl<const OVERLAY: bool, const FLAT: bool, L: crate::loader::EnvLoader> Vk<'_, OVERLAY, FLAT, L> {
    /// `Lean.reduceBool c` and `Lean.reduceNat c`, the head a constant of no universe levels applied
    /// to one argument that is a constant `c`, are the value `c`'s compiled code computes, which the
    /// loader runs (Lean's `ir::run_boxed_kernel`): `Bool.true` or `Bool.false`, a `Nat` literal. An
    /// error of the code, or a value of another kind, refuses the declaration with Lean's message;
    /// without compiled code to run, the check declines.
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
        let r = match self.loading {
            Some(loading) => loading.loader().eval_native(NameId(arg.a), nat, &self.st),
            None => Err(unavailable()),
        };
        match r {
            Ok(NativeValue::Bool(b)) => Ok(Some(if b {
                self.w.bool_true
            } else {
                self.w.bool_false
            })),
            Ok(NativeValue::Nat(x)) => Ok(Some(self.mk_nat(&x))),
            Err(NativeError::Refused(m)) => crate::error::reject_other(m),
            Err(NativeError::Unavailable(m)) => crate::error::decline(m),
        }
    }
}
