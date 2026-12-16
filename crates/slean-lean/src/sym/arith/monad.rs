//! The type classes of Lean v4.36.0's `src/Lean/Meta/Sym/Arith/MonadCanon.lean`,
//! `MonadRing.lean`, `MonadSemiring.lean` and `MonadVar.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0) as one Rust trait: what the arithmetic functions (`Functions.lean`,
//! `DenoteExpr.lean`) take from their monad. `NormM` implements it here (`Norm.lean`'s instances);
//! grind's ring monads implement it in slean-grind (`CommRing/RingM.lean`'s instances).
//!
//! A monad that has no instance of one of the classes answers its methods with an internal error:
//! the Lean functions taking that class are never instantiated at it.

use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::arith::types::{CommRing, CommSemiring, Ring, Semiring};
use lean_types::monad::MetaM;
slean_version::if_ge_4_36! {
    use lean_types::monad::NormM;
}

type Res<T> = Result<T, Exception>;

/// The operations of `MonadCanon`, `MonadRing`, `MonadCommRing`, `MonadSemiring`,
/// `MonadCommSemiring`, `MonadGetVar` and `MonadMkVar`, and the `MetaM` layer the functions check instances and
/// raise errors in.
pub trait ArithM<'a> {
    /// The `MetaM` layer.
    fn meta(&mut self) -> &mut MetaM<'a>;
    /// `canonExpr e` (`MonadCanon`).
    fn canon_expr(&mut self, e: Expr) -> Res<Expr>;
    /// `MonadCanon.synthInstance? type`.
    fn synth_instance_q(&mut self, ty: Expr) -> Res<Option<Expr>>;
    /// `getRing` (`MonadRing`).
    fn get_ring(&mut self) -> Res<Ring>;
    /// `modifyRing f` (`MonadRing`).
    fn modify_ring(&mut self, f: impl FnOnce(Ring) -> Ring) -> Res<()>;
    /// `getCommRing` (`MonadCommRing`).
    fn get_comm_ring(&mut self) -> Res<CommRing>;
    /// `modifyCommRing f` (`MonadCommRing`).
    fn modify_comm_ring(&mut self, f: impl FnOnce(CommRing) -> CommRing) -> Res<()>;
    /// `getSemiring` (`MonadSemiring`).
    fn get_semiring(&mut self) -> Res<Semiring>;
    /// `modifySemiring f` (`MonadSemiring`).
    fn modify_semiring(&mut self, f: impl FnOnce(Semiring) -> Semiring) -> Res<()>;
    /// `getCommSemiring` (`MonadCommSemiring`).
    fn get_comm_semiring(&mut self) -> Res<CommSemiring>;
    /// `modifyCommSemiring f` (`MonadCommSemiring`).
    fn modify_comm_semiring(&mut self, f: impl FnOnce(CommSemiring) -> CommSemiring) -> Res<()>;
    /// `getVar x` (`MonadGetVar`).
    fn get_var(&mut self, x: &lean_obj::Nat) -> Res<Expr>;
    /// `mkVar e` (`MonadMkVar`).
    fn mk_var(&mut self, e: &Expr) -> Res<lean_obj::Nat>;
    /// `reportIssue! msg` (`Sym.reportIssueIfVerbose`, through `MonadLiftT SymM`).
    fn report_issue_if_verbose(&mut self, msg: lean_types::lean::message::MessageData) -> Res<()>;
}

/// An internal error for a class the monad has no instance of.
pub fn no_instance<'a, T>(m: &mut MetaM<'a>, class: &str) -> Res<T> {
    crate::meta::imports::throw_error_meta(
        m,
        crate::m!(format!(
            "internal error: `Sym.Arith` function called without a `{class}` instance"
        )),
    )
}

slean_version::if_ge_4_36! {
impl<'a> ArithM<'a> for NormM<'a> {
    fn meta(&mut self) -> &mut MetaM<'a> {
        crate::sym::arith::norm::nsym(self).inner_mut()
    }
    fn canon_expr(&mut self, e: Expr) -> Res<Expr> {
        crate::sym::arith::norm::canon_expr(self, e)
    }
    fn synth_instance_q(&mut self, ty: Expr) -> Res<Option<Expr>> {
        crate::sym::arith::norm::synth_instance_q(self, ty)
    }
    fn get_ring(&mut self) -> Res<Ring> {
        crate::sym::arith::norm::get_ring(self)
    }
    fn modify_ring(&mut self, f: impl FnOnce(Ring) -> Ring) -> Res<()> {
        crate::sym::arith::norm::modify_ring(self, f)
    }
    fn get_comm_ring(&mut self) -> Res<CommRing> {
        crate::sym::arith::norm::get_comm_ring(self)
    }
    fn modify_comm_ring(&mut self, f: impl FnOnce(CommRing) -> CommRing) -> Res<()> {
        crate::sym::arith::norm::modify_comm_ring(self, f)
    }
    fn get_semiring(&mut self) -> Res<Semiring> {
        crate::sym::arith::norm::get_semiring(self)
    }
    fn modify_semiring(&mut self, f: impl FnOnce(Semiring) -> Semiring) -> Res<()> {
        crate::sym::arith::norm::modify_semiring(self, f)
    }
    fn get_comm_semiring(&mut self) -> Res<CommSemiring> {
        crate::sym::arith::norm::get_comm_semiring(self)
    }
    fn modify_comm_semiring(&mut self, f: impl FnOnce(CommSemiring) -> CommSemiring) -> Res<()> {
        crate::sym::arith::norm::modify_comm_semiring(self, f)
    }
    fn get_var(&mut self, x: &lean_obj::Nat) -> Res<Expr> {
        Ok(crate::sym::arith::norm::get_var(self, x))
    }
    fn mk_var(&mut self, e: &Expr) -> Res<lean_obj::Nat> {
        Ok(crate::sym::arith::norm::mk_var(self, e))
    }
    fn report_issue_if_verbose(&mut self, msg: lean_types::lean::message::MessageData) -> Res<()> {
        crate::sym::sym_m::report_issue_if_verbose(crate::sym::arith::norm::nsym(self), msg)
    }
}
}
