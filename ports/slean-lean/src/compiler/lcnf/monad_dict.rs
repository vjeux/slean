//! Monad dictionaries applied as compiled code applies them, for the ports of monad-generic
//! declarations: they build a monadic value from the instance dictionaries and never run it. A
//! one-field class (`Pure`, `Bind`, `Inhabited`, `MonadLift`, `MonadLiftT`, `MonadFunctor`,
//! `MonadFinally`) is a trivial structure, so its dictionary is the field itself. `Monad` is
//! `⟨toApplicative, toBind⟩`, `Applicative` `⟨toFunctor, toPure, toSeq, toSeqLeft, toSeqRight⟩`
//! and `Functor` `⟨map, mapConst⟩` (`Init/Prelude.lean`).

use lean_obj::Obj;

/// An erased (type or proof) argument, as compiled code passes it.
pub(crate) fn erased() -> Obj {
    Obj::boxed(0)
}
