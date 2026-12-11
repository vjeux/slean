//! Monad handles and results of the generated calls (PORT-DESIGN.md §3, "Monad handles").
//!
//! A compiled function in a monad takes, after its own arguments, the contexts and state cells the
//! monad's definition unfolds to (`MetaM := ReaderT Meta.Context (StateRefT Meta.State CoreM)`,
//! `CoreM := ReaderT Core.Context (StateRefT Core.State (EIO Exception))`). A handle holds them,
//! borrowed, and [`MetaM::abi_args`] lists them in that order. The world argument of `EIO` and
//! `BaseIO` is not passed in direct calls (v4.36.0's compiler omits `Void` parameters). An `EIO`
//! function returns an `EST.Out` (`ok [value]`, tag 0, or `error [exception]`, tag 1), read by
//! [`eio`]; a `BaseIO` function returns its value.
//!
//! The handles are plain data. Their runtime methods (save and restore, telescopes, traces) are
//! extension traits in slean-core and slean-meta (elaborator core).

use crate::init::system::st::Ref;
use crate::lean::exception::Exception;
use crate::{Handle, Obj, lean_object};

/// The result of a `CoreM` computation.
pub type CoreResult<T> = Result<T, Exception>;
/// The result of a `MetaM` computation.
pub type MetaResult<T> = Result<T, Exception>;

/// `ST.Ref IO.RealWorld σ`: the state cell of a `StateRefT` layer.
pub type StateRef<S> = Ref<Obj, S>;

/// `CoreM`'s context and state cell.
#[derive(Clone, Copy)]
pub struct CoreM<'a> {
    pub ctx: &'a crate::lean::core_m::Context,
    pub st: &'a StateRef<crate::lean::core_m::State>,
}

impl CoreM<'_> {
    /// The arguments a compiled `CoreM` function takes after its own, borrowed: `Core.Context`,
    /// the `Core.State` cell.
    pub fn abi_args(&self) -> [*mut lean_object; 2] {
        [self.ctx.as_raw(), self.st.as_raw()]
    }
}

/// `MetaM`'s context and state cell, over `CoreM`'s.
#[derive(Clone, Copy)]
pub struct MetaM<'a> {
    pub ctx: &'a crate::lean::meta::basic::Context,
    pub st: &'a StateRef<crate::lean::meta::basic::State>,
    pub core: CoreM<'a>,
}

impl MetaM<'_> {
    /// The arguments a compiled `MetaM` function takes after its own, borrowed: `Meta.Context`,
    /// the `Meta.State` cell, then `CoreM`'s.
    pub fn abi_args(&self) -> [*mut lean_object; 4] {
        let [c, s] = self.core.abi_args();
        [self.ctx.as_raw(), self.st.as_raw(), c, s]
    }
}

/// The result of a `TermElabM` computation.
pub type TermResult<T> = Result<T, Exception>;
/// The result of a `TacticM` computation.
pub type TacticResult<T> = Result<T, Exception>;

/// `TermElabM`'s context and state cell, over `MetaM`'s
/// (`TermElabM := ReaderT Term.Context (StateRefT Term.State MetaM)`).
#[derive(Clone, Copy)]
pub struct TermM<'a> {
    pub ctx: &'a crate::lean::elab::term::term_elab_m::Context,
    pub st: &'a StateRef<crate::lean::elab::term::term_elab_m::TermState>,
    pub meta: MetaM<'a>,
}

impl TermM<'_> {
    /// The arguments a compiled `TermElabM` function takes after its own, borrowed:
    /// `Term.Context`, the `Term.State` cell, then `MetaM`'s.
    pub fn abi_args(&self) -> [*mut lean_object; 6] {
        let [a, b, c, d] = self.meta.abi_args();
        [self.ctx.as_raw(), self.st.as_raw(), a, b, c, d]
    }
}

/// `TacticM`'s context and state cell, over `TermElabM`'s
/// (`TacticM := ReaderT Tactic.Context (StateRefT Tactic.State TermElabM)`). The cell holds the
/// goal list itself: `Tactic.State` is a structure with one field.
#[derive(Clone, Copy)]
pub struct TacticM<'a> {
    pub ctx: &'a crate::lean::elab::tactic::basic::Context,
    pub st: &'a StateRef<crate::lean::elab::term::term_elab_m::TacticState>,
    pub term: TermM<'a>,
}

impl TacticM<'_> {
    /// The arguments a compiled `TacticM` function takes after its own, borrowed:
    /// `Tactic.Context`, the `Tactic.State` cell, then `TermElabM`'s. A `Tactic` closure takes
    /// the syntax, these eight and the world.
    pub fn abi_args(&self) -> [*mut lean_object; 8] {
        let [a, b, c, d, e, f] = self.term.abi_args();
        [self.ctx.as_raw(), self.st.as_raw(), a, b, c, d, e, f]
    }
}

/// `SymM`'s context and state cell, over `MetaM`'s
/// (`SymM := ReaderT Sym.Context (StateRefT Sym.State MetaM)`, `Lean/Meta/Sym/SymM.lean`).
#[derive(Clone, Copy)]
pub struct SymM<'a> {
    pub ctx: &'a crate::lean::meta::sym::sym_m::Context,
    pub st: &'a StateRef<crate::lean::meta::sym::sym_m::SymState>,
    pub meta: MetaM<'a>,
}

impl SymM<'_> {
    /// The arguments a compiled `SymM` function takes after its own, borrowed: `Sym.Context`,
    /// the `Sym.State` cell, then `MetaM`'s.
    pub fn abi_args(&self) -> [*mut lean_object; 6] {
        let [a, b, c, d] = self.meta.abi_args();
        [self.ctx.as_raw(), self.st.as_raw(), a, b, c, d]
    }

    /// The state cells, outermost first: sym, meta, core.
    pub fn state_cells(&self) -> [*mut lean_object; 3] {
        [
            self.st.as_raw(),
            self.meta.st.as_raw(),
            self.meta.core.st.as_raw(),
        ]
    }
}

/// `GrindM`'s methods, context and state cell, over `SymM`'s (`GrindM := ReaderT MethodsRef
/// (ReaderT Grind.Context (StateRefT Grind.State SymM))`, `Lean/Meta/Tactic/Grind/Types.lean`).
#[derive(Clone, Copy)]
pub struct GrindM<'a> {
    /// `MethodsRef`, an opaque pointer to `Methods`.
    pub methods: &'a Obj,
    pub ctx: &'a crate::lean::meta::tactic::grind::types::Context,
    pub st: &'a StateRef<crate::lean::meta::tactic::grind::types::GrindState>,
    pub sym: SymM<'a>,
}

impl GrindM<'_> {
    /// The arguments a compiled `GrindM` function takes after its own, borrowed: the methods,
    /// `Grind.Context`, the `Grind.State` cell, then `SymM`'s.
    pub fn abi_args(&self) -> [*mut lean_object; 9] {
        let [a, b, c, d, e, f] = self.sym.abi_args();
        [
            self.methods.as_raw(),
            self.ctx.as_raw(),
            self.st.as_raw(),
            a,
            b,
            c,
            d,
            e,
            f,
        ]
    }

    /// The state cells, outermost first: grind, sym, meta, core.
    pub fn state_cells(&self) -> [*mut lean_object; 4] {
        let [s, m, c] = self.sym.state_cells();
        [self.st.as_raw(), s, m, c]
    }
}

/// `GoalM`'s goal cell, over `GrindM`'s (`GoalM := StateRefT Goal GrindM`).
#[derive(Clone, Copy)]
pub struct GoalM<'a> {
    pub goal: &'a StateRef<crate::lean::meta::tactic::grind::types::Goal>,
    pub grind: GrindM<'a>,
}

impl GoalM<'_> {
    /// The arguments a compiled `GoalM` function takes after its own, borrowed: the goal cell,
    /// then `GrindM`'s.
    pub fn abi_args(&self) -> [*mut lean_object; 10] {
        let [a, b, c, d, e, f, g, h, i] = self.grind.abi_args();
        [self.goal.as_raw(), a, b, c, d, e, f, g, h, i]
    }

    /// The state cells, outermost first: goal, grind, sym, meta, core.
    pub fn state_cells(&self) -> [*mut lean_object; 5] {
        let [g, s, m, c] = self.grind.state_cells();
        [self.goal.as_raw(), g, s, m, c]
    }
}

/// The result of a compiled `EIO ε` function: `Ok(value)` or `Err(error)`.
///
/// # Safety
/// `r` must be an owned `EST.Out ε σ α` whose value is a `T` and whose error is an `E`.
pub unsafe fn eio<T: Handle, E: Handle>(r: *mut lean_object) -> Result<T, E> {
    let out = unsafe { Obj::from_raw(r) };
    let ok = out.tag() == 0;
    let v = unsafe { out.field::<Obj>(0) }.clone().into_raw();
    drop(out);
    if ok {
        Ok(unsafe { T::from_raw(v) })
    } else {
        Err(unsafe { E::from_raw(v) })
    }
}

/// `r` as the `EST.Out` a compiled `EIO ε` function returns (owned): `ok [value]`, tag 0, or
/// `error [error]`, tag 1. The inverse of [`eio`], for the export entries of ported functions.
pub fn eio_out<T: Handle, E: Handle>(r: Result<T, E>) -> *mut lean_object {
    match r {
        Ok(v) => Obj::ctor(0, [crate::obj::into_obj(v)], 0).into_raw(),
        Err(e) => Obj::ctor(1, [crate::obj::into_obj(e)], 0).into_raw(),
    }
}
