//! Lean module `Lean.Elab.Tactic.Do.Internal.VCGen.FrameProc`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Elab.Tactic.Do.Internal.VCGen.FrameProc")]
pub struct FrameProc {
    prog: crate::init::prelude::Name,
    mk_op_app_m: lean_obj::Obj,
    resource_ty: lean_obj::Obj,
    op: LatticeOp,
    proc: crate::Option<lean_obj::Obj>,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.Do.Internal.VCGen.FrameProcs")]
pub struct FrameProcs {
    by_prog: crate::lean_std::data::hash_map::basic::HashMap<crate::init::prelude::Name, FrameProc>,
    lattice_ops:
        crate::lean_std::data::hash_map::basic::HashMap<crate::init::prelude::Name, LatticeOp>,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.Do.Internal.VCGen.LatticeOp")]
pub struct LatticeOp {
    head: crate::init::prelude::Name,
    num_const: lean_obj::Nat,
    rewrites: lean_obj::LArray<crate::init::prelude::Name>,
    #[lean("terminal?")]
    terminal_q: crate::Option<crate::init::prelude::Name>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct LatticeOp;
    pub struct FrameProc;
    pub struct FrameProcs;
}
