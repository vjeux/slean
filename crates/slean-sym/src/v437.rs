//! v4.37 declarations that Sym's ported code calls but slean does not port: their compiled
//! originals (spec 036 FR4).

#![forbid(unsafe_code)]

use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, FVarId};
use lean_types::monad::SymM;

lean_obj::import! {
    /// `getLetValueS? fvarId` (Lean/Meta/Sym/SymM.lean): the let-variable's value, maximally shared.
    pub fn get_let_value_s_q(m: &mut SymM<'_>, fvar_id0: FVarId) -> core::result::Result<lean_types::Option<Expr>, Exception> = "l_Lean_Meta_Sym_getLetValueS_x3f"(fvar_id0, m..6);
    /// `instantiateAssignedMVarHeadS? e` (Lean/Meta/Sym/InstantiateMVarsS.lean): `e` with an assigned
    /// metavariable head replaced by its value and beta-reduced.
    pub fn instantiate_assigned_mvar_head_s_q(m: &mut SymM<'_>, e0: Expr) -> core::result::Result<lean_types::Option<Expr>, Exception> = "l_Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f"(e0, m..6);
}
