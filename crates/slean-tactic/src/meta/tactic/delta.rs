//! `Lean.Meta.Tactic.Delta` (`Lean/Meta/Tactic/Delta.lean`): `MVarId.deltaTarget` and
//! `MVarId.deltaLocalDecl`.
//!
//! Not ported yet (the compiled originals run): `delta?` and `deltaExpand`, a `Core.transform`.

use crate::meta::tactic::replace::{change, change_local_decl};
use crate::meta::tactic::util::{check_not_assigned, get_type};
use crate::names;
use lean_obj::{LeanStatic, Obj};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{FVarId, MVarId};
use lean_types::monad::MetaM;
use slean_meta::basic::{LocalDeclExt, MetaOps};
use slean_meta::imports::MetaResult;

static NAME_DELTA: LeanStatic<Name> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    NAME_DELTA.set(names::simple("delta"));
}

/// `mvarId.deltaTarget p`: the target delta-expanded at the constants satisfying `p` (a Lean
/// closure `Name → Bool`).
pub fn delta_target(m: &mut MetaM<'_>, mvar_id: &MVarId, p: &Obj) -> MetaResult<MVarId> {
    m.with_mvar_context(mvar_id, |m| {
        check_not_assigned(m, mvar_id, NAME_DELTA.get())?;
        let ty = get_type(m, mvar_id)?;
        let t2 = lean_calls::lean::meta::tactic::delta::delta_expand(
            m.inner_mut(),
            ty,
            p.clone(),
            false,
        )?;
        change(m, mvar_id, t2, false)
    })
}

/// `mvarId.deltaLocalDecl fvarId p`.
pub fn delta_local_decl(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    fvar_id: &FVarId,
    p: &Obj,
) -> MetaResult<MVarId> {
    m.with_mvar_context(mvar_id, |m| {
        check_not_assigned(m, mvar_id, NAME_DELTA.get())?;
        let ty = m.get_fvar_decl(fvar_id)?.type_().clone();
        let t2 = lean_calls::lean::meta::tactic::delta::delta_expand(
            m.inner_mut(),
            ty,
            p.clone(),
            false,
        )?;
        change_local_decl(m, mvar_id, fvar_id, t2, false)
    })
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    pub fn delta_target(m: &mut MetaM<'_>, mvar_id: MVarId, p: Obj) -> MetaResult<MVarId> {
        crate::init_ports();
        super::delta_target(m, &mvar_id, &p)
    }

    pub fn delta_local_decl(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        fvar_id: FVarId,
        p: Obj,
    ) -> MetaResult<MVarId> {
        crate::init_ports();
        super::delta_local_decl(m, &mvar_id, &fvar_id, &p)
    }
}
