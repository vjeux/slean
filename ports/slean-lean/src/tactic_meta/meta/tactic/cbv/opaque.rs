//! `Lean.Meta.Tactic.Cbv.Opaque` (`Lean/Meta/Tactic/Cbv/Opaque.lean`): the `@[cbv_opaque]`
//! declarations, which `cbv` does not unfold.
//!
//! The extension and the attribute's registration (with its `add`/`erase` closures) stay the
//! compiled module's initializers.

use crate::core::rt::core_m::{CoreOps, CoreResult};
use lean_obj::statics::LeanLazy;
use lean_types::init::prelude::{Inhabited, InhabitedApi, Name};
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::monad::CoreM;
use slean_rt::containers::HashSetExt;

static INST_INHABITED: LeanLazy<Inhabited<HashSet<Name>>> =
    LeanLazy::new(|| Inhabited::mk(HashSet::empty()));

/// `cbvOpaqueExt.getState env`.
fn state(c: &mut CoreM<'_>) -> HashSet<Name> {
    let ext = crate::tactic_meta::ext::scoped_ext::<Name, Name, HashSet<Name>>(
        crate::lean_globals::lean::meta::tactic::cbv::opaque::CBV_OPAQUE_EXT.get(),
    );
    crate::tactic_meta::ext::scoped_get_state(INST_INHABITED.get(), &ext, c.env())
}

/// `cbvOpaque`: the `@[cbv_opaque]` declarations.
pub fn cbv_opaque(c: &mut CoreM<'_>) -> CoreResult<HashSet<Name>> {
    Ok(state(c))
}

/// `isCbvOpaque name`.
pub fn is_cbv_opaque(c: &mut CoreM<'_>, name: &Name) -> CoreResult<bool> {
    Ok(state(c).contains(name))
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.Tactic.Cbv.cbvOpaque", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
    pub fn cbv_opaque(c: &mut CoreM<'_>) -> CoreResult<HashSet<Name>> {
        crate::tactic_meta::init_ports();
        super::cbv_opaque(c)
    }

    #[lean_obj::lean_export("Lean.Meta.Tactic.Cbv.isCbvOpaque", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
    pub fn is_cbv_opaque(c: &mut CoreM<'_>, name: &Name) -> CoreResult<bool> {
        crate::tactic_meta::init_ports();
        super::is_cbv_opaque(c, name)
    }
}
