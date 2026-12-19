//! Port of Lean v4.36.0's `Lean.Meta.Tactic.Grind.BVDecide.Types`
//! (Lean/Meta/Tactic/Grind/BVDecide/Types.lean): the bit-blaster's caches in the goal, as the
//! state of its solver extension `bvExt` (the module's global, registered by its initializer).

use crate::grind::handles::Res;
use lean_obj::Obj;
use lean_types::lean::meta::tactic::grind::bv_decide::types::Caches;
use lean_types::lean::meta::tactic::grind::types::SolverExtension;
use lean_types::monad::GoalM;

lean_obj::global! {
    /// `bvExt : SolverExtension Caches`.
    pub static BV_EXT: SolverExtension<Obj> = "l_Lean_Meta_Grind_BVDecide_bvExt";
}

/// `getCaches`: `bvExt.getState`.
#[lean_obj::lean_export("Lean.Meta.Grind.BVDecide.getCaches", boxed, red_arg(x0 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn get_caches(g: &mut GoalM<'_>) -> Res<Caches> {
    crate::grind::solver_ext::solver_extension_get_state(g, BV_EXT.get()).map(Caches::from_obj)
}

/// `setCaches caches`: `bvExt.modifyState fun _ => caches`.
#[lean_obj::lean_export("Lean.Meta.Grind.BVDecide.setCaches", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
pub fn set_caches(g: &mut GoalM<'_>, caches: Caches) -> Res<()> {
    let caches = caches.into_obj();
    crate::grind::solver_ext::solver_extension_modify_state(g, BV_EXT.get(), move |_| caches);
    Ok(())
}
