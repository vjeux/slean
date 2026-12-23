//! Port of Lake's `Lake.Config.Context` (`src/lake/Lake/Config/Context.lean`): running the
//! `LakeT`/`LakeM` readers on a `Lake.Context` (a context is its workspace).

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};

/// `Lake.LakeT.run ctx self`: `ReaderT.run self ctx`.
#[lean_obj::lean_export("Lake.LakeT.run", erased = [0, 1], red_arg(x2, x3))]
pub fn lake_t_run(ctx: Obj, x: Obj) -> Obj {
    Closure::from_obj(x).into_apply(vec![ctx])
}

/// `Lake.LakeM.run ctx self`: `(ReaderT.run self ctx).run` (`Id`).
#[lean_obj::lean_export("Lake.LakeM.run", erased = [0], red_arg(x1, x2))]
pub fn lake_m_run(ctx: Obj, x: Obj) -> Obj {
    Closure::from_obj(x).into_apply(vec![ctx])
}
