//! Port of Lake's `Lake.Config.Context` (`src/lake/Lake/Config/Context.lean`): running the
//! `LakeT`/`LakeM` readers on a `Lake.Context` (a context is its workspace).

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};

/// `Lake.LakeT.run ctx self`: `ReaderT.run self ctx`.
pub fn lake_t_run(ctx: Obj, x: Obj) -> Obj {
    Closure::cast_ref(&x).apply(vec![ctx])
}

/// `Lake.LakeM.run ctx self`: `(ReaderT.run self ctx).run` (`Id`).
pub fn lake_m_run(ctx: Obj, x: Obj) -> Obj {
    Closure::cast_ref(&x).apply(vec![ctx])
}
