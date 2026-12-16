//! C exports of `instantiateExprMVars`'s and `instantiateLevelMVars`'s kernels (Lean v4.36.0's
//! `src/library/instantiate_mvars.cpp`), ported in [`slean_leanobj::instantiate_mvars`].

use slean_leanobj::obj::*;

lean_obj::export! {
    native fn lean_instantiate_expr_mvars(m: ObjRef, e: Expr) -> ObjRef = slean_leanobj::instantiate_mvars::run_instantiate_all;
    native fn lean_instantiate_level_mvars(m: ObjRef, l: Level) -> ObjRef = slean_leanobj::instantiate_mvars::run_instantiate_level;
}
