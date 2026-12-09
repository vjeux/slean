//! Port of Lake's `Lake.Config.LakeConfig` (`src/lake/Lake/Config/LakeConfig.lean`): the cache
//! service kinds of Lake's own configuration. The configuration structures are the original's.
//! Lake code is not under a heartbeat budget.
//!
//! `CacheServiceKind`: 0 `undef`, 1 `reservoir`, 2 `s3`.

#![forbid(unsafe_code)]

use lean_obj::{LString, Obj};
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;

/// `Lake.CacheServiceKind.ofString?`: `reservoir` or `s3`.
pub fn cache_service_kind_of_string_q(s: &LString) -> LOption<Obj> {
    match s.as_str() {
        "reservoir" => LOption::some(Obj::boxed(1)),
        "s3" => LOption::some(Obj::boxed(2)),
        _ => LOption::none(),
    }
}
