//! Port of Lake's `Lake.Build.Context` (`src/lake/Lake/Build/Context.lean`): the build
//! configuration's progress setting and the job queue. The monadic getters stay compiled.
//!
//! A `BuildConfig` holds four objects (`toLogConfig`, `outputsFile?`, `leanOptOverrides`,
//! `macosxDeploymentTarget?`), then the bytes `oldMode`, `trustHash`, `noBuild`, `verbosity`
//! (`quiet` 0, `normal` 1, `verbose` 2) and `showSuccess`.

use lean_obj::{LArray, Obj, Value};

/// `Lake.BuildConfig.showProgress`: `(noBuild ∧ verbosity == verbose) ∨ verbosity != quiet`.
#[lean_obj::lean_export("Lake.BuildConfig.showProgress", boxed)]
pub fn show_progress(cfg: &Obj) -> bool {
    let c = cfg.ctor().expect("a BuildConfig");
    let (no_build, verbosity) = (c.u8(2) != 0, c.u8(3));
    (no_build && verbosity == 2) || verbosity != 0
}

lean_obj::import! {
    /// `ST.Prim.mkRef`.
    fn st_mk_ref(a: Obj) -> Obj = "lean_st_mk_ref";
}

/// `Lake.mkJobQueue`: a new, empty job queue.
#[lean_obj::lean_export("Lake.mkJobQueue", world, boxed)]
pub fn mk_job_queue() -> Obj {
    st_mk_ref(LArray::<Obj>::new().into_obj())
}
