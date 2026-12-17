//! Port of Lake's `Lake.Load.Lean` (`src/lake/Lake/Load/Lean.lean`): a Lean configuration file
//! elaborated and its Lake configuration extracted. Both steps are the originals'. Lake code is
//! not under a heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::Obj;

pub mod elab;
pub mod eval;

lean_obj::import! {
    /// `Lake.importConfigFile` (LogIO)
    fn import_config_file(cfg: Obj, log: Obj) -> Obj = "l_Lake_importConfigFile";
    /// `Lake.LakefileConfig.loadFromEnv` (LogIO)
    fn load_from_env(env: Obj, opts: Obj, log: Obj) -> Obj = "l_Lake_LakefileConfig_loadFromEnv";
}

/// `Lake.loadLeanConfig cfg`: `importConfigFile cfg` then `LakefileConfig.loadFromEnv` with the
/// configuration's Lean options, a `LogIO` computation.
#[lean_obj::lean_export("Lake.loadLeanConfig", world, boxed)]
pub fn load_lean_config(cfg: Obj, log: Obj) -> Obj {
    // spec 031 FR85: elaborating a `lakefile.lean` needs Lean's frontend.
    crate::lake_main::ensure_frontend();
    let lean_opts = cfg.ctor().expect("a LoadConfig").field(13).clone();
    let r = import_config_file(cfg, log);
    let c = r.ctor().expect("an EResult");
    if c.tag() != 0 {
        return r;
    }
    let (env, log) = (c.field(0).clone(), c.field(1).clone());
    load_from_env(env, lean_opts, log)
}
