//! Port of Lake's `Lake.Config.Script` (`src/lake/Lake/Config/Script.lean`): running a script.
//!
//! Layout: `Script.mk name fn doc?`; `ScriptM` is `LakeT IO` (the context, then the world).

#![forbid(unsafe_code)]

use lean_obj::{Obj, Value};

/// `Lake.Script.run args self`: `self.fn args` (in `ScriptM`, on the context).
pub fn script_run(
    args: lean_types::List<lean_obj::LString>,
    script: Obj,
    ctx: &Obj,
) -> Result<lean_types::Boxed<u32>, Obj> {
    let f = script.ctor().expect("a Script").field(1).clone();
    let r = lean_obj::closure::Closure::cast_ref(&f).apply(vec![
        args.into_obj(),
        ctx.clone(),
        Obj::boxed(0),
    ]);
    lean_obj::closure::decode_est_out(r).map(lean_types::Boxed::from_obj)
}
