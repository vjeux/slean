//! `Init.Control.Basic` (src/Init/Control/Basic.lean): `controlAt` and `control`, over the
//! dictionaries they take.

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::init::control::basic::{MonadControlT, MonadControlTApi as _};
use lean_types::init::prelude::{Bind, BindApi as _};

/// `controlAt m f`: `liftWith f >>= restoreM`.
#[lean_obj::lean_export("controlAt", erased = [0, 1, 4], red_arg(x2, x3, x5))]
pub fn control_at(inst: MonadControlT<Obj, Obj>, bind: Bind<Obj>, f: Obj) -> Obj {
    let lifted = Closure::cast_ref(inst.lift_with()).apply2(Obj::boxed(0), f);
    let restore = Closure::from_fn_with(vec![inst.restore_m().clone()], 1, |caps, args| {
        Closure::cast_ref(&caps[0]).apply2(Obj::boxed(0), args[0].clone())
    });
    Closure::cast_ref(bind.bind()).apply4(Obj::boxed(0), Obj::boxed(0), lifted, restore.into_obj())
}

/// `control f`: `controlAt m f`.
#[lean_obj::lean_export("control", erased = [0, 1, 4], red_arg(x2, x3, x5))]
pub fn control(inst: MonadControlT<Obj, Obj>, bind: Bind<Obj>, f: Obj) -> Obj {
    control_at(inst, bind, f)
}
