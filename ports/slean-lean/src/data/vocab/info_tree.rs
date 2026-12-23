//! Lean.Elab.InfoTree.Types (src/Lean/Elab/InfoTree/Types.lean; runtime's, from elab-do).

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};

/// `setInfoState s : m Unit`: `modifyInfoState fun _ => s` (a `MonadInfoTree m` instance's fields:
/// `getInfoState`, `modifyInfoState`).
#[lean_obj::lean_export("Lean.Elab.setInfoState", erased = [0], red_arg(x1, x2))]
pub fn set_info_state(
    inst: lean_types::lean::elab::info_tree::types::MonadInfoTree<Obj>,
    s: lean_types::lean::elab::info_tree::types::InfoState,
) -> Obj {
    let modify = Closure::cast_ref(
        inst.as_obj()
            .ctor()
            .expect("a MonadInfoTree instance")
            .field(1),
    )
    .clone();
    let f = Closure::from_fn_with(vec![s.into_obj()], 1, |c, _| c[0].take());
    modify.apply1(f.into_obj())
}

// `instMonadInfoTreeOfMonadLift` (src/Lean/Elab/InfoTree/Types.lean): `MonadInfoTree` through a
// `MonadLift`.

lean_obj::import! {
    pap fn info_tree_lift_lam(modify_info_state: lean_obj::Obj, lift: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l_Lean_Elab_instMonadInfoTreeOfMonadLift___redArg___lam__0" / 3;
}

/// `instMonadInfoTreeOfMonadLift` (`[MonadLift m n] [MonadInfoTree m] : MonadInfoTree n`):
/// `getInfoState` lifted (`liftM`), `modifyInfoState f` as `liftM (modifyInfoState f)`.
#[lean_obj::lean_export("Lean.Elab.instMonadInfoTreeOfMonadLift", erased = [0, 1], red_arg(x2, x3))]
pub fn inst_monad_info_tree_of_monad_lift(
    lift: lean_types::init::prelude::MonadLift<lean_obj::Obj>,
    inst: lean_types::lean::elab::info_tree::types::MonadInfoTree<lean_obj::Obj>,
) -> lean_types::lean::elab::info_tree::types::MonadInfoTree<lean_obj::Obj> {
    use lean_types::lean::elab::info_tree::types::{MonadInfoTree, MonadInfoTreeApi as _};
    let lift = lean_obj::Value::into_obj(lift);
    let get = lean_obj::closure::Closure::cast_ref(&lift)
        .apply2(lean_obj::Obj::boxed(0), inst.get_info_state().clone());
    MonadInfoTree::mk(
        get,
        lean_obj::Value::into_obj(info_tree_lift_lam(inst.modify_info_state().clone(), lift)),
    )
}

/// `instMonadInfoTreeOfMonadLift`'s `modifyInfoState f`: `liftM (modifyInfoState f)`.
#[lean_obj::lean_export("Lean.Elab.instMonadInfoTreeOfMonadLift._redArg._lam_0")]
pub fn inst_monad_info_tree_of_monad_lift_lam_0(
    modify_info_state: lean_obj::Obj,
    lift: lean_obj::Obj,
    f: lean_obj::Obj,
) -> lean_obj::Obj {
    let x = lean_obj::closure::Closure::from_obj(modify_info_state).into_apply1(f);
    lean_obj::closure::Closure::from_obj(lift).into_apply2(lean_obj::Obj::boxed(0), x)
}
