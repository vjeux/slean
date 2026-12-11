//! Lean.Elab.InfoTree.Types (src/Lean/Elab/InfoTree/Types.lean; runtime's, from elab-do).

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};

/// `setInfoState s : m Unit`: `modifyInfoState fun _ => s` (a `MonadInfoTree m` instance's fields:
/// `getInfoState`, `modifyInfoState`).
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
    let f = Closure::from_fn_with(vec![s.into_obj()], 1, |c, _| c[0].clone());
    modify.apply1(f.into_obj())
}
