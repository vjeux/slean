//! Port of Lean v4.37.0's `src/Lean/Meta/Sym/Arith/Types.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): the arithmetic classification state, kept in the `SymM`
//! extension `arithExt`, and its exponent threshold.
//!
//! The structures are lean-types' views; `modifyArithState` and `withExpThreshold` take Rust
//! closures ([`modify_arith_state`], [`with_exp_threshold`]), their exports Lean closures. Safe code over lean-types handles; its C
//! entries are generated (by its `#[lean_export]` attributes).

use crate::sym::loose_bvars_s::small;
use lean_obj::{LArray, Nat, Obj};
use lean_types::lean::exception::Exception;
use lean_types::lean::meta::sym::arith::types::State;
use lean_types::lean::meta::sym::sym_m::SymExtensionApi;
use lean_types::monad::SymM;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

/// `arithExt`'s index in `Sym.State.extensions`.
fn ext_id() -> usize {
    small(
        crate::lean_globals::lean::meta::sym::arith::types::ARITH_EXT
            .get()
            .id(),
    )
}

/// `getArithState`: `arithExt.getState` (`extensions[arithExt.id]!`).
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.getArithState", boxed, red_arg(x1 borrowed, x4 borrowed, void), red_arg_boxed)]
pub fn get_arith_state(s: &mut SymM<'_>) -> Res<State> {
    let id = ext_id();
    let st = s.with_state(|st| st.extensions().get(id).cloned());
    match st {
        Some(v) => Ok(State::from_obj(v)),
        None => {
            crate::sym::sym_m::lean_panic("Error: index out of bounds");
            Ok(State::from_obj(Obj::boxed(0)))
        }
    }
}

/// `modifyArithState f`: `arithExt.modifyState f` (`extensions.modify arithExt.id`).
pub fn modify_arith_state(s: &mut SymM<'_>, f: impl FnOnce(State) -> State) {
    let id = ext_id();
    s.state().update(|st| {
        let exts = st.extensions().clone();
        let st = st.with_extensions(LArray::new());
        if id >= exts.len() {
            return st.with_extensions(exts);
        }
        let mut v: Vec<Obj> = exts.iter().cloned().collect();
        drop(exts);
        let old = std::mem::replace(&mut v[id], Obj::boxed(0));
        v[id] = f(State::from_obj(old)).into_obj();
        st.with_extensions(LArray::from_vec(v))
    });
}

/// `getExpThreshold`.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.getExpThreshold", boxed, red_arg(x1 borrowed, x4 borrowed, void), red_arg_boxed)]
pub fn get_exp_threshold(s: &mut SymM<'_>) -> Res<Nat> {
    Ok(get_arith_state(s)?.exp().clone())
}

/// `setExpThreshold exp`.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.setExpThreshold", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn set_exp_threshold(s: &mut SymM<'_>, exp: Nat) -> Res<()> {
    modify_arith_state(s, |st| st.with_exp(exp));
    Ok(())
}

/// `withExpThreshold exp k`: `k` with the exponent threshold `exp`, the old one restored
/// whatever `k` does.
pub fn with_exp_threshold<T>(
    s: &mut SymM<'_>,
    exp: Nat,
    k: impl FnOnce(&mut SymM<'_>) -> Res<T>,
) -> Res<T> {
    let old = get_arith_state(s)?.exp().clone();
    set_exp_threshold(s, exp)?;
    let r = k(s);
    set_exp_threshold(s, old)?;
    r
}

/// The export of `modifyArithState f` (`f` a Lean closure).
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.modifyArithState", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn entry_modify_arith_state(s: &mut SymM<'_>, f: Obj) -> Res<()> {
    use lean_obj::Value as _;
    let f = lean_obj::closure::Closure::from_obj(f);
    modify_arith_state(s, |st| State::from_obj(f.into_apply1(st.into_obj())));
    Ok(())
}

/// The export of `withExpThreshold exp k` (`k` a `SymM` closure).
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.withExpThreshold", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn entry_with_exp_threshold(s: &mut SymM<'_>, exp: Nat, k: Obj) -> Res<Obj> {
    use lean_obj::Value as _;
    let k = lean_obj::closure::Closure::from_obj(k);
    with_exp_threshold(s, exp, |s| {
        k.into_call(s, Vec::new())
            .map_err(lean_types::lean::exception::Exception::from_obj)
    })
}
