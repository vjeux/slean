//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.Meta.Grind.instInhabitedMethods.default._lam_0`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lean.Meta.Grind.instInhabitedMethods.default._lam_0", world, boxed)]
pub fn lean_meta_grind_inst_inhabited_methods_default_lam_0(_x_1: &lean_obj::Obj, _x_2: &lean_obj::Obj,
        _x_3: &lean_obj::Obj, _x_4: &lean_obj::Obj, _x_5: &lean_obj::Obj, _x_6: &lean_obj::Obj, _x_7: &lean_obj::Obj,
        _x_8: &lean_obj::Obj, _x_9: &lean_obj::Obj, _x_10: &lean_obj::Obj, _x_11: &lean_obj::Obj) -> lean_obj::Obj {
    let x_13: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_14: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_13.clone()], 0).finish();
    x_14
}
/// `Lean.Meta.Grind.instInhabitedSolverExtension`: a derived instance of a parametric type.
#[lean_obj::lean_export("Lean.Meta.Grind.instInhabitedSolverExtension", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_meta_grind_inst_inhabited_solver_extension() -> lean_obj::Obj {
    lean_meta_grind_inst_inhabited_solver_extension_default()
}
/// `Lean.Meta.Grind.instInhabitedSolverExtension.default`: id `0`, a `mkInitial` failing with
/// `(Inhabited.default for IO.Error)`, disabled, handlers that do nothing (`mbtc`/`check`
/// returning `false`), the action running `kna`. Its closures are Rust closures (the default
/// is only a panic fallback, never stored in the environment).
#[lean_obj::lean_export("Lean.Meta.Grind.instInhabitedSolverExtension.default", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_meta_grind_inst_inhabited_solver_extension_default() -> lean_obj::Obj {
    static V: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
        use crate::grind::types_solvers as ts;
        use lean_types::lean::meta::tactic::grind::types::{SolverExtension, SolverExtensionApi as _};
        let mk_initial = lean_obj::closure::Closure::from_fn(1, |_| {
            let err = lean_obj::Obj::new_ctor(
                18,
                [lean_obj::Value::into_obj(lean_obj::LString::new(
                    "(`Inhabited.default` for `IO.Error`)",
                ))],
                0,
            )
            .finish();
            lean_obj::Obj::new_ctor(1, [err], 0).finish()
        });
        lean_obj::Value::into_obj(SolverExtension::<lean_obj::Obj>::mk(
            lean_obj::Nat::small(0),
            lean_obj::Value::into_obj(mk_initial),
            ts::enabled_by(|_| false),
            ts::default_return_unit2(),
            ts::default_return_unit2(),
            ts::default_return_unit2(),
            ts::default_return_false(),
            ts::default_action(),
            ts::default_return_false(),
            ts::default_return_unit(),
            <lean_types::Option<lean_obj::Obj> as lean_types::OptionApi<_>>::none(),
        ))
    });
    V.get().clone()
}
}
