//! The compiled lambdas of hand-written instances in Lean v4.36.0's `src/Lean/Meta/
//! AbstractMVars.lean`, `SynthInstance.lean` and `Instances.lean` (Copyright Microsoft
//! Corporation, Apache 2.0). Their instance objects are FR46 generated constants (paps of these
//! lambdas), so the all-Rust link needs the lambdas themselves (spec 016 FR46).

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::ProdApi as _;

/// `getMCtx := return (← get).mctx` at a `StateM` whose state holds the context in field
/// `idx`: `(s.mctx, s)`, the state given twice (borrowed, then owned) as the compiled code does.
fn get_mctx(s: &Obj, s_owned: Obj, idx: usize) -> Obj {
    let mctx = s.ctor().expect("a state structure").field(idx).clone();
    lean_types::Prod::<Obj, Obj>::new(mctx, s_owned).into_obj()
}

/// `modifyMCtx f := modify fun s => { s with mctx := f s.mctx }`: `((), s')`, the field moved
/// out of an exclusive state, updated and put back (a shared one is copied first).
fn modify_mctx(f: Obj, s: Obj, idx: usize) -> Obj {
    let mut s = s;
    {
        let mut c = s.make_mut().expect("a state structure");
        let m = c.take(idx);
        c.set(idx, Closure::from_obj(f).apply1(m));
    }
    lean_types::Prod::<Obj, Obj>::new(Obj::boxed(0), s).into_obj()
}

/// `AbstractMVars.instMonadMCtxM._lam_0` (AbstractMVars.lean:32): `getMCtx`, `mctx` being
/// `State`'s field 2.
pub fn abstract_mvars_get_mctx(s: &Obj, s_owned: Obj) -> Obj {
    get_mctx(s, s_owned, 2)
}

/// `AbstractMVars.instMonadMCtxM._lam_1` (AbstractMVars.lean:33): `modifyMCtx`.
pub fn abstract_mvars_modify_mctx(f: Obj, s: Obj) -> Obj {
    modify_mctx(f, s, 2)
}

/// `SynthInstance.MkTableKey.instMonadMCtxM._lam_0` (SynthInstance.lean:114): `getMCtx`,
/// `mctx` being `MkTableKey.State`'s field 3.
pub fn mk_table_key_get_mctx(s: &Obj, s_owned: Obj) -> Obj {
    get_mctx(s, s_owned, 3)
}

/// `SynthInstance.MkTableKey.instMonadMCtxM._lam_1` (SynthInstance.lean:115): `modifyMCtx`.
pub fn mk_table_key_modify_mctx(f: Obj, s: Obj) -> Obj {
    modify_mctx(f, s, 3)
}

/// `instBEqInstanceEntry._lam_0 e₁ e₂` (Instances.lean:67): `e₁.val == e₂.val` (Expr.eqv).
pub fn inst_beq_instance_entry(a: &Obj, b: &Obj) -> u8 {
    use lean_types::lean::meta::instances::{InstanceEntry, InstanceEntryApi as _};
    (InstanceEntry::cast_ref(a).val() == InstanceEntry::cast_ref(b).val()) as u8
}
