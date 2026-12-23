//! Init/WFExtrinsicFix.lean (Lean 4, Apache 2.0) (spec 002 FR29): `WellFounded.opaqueFix₃`, the
//! loop `opaqueFix₃ R F a b c = F a b c (fun a b c _ => opaqueFix₃ R F a b c)`.

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};

/// `WellFounded.opaqueFix₃._redArg F a b c`: `F a b c` with the recursive call (`_lam_0`) as its
/// last argument.
#[lean_obj::lean_export("WellFounded.opaqueFix₃._redArg")]
pub fn opaque_fix3_red_arg(f: Obj, a: Obj, b: Obj, c: Obj) -> Obj {
    let rec = Closure::from_fn_with(vec![f.clone()], 4, |cs, mut args| {
        let _proof = args.pop();
        let c = args.pop().expect("c");
        let b = args.pop().expect("b");
        let a = args.pop().expect("a");
        opaque_fix3_lam_0(cs[0].take(), a, b, c)
    });
    Closure::from_obj(f).into_apply(vec![a, b, c, rec.into_obj()])
}

/// The recursive call (`_redArg._lam_0`): `opaqueFix₃ R F a b c` (the proof unused).
#[lean_obj::lean_export("WellFounded.opaqueFix₃._redArg._lam_0", erased = [4])]
pub fn opaque_fix3_lam_0(f: Obj, a: Obj, b: Obj, c: Obj) -> Obj {
    opaque_fix3_red_arg(f, a, b, c)
}
