//! Universe instantiation of constants (Lean.Environment: `ConstantVal.instantiateTypeLevelParams`,
//! `ConstantInfo.instantiateTypeLevelParams`, `ConstantInfo.instantiateValueLevelParams!`), on
//! elaboration paths: allocations are those of `Expr.instantiateLevelParams`.

use super::MODULE;
use crate::lean::data::Obj;
use slean_rt::lean::*;

unsafe extern "C" {
    // `Lean.Util.InstantiateLevelParams`: `e` borrowed, the parameters and levels owned.
    fn l_Lean_Expr_instantiateLevelParams(e: Obj, ps: Obj, us: Obj) -> Obj;
    // `Lean.Declaration` (`c` borrowed).
    fn l_Lean_ConstantInfo_toConstantVal(c: Obj) -> Obj;
    fn l_Lean_ConstantInfo_value_x21(c: Obj, allow_opaque: u8) -> Obj;
    fn l_Lean_ConstantInfo_levelParams(c: Obj) -> Obj;
}

entry!(obj "Lean.ConstantVal.instantiateTypeLevelParams"; fn l_Lean_ConstantVal_instantiateTypeLevelParams(c: Obj, ls: Obj) owned [c, ls] {
    // `c.type.instantiateLevelParams c.levelParams ls` (`ConstantVal`: name, levelParams, type)
    let params = lean_ctor_get(c, 1);
    lean_inc(params);
    let ty = lean_ctor_get(c, 2);
    lean_inc_ref(ty);
    lean_dec_ref(c);
    let r = l_Lean_Expr_instantiateLevelParams(ty, params, ls);
    lean_dec_ref(ty);
    r
});

entry!(obj "Lean.ConstantInfo.instantiateTypeLevelParams"; fn l_Lean_ConstantInfo_instantiateTypeLevelParams(c: Obj, ls: Obj) owned [ls] {
    l_Lean_ConstantVal_instantiateTypeLevelParams(l_Lean_ConstantInfo_toConstantVal(c), ls)
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ConstantInfo_instantiateTypeLevelParams___boxed(
    c: Obj,
    ls: Obj,
) -> Obj {
    unsafe {
        let r = l_Lean_ConstantInfo_instantiateTypeLevelParams(c, ls);
        lean_dec_ref(c);
        r
    }
}

entry!(obj "Lean.ConstantInfo.instantiateValueLevelParams!"; fn l_Lean_ConstantInfo_instantiateValueLevelParams_x21(c: Obj, ls: Obj, allow_opaque: u8) owned [ls] {
    // `(c.value! allowOpaque).instantiateLevelParams c.levelParams ls`
    let value = l_Lean_ConstantInfo_value_x21(c, allow_opaque);
    let params = l_Lean_ConstantInfo_levelParams(c);
    let r = l_Lean_Expr_instantiateLevelParams(value, params, ls);
    lean_dec_ref(value);
    r
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ConstantInfo_instantiateValueLevelParams_x21___boxed(
    c: Obj,
    ls: Obj,
    allow_opaque: Obj,
) -> Obj {
    unsafe {
        let r = l_Lean_ConstantInfo_instantiateValueLevelParams_x21(
            c,
            ls,
            lean_unbox(allow_opaque) as u8,
        );
        lean_dec_ref(c);
        r
    }
}

/// The entry points defined here, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_ConstantVal_instantiateTypeLevelParams as *const (),
        l_Lean_ConstantInfo_instantiateTypeLevelParams___boxed as *const (),
        l_Lean_ConstantInfo_instantiateValueLevelParams_x21___boxed as *const (),
    ]
}
