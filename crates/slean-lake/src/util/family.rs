//! Port of Lake's `Lake.Util.Family` (`src/lake/Lake/Util/Family.lean`): the casts between a
//! type family and its specific types (`@[macro_inline]`, so compiled callers inline them;
//! Rust callers use these).

#![forbid(unsafe_code)]

use lean_obj::Obj;

/// `Lake.toFamily b`: `cast FamilyOut.fam_eq.symm b` (the same object).
pub fn to_family(b: Obj) -> Obj {
    b
}

/// `Lake.ofFamily b`: `cast FamilyOut.fam_eq b` (the same object).
pub fn of_family(b: Obj) -> Obj {
    b
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, nat, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr2";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.familyDef", module = "Lake.Util.Family")] pub c_l_lake_familydef "Lake.familyDef" = {
        let v161_x_1 = c_l_lake_familydef_closed_24();
        let v159_x_1 = s(" := ");
        let v160_x_1 = ctor(5, [v159_x_1.clone()], 0).finish();
        let v157_x_1 = c_l_lake_familydef_closed_24();
        let v154_x_1 = c_l_lake_familydef_closed_16();
        let v151_x_1 = s(" : ");
        let v153_x_1 = ctor(5, [v151_x_1.clone()], 0).finish();
        let v149_x_1 = c_l_lake_familydef_closed_16();
        let v145_x_1 = s("family_def ");
        let v146_x_1 = ctor(5, [v145_x_1.clone()], 0).finish();
        let v167_x_1 = s("docComment");
        let v168_x_1 = f_l_lean_name_mkstr1(v167_x_1.clone());
        let v143_x_1 = ctor(0, [v168_x_1.clone()], 0).finish();
        let v165_x_1 = s("optional");
        let v143_x_2 = f_l_lean_name_mkstr1(v165_x_1.clone());
        let v146_x_2 = ctor(1, [v143_x_2.clone(), v143_x_1.clone()], 0).finish();
        let v146_x_3 = c_l_lake_familydef_closed_4();
        let v149_x_2 = ctor(2, [v146_x_3.clone(), v146_x_2.clone(), v146_x_1.clone()], 0).finish();
        let v149_x_3 = c_l_lake_familydef_closed_4();
        let v153_x_2 = ctor(2, [v149_x_3.clone(), v149_x_2.clone(), v149_x_1.clone()], 0).finish();
        let v153_x_3 = c_l_lake_familydef_closed_4();
        let v154_x_2 = ctor(2, [v153_x_3.clone(), v153_x_2.clone(), v153_x_1.clone()], 0).finish();
        let v154_x_3 = c_l_lake_familydef_closed_4();
        let v157_x_2 = ctor(2, [v154_x_3.clone(), v154_x_2.clone(), v154_x_1.clone()], 0).finish();
        let v157_x_3 = c_l_lake_familydef_closed_4();
        let v160_x_2 = ctor(2, [v157_x_3.clone(), v157_x_2.clone(), v157_x_1.clone()], 0).finish();
        let v160_x_3 = c_l_lake_familydef_closed_4();
        let v161_x_2 = ctor(2, [v160_x_3.clone(), v160_x_2.clone(), v160_x_1.clone()], 0).finish();
        let v161_x_3 = c_l_lake_familydef_closed_4();
        let v163_x_1 = ctor(2, [v161_x_3.clone(), v161_x_2.clone(), v161_x_1.clone()], 0).finish();
        let v163_x_2 = nat(1022);
        let v152_x_1 = s("familyDef");
        let v152_x_2 = s("Lake");
        let v163_x_3 = f_l_lean_name_mkstr2(v152_x_2.clone(), v152_x_1.clone());
        ctor(3, [v163_x_3.clone(), v163_x_2.clone(), v163_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lake_familydef_closed_16 "Lake.familyDef._closed_16" = { let v148_x_1 = s("ident"); let x_1 = f_l_lean_name_mkstr1(v148_x_1.clone()); ctor(0, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_lake_familydef_closed_24 "Lake.familyDef._closed_24" = {
        let x_1 = nat(0);
        let v156_x_1 = s("term");
        let x_2 = f_l_lean_name_mkstr1(v156_x_1.clone());
        ctor(7, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lake_familydef_closed_4 "Lake.familyDef._closed_4" = { let x_1 = s("andthen"); f_l_lean_name_mkstr1(x_1.clone()) } }
}
