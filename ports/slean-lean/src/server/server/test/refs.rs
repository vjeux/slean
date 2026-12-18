//! Port of Lean v4.37.0's `src/Lean/Server/Test/Refs.lean` (Copyright Lean FRO, Apache 2.0): the
//! constants of the server's reference-finding test declarations. Each is `Test6.mk`, the only
//! constructor of a field-less inductive: its scalar 0.

use lean_obj::Obj;

/// `Lean.Server.Test.Refs.test7 : Test6 := .mk`.
#[lean_obj::lean_export("Lean.Server.Test.Refs.test7", module = "Lean.Server.Test.Refs")]
pub fn test7() -> Obj {
    Obj::boxed(0)
}

/// `test8 : Test6 := .mk`.
#[lean_obj::lean_export("Lean.Server.Test.Refs.test8", module = "Lean.Server.Test.Refs")]
pub fn test8() -> Obj {
    Obj::boxed(0)
}

/// `test9 := test7`.
#[lean_obj::lean_export("Lean.Server.Test.Refs.test9", module = "Lean.Server.Test.Refs")]
pub fn test9() -> Obj {
    test7()
}

/// `test10 := test9`.
#[lean_obj::lean_export("Lean.Server.Test.Refs.test10", module = "Lean.Server.Test.Refs")]
pub fn test10() -> Obj {
    test9()
}
