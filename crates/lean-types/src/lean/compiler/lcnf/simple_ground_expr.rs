//! Lean module `Lean.Compiler.LCNF.SimpleGroundExpr`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Compiler.LCNF.SimpleGroundArg")]
#[derive(LeanInhabited)]
#[lean(default = <SimpleGroundArg as SimpleGroundArgApi>::tagged(lean_obj::Nat::from_u64(0)))]
pub enum SimpleGroundArg {
    Tagged { val: lean_obj::Nat },
    Reference { n: crate::init::prelude::Name },
    RawReference { s: lean_obj::LString },
}

#[lean_obj::lean_enum("Lean.Compiler.LCNF.SimpleGroundExpr")]
#[derive(LeanInhabited)]
#[lean(default = <SimpleGroundExpr as SimpleGroundExprApi>::ctor(lean_obj::Nat::from_u64(0), <lean_obj::LArray<SimpleGroundArg>>::new(), <lean_obj::LArray<crate::Boxed<u64>>>::new(), <lean_obj::LArray<crate::Boxed<u8>>>::new()))]
pub enum SimpleGroundExpr {
    Ctor {
        cidx: lean_obj::Nat,
        obj_args: lean_obj::LArray<SimpleGroundArg>,
        usize_args: lean_obj::LArray<crate::Boxed<u64>>,
        scalar_args: lean_obj::LArray<crate::Boxed<u8>>,
    },
    String {
        data: lean_obj::LString,
    },
    Pap {
        func: crate::init::prelude::Name,
        args: lean_obj::LArray<SimpleGroundArg>,
    },
    NameMkStr {
        args: lean_obj::LArray<crate::Prod<crate::init::prelude::Name, crate::Boxed<u64>>>,
    },
    Reference {
        n: crate::init::prelude::Name,
    },
    Array {
        elems: lean_obj::LArray<SimpleGroundArg>,
    },
    ByteArray {
        data: lean_obj::LArray<crate::Boxed<u8>>,
    },
}

#[lean_obj::lean_struct("Lean.Compiler.LCNF.SimpleGroundExtState")]
#[derive(LeanInhabited)]
#[lean(default = <SimpleGroundExtState as SimpleGroundExtStateApi>::mk(lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), <crate::List<crate::init::prelude::Name> as crate::ListApi<_>>::nil()))]
pub struct SimpleGroundExtState {
    const_names: lean_obj::Obj,
    rev_names: crate::List<crate::init::prelude::Name>,
}

#[lean_obj::lean_enum(
    "_private.Lean.Compiler.LCNF.SimpleGroundExpr.0.Lean.Compiler.LCNF.SimpleGroundValue"
)]
#[derive(LeanInhabited)]
#[lean(inst(Inhabited = "Lean.Compiler.LCNF.instInhabitedSimpleGroundValue"))]
#[lean(default = <SimpleGroundValue as SimpleGroundValueApi>::arg(<SimpleGroundArg as crate::derive::Inhabited>::default_value()))]
pub enum SimpleGroundValue {
    Arg {
        arg: SimpleGroundArg,
    },
    Uint8 {
        val: u8,
    },
    Uint16 {
        val: u16,
    },
    Uint32 {
        val: u32,
    },
    Uint64 {
        val: u64,
    },
    Usize {
        val: u64,
    },
    ArrayBuilder {
        elems: crate::List<SimpleGroundArg>,
        remaining_capacity: lean_obj::Nat,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct SimpleGroundArg;
    pub struct SimpleGroundExpr;
    pub struct SimpleGroundExtState;
    pub struct SimpleGroundValue;
}
