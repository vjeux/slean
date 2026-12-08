//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/IsClass.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): `isClass?` without reduction or metavariable instantiation.

use slean_leanobj::compiled::O;
use slean_leanobj::obj::ObjRef;
use slean_rt::lean::*;

const MODULE: &str = "Lean.Meta.Sym.IsClass";

unsafe extern "C" {
    fn l_Lean_isClass(env: O, n: O) -> u8;
}

/// `isClass? env type`: the class at the head of `type`, under binders, `let`s and annotations.
pub fn is_class(env: &ObjRef, ty: &ObjRef) -> Option<ObjRef> {
    let mut e = ty;
    unsafe {
        loop {
            match lean_obj_tag(e.raw()) {
                // `.letE _ _ _ b _`
                8 => e = e.field(3),
                // `.forallE _ _ b _`
                7 => e = e.field(2),
                // `.mdata _ b`
                10 => e = e.field(1),
                // `.app f _`
                5 => e = e.field(0),
                // `.const n _`
                4 => {
                    let n = e.field(0);
                    return (l_Lean_isClass(env.clone().into_raw(), n.raw()) != 0)
                        .then(|| n.clone());
                }
                _ => return None,
            }
        }
    }
}

slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.isClass?",
fn l_Lean_Meta_Sym_isClass_x3f(env: O, ty: O) -> O, owned [env],
{
    let env = ObjRef::from_owned(env);
    match is_class(&env, &ObjRef::from_borrowed(ty)) {
        Some(n) => {
            let o = lean_alloc_ctor(1, 1, 0);
            lean_ctor_set(o, 0, n.into_raw());
            o
        }
        None => lean_box(0),
    }
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_Sym_isClass_x3f___boxed(env: O, ty: O) -> O {
    unsafe {
        let r = l_Lean_Meta_Sym_isClass_x3f(env, ty);
        lean_dec(ty);
        r
    }
}

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Meta_Sym_IsClass, meta_initialize_Lean_Meta_Sym_IsClass, initialize_Lean_Meta_Sym_IsClass;
    imports: [
        Lean_Meta_Sym_SymM: runtime_initialize_Lean_Meta_Sym_SymM, initialize_Lean_Meta_Sym_SymM,
    ];
    globals: [];
    aliases: [];
    runtime: |_| None;
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_Meta_Sym_isClass_x3f as *const (),
        l_Lean_Meta_Sym_isClass_x3f___boxed as *const (),
        runtime_initialize_Lean_Meta_Sym_IsClass as *const (),
        meta_initialize_Lean_Meta_Sym_IsClass as *const (),
        initialize_Lean_Meta_Sym_IsClass as *const (),
    ]
}
