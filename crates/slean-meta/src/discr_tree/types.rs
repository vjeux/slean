//! Port of Lean v4.36.0's `src/Lean/Meta/DiscrTree/Types.lean` (Copyright Microsoft Corporation,
//! Apache 2.0): discrimination tree keys and tries, their derived `Inhabited`, `BEq` and `Repr`
//! instances, `Key.hash`, and the generated eliminators. Every entry point keeps the compiled
//! module's C symbol, signature and reference counting.
//!
//! Layouts: `Key.star`, `.other`, `.arrow` are the boxed scalars 0, 1, 5; `.lit v` is
//! constructor 2 with one field, `.fvar id n` 3 and `.const c n` 4 with two, `.proj s i n` 6
//! with three. `Trie.chain key child` is constructor 0, `Trie.node vs children` 1.

use crate::lean::{self as l, Closure, Ctor, Fn2, Fn4, Fn5, Fn6, FnInit, InitFlags, Ptr, Str};
use crate::original;
use slean_leanobj::port;
use slean_rt::lean::*;
use std::ffi::c_void;

const MODULE: &str = "Lean.Meta.DiscrTree.Types";

unsafe extern "C" {
    fn l_Lean_instBEqLiteral_beq(a: *mut lean_object, b: *mut lean_object) -> u8;
    fn l_Lean_instBEqFVarId_beq(a: *mut lean_object, b: *mut lean_object) -> u8;
    fn l_Lean_Literal_hash(a: *mut lean_object) -> u64;
    fn l_Lean_instHashableFVarId_hash(a: *mut lean_object) -> u64;
    fn l_Lean_instReprLiteral_repr(a: *mut lean_object, prec: *mut lean_object)
    -> *mut lean_object;
    fn l_Lean_Name_reprPrec(n: *mut lean_object, prec: *mut lean_object) -> *mut lean_object;
    fn l_Nat_reprFast(n: *mut lean_object) -> *mut lean_object;
    fn l_Repr_addAppParen(f: *mut lean_object, prec: *mut lean_object) -> *mut lean_object;
    fn lean_initialize_runtime_module();
    fn runtime_initialize_Lean_Expr(builtin: u8) -> *mut lean_object;
    fn initialize_Lean_Expr(builtin: u8) -> *mut lean_object;
}

// ---------------------------------------------------------------------------------------------
// Eliminators (`Key.ctorElim`, `Key.star.elim`, ..., `Trie.ctorElim`, ...): `t` and `k` owned;
// the motive, `ctorIdx` and `h` are erased (boxed) arguments.

/// `Key.ctorElim` with its erased arguments removed (`_redArg`).
unsafe fn key_ctor_elim(t: *mut lean_object, k: *mut lean_object) -> *mut lean_object {
    unsafe {
        match lean_obj_tag(t) {
            2 => {
                let a = lean_ctor_get(t, 0);
                lean_inc_ref(a);
                lean_dec_ref(t);
                lean_apply_1(k, a)
            }
            3 | 4 => {
                let (a, b) = (lean_ctor_get(t, 0), lean_ctor_get(t, 1));
                lean_inc(a);
                lean_inc(b);
                lean_dec_ref(t);
                lean_apply_2(k, a, b)
            }
            6 => {
                let (a, b, c) = (
                    lean_ctor_get(t, 0),
                    lean_ctor_get(t, 1),
                    lean_ctor_get(t, 2),
                );
                lean_inc(a);
                lean_inc(b);
                lean_inc(c);
                lean_dec_ref(t);
                lean_apply_3(k, a, b, c)
            }
            _ => {
                lean_dec(t);
                k
            }
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_DiscrTree_Key_ctorElim(
    motive: *mut lean_object,
    ctor_idx: *mut lean_object,
    t: *mut lean_object,
    h: *mut lean_object,
    k: *mut lean_object,
) -> *mut lean_object {
    if !port::enabled(MODULE) {
        return unsafe {
            original!(Fn5, "l_Lean_Meta_DiscrTree_Key_ctorElim")(motive, ctor_idx, t, h, k)
        };
    }
    l::object(
        MODULE,
        "Lean.Meta.DiscrTree.Key.ctorElim",
        &[t, k],
        || unsafe { key_ctor_elim(t, k) },
        || unsafe {
            original!(Fn5, "l_Lean_Meta_DiscrTree_Key_ctorElim")(motive, ctor_idx, t, h, k)
        },
    )
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_DiscrTree_Key_ctorElim___boxed(
    motive: *mut lean_object,
    ctor_idx: *mut lean_object,
    t: *mut lean_object,
    h: *mut lean_object,
    k: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        let r = l_Lean_Meta_DiscrTree_Key_ctorElim(motive, ctor_idx, t, h, k);
        lean_dec(ctor_idx);
        r
    }
}

/// `Key.<ctor>.elim (motive) (t) (h) (k)`: all the same function, `Key.ctorElim`.
macro_rules! key_elim {
    ($($sym:ident, $name:literal;)*) => {$(
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $sym(
            motive: *mut lean_object,
            t: *mut lean_object,
            h: *mut lean_object,
            k: *mut lean_object,
        ) -> *mut lean_object {
            if !port::enabled(MODULE) {
                return unsafe { original!(Fn4, stringify!($sym))(motive, t, h, k) };
            }
            l::object(
                MODULE,
                $name,
                &[t, k],
                || unsafe { key_ctor_elim(t, k) },
                || unsafe { original!(Fn4, stringify!($sym))(motive, t, h, k) },
            )
        }
    )*};
}

key_elim! {
    l_Lean_Meta_DiscrTree_Key_star_elim, "Lean.Meta.DiscrTree.Key.star.elim";
    l_Lean_Meta_DiscrTree_Key_other_elim, "Lean.Meta.DiscrTree.Key.other.elim";
    l_Lean_Meta_DiscrTree_Key_lit_elim, "Lean.Meta.DiscrTree.Key.lit.elim";
    l_Lean_Meta_DiscrTree_Key_fvar_elim, "Lean.Meta.DiscrTree.Key.fvar.elim";
    l_Lean_Meta_DiscrTree_Key_const_elim, "Lean.Meta.DiscrTree.Key.const.elim";
    l_Lean_Meta_DiscrTree_Key_arrow_elim, "Lean.Meta.DiscrTree.Key.arrow.elim";
    l_Lean_Meta_DiscrTree_Key_proj_elim, "Lean.Meta.DiscrTree.Key.proj.elim";
}

/// `Trie.ctorElim` with its erased arguments removed.
unsafe fn trie_ctor_elim(t: *mut lean_object, k: *mut lean_object) -> *mut lean_object {
    unsafe {
        let (a, b) = (lean_ctor_get(t, 0), lean_ctor_get(t, 1));
        if lean_obj_tag(t) == 0 {
            // chain key child: the key may be a boxed scalar.
            lean_inc(a);
            lean_inc_ref(b);
        } else {
            lean_inc_ref(a);
            lean_inc_ref(b);
        }
        lean_dec_ref(t);
        lean_apply_2(k, a, b)
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_DiscrTree_Trie_ctorElim(
    alpha: *mut lean_object,
    motive: *mut lean_object,
    ctor_idx: *mut lean_object,
    t: *mut lean_object,
    h: *mut lean_object,
    k: *mut lean_object,
) -> *mut lean_object {
    if !port::enabled(MODULE) {
        return unsafe {
            original!(Fn6, "l_Lean_Meta_DiscrTree_Trie_ctorElim")(alpha, motive, ctor_idx, t, h, k)
        };
    }
    l::object(
        MODULE,
        "Lean.Meta.DiscrTree.Trie.ctorElim",
        &[t, k],
        || unsafe { trie_ctor_elim(t, k) },
        || unsafe {
            original!(Fn6, "l_Lean_Meta_DiscrTree_Trie_ctorElim")(alpha, motive, ctor_idx, t, h, k)
        },
    )
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_DiscrTree_Trie_ctorElim___boxed(
    alpha: *mut lean_object,
    motive: *mut lean_object,
    ctor_idx: *mut lean_object,
    t: *mut lean_object,
    h: *mut lean_object,
    k: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        let r = l_Lean_Meta_DiscrTree_Trie_ctorElim(alpha, motive, ctor_idx, t, h, k);
        lean_dec(ctor_idx);
        r
    }
}

macro_rules! trie_elim {
    ($($sym:ident, $name:literal;)*) => {$(
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $sym(
            alpha: *mut lean_object,
            motive: *mut lean_object,
            t: *mut lean_object,
            h: *mut lean_object,
            k: *mut lean_object,
        ) -> *mut lean_object {
            if !port::enabled(MODULE) {
                return unsafe { original!(Fn5, stringify!($sym))(alpha, motive, t, h, k) };
            }
            l::object(
                MODULE,
                $name,
                &[t, k],
                || unsafe { trie_ctor_elim(t, k) },
                || unsafe { original!(Fn5, stringify!($sym))(alpha, motive, t, h, k) },
            )
        }
    )*};
}

trie_elim! {
    l_Lean_Meta_DiscrTree_Trie_chain_elim, "Lean.Meta.DiscrTree.Trie.chain.elim";
    l_Lean_Meta_DiscrTree_Trie_node_elim, "Lean.Meta.DiscrTree.Trie.node.elim";
}

// ---------------------------------------------------------------------------------------------
// `instance : Inhabited Key` (`default := .star`).

#[unsafe(no_mangle)]
pub static l_Lean_Meta_DiscrTree_instInhabitedKey_default: Ptr = Ptr::boxed(0);
#[unsafe(no_mangle)]
pub static l_Lean_Meta_DiscrTree_instInhabitedKey: Ptr = Ptr::boxed(0);

// ---------------------------------------------------------------------------------------------
// `deriving BEq`: both keys borrowed.

fn key_beq(a: *mut lean_object, b: *mut lean_object) -> u8 {
    unsafe {
        let tb = lean_obj_tag(b);
        match lean_obj_tag(a) {
            t @ (0 | 1 | 5) => (tb == t) as u8,
            2 => {
                if tb != 2 {
                    return 0;
                }
                l_Lean_instBEqLiteral_beq(lean_ctor_get(a, 0), lean_ctor_get(b, 0))
            }
            3 => {
                if tb != 3 {
                    return 0;
                }
                if l_Lean_instBEqFVarId_beq(lean_ctor_get(a, 0), lean_ctor_get(b, 0)) == 0 {
                    return 0;
                }
                lean_nat_dec_eq(lean_ctor_get(a, 1), lean_ctor_get(b, 1))
            }
            4 => {
                if tb != 4 {
                    return 0;
                }
                if lean_name_eq(lean_ctor_get(a, 0), lean_ctor_get(b, 0)) == 0 {
                    return 0;
                }
                lean_nat_dec_eq(lean_ctor_get(a, 1), lean_ctor_get(b, 1))
            }
            _ => {
                if tb != 6 {
                    return 0;
                }
                if lean_name_eq(lean_ctor_get(a, 0), lean_ctor_get(b, 0)) == 0 {
                    return 0;
                }
                if lean_nat_dec_eq(lean_ctor_get(a, 1), lean_ctor_get(b, 1)) == 0 {
                    return 0;
                }
                lean_nat_dec_eq(lean_ctor_get(a, 2), lean_ctor_get(b, 2))
            }
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_DiscrTree_instBEqKey_beq(
    a: *mut lean_object,
    b: *mut lean_object,
) -> u8 {
    type F = unsafe extern "C" fn(*mut lean_object, *mut lean_object) -> u8;
    if !port::enabled(MODULE) {
        return unsafe { original!(F, "l_Lean_Meta_DiscrTree_instBEqKey_beq")(a, b) };
    }
    l::scalar(
        MODULE,
        "Lean.Meta.DiscrTree.instBEqKey.beq",
        &[],
        || key_beq(a, b),
        || unsafe { original!(F, "l_Lean_Meta_DiscrTree_instBEqKey_beq")(a, b) },
    )
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_DiscrTree_instBEqKey_beq___boxed(
    a: *mut lean_object,
    b: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        let r = l_Lean_Meta_DiscrTree_instBEqKey_beq(a, b);
        lean_dec(b);
        lean_dec(a);
        lean_box(r as usize)
    }
}

static INST_BEQ_KEY: Closure = l::closure(
    l_Lean_Meta_DiscrTree_instBEqKey_beq___boxed as *const c_void,
    2,
);
#[unsafe(no_mangle)]
pub static l_Lean_Meta_DiscrTree_instBEqKey: Ptr = Ptr::to(&INST_BEQ_KEY);

// ---------------------------------------------------------------------------------------------
// `deriving Repr`: the key owned, the precedence borrowed.

static S_ARROW: Str<30> = l::str(b"Lean.Meta.DiscrTree.Key.arrow\0");
static T_ARROW: Ctor<1, 0> = l::ctor(3, [Ptr::to(&S_ARROW)], []);
static S_STAR: Str<29> = l::str(b"Lean.Meta.DiscrTree.Key.star\0");
static T_STAR: Ctor<1, 0> = l::ctor(3, [Ptr::to(&S_STAR)], []);
static S_OTHER: Str<30> = l::str(b"Lean.Meta.DiscrTree.Key.other\0");
static T_OTHER: Ctor<1, 0> = l::ctor(3, [Ptr::to(&S_OTHER)], []);
static S_LIT: Str<28> = l::str(b"Lean.Meta.DiscrTree.Key.lit\0");
static T_LIT: Ctor<1, 0> = l::ctor(3, [Ptr::to(&S_LIT)], []);
/// `text "Lean.Meta.DiscrTree.Key.lit" ++ Format.line`.
static T_LIT_LINE: Ctor<2, 0> = l::ctor(5, [Ptr::to(&T_LIT), Ptr::boxed(1)], []);
static S_FVAR: Str<29> = l::str(b"Lean.Meta.DiscrTree.Key.fvar\0");
static T_FVAR: Ctor<1, 0> = l::ctor(3, [Ptr::to(&S_FVAR)], []);
static T_FVAR_LINE: Ctor<2, 0> = l::ctor(5, [Ptr::to(&T_FVAR), Ptr::boxed(1)], []);
static S_CONST: Str<30> = l::str(b"Lean.Meta.DiscrTree.Key.const\0");
static T_CONST: Ctor<1, 0> = l::ctor(3, [Ptr::to(&S_CONST)], []);
static T_CONST_LINE: Ctor<2, 0> = l::ctor(5, [Ptr::to(&T_CONST), Ptr::boxed(1)], []);
static S_PROJ: Str<29> = l::str(b"Lean.Meta.DiscrTree.Key.proj\0");
static T_PROJ: Ctor<1, 0> = l::ctor(3, [Ptr::to(&S_PROJ)], []);
static T_PROJ_LINE: Ctor<2, 0> = l::ctor(5, [Ptr::to(&T_PROJ), Ptr::boxed(1)], []);

/// `Format.append a b` (constructor 5).
unsafe fn append(a: *mut lean_object, b: *mut lean_object) -> *mut lean_object {
    unsafe {
        let o = lean_alloc_ctor(5, 2, 0);
        lean_ctor_set(o, 0, a);
        lean_ctor_set(o, 1, b);
        o
    }
}

/// `Format.text s` (constructor 3).
unsafe fn text(s: *mut lean_object) -> *mut lean_object {
    unsafe {
        let o = lean_alloc_ctor(3, 1, 0);
        lean_ctor_set(o, 0, s);
        o
    }
}

/// `Repr.addAppParen (Format.group (Format.nest indent f)) prec`, with `indent` the derived
/// handler's `if prec ≥ max_prec then 1 else 2` (as `Int`, boxed).
unsafe fn group_nest_paren(f: *mut lean_object, prec: *mut lean_object) -> *mut lean_object {
    unsafe {
        let indent = if lean_nat_dec_le(lean_box(1024), prec) != 0 {
            lean_box(1)
        } else {
            lean_box(2)
        };
        let nest = lean_alloc_ctor(4, 2, 0);
        lean_ctor_set(nest, 0, indent);
        lean_ctor_set(nest, 1, f);
        let group = lean_alloc_ctor(6, 1, 1);
        lean_ctor_set(group, 0, nest);
        lean_ctor_set_uint8(group, 8, 0);
        l_Repr_addAppParen(group, prec)
    }
}

unsafe fn key_repr(x: *mut lean_object, prec: *mut lean_object) -> *mut lean_object {
    unsafe {
        match lean_obj_tag(x) {
            0 => group_nest_paren(Ptr::to(&T_STAR).get(), prec),
            1 => group_nest_paren(Ptr::to(&T_OTHER).get(), prec),
            5 => group_nest_paren(Ptr::to(&T_ARROW).get(), prec),
            2 => {
                let a = lean_ctor_get(x, 0);
                lean_inc_ref(a);
                lean_dec_ref(x);
                // The compiled code evaluates the indentation before the argument's repr; both
                // allocate nothing observable in between, so the order is immaterial here.
                let r = l_Lean_instReprLiteral_repr(a, lean_box(1024));
                group_nest_paren(append(Ptr::to(&T_LIT_LINE).get(), r), prec)
            }
            tag @ (3 | 4) => {
                let (a, n) = (lean_ctor_get(x, 0), lean_ctor_get(x, 1));
                // reset: an exclusive key's cell becomes the first `append`.
                let cell = if lean_is_exclusive(x) {
                    Some(x)
                } else {
                    lean_inc(n);
                    lean_inc(a);
                    lean_dec(x);
                    None
                };
                let head = if tag == 3 {
                    &T_FVAR_LINE
                } else {
                    &T_CONST_LINE
                };
                let ra = l_Lean_Name_reprPrec(a, lean_box(1024));
                let first = match cell {
                    Some(c) => {
                        lean_ctor_set_tag(c, 5);
                        lean_ctor_set(c, 1, ra);
                        lean_ctor_set(c, 0, Ptr::to(head).get());
                        c
                    }
                    None => append(Ptr::to(head).get(), ra),
                };
                let f = append(first, lean_box(1));
                let f = append(f, text(l_Nat_reprFast(n)));
                group_nest_paren(f, prec)
            }
            _ => {
                let (s, i, n) = (
                    lean_ctor_get(x, 0),
                    lean_ctor_get(x, 1),
                    lean_ctor_get(x, 2),
                );
                lean_inc(s);
                lean_inc(i);
                lean_inc(n);
                lean_dec_ref(x);
                let f = append(
                    Ptr::to(&T_PROJ_LINE).get(),
                    l_Lean_Name_reprPrec(s, lean_box(1024)),
                );
                let f = append(f, lean_box(1));
                let f = append(f, text(l_Nat_reprFast(i)));
                let f = append(f, lean_box(1));
                let f = append(f, text(l_Nat_reprFast(n)));
                group_nest_paren(f, prec)
            }
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_DiscrTree_instReprKey_repr(
    x: *mut lean_object,
    prec: *mut lean_object,
) -> *mut lean_object {
    if !port::enabled(MODULE) {
        return unsafe { original!(Fn2, "l_Lean_Meta_DiscrTree_instReprKey_repr")(x, prec) };
    }
    l::object(
        MODULE,
        "Lean.Meta.DiscrTree.instReprKey.repr",
        &[x],
        || unsafe { key_repr(x, prec) },
        || unsafe { original!(Fn2, "l_Lean_Meta_DiscrTree_instReprKey_repr")(x, prec) },
    )
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_DiscrTree_instReprKey_repr___boxed(
    x: *mut lean_object,
    prec: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        let r = l_Lean_Meta_DiscrTree_instReprKey_repr(x, prec);
        lean_dec(prec);
        r
    }
}

static INST_REPR_KEY: Closure = l::closure(
    l_Lean_Meta_DiscrTree_instReprKey_repr___boxed as *const c_void,
    2,
);
#[unsafe(no_mangle)]
pub static l_Lean_Meta_DiscrTree_instReprKey: Ptr = Ptr::to(&INST_REPR_KEY);

// ---------------------------------------------------------------------------------------------
// `Key.hash`: borrowed.

/// `Name.hash` (`.anonymous` is 1723; otherwise the hash cached after the two fields).
fn name_hash(n: *mut lean_object) -> u64 {
    unsafe {
        if lean_obj_tag(n) == 0 {
            1723
        } else {
            lean_ctor_get_uint64(n, 16)
        }
    }
}

fn key_hash(x: *mut lean_object) -> u64 {
    unsafe {
        match lean_obj_tag(x) {
            0 => 7883,
            1 => 2411,
            2 => lean_uint64_mix_hash(1879, l_Lean_Literal_hash(lean_ctor_get(x, 0))),
            3 => {
                let h = l_Lean_instHashableFVarId_hash(lean_ctor_get(x, 0));
                let a = lean_uint64_of_nat(lean_ctor_get(x, 1));
                lean_uint64_mix_hash(3541, lean_uint64_mix_hash(h, a))
            }
            4 => {
                let h = name_hash(lean_ctor_get(x, 0));
                let a = lean_uint64_of_nat(lean_ctor_get(x, 1));
                lean_uint64_mix_hash(5237, lean_uint64_mix_hash(h, a))
            }
            5 => 17,
            _ => {
                let a = lean_uint64_of_nat(lean_ctor_get(x, 2));
                let s = name_hash(lean_ctor_get(x, 0));
                let i = lean_uint64_of_nat(lean_ctor_get(x, 1));
                lean_uint64_mix_hash(a, lean_uint64_mix_hash(s, i))
            }
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_DiscrTree_Key_hash(x: *mut lean_object) -> u64 {
    type F = unsafe extern "C" fn(*mut lean_object) -> u64;
    if !port::enabled(MODULE) {
        return unsafe { original!(F, "l_Lean_Meta_DiscrTree_Key_hash")(x) };
    }
    l::scalar(
        MODULE,
        "Lean.Meta.DiscrTree.Key.hash",
        &[],
        || key_hash(x),
        || unsafe { original!(F, "l_Lean_Meta_DiscrTree_Key_hash")(x) },
    )
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_DiscrTree_Key_hash___boxed(
    x: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        let r = l_Lean_Meta_DiscrTree_Key_hash(x);
        lean_dec(x);
        lean_box_uint64(r)
    }
}

static INST_HASHABLE_KEY: Closure =
    l::closure(l_Lean_Meta_DiscrTree_Key_hash___boxed as *const c_void, 1);
#[unsafe(no_mangle)]
pub static l_Lean_Meta_DiscrTree_instHashableKey: Ptr = Ptr::to(&INST_HASHABLE_KEY);

// ---------------------------------------------------------------------------------------------
// Initialization, like the compiled module. A disabled port runs the original's.

static INIT: InitFlags = InitFlags::new();

#[unsafe(no_mangle)]
pub unsafe extern "C" fn runtime_initialize_Lean_Meta_DiscrTree_Types(
    builtin: u8,
) -> *mut lean_object {
    unsafe {
        if !port::enabled(MODULE) {
            return original!(FnInit, "runtime_initialize_Lean_Meta_DiscrTree_Types")(builtin);
        }
        if l::once(&INIT.runtime) {
            return l::io_ok_unit();
        }
        lean_initialize_runtime_module();
        // The two `Inhabited` globals are the constant `.star`.
        l::run_inits(&[&|| runtime_initialize_Lean_Expr(builtin)])
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn meta_initialize_Lean_Meta_DiscrTree_Types(
    builtin: u8,
) -> *mut lean_object {
    unsafe {
        if !port::enabled(MODULE) {
            return original!(FnInit, "meta_initialize_Lean_Meta_DiscrTree_Types")(builtin);
        }
        l::once(&INIT.meta);
        l::io_ok_unit()
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn initialize_Lean_Meta_DiscrTree_Types(builtin: u8) -> *mut lean_object {
    unsafe {
        if !port::enabled(MODULE) {
            return original!(FnInit, "initialize_Lean_Meta_DiscrTree_Types")(builtin);
        }
        if l::once(&INIT.all) {
            return l::io_ok_unit();
        }
        l::run_inits(&[
            &|| initialize_Lean_Expr(builtin),
            &|| runtime_initialize_Lean_Meta_DiscrTree_Types(builtin),
            &|| meta_initialize_Lean_Meta_DiscrTree_Types(builtin),
        ])
    }
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_Meta_DiscrTree_Key_ctorElim as *const (),
        l_Lean_Meta_DiscrTree_Key_ctorElim___boxed as *const (),
        l_Lean_Meta_DiscrTree_Key_star_elim as *const (),
        l_Lean_Meta_DiscrTree_Key_other_elim as *const (),
        l_Lean_Meta_DiscrTree_Key_lit_elim as *const (),
        l_Lean_Meta_DiscrTree_Key_fvar_elim as *const (),
        l_Lean_Meta_DiscrTree_Key_const_elim as *const (),
        l_Lean_Meta_DiscrTree_Key_arrow_elim as *const (),
        l_Lean_Meta_DiscrTree_Key_proj_elim as *const (),
        l_Lean_Meta_DiscrTree_Trie_ctorElim as *const (),
        l_Lean_Meta_DiscrTree_Trie_ctorElim___boxed as *const (),
        l_Lean_Meta_DiscrTree_Trie_chain_elim as *const (),
        l_Lean_Meta_DiscrTree_Trie_node_elim as *const (),
        &raw const l_Lean_Meta_DiscrTree_instInhabitedKey_default as *const (),
        &raw const l_Lean_Meta_DiscrTree_instInhabitedKey as *const (),
        l_Lean_Meta_DiscrTree_instBEqKey_beq as *const (),
        l_Lean_Meta_DiscrTree_instBEqKey_beq___boxed as *const (),
        &raw const l_Lean_Meta_DiscrTree_instBEqKey as *const (),
        l_Lean_Meta_DiscrTree_instReprKey_repr as *const (),
        l_Lean_Meta_DiscrTree_instReprKey_repr___boxed as *const (),
        &raw const l_Lean_Meta_DiscrTree_instReprKey as *const (),
        l_Lean_Meta_DiscrTree_Key_hash as *const (),
        l_Lean_Meta_DiscrTree_Key_hash___boxed as *const (),
        &raw const l_Lean_Meta_DiscrTree_instHashableKey as *const (),
        runtime_initialize_Lean_Meta_DiscrTree_Types as *const (),
        meta_initialize_Lean_Meta_DiscrTree_Types as *const (),
        initialize_Lean_Meta_DiscrTree_Types as *const (),
    ]
}
