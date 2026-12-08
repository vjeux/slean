//! Port of Lean v4.36.0's `src/Lean/HeadIndex.lean` (Copyright Microsoft Corporation, Apache 2.0):
//! `HeadIndex`, the head symbol of an expression (the key of `KExprMap`), its derived instances,
//! and `Expr.headNumArgs` / `Expr.toHeadIndex`.

use slean_leanobj::port;
use slean_leanobj::statics::{ObjOnce, StaticClosure, StaticCtor, StaticString, SyncPtr};
use slean_rt::lean::*;
use std::ffi::c_void;

const MODULE: &str = "Lean.HeadIndex";

type O = *mut lean_object;

unsafe extern "C" {
    // `Lean.Expr` and `Init` (not ported yet / stays Lean).
    fn l_Lean_instBEqFVarId_beq(a: O, b: O) -> u8;
    fn l_Lean_instBEqMVarId_beq(a: O, b: O) -> u8;
    fn l_Lean_instBEqLiteral_beq(a: O, b: O) -> u8;
    fn l_Lean_instHashableFVarId_hash(a: O) -> u64;
    fn l_Lean_instHashableMVarId_hash(a: O) -> u64;
    fn l_Lean_Literal_hash(a: O) -> u64;
    fn l_Lean_Name_reprPrec(n: O, prec: O) -> O;
    fn l_Lean_instReprLiteral_repr(l: O, prec: O) -> O;
    fn l_Nat_reprFast(n: O) -> O;
    fn l_Repr_addAppParen(f: O, prec: O) -> O;
    fn lean_expr_instantiate1(body: O, value: O) -> O;
    fn l_mkPanicMessageWithDecl(module: O, decl: O, line: O, col: O, msg: O) -> O;
}

// `HeadIndex` constructors: fvar 0, mvar 1, const 2, proj 3 (2 fields), lit 4, then the nullary
// sort 5, lam 6 and forallE 7 (scalars).

slean_leanobj::ctor_elims! {
    fields: [1, 1, 1, 2, 1, 0, 0, 0];
    ctor_idx: l_Lean_HeadIndex_ctorIdx___impl, l_Lean_HeadIndex_ctorIdx___impl___boxed;
    ctor_elim: l_Lean_HeadIndex_ctorElim___redArg, l_Lean_HeadIndex_ctorElim, l_Lean_HeadIndex_ctorElim___boxed;
    elims: [
        l_Lean_HeadIndex_fvar_elim___redArg, l_Lean_HeadIndex_fvar_elim;
        l_Lean_HeadIndex_mvar_elim___redArg, l_Lean_HeadIndex_mvar_elim;
        l_Lean_HeadIndex_const_elim___redArg, l_Lean_HeadIndex_const_elim;
        l_Lean_HeadIndex_proj_elim___redArg, l_Lean_HeadIndex_proj_elim;
        l_Lean_HeadIndex_lit_elim___redArg, l_Lean_HeadIndex_lit_elim;
        l_Lean_HeadIndex_sort_elim___redArg, l_Lean_HeadIndex_sort_elim;
        l_Lean_HeadIndex_lam_elim___redArg, l_Lean_HeadIndex_lam_elim;
        l_Lean_HeadIndex_forallE_elim___redArg, l_Lean_HeadIndex_forallE_elim;
    ];
}

const B0: SyncPtr = SyncPtr::boxed(0);

/// `default : HeadIndex` (`.fvar default`).
static DEFAULT: StaticCtor<1, 0> = StaticCtor::new(0, [B0], []);

#[unsafe(no_mangle)]
pub static mut l_Lean_instInhabitedHeadIndex_default: SyncPtr = SyncPtr::of(&DEFAULT);
#[unsafe(no_mangle)]
pub static mut l_Lean_instInhabitedHeadIndex: SyncPtr = SyncPtr::of(&DEFAULT);

/// The derived `BEq`: both borrowed.
fn beq(a: O, b: O) -> u8 {
    unsafe {
        let tag = lean_obj_tag(a);
        if lean_obj_tag(b) != tag {
            return 0;
        }
        match tag {
            0 => l_Lean_instBEqFVarId_beq(lean_ctor_get(a, 0), lean_ctor_get(b, 0)),
            1 => l_Lean_instBEqMVarId_beq(lean_ctor_get(a, 0), lean_ctor_get(b, 0)),
            2 => lean_name_eq(lean_ctor_get(a, 0), lean_ctor_get(b, 0)),
            3 => {
                if lean_name_eq(lean_ctor_get(a, 0), lean_ctor_get(b, 0)) == 0 {
                    0
                } else {
                    lean_nat_dec_eq(lean_ctor_get(a, 1), lean_ctor_get(b, 1))
                }
            }
            4 => l_Lean_instBEqLiteral_beq(lean_ctor_get(a, 0), lean_ctor_get(b, 0)),
            _ => 1,
        }
    }
}

type FnU8x2 = unsafe extern "C" fn(O, O) -> u8;
type FnU64 = unsafe extern "C" fn(O) -> u64;
type FnObj1 = unsafe extern "C" fn(O) -> O;
type FnObj2 = unsafe extern "C" fn(O, O) -> O;

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_instBEqHeadIndex_beq(a: O, b: O) -> u8 {
    const SYM: &str = "l_Lean_instBEqHeadIndex_beq";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<FnU8x2>(SYM)(a, b) };
    }
    port::scalar(
        MODULE,
        "Lean.instBEqHeadIndex.beq",
        &[],
        || beq(a, b),
        || unsafe { port::original::<FnU8x2>(SYM)(a, b) },
    )
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_instBEqHeadIndex_beq___boxed(a: O, b: O) -> O {
    unsafe {
        let r = l_Lean_instBEqHeadIndex_beq(a, b);
        lean_dec(b);
        lean_dec(a);
        lean_box(r as usize)
    }
}

static BEQ: StaticClosure =
    StaticClosure::new(l_Lean_instBEqHeadIndex_beq___boxed as *const c_void, 2);
#[unsafe(no_mangle)]
pub static mut l_Lean_instBEqHeadIndex: SyncPtr = SyncPtr::of(&BEQ);

// The derived `Repr`: `Repr.addAppParen (.group (.nest indent (text "C" ++ .line ++ arg ...))) prec`
// with `indent` 1 at `max_prec` and 2 below, as `deriving Repr` generates.

macro_rules! ctor_text {
    ($text:ident, $tag:ident, $line:ident, $s:expr) => {
        static $text: StaticString<{ $s.len() + 1 }> = slean_leanobj::static_string!($s);
        /// `Format.text`.
        static $tag: StaticCtor<1, 0> = StaticCtor::new(3, [SyncPtr::of(&$text)], []);
        /// `text ++ Format.line`.
        static $line: StaticCtor<2, 0> =
            StaticCtor::new(5, [SyncPtr::of(&$tag), SyncPtr::boxed(1)], []);
    };
}

ctor_text!(FVAR_S, FVAR_T, FVAR_L, "Lean.HeadIndex.fvar");
ctor_text!(MVAR_S, MVAR_T, MVAR_L, "Lean.HeadIndex.mvar");
ctor_text!(CONST_S, CONST_T, CONST_L, "Lean.HeadIndex.const");
ctor_text!(PROJ_S, PROJ_T, PROJ_L, "Lean.HeadIndex.proj");
ctor_text!(LIT_S, LIT_T, LIT_L, "Lean.HeadIndex.lit");
static SORT_S: StaticString<20> = slean_leanobj::static_string!("Lean.HeadIndex.sort");
static SORT_T: StaticCtor<1, 0> = StaticCtor::new(3, [SyncPtr::of(&SORT_S)], []);
static LAM_S: StaticString<19> = slean_leanobj::static_string!("Lean.HeadIndex.lam");
static LAM_T: StaticCtor<1, 0> = StaticCtor::new(3, [SyncPtr::of(&LAM_S)], []);
static FORALLE_S: StaticString<23> = slean_leanobj::static_string!("Lean.HeadIndex.forallE");
static FORALLE_T: StaticCtor<1, 0> = StaticCtor::new(3, [SyncPtr::of(&FORALLE_S)], []);

static INDENT_2: ObjOnce = ObjOnce::new();
static INDENT_1: ObjOnce = ObjOnce::new();

unsafe extern "C-unwind" fn int_2() -> O {
    unsafe { lean_nat_to_int(lean_unsigned_to_nat(2)) }
}

unsafe extern "C-unwind" fn int_1() -> O {
    unsafe { lean_nat_to_int(lean_unsigned_to_nat(1)) }
}

unsafe fn ctor2(tag: u32, a: O, b: O) -> O {
    unsafe {
        let c = lean_alloc_ctor(tag, 2, 0);
        lean_ctor_set(c, 0, a);
        lean_ctor_set(c, 1, b);
        c
    }
}

/// `Repr.addAppParen (.group (.nest indent body)) prec`.
unsafe fn finish(body: O, prec: O) -> O {
    unsafe {
        let indent = if lean_nat_dec_le(lean_unsigned_to_nat(1024), prec) == 0 {
            INDENT_2.get(int_2)
        } else {
            INDENT_1.get(int_1)
        };
        lean_inc(indent);
        let nest = ctor2(4, indent, body);
        let group = lean_alloc_ctor(6, 1, 1);
        lean_ctor_set(group, 0, nest);
        lean_ctor_set_uint8(group, size_of::<*const lean_object>() as u32, 0);
        l_Repr_addAppParen(group, prec)
    }
}

/// `reprPrec (h : HeadIndex) prec`: `h` owned, `prec` borrowed.
fn repr(h: O, prec: O) -> O {
    unsafe {
        let max_prec = lean_unsigned_to_nat(1024);
        // The indentation is chosen before the body is built, as compiled.
        match lean_obj_tag(h) {
            0 | 1 | 2 => {
                let tag = lean_obj_tag(h);
                let id = lean_ctor_get(h, 0);
                lean_inc(id);
                lean_dec_ref(h);
                let head = match tag {
                    0 => FVAR_L.get(),
                    1 => MVAR_L.get(),
                    _ => CONST_L.get(),
                };
                let body = ctor2(5, head, l_Lean_Name_reprPrec(id, max_prec));
                finish(body, prec)
            }
            3 => {
                let struct_name = lean_ctor_get(h, 0);
                let idx = lean_ctor_get(h, 1);
                // The compiled code reuses an exclusive `proj` cell as the first `append`.
                let cell = if lean_is_exclusive(h) {
                    Some(h)
                } else {
                    lean_inc(idx);
                    lean_inc(struct_name);
                    lean_dec(h);
                    None
                };
                let name = l_Lean_Name_reprPrec(struct_name, max_prec);
                let first = match cell {
                    Some(c) => {
                        lean_ctor_set_tag(c, 5);
                        lean_ctor_set(c, 1, name);
                        lean_ctor_set(c, 0, PROJ_L.get());
                        c
                    }
                    None => ctor2(5, PROJ_L.get(), name),
                };
                let with_line = ctor2(5, first, lean_box(1));
                let idx_text = lean_alloc_ctor(3, 1, 0);
                lean_ctor_set(idx_text, 0, l_Nat_reprFast(idx));
                finish(ctor2(5, with_line, idx_text), prec)
            }
            4 => {
                let lit = lean_ctor_get(h, 0);
                lean_inc_ref(lit);
                lean_dec_ref(h);
                let body = ctor2(5, LIT_L.get(), l_Lean_instReprLiteral_repr(lit, max_prec));
                finish(body, prec)
            }
            5 => finish(SORT_T.get(), prec),
            6 => finish(LAM_T.get(), prec),
            _ => finish(FORALLE_T.get(), prec),
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_instReprHeadIndex_repr(h: O, prec: O) -> O {
    const SYM: &str = "l_Lean_instReprHeadIndex_repr";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<FnObj2>(SYM)(h, prec) };
    }
    port::object(
        MODULE,
        "Lean.instReprHeadIndex.repr",
        slean_leanobj::crosscheck::Shape::Full,
        &[h],
        || repr(h, prec),
        || unsafe { port::original::<FnObj2>(SYM)(h, prec) },
    )
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_instReprHeadIndex_repr___boxed(h: O, prec: O) -> O {
    unsafe {
        let r = l_Lean_instReprHeadIndex_repr(h, prec);
        lean_dec(prec);
        r
    }
}

static REPR: StaticClosure =
    StaticClosure::new(l_Lean_instReprHeadIndex_repr___boxed as *const c_void, 2);
#[unsafe(no_mangle)]
pub static mut l_Lean_instReprHeadIndex: SyncPtr = SyncPtr::of(&REPR);

/// `Name.hash`: the cached hash, 1723 for `.anonymous`.
unsafe fn name_hash(n: O) -> u64 {
    unsafe {
        if lean_obj_tag(n) == 0 {
            1723
        } else {
            lean_ctor_get_uint64(n, (size_of::<*const lean_object>() * 2) as u32)
        }
    }
}

/// `HeadIndex.hash`: borrowed.
fn hash(h: O) -> u64 {
    unsafe {
        match lean_obj_tag(h) {
            0 => lean_uint64_mix_hash(11, l_Lean_instHashableFVarId_hash(lean_ctor_get(h, 0))),
            1 => lean_uint64_mix_hash(13, l_Lean_instHashableMVarId_hash(lean_ctor_get(h, 0))),
            2 => lean_uint64_mix_hash(17, name_hash(lean_ctor_get(h, 0))),
            3 => {
                let n = name_hash(lean_ctor_get(h, 0));
                let i = lean_uint64_of_nat(lean_ctor_get(h, 1));
                lean_uint64_mix_hash(19, lean_uint64_mix_hash(n, i))
            }
            4 => lean_uint64_mix_hash(23, l_Lean_Literal_hash(lean_ctor_get(h, 0))),
            5 => 29,
            6 => 31,
            _ => 37,
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_HeadIndex_hash(h: O) -> u64 {
    const SYM: &str = "l_Lean_HeadIndex_hash";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<FnU64>(SYM)(h) };
    }
    port::scalar(
        MODULE,
        "Lean.HeadIndex.hash",
        &[],
        || hash(h),
        || unsafe { port::original::<FnU64>(SYM)(h) },
    )
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_HeadIndex_hash___boxed(h: O) -> O {
    unsafe {
        let r = l_Lean_HeadIndex_hash(h);
        lean_dec(h);
        lean_box_uint64(r)
    }
}

static HASHABLE: StaticClosure =
    StaticClosure::new(l_Lean_HeadIndex_hash___boxed as *const c_void, 1);
#[unsafe(no_mangle)]
pub static mut l_Lean_instHashableHeadIndex: SyncPtr = SyncPtr::of(&HASHABLE);

// `Expr` constructor tags: bvar 0, fvar 1, mvar 2, sort 3, const 4, app 5, lam 6, forallE 7,
// letE 8, lit 9, mdata 10, proj 11.

/// `Expr.headNumArgs.go`: `e` borrowed, `n` owned.
fn head_num_args_go(mut e: O, mut n: O) -> O {
    unsafe {
        loop {
            match lean_obj_tag(e) {
                5 => {
                    let next = lean_nat_add(n, lean_unsigned_to_nat(1));
                    lean_dec(n);
                    n = next;
                    e = lean_ctor_get(e, 0);
                }
                8 => e = lean_ctor_get(e, 3),
                10 => e = lean_ctor_get(e, 1),
                _ => return n,
            }
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_HeadIndex_0__Lean_Expr_headNumArgs_go(e: O, n: O) -> O {
    head_num_args_go(e, n)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_HeadIndex_0__Lean_Expr_headNumArgs_go___boxed(
    e: O,
    n: O,
) -> O {
    unsafe {
        let r = head_num_args_go(e, n);
        lean_dec_ref(e);
        r
    }
}

/// `Expr.headNumArgs`: borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Expr_headNumArgs(e: O) -> O {
    const SYM: &str = "l_Lean_Expr_headNumArgs";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<FnObj1>(SYM)(e) };
    }
    port::object(
        MODULE,
        "Lean.Expr.headNumArgs",
        slean_leanobj::crosscheck::Shape::Full,
        &[],
        || head_num_args_go(e, unsafe { lean_unsigned_to_nat(0) }),
        || unsafe { port::original::<FnObj1>(SYM)(e) },
    )
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Expr_headNumArgs___boxed(e: O) -> O {
    unsafe {
        let r = l_Lean_Expr_headNumArgs(e);
        lean_dec_ref(e);
        r
    }
}

/// `some .sort`, `some .lam`, `some .forallE`.
static SOME_SORT: StaticCtor<1, 0> = StaticCtor::new(1, [SyncPtr::boxed(5)], []);
static SOME_LAM: StaticCtor<1, 0> = StaticCtor::new(1, [SyncPtr::boxed(6)], []);
static SOME_FORALLE: StaticCtor<1, 0> = StaticCtor::new(1, [SyncPtr::boxed(7)], []);

unsafe fn ctor1(tag: u32, a: O) -> O {
    unsafe {
        let c = lean_alloc_ctor(tag, 1, 0);
        lean_ctor_set(c, 0, a);
        c
    }
}

/// `toHeadIndexQuick?`: borrowed.
fn to_head_index_quick(mut e: O) -> O {
    unsafe {
        loop {
            let field = |i: u32| {
                let f = lean_ctor_get(e, i);
                lean_inc(f);
                f
            };
            return match lean_obj_tag(e) {
                2 => ctor1(1, ctor1(1, field(0))),
                1 => ctor1(1, ctor1(0, field(0))),
                4 => ctor1(1, ctor1(2, field(0))),
                11 => {
                    let idx = field(1);
                    let name = field(0);
                    ctor1(1, ctor2(3, name, idx))
                }
                3 => SOME_SORT.get(),
                6 => SOME_LAM.get(),
                7 => SOME_FORALLE.get(),
                9 => ctor1(1, ctor1(4, field(0))),
                5 => {
                    e = lean_ctor_get(e, 0);
                    continue;
                }
                8 => {
                    e = lean_ctor_get(e, 3);
                    continue;
                }
                10 => {
                    e = lean_ctor_get(e, 1);
                    continue;
                }
                _ => lean_box(0),
            };
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_HeadIndex_0__Lean_Expr_toHeadIndexQuick_x3f(e: O) -> O {
    to_head_index_quick(e)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_HeadIndex_0__Lean_Expr_toHeadIndexQuick_x3f___boxed(
    e: O,
) -> O {
    unsafe {
        let r = to_head_index_quick(e);
        lean_dec_ref(e);
        r
    }
}

static MODULE_STR: StaticString<15> = slean_leanobj::static_string!("Lean.HeadIndex");
static DECL_STR: StaticString<52> =
    slean_leanobj::static_string!("_private.Lean.HeadIndex.0.Lean.Expr.toHeadIndexSlow");
static MSG_STR: StaticString<27> = slean_leanobj::static_string!("unexpected expression kind");
static PANIC_MSG: ObjOnce = ObjOnce::new();

unsafe extern "C-unwind" fn panic_msg() -> O {
    unsafe {
        l_mkPanicMessageWithDecl(
            MODULE_STR.get(),
            DECL_STR.get(),
            lean_unsigned_to_nat(104),
            lean_unsigned_to_nat(31),
            MSG_STR.get(),
        )
    }
}

/// `toHeadIndexSlow`: owned.
fn to_head_index_slow(mut e: O) -> O {
    unsafe {
        loop {
            let tag = lean_obj_tag(e);
            let field = |i: u32| {
                let f = lean_ctor_get(e, i);
                lean_inc(f);
                f
            };
            return match tag {
                2 | 1 | 4 => {
                    let id = field(0);
                    lean_dec_ref(e);
                    ctor1(
                        match tag {
                            2 => 1,
                            1 => 0,
                            _ => 2,
                        },
                        id,
                    )
                }
                11 => {
                    let name = field(0);
                    let idx = field(1);
                    lean_dec_ref(e);
                    ctor2(3, name, idx)
                }
                3 => {
                    lean_dec_ref(e);
                    lean_box(5)
                }
                6 => {
                    lean_dec_ref(e);
                    lean_box(6)
                }
                7 => {
                    lean_dec_ref(e);
                    lean_box(7)
                }
                9 => {
                    let lit = field(0);
                    lean_dec_ref(e);
                    ctor1(4, lit)
                }
                5 => {
                    let f = field(0);
                    lean_dec_ref(e);
                    e = f;
                    continue;
                }
                8 => {
                    let value = field(2);
                    let body = field(3);
                    lean_dec_ref(e);
                    let next = lean_expr_instantiate1(body, value);
                    lean_dec_ref(value);
                    lean_dec_ref(body);
                    e = next;
                    continue;
                }
                10 => {
                    let inner = field(1);
                    lean_dec_ref(e);
                    e = inner;
                    continue;
                }
                _ => {
                    lean_dec_ref(e);
                    lean_panic_fn_borrowed(DEFAULT.get(), PANIC_MSG.get(panic_msg))
                }
            };
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_HeadIndex_0__Lean_Expr_toHeadIndexSlow(e: O) -> O {
    to_head_index_slow(e)
}

/// `Expr.toHeadIndex`: owned.
fn to_head_index(e: O) -> O {
    unsafe {
        let q = to_head_index_quick(e);
        if lean_obj_tag(q) == 0 {
            to_head_index_slow(e)
        } else {
            lean_dec_ref(e);
            let v = lean_ctor_get(q, 0);
            lean_inc(v);
            lean_dec_ref(q);
            v
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Expr_toHeadIndex(e: O) -> O {
    const SYM: &str = "l_Lean_Expr_toHeadIndex";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<FnObj1>(SYM)(e) };
    }
    port::object(
        MODULE,
        "Lean.Expr.toHeadIndex",
        slean_leanobj::crosscheck::Shape::Full,
        &[e],
        || to_head_index(e),
        || unsafe { port::original::<FnObj1>(SYM)(e) },
    )
}

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_HeadIndex, meta_initialize_Lean_HeadIndex, initialize_Lean_HeadIndex;
    imports: [Lean_Expr: runtime_initialize_Lean_Expr, initialize_Lean_Expr];
    globals: [];
    aliases: [
        l_Lean_instInhabitedHeadIndex_default,
        l_Lean_instInhabitedHeadIndex,
        l_Lean_instBEqHeadIndex,
        l_Lean_instReprHeadIndex,
        l_Lean_instHashableHeadIndex,
    ];
    runtime: |_| None;
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_HeadIndex_ctorIdx___impl as *const (),
        l_Lean_HeadIndex_ctorIdx___impl___boxed as *const (),
        l_Lean_HeadIndex_ctorElim___redArg as *const (),
        l_Lean_HeadIndex_ctorElim as *const (),
        l_Lean_HeadIndex_ctorElim___boxed as *const (),
        l_Lean_HeadIndex_fvar_elim___redArg as *const (),
        l_Lean_HeadIndex_fvar_elim as *const (),
        l_Lean_HeadIndex_mvar_elim___redArg as *const (),
        l_Lean_HeadIndex_mvar_elim as *const (),
        l_Lean_HeadIndex_const_elim___redArg as *const (),
        l_Lean_HeadIndex_const_elim as *const (),
        l_Lean_HeadIndex_proj_elim___redArg as *const (),
        l_Lean_HeadIndex_proj_elim as *const (),
        l_Lean_HeadIndex_lit_elim___redArg as *const (),
        l_Lean_HeadIndex_lit_elim as *const (),
        l_Lean_HeadIndex_sort_elim___redArg as *const (),
        l_Lean_HeadIndex_sort_elim as *const (),
        l_Lean_HeadIndex_lam_elim___redArg as *const (),
        l_Lean_HeadIndex_lam_elim as *const (),
        l_Lean_HeadIndex_forallE_elim___redArg as *const (),
        l_Lean_HeadIndex_forallE_elim as *const (),
        &raw const l_Lean_instInhabitedHeadIndex_default as *const (),
        &raw const l_Lean_instInhabitedHeadIndex as *const (),
        l_Lean_instBEqHeadIndex_beq as *const (),
        l_Lean_instBEqHeadIndex_beq___boxed as *const (),
        &raw const l_Lean_instBEqHeadIndex as *const (),
        l_Lean_instReprHeadIndex_repr as *const (),
        l_Lean_instReprHeadIndex_repr___boxed as *const (),
        &raw const l_Lean_instReprHeadIndex as *const (),
        l_Lean_HeadIndex_hash as *const (),
        l_Lean_HeadIndex_hash___boxed as *const (),
        &raw const l_Lean_instHashableHeadIndex as *const (),
        l___private_Lean_HeadIndex_0__Lean_Expr_headNumArgs_go as *const (),
        l___private_Lean_HeadIndex_0__Lean_Expr_headNumArgs_go___boxed as *const (),
        l_Lean_Expr_headNumArgs as *const (),
        l_Lean_Expr_headNumArgs___boxed as *const (),
        l___private_Lean_HeadIndex_0__Lean_Expr_toHeadIndexQuick_x3f as *const (),
        l___private_Lean_HeadIndex_0__Lean_Expr_toHeadIndexQuick_x3f___boxed as *const (),
        l___private_Lean_HeadIndex_0__Lean_Expr_toHeadIndexSlow as *const (),
        l_Lean_Expr_toHeadIndex as *const (),
        runtime_initialize_Lean_HeadIndex as *const (),
        meta_initialize_Lean_HeadIndex as *const (),
        initialize_Lean_HeadIndex as *const (),
    ]
}
