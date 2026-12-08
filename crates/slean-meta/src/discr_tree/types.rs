//! Port of Lean v4.36.0's `src/Lean/Meta/DiscrTree/Types.lean` (Copyright Microsoft Corporation,
//! Apache 2.0): discrimination tree keys and tries, their derived `Inhabited`, `BEq` and `Repr`
//! instances, `Key.hash`, and the generated eliminators.

use crate::format as fmt;
use slean_leanobj::compiled::O;

use slean_leanobj::compiled as obj;
use slean_leanobj::obj::{ObjRef, name_eq, nat_eq};
use slean_leanobj::statics::{StaticClosure, StaticCtor, StaticString, SyncPtr};
use slean_rt::lean::*;
use std::ffi::c_void;

const MODULE: &str = "Lean.Meta.DiscrTree.Types";

type Obj = *mut lean_object;

/// A discrimination tree key (`inductive Key`), viewed in its Lean object: `star`, `other` and
/// `arrow` are boxed scalars, the others constructors holding their fields.
#[derive(Clone, Copy)]
pub enum Key<'a> {
    Star,
    Other,
    Lit(&'a ObjRef),
    FVar(&'a ObjRef, &'a ObjRef),
    Const(&'a ObjRef, &'a ObjRef),
    Arrow,
    Proj(&'a ObjRef, &'a ObjRef, &'a ObjRef),
}

impl<'a> Key<'a> {
    pub fn of(k: &'a ObjRef) -> Key<'a> {
        match obj::tag(k) {
            0 => Key::Star,
            1 => Key::Other,
            2 => Key::Lit(k.field(0)),
            3 => Key::FVar(k.field(0), k.field(1)),
            4 => Key::Const(k.field(0), k.field(1)),
            5 => Key::Arrow,
            _ => Key::Proj(k.field(0), k.field(1), k.field(2)),
        }
    }
}

/// A trie (`inductive Trie`): `chain key child` or `node values children`.
pub enum Trie<'a> {
    Chain(&'a ObjRef, &'a ObjRef),
    Node(&'a ObjRef, &'a ObjRef),
}

impl<'a> Trie<'a> {
    pub fn of(t: &'a ObjRef) -> Trie<'a> {
        if obj::tag(t) == 0 {
            Trie::Chain(t.field(0), t.field(1))
        } else {
            Trie::Node(t.field(0), t.field(1))
        }
    }
}

unsafe extern "C" {
    fn l_Lean_instBEqLiteral_beq(a: Obj, b: Obj) -> u8;
    fn l_Lean_instBEqFVarId_beq(a: Obj, b: Obj) -> u8;
    fn l_Lean_Literal_hash(a: Obj) -> u64;
    fn l_Lean_instHashableFVarId_hash(a: Obj) -> u64;
    fn l_Lean_instReprLiteral_repr(a: Obj, prec: Obj) -> Obj;
}

/// `deriving BEq`.
pub fn beq(a: &ObjRef, b: &ObjRef) -> bool {
    unsafe {
        match (Key::of(a), Key::of(b)) {
            (Key::Star, Key::Star) | (Key::Other, Key::Other) | (Key::Arrow, Key::Arrow) => true,
            (Key::Lit(x), Key::Lit(y)) => l_Lean_instBEqLiteral_beq(x.raw(), y.raw()) != 0,
            (Key::FVar(x, n), Key::FVar(y, m)) => {
                l_Lean_instBEqFVarId_beq(x.raw(), y.raw()) != 0 && nat_eq(n, m)
            }
            (Key::Const(x, n), Key::Const(y, m)) => name_eq(x, y) && nat_eq(n, m),
            (Key::Proj(s, i, n), Key::Proj(t, j, m)) => {
                name_eq(s, t) && nat_eq(i, j) && nat_eq(n, m)
            }
            _ => false,
        }
    }
}

/// `Name.hash`: the hash cached in the name (`.anonymous` is 1723).
pub fn name_hash(n: &ObjRef) -> u64 {
    if obj::tag(n) == 0 {
        1723
    } else {
        unsafe { lean_ctor_get_uint64(n.raw(), 16) }
    }
}

fn nat_hash(n: &ObjRef) -> u64 {
    unsafe { lean_uint64_of_nat(n.raw()) }
}

fn mix(a: u64, b: u64) -> u64 {
    lean_uint64_mix_hash(a, b)
}

/// `Key.hash`.
pub fn hash(k: &ObjRef) -> u64 {
    match Key::of(k) {
        Key::Const(n, a) => mix(5237, mix(name_hash(n), nat_hash(a))),
        Key::FVar(n, a) => {
            let h = unsafe { l_Lean_instHashableFVarId_hash(n.raw()) };
            mix(3541, mix(h, nat_hash(a)))
        }
        Key::Lit(v) => mix(1879, unsafe { l_Lean_Literal_hash(v.raw()) }),
        Key::Star => 7883,
        Key::Other => 2411,
        Key::Arrow => 17,
        Key::Proj(s, i, a) => mix(nat_hash(a), mix(name_hash(s), nat_hash(i))),
    }
}

// `deriving Repr`: each constructor's text, and `text ... ++ Format.line` for those with
// arguments (closed terms).
static S_ARROW: StaticString<30> = slean_leanobj::static_string!("Lean.Meta.DiscrTree.Key.arrow");
static T_ARROW: StaticCtor<1, 0> = StaticCtor::new(3, [SyncPtr::of(&S_ARROW)], []);
static S_STAR: StaticString<29> = slean_leanobj::static_string!("Lean.Meta.DiscrTree.Key.star");
static T_STAR: StaticCtor<1, 0> = StaticCtor::new(3, [SyncPtr::of(&S_STAR)], []);
static S_OTHER: StaticString<30> = slean_leanobj::static_string!("Lean.Meta.DiscrTree.Key.other");
static T_OTHER: StaticCtor<1, 0> = StaticCtor::new(3, [SyncPtr::of(&S_OTHER)], []);
static S_LIT: StaticString<28> = slean_leanobj::static_string!("Lean.Meta.DiscrTree.Key.lit");
static T_LIT: StaticCtor<1, 0> = StaticCtor::new(3, [SyncPtr::of(&S_LIT)], []);
static T_LIT_LINE: StaticCtor<2, 0> =
    StaticCtor::new(5, [SyncPtr::of(&T_LIT), SyncPtr::boxed(1)], []);
static S_FVAR: StaticString<29> = slean_leanobj::static_string!("Lean.Meta.DiscrTree.Key.fvar");
static T_FVAR: StaticCtor<1, 0> = StaticCtor::new(3, [SyncPtr::of(&S_FVAR)], []);
static T_FVAR_LINE: StaticCtor<2, 0> =
    StaticCtor::new(5, [SyncPtr::of(&T_FVAR), SyncPtr::boxed(1)], []);
static S_CONST: StaticString<30> = slean_leanobj::static_string!("Lean.Meta.DiscrTree.Key.const");
static T_CONST: StaticCtor<1, 0> = StaticCtor::new(3, [SyncPtr::of(&S_CONST)], []);
static T_CONST_LINE: StaticCtor<2, 0> =
    StaticCtor::new(5, [SyncPtr::of(&T_CONST), SyncPtr::boxed(1)], []);
static S_PROJ: StaticString<29> = slean_leanobj::static_string!("Lean.Meta.DiscrTree.Key.proj");
static T_PROJ: StaticCtor<1, 0> = StaticCtor::new(3, [SyncPtr::of(&S_PROJ)], []);
static T_PROJ_LINE: StaticCtor<2, 0> =
    StaticCtor::new(5, [SyncPtr::of(&T_PROJ), SyncPtr::boxed(1)], []);

// The texts that end up in results, read through pointers that a checked port aims at the
// original's objects (`local_aliases` below), so both implementations share them.
static mut P_ARROW: SyncPtr = SyncPtr::of(&T_ARROW);
static mut P_STAR: SyncPtr = SyncPtr::of(&T_STAR);
static mut P_OTHER: SyncPtr = SyncPtr::of(&T_OTHER);
static mut P_LIT_LINE: SyncPtr = SyncPtr::of(&T_LIT_LINE);
static mut P_FVAR_LINE: SyncPtr = SyncPtr::of(&T_FVAR_LINE);
static mut P_CONST_LINE: SyncPtr = SyncPtr::of(&T_CONST_LINE);
static mut P_PROJ_LINE: SyncPtr = SyncPtr::of(&T_PROJ_LINE);

/// A static object (persistent: references need no counting).
fn at(p: SyncPtr) -> ObjRef {
    unsafe { ObjRef::from_owned(p.get()) }
}

const MAX_PREC: usize = 1024;

/// `Repr.addAppParen (Format.group (Format.nest (if prec ≥ max_prec then 1 else 2) f)) prec`,
/// the shape of every derived constructor.
fn ctor_repr(f: ObjRef, prec: &ObjRef) -> ObjRef {
    let at_max = unsafe { lean_nat_dec_le(lean_box(MAX_PREC), prec.raw()) } != 0;
    let indent = if at_max { 1 } else { 2 };
    fmt::add_app_paren(fmt::group(fmt::nest(obj::boxed(indent), f)), prec)
}

/// `reprPrec k prec` (`deriving Repr`): `k` owned.
pub fn repr(k: ObjRef, prec: &ObjRef) -> ObjRef {
    match obj::tag(&k) {
        0 => ctor_repr(at(unsafe { P_STAR }), prec),
        1 => ctor_repr(at(unsafe { P_OTHER }), prec),
        5 => ctor_repr(at(unsafe { P_ARROW }), prec),
        2 => {
            let ([v], _) = obj::take_ref::<1>(k);
            let v = unsafe {
                ObjRef::from_owned(l_Lean_instReprLiteral_repr(
                    v.into_raw(),
                    lean_box(MAX_PREC),
                ))
            };
            ctor_repr(fmt::append(at(unsafe { P_LIT_LINE }), v), prec)
        }
        tag @ (3 | 4) => {
            // The key's cell becomes the first `++`, as in Lean's compiled code.
            let ([id, n], cell) = obj::take_ref::<2>(k);
            let head = at(unsafe { if tag == 3 { P_FVAR_LINE } else { P_CONST_LINE } });
            let f = fmt::append_in(cell, head, fmt::name_repr_prec(id, MAX_PREC));
            let f = fmt::append(f, fmt::line());
            let f = fmt::append(f, fmt::text(fmt::nat_repr(n)));
            ctor_repr(f, prec)
        }
        _ => {
            let ([s, i, n], _) = obj::take_ref::<3>(k);
            let f = fmt::append(at(unsafe { P_PROJ_LINE }), fmt::name_repr_prec(s, MAX_PREC));
            let f = fmt::append(f, fmt::line());
            let f = fmt::append(f, fmt::text(fmt::nat_repr(i)));
            let f = fmt::append(f, fmt::line());
            let f = fmt::append(f, fmt::text(fmt::nat_repr(n)));
            ctor_repr(f, prec)
        }
    }
}

/// `f a`, ..., as `lean_apply_*` (everything owned).
fn apply(f: ObjRef, args: Vec<ObjRef>) -> ObjRef {
    unsafe {
        let f = f.into_raw();
        let mut a: Vec<Obj> = args.into_iter().map(ObjRef::into_raw).collect();
        ObjRef::from_owned(match a.len() {
            1 => lean_apply_1(f, a[0]),
            2 => lean_apply_2(f, a[0], a[1]),
            3 => lean_apply_3(f, a[0], a[1], a[2]),
            n => lean_apply_n(f, n as u32, a.as_mut_ptr()),
        })
    }
}

/// `Key.ctorElim`: `k` applied to the fields of `t` (both owned), or `k` itself for the
/// constructors without fields.
fn key_ctor_elim(t: ObjRef, k: ObjRef) -> ObjRef {
    match obj::tag(&t) {
        2 => {
            let (fields, _) = obj::take_ref::<1>(t);
            apply(k, fields.into())
        }
        3 | 4 => {
            let (fields, _) = obj::take_ref::<2>(t);
            apply(k, fields.into())
        }
        6 => {
            let (fields, _) = obj::take_ref::<3>(t);
            apply(k, fields.into())
        }
        _ => k,
    }
}

/// `Trie.ctorElim`: `k` applied to the two fields of `t` (both owned).
fn trie_ctor_elim(t: ObjRef, k: ObjRef) -> ObjRef {
    let (fields, _) = obj::take_ref::<2>(t);
    apply(k, fields.into())
}

// ---------------------------------------------------------------------------------------------
// Entry points: the compiled module's C symbols and calling conventions (erased arguments are
// boxed scalars). Each forwards to the renamed original when `SLEAN_RUST` excludes the module and
// is compared with it under `SLEAN_RUST_CHECK`.

fn own(o: Obj) -> ObjRef {
    unsafe { ObjRef::from_owned(o) }
}

fn borrow(o: &Obj) -> &ObjRef {
    unsafe { ObjRef::borrow(o) }
}

slean_leanobj::entry!(MODULE, "Lean.Meta.DiscrTree.Key.ctorElim",
    fn l_Lean_Meta_DiscrTree_Key_ctorElim(motive: O, ctor_idx: O, t: O, h: O, k: O) -> O,
    owned [t, k], key_ctor_elim(own(t), own(k)).into_raw());

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_DiscrTree_Key_ctorElim___boxed(
    motive: O,
    ctor_idx: O,
    t: O,
    h: O,
    k: O,
) -> O {
    let r = unsafe { l_Lean_Meta_DiscrTree_Key_ctorElim(motive, ctor_idx, t, h, k) };
    drop(own(ctor_idx));
    r
}

/// `Key.<ctor>.elim motive t h k`: `Key.ctorElim`.
macro_rules! key_elim {
    ($($sym:ident, $name:literal;)*) => {$(
        slean_leanobj::entry!(MODULE, $name, fn $sym(motive: O, t: O, h: O, k: O) -> O,
            owned [t, k], key_ctor_elim(own(t), own(k)).into_raw());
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

slean_leanobj::entry!(MODULE, "Lean.Meta.DiscrTree.Trie.ctorElim",
    fn l_Lean_Meta_DiscrTree_Trie_ctorElim(alpha: O, motive: O, ctor_idx: O, t: O, h: O, k: O) -> O,
    owned [t, k], trie_ctor_elim(own(t), own(k)).into_raw());

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_DiscrTree_Trie_ctorElim___boxed(
    alpha: O,
    motive: O,
    ctor_idx: O,
    t: O,
    h: O,
    k: O,
) -> O {
    let r = unsafe { l_Lean_Meta_DiscrTree_Trie_ctorElim(alpha, motive, ctor_idx, t, h, k) };
    drop(own(ctor_idx));
    r
}

/// `Trie.<ctor>.elim α motive t h k`: `Trie.ctorElim`.
macro_rules! trie_elim {
    ($($sym:ident, $name:literal;)*) => {$(
        slean_leanobj::entry!(MODULE, $name, fn $sym(alpha: O, motive: O, t: O, h: O, k: O) -> O,
            owned [t, k], trie_ctor_elim(own(t), own(k)).into_raw());
    )*};
}

trie_elim! {
    l_Lean_Meta_DiscrTree_Trie_chain_elim, "Lean.Meta.DiscrTree.Trie.chain.elim";
    l_Lean_Meta_DiscrTree_Trie_node_elim, "Lean.Meta.DiscrTree.Trie.node.elim";
}

/// `instance : Inhabited Key := ⟨.star⟩` and its `default`.
#[unsafe(no_mangle)]
pub static l_Lean_Meta_DiscrTree_instInhabitedKey_default: SyncPtr = SyncPtr::boxed(0);
#[unsafe(no_mangle)]
pub static l_Lean_Meta_DiscrTree_instInhabitedKey: SyncPtr = SyncPtr::boxed(0);

slean_leanobj::entry!(MODULE, "Lean.Meta.DiscrTree.instBEqKey.beq",
    fn l_Lean_Meta_DiscrTree_instBEqKey_beq(a: O, b: O) -> u8,
    owned [], beq(borrow(&a), borrow(&b)) as u8);

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_DiscrTree_instBEqKey_beq___boxed(a: O, b: O) -> O {
    let r = unsafe { l_Lean_Meta_DiscrTree_instBEqKey_beq(a, b) };
    drop((own(b), own(a)));
    lean_box(r as usize)
}

static INST_BEQ_KEY: StaticClosure = StaticClosure::new(
    l_Lean_Meta_DiscrTree_instBEqKey_beq___boxed as *const c_void,
    2,
);
#[unsafe(no_mangle)]
pub static l_Lean_Meta_DiscrTree_instBEqKey: SyncPtr = SyncPtr::of(&INST_BEQ_KEY);

slean_leanobj::entry!(MODULE, "Lean.Meta.DiscrTree.instReprKey.repr",
    fn l_Lean_Meta_DiscrTree_instReprKey_repr(k: O, prec: O) -> O,
    owned [k], repr(own(k), borrow(&prec)).into_raw());

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_DiscrTree_instReprKey_repr___boxed(k: O, prec: O) -> O {
    let r = unsafe { l_Lean_Meta_DiscrTree_instReprKey_repr(k, prec) };
    drop(own(prec));
    r
}

static INST_REPR_KEY: StaticClosure = StaticClosure::new(
    l_Lean_Meta_DiscrTree_instReprKey_repr___boxed as *const c_void,
    2,
);
#[unsafe(no_mangle)]
pub static l_Lean_Meta_DiscrTree_instReprKey: SyncPtr = SyncPtr::of(&INST_REPR_KEY);

slean_leanobj::entry!(MODULE, "Lean.Meta.DiscrTree.Key.hash",
    fn l_Lean_Meta_DiscrTree_Key_hash(k: O) -> u64, owned [], hash(borrow(&k)));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_DiscrTree_Key_hash___boxed(k: O) -> O {
    let r = unsafe { l_Lean_Meta_DiscrTree_Key_hash(k) };
    drop(own(k));
    unsafe { lean_box_uint64(r) }
}

static INST_HASHABLE_KEY: StaticClosure =
    StaticClosure::new(l_Lean_Meta_DiscrTree_Key_hash___boxed as *const c_void, 1);
#[unsafe(no_mangle)]
pub static l_Lean_Meta_DiscrTree_instHashableKey: SyncPtr = SyncPtr::of(&INST_HASHABLE_KEY);

// ---------------------------------------------------------------------------------------------
// Initialization: only the imports (this module's globals are static objects). The static
// closures are not aliased to the original's: calls through them must reach the port.

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Meta_DiscrTree_Types, meta_initialize_Lean_Meta_DiscrTree_Types,
        initialize_Lean_Meta_DiscrTree_Types;
    imports: [
        Lean_Expr: runtime_initialize_Lean_Expr, initialize_Lean_Expr,
    ];
    globals: [];
    aliases: [];
    local_aliases: [
        P_ARROW = "l_Lean_Meta_DiscrTree_instReprKey_repr___closed__1_value",
        P_STAR = "l_Lean_Meta_DiscrTree_instReprKey_repr___closed__3_value",
        P_OTHER = "l_Lean_Meta_DiscrTree_instReprKey_repr___closed__5_value",
        P_LIT_LINE = "l_Lean_Meta_DiscrTree_instReprKey_repr___closed__10_value",
        P_FVAR_LINE = "l_Lean_Meta_DiscrTree_instReprKey_repr___closed__13_value",
        P_CONST_LINE = "l_Lean_Meta_DiscrTree_instReprKey_repr___closed__16_value",
        P_PROJ_LINE = "l_Lean_Meta_DiscrTree_instReprKey_repr___closed__19_value",
    ];
    runtime: |_| None;
    meta: |_| None;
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
