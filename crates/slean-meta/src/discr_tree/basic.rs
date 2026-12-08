//! Port of Lean v4.36.0's `src/Lean/Meta/DiscrTree/Basic.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): `noindex` annotations, the `Inhabited`, `ToExpr`, `LT` and
//! `ToFormat` instances, `Key.lt`, formatting, `keysAsPattern`, and insertion.

use super::types::{self, Key, Trie};
use crate::format as fmt;
use crate::heartbeat;
use crate::lean::Fn3;
use crate::original;
use slean_leanobj::compiled as obj;
use slean_leanobj::compiled::O;
use slean_leanobj::obj::{ObjRef, name_eq, nat_eq};
use slean_leanobj::port;
use slean_leanobj::statics::{
    ObjOnce, StaticArray, StaticClosure, StaticCtor, StaticString, SyncPtr,
};
use slean_rt::lean::*;
use std::ffi::c_void;

const MODULE: &str = "Lean.Meta.DiscrTree.Basic";

type Obj = *mut lean_object;

unsafe extern "C" {
    fn l_Lean_mkAnnotation(kind: Obj, e: Obj) -> Obj;
    fn l_Lean_annotation_x3f(kind: Obj, e: Obj) -> Obj;
    fn l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg() -> Obj;
    fn l_Lean_mkConst(n: Obj, ls: Obj) -> Obj;
    fn l_Lean_Expr_lit___override(l: Obj) -> Obj;
    fn l_Lean_Expr_app___override(f: Obj, a: Obj) -> Obj;
    fn l___private_Lean_ToExpr_0__Lean_Name_toExprAux(n: Obj) -> Obj;
    fn l_Lean_mkNatLit(n: Obj) -> Obj;
    fn l_Lean_mkAppB(f: Obj, a: Obj, b: Obj) -> Obj;
    fn l_Lean_mkApp3(f: Obj, a: Obj, b: Obj, c: Obj) -> Obj;
    fn l_Lean_Literal_lt(a: Obj, b: Obj) -> u8;
    fn l_Lean_Name_quickLt(a: Obj, b: Obj) -> u8;
    fn l_Lean_instBEqFVarId_beq(a: Obj, b: Obj) -> u8;
    fn l_String_quote(s: Obj) -> Obj;
    fn l_List_format___redArg(inst: Obj, l: Obj) -> Obj;
    fn l_List_mapTR_loop___redArg(f: Obj, l: Obj, acc: Obj) -> Obj;
    fn l_Std_Format_join(l: Obj) -> Obj;
    fn l_Lean_PersistentHashMap_foldl___redArg(m: Obj, f: Obj, init: Obj) -> Obj;
    fn l_Array_binInsertM___redArg(
        monad: Obj,
        lt: Obj,
        merge: Obj,
        add: Obj,
        a: Obj,
        k: Obj,
    ) -> Obj;
    fn l_Lean_PersistentHashMap_alterAux___redArg(
        beq: Obj,
        hashable: Obj,
        f: Obj,
        node: Obj,
        h: usize,
        depth: usize,
        k: Obj,
    ) -> Obj;
    fn l_mkPanicMessageWithDecl(module: Obj, decl: Obj, line: Obj, col: Obj, msg: Obj) -> Obj;
    fn l_panic___redArg(inhabited: Obj, msg: Obj) -> Obj;
    fn l_Lean_Environment_findConstVal_x3f(env: Obj, n: Obj, skip_realize: u8) -> Obj;
    fn l_Lean_mkLevelParam(n: Obj) -> Obj;
    fn l_List_reverse___redArg(l: Obj) -> Obj;
    fn l_Lean_mkFVar(id: Obj) -> Obj;
    fn l_Lean_MessageData_ofExpr(e: Obj) -> Obj;
    fn l_Lean_MessageData_ofFormat(f: Obj) -> Obj;
    fn l_Lean_stringToMessageData(s: Obj) -> Obj;
    fn l_Lean_MessageData_paren(m: Obj) -> Obj;
    static l_Lean_MessageData_nil: Obj;
    fn l_Id_instMonad___lam__0(a: Obj, b: Obj, c: Obj, d: Obj) -> Obj;
    fn l_Id_instMonad___lam__1___boxed(a: Obj, b: Obj, c: Obj, d: Obj) -> Obj;
    fn l_Id_instMonad___lam__2___boxed(a: Obj, b: Obj) -> Obj;
    fn l_Id_instMonad___lam__3(a: Obj, b: Obj, c: Obj, d: Obj) -> Obj;
    fn l_Id_instMonad___lam__4___boxed(a: Obj, b: Obj, c: Obj, d: Obj) -> Obj;
    fn l_Id_instMonad___lam__5___boxed(a: Obj, b: Obj, c: Obj, d: Obj) -> Obj;
    fn l_Id_instMonad___lam__6(a: Obj, b: Obj, c: Obj, d: Obj) -> Obj;
}

use super::types::{
    l_Lean_Meta_DiscrTree_Key_hash___boxed, l_Lean_Meta_DiscrTree_instBEqKey_beq___boxed,
};

fn own(o: Obj) -> ObjRef {
    unsafe { ObjRef::from_owned(o) }
}

fn borrow(o: &Obj) -> &ObjRef {
    unsafe { ObjRef::borrow(o) }
}

/// A closed term (persistent: references need no counting).
fn closed<T>(t: &'static T) -> ObjRef {
    unsafe { ObjRef::from_owned(SyncPtr::of(t).get()) }
}

/// A static object through its pointer (see `local_aliases`; persistent).
fn at(p: SyncPtr) -> ObjRef {
    unsafe { ObjRef::from_owned(p.get()) }
}

/// Calls a Lean function with owned arguments.
macro_rules! call {
    ($f:expr $(, $a:expr)*) => {{
        #[allow(unused_unsafe)]
        let r = unsafe { ObjRef::from_owned($f($(ObjRef::into_raw($a)),*)) };
        r
    }};
}

fn apply2(f: ObjRef, a: ObjRef, b: ObjRef) -> ObjRef {
    unsafe { ObjRef::from_owned(lean_apply_2(f.into_raw(), a.into_raw(), b.into_raw())) }
}

/// A closure over the C function `f` of arity `arity` with the fixed arguments `fixed`.
fn closure(f: *const c_void, arity: u32, fixed: Vec<ObjRef>) -> ObjRef {
    unsafe {
        let c = lean_alloc_closure(f as *mut c_void, arity, fixed.len() as u32);
        for (i, a) in fixed.into_iter().enumerate() {
            lean_closure_set(c, i as u32, a.into_raw());
        }
        ObjRef::from_owned(c)
    }
}

// ---------------------------------------------------------------------------------------------
// `mkNoindexAnnotation`, `hasNoindexAnnotation`.

static S_NOINDEX: StaticString<8> = slean_leanobj::static_string!("noindex");
slean_leanobj::static_name!(noindex; crate::discr_tree::basic::S_NOINDEX, [176, 166, 27, 47, 207, 202, 99, 39]);

/// `mkAnnotation `noindex e`.
pub fn mk_noindex_annotation(e: ObjRef) -> ObjRef {
    call!(l_Lean_mkAnnotation, at(unsafe { P_NOINDEX }), e)
}

/// `annotation? `noindex e |>.isSome`.
pub fn has_noindex_annotation(e: &ObjRef) -> bool {
    let r = unsafe { ObjRef::from_owned(l_Lean_annotation_x3f(P_NOINDEX.get(), e.raw())) };
    !r.is_scalar()
}

// ---------------------------------------------------------------------------------------------
// `Inhabited (Trie Î±)` (`.node #[] #[]`), `Inhabited (DiscrTree Î±)` and `empty` (`{}`).

static EMPTY_ARRAY: StaticArray<0> = StaticArray::new([]);
/// `Trie.node #[] #[]`.
static EMPTY_NODE: StaticCtor<2, 0> = StaticCtor::new(
    1,
    [SyncPtr::of(&EMPTY_ARRAY), SyncPtr::of(&EMPTY_ARRAY)],
    [],
);

/// The empty `PersistentHashMap`'s entries, and the empty tree (`Node.entries` of them, the
/// representation of `{ root := {} }`), closed terms computed on first use as in Lean.
static EMPTY_ENTRIES: ObjOnce = ObjOnce::new();
static EMPTY_TREE: ObjOnce = ObjOnce::new();
/// `instInhabited`'s and `empty`'s own closed terms, each the empty tree.
static INST_INHABITED: ObjOnce = ObjOnce::new();
static EMPTY: ObjOnce = ObjOnce::new();

unsafe extern "C-unwind" fn init_empty_tree() -> Obj {
    unsafe extern "C-unwind" fn init_entries() -> Obj {
        unsafe { l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg() }
    }
    let entries = unsafe { ObjRef::from_owned(EMPTY_ENTRIES.get(init_entries)) };
    obj::ctor(0, [entries], 0).into_raw()
}

unsafe extern "C-unwind" fn init_from_empty_tree() -> Obj {
    empty_tree().into_raw()
}

fn empty_tree() -> ObjRef {
    own(EMPTY_TREE.get(init_empty_tree))
}

fn inst_inhabited() -> ObjRef {
    own(INST_INHABITED.get(init_from_empty_tree))
}

// ---------------------------------------------------------------------------------------------
// `ToExpr Key`.

pub(crate) static S_LEAN: StaticString<5> = slean_leanobj::static_string!("Lean");
pub(crate) static S_META: StaticString<5> = slean_leanobj::static_string!("Meta");
pub(crate) static S_DISCR_TREE: StaticString<10> = slean_leanobj::static_string!("DiscrTree");
pub(crate) static S_KEY: StaticString<4> = slean_leanobj::static_string!("Key");
pub(crate) static S_STAR: StaticString<5> = slean_leanobj::static_string!("star");
pub(crate) static S_OTHER: StaticString<6> = slean_leanobj::static_string!("other");
pub(crate) static S_LIT: StaticString<4> = slean_leanobj::static_string!("lit");
pub(crate) static S_LITERAL: StaticString<8> = slean_leanobj::static_string!("Literal");
pub(crate) static S_NAT_VAL: StaticString<7> = slean_leanobj::static_string!("natVal");
pub(crate) static S_STR_VAL: StaticString<7> = slean_leanobj::static_string!("strVal");
pub(crate) static S_FVAR: StaticString<5> = slean_leanobj::static_string!("fvar");
pub(crate) static S_FVAR_ID: StaticString<7> = slean_leanobj::static_string!("FVarId");
pub(crate) static S_MK: StaticString<3> = slean_leanobj::static_string!("mk");
pub(crate) static S_CONST: StaticString<6> = slean_leanobj::static_string!("const");
pub(crate) static S_ARROW: StaticString<6> = slean_leanobj::static_string!("arrow");
pub(crate) static S_PROJ: StaticString<5> = slean_leanobj::static_string!("proj");

pub(crate) const H_LEAN: [u8; 8] = [70, 193, 83, 126, 233, 67, 208, 165];
pub(crate) const H_META: [u8; 8] = [194, 50, 106, 158, 41, 60, 103, 214];
pub(crate) const H_DISCR_TREE: [u8; 8] = [19, 99, 219, 73, 75, 134, 74, 174];
pub(crate) const H_KEY: [u8; 8] = [160, 101, 12, 51, 56, 72, 50, 91];
pub(crate) const H_LITERAL: [u8; 8] = [39, 22, 220, 12, 129, 114, 43, 97];
pub(crate) const H_FVAR_ID: [u8; 8] = [134, 80, 170, 214, 218, 146, 55, 86];

/// `Lean.Meta.DiscrTree.Key.<ctor>` with the component hashes of Lean's closed terms.
macro_rules! key_ctor_name {
    ($m:ident, $s:ident, $h:expr) => {
        slean_leanobj::static_name!($m;
            crate::discr_tree::basic::S_LEAN, crate::discr_tree::basic::H_LEAN;
            crate::discr_tree::basic::S_META, crate::discr_tree::basic::H_META;
            crate::discr_tree::basic::S_DISCR_TREE, crate::discr_tree::basic::H_DISCR_TREE;
            crate::discr_tree::basic::S_KEY, crate::discr_tree::basic::H_KEY;
            crate::discr_tree::basic::$s, $h);
    };
}

key_ctor_name!(n_star, S_STAR, [8, 3, 45, 254, 183, 37, 206, 62]);
key_ctor_name!(n_other, S_OTHER, [138, 126, 131, 170, 147, 7, 98, 166]);
key_ctor_name!(n_lit, S_LIT, [202, 151, 84, 78, 164, 133, 51, 209]);
key_ctor_name!(n_fvar, S_FVAR, [191, 195, 92, 248, 246, 94, 216, 42]);
key_ctor_name!(n_const, S_CONST, [146, 102, 128, 62, 226, 52, 61, 241]);
key_ctor_name!(n_arrow, S_ARROW, [89, 115, 112, 17, 35, 166, 93, 117]);
key_ctor_name!(n_proj, S_PROJ, [96, 241, 3, 72, 213, 31, 49, 170]);
slean_leanobj::static_name!(n_nat_val;
    crate::discr_tree::basic::S_LEAN, crate::discr_tree::basic::H_LEAN;
    crate::discr_tree::basic::S_LITERAL, crate::discr_tree::basic::H_LITERAL;
    crate::discr_tree::basic::S_NAT_VAL, [64, 199, 201, 37, 137, 51, 1, 129]);
slean_leanobj::static_name!(n_str_val;
    crate::discr_tree::basic::S_LEAN, crate::discr_tree::basic::H_LEAN;
    crate::discr_tree::basic::S_LITERAL, crate::discr_tree::basic::H_LITERAL;
    crate::discr_tree::basic::S_STR_VAL, [68, 214, 249, 146, 84, 160, 212, 27]);
slean_leanobj::static_name!(n_fvar_id_mk;
    crate::discr_tree::basic::S_LEAN, crate::discr_tree::basic::H_LEAN;
    crate::discr_tree::basic::S_FVAR_ID, crate::discr_tree::basic::H_FVAR_ID;
    crate::discr_tree::basic::S_MK, [246, 212, 153, 136, 172, 214, 179, 96]);
slean_leanobj::static_name!(n_key;
    crate::discr_tree::basic::S_LEAN, crate::discr_tree::basic::H_LEAN;
    crate::discr_tree::basic::S_META, crate::discr_tree::basic::H_META;
    crate::discr_tree::basic::S_DISCR_TREE, crate::discr_tree::basic::H_DISCR_TREE;
    crate::discr_tree::basic::S_KEY, crate::discr_tree::basic::H_KEY);

/// `mkConst n []` of a closed name, a closed term computed on first use.
macro_rules! const_expr {
    ($($f:ident, $cell:ident, $name:path;)*) => {$(
        static $cell: ObjOnce = ObjOnce::new();
        fn $f() -> ObjRef {
            unsafe extern "C-unwind" fn init() -> Obj {
                unsafe { l_Lean_mkConst(SyncPtr::of(&$name).get(), lean_box(0)) }
            }
            own($cell.get(init))
        }
    )*};
}

const_expr! {
    c_star, C_STAR, n_star::N;
    c_other, C_OTHER, n_other::N;
    c_lit, C_LIT, n_lit::N;
    c_nat_val, C_NAT_VAL, n_nat_val::N;
    c_str_val, C_STR_VAL, n_str_val::N;
    c_fvar, C_FVAR, n_fvar::N;
    c_fvar_id_mk, C_FVAR_ID_MK, n_fvar_id_mk::N;
    c_const, C_CONST, n_const::N;
    c_arrow, C_ARROW, n_arrow::N;
    c_proj, C_PROJ, n_proj::N;
    c_key, C_KEY, n_key::N;
}

fn name_to_expr(n: ObjRef) -> ObjRef {
    call!(l___private_Lean_ToExpr_0__Lean_Name_toExprAux, n)
}

fn nat_lit(n: ObjRef) -> ObjRef {
    call!(l_Lean_mkNatLit, n)
}

fn app(f: ObjRef, a: ObjRef) -> ObjRef {
    call!(l_Lean_Expr_app___override, f, a)
}

/// `toExpr k` (the key owned).
pub fn to_expr(k: ObjRef) -> ObjRef {
    match obj::tag(&k) {
        0 => c_star(),
        1 => c_other(),
        5 => c_arrow(),
        2 => {
            let ([lit], _) = obj::take_ref::<1>(k);
            let f = c_lit();
            let ctor = if obj::tag(&lit) == 0 {
                c_nat_val()
            } else {
                c_str_val()
            };
            app(f, app(ctor, call!(l_Lean_Expr_lit___override, lit)))
        }
        3 => {
            let ([id, n], _) = obj::take_ref::<2>(k);
            let f = c_fvar();
            let id = app(c_fvar_id_mk(), name_to_expr(id));
            call!(l_Lean_mkAppB, f, id, nat_lit(n))
        }
        4 => {
            let ([c, n], _) = obj::take_ref::<2>(k);
            let f = c_const();
            call!(l_Lean_mkAppB, f, name_to_expr(c), nat_lit(n))
        }
        _ => {
            let ([s, i, n], _) = obj::take_ref::<3>(k);
            let f = c_proj();
            call!(l_Lean_mkApp3, f, name_to_expr(s), nat_lit(i), nat_lit(n))
        }
    }
}

unsafe extern "C" fn to_expr_closure(k: Obj) -> Obj {
    to_expr(own(k)).into_raw()
}

static TO_EXPR_KEY: StaticClosure = StaticClosure::new(to_expr_closure as *const c_void, 1);
static INST_TO_EXPR_KEY: ObjOnce = ObjOnce::new();

unsafe extern "C-unwind" fn init_inst_to_expr_key() -> Obj {
    obj::ctor(0, [closed(&TO_EXPR_KEY), c_key()], 0).into_raw()
}

// ---------------------------------------------------------------------------------------------
// `Key.lt`.

fn nat_lt(a: &ObjRef, b: &ObjRef) -> bool {
    unsafe { lean_nat_dec_lt(a.raw(), b.raw()) != 0 }
}

fn quick_lt(a: &ObjRef, b: &ObjRef) -> bool {
    unsafe { l_Lean_Name_quickLt(a.raw(), b.raw()) != 0 }
}

/// `Key.lt`.
pub fn key_lt(a: &ObjRef, b: &ObjRef) -> bool {
    match (Key::of(a), Key::of(b)) {
        (Key::Lit(v), Key::Lit(w)) => unsafe { l_Lean_Literal_lt(v.raw(), w.raw()) != 0 },
        (Key::FVar(n1, a1), Key::FVar(n2, a2)) => {
            quick_lt(n1, n2)
                || (unsafe { l_Lean_instBEqFVarId_beq(n1.raw(), n2.raw()) != 0 } && nat_lt(a1, a2))
        }
        (Key::Const(n1, a1), Key::Const(n2, a2)) => {
            quick_lt(n1, n2) || (name_eq(n1, n2) && nat_lt(a1, a2))
        }
        (Key::Proj(s1, i1, a1), Key::Proj(s2, i2, a2)) => {
            quick_lt(s1, s2)
                || (name_eq(s1, s2) && nat_lt(i1, i2))
                || (name_eq(s1, s2) && nat_eq(i1, i2) && nat_lt(a1, a2))
        }
        _ => obj::tag(a) < obj::tag(b),
    }
}

// ---------------------------------------------------------------------------------------------
// `Key.format`, `Trie.format`, `format`.

static S_FMT_STAR: StaticString<2> = slean_leanobj::static_string!("*");
static T_FMT_STAR: StaticCtor<1, 0> = StaticCtor::new(3, [SyncPtr::of(&S_FMT_STAR)], []);
static S_FMT_OTHER: StaticString<4> = slean_leanobj::static_string!("◾");
static T_FMT_OTHER: StaticCtor<1, 0> = StaticCtor::new(3, [SyncPtr::of(&S_FMT_OTHER)], []);
static S_FMT_ARROW: StaticString<4> = slean_leanobj::static_string!("∀");
static T_FMT_ARROW: StaticCtor<1, 0> = StaticCtor::new(3, [SyncPtr::of(&S_FMT_ARROW)], []);
static S_FMT_DOT: StaticString<2> = slean_leanobj::static_string!(".");
static T_FMT_DOT: StaticCtor<1, 0> = StaticCtor::new(3, [SyncPtr::of(&S_FMT_DOT)], []);
static S_ARROW_SEP: StaticString<5> = slean_leanobj::static_string!(" => ");
static T_ARROW_SEP: StaticCtor<1, 0> = StaticCtor::new(3, [SyncPtr::of(&S_ARROW_SEP)], []);
static S_LPAREN: StaticString<2> = slean_leanobj::static_string!("(");
static T_LPAREN: StaticCtor<1, 0> = StaticCtor::new(3, [SyncPtr::of(&S_LPAREN)], []);
static S_RPAREN: StaticString<2> = slean_leanobj::static_string!(")");
static T_RPAREN: StaticCtor<1, 0> = StaticCtor::new(3, [SyncPtr::of(&S_RPAREN)], []);
static S_CHAIN: StaticString<7> = slean_leanobj::static_string!("chain ");
static T_CHAIN: StaticCtor<1, 0> = StaticCtor::new(3, [SyncPtr::of(&S_CHAIN)], []);
static S_NODE: StaticString<5> = slean_leanobj::static_string!("node");
static T_NODE: StaticCtor<1, 0> = StaticCtor::new(3, [SyncPtr::of(&S_NODE)], []);
static S_SPACE: StaticString<2> = slean_leanobj::static_string!(" ");
static T_SPACE: StaticCtor<1, 0> = StaticCtor::new(3, [SyncPtr::of(&S_SPACE)], []);
static S_HASH: StaticString<2> = slean_leanobj::static_string!("#");
static T_HASH: StaticCtor<1, 0> = StaticCtor::new(3, [SyncPtr::of(&S_HASH)], []);
/// `(true, Format.nil)`, `format`'s fold seed.
static FOLD_SEED: StaticCtor<2, 0> = StaticCtor::new(0, [SyncPtr::boxed(1), SyncPtr::boxed(0)], []);

fn paren(f: ObjRef) -> ObjRef {
    fmt::paren(at(unsafe { P_LPAREN }), f, at(unsafe { P_RPAREN }))
}

/// `Key.format` (the key owned).
pub fn key_format(k: ObjRef) -> ObjRef {
    match obj::tag(&k) {
        0 => at(unsafe { P_FMT_STAR }),
        1 => at(unsafe { P_FMT_OTHER }),
        5 => at(unsafe { P_FMT_ARROW }),
        2 => {
            let ([lit], _) = obj::take_ref::<1>(k);
            // `.lit (.natVal v) => format v` / `.lit (.strVal v) => repr v`: the literal's cell
            // becomes the text, as in Lean's compiled code.
            let is_nat = obj::tag(&lit) == 0;
            let ([v], cell) = obj::take_ref::<1>(lit);
            let s = if is_nat {
                fmt::nat_repr(v)
            } else {
                call!(l_String_quote, v)
            };
            obj::build_ref(cell, 3, [s])
        }
        6 => {
            let ([s, i, _], _) = obj::take_ref::<3>(k);
            let f = fmt::append(fmt::text(fmt::name_to_string(s)), at(unsafe { P_FMT_DOT }));
            fmt::append(f, fmt::text(fmt::nat_repr(i)))
        }
        // `.const k _` and `.fvar k _`: the name.
        _ => {
            let n = k.field(0).clone();
            drop(k);
            fmt::text(fmt::name_to_string(n))
        }
    }
}

/// `format c` for a trie (`Trie.format`): `inst` is `ToFormat Î±`'s `format`; both owned.
pub fn trie_format(inst: ObjRef, t: ObjRef) -> ObjRef {
    let is_chain = matches!(Trie::of(&t), Trie::Chain(..));
    let ([a, b], cell) = obj::take_ref::<2>(t);
    if is_chain {
        // `group (paren ("chain " ++ format k ++ " => " ++ format c))`
        let f = fmt::append_in(cell, at(unsafe { P_CHAIN }), key_format(a));
        let f = fmt::append(f, at(unsafe { P_ARROW_SEP }));
        let f = fmt::append(f, trie_format(inst, b));
        fmt::group(paren(f))
    } else {
        // `group (paren ("node" ++ values ++ join (children.map (line ++ paren (k => c)))))`
        let entry = closure(trie_format_entry as *const c_void, 2, vec![inst.clone()]);
        let values = if unsafe { lean_array_size(a.raw()) } != 0 {
            let l = call!(l_List_format___redArg, inst, call!(lean_array_to_list, a));
            fmt::append(
                at(unsafe { P_SPACE }),
                fmt::append(at(unsafe { P_HASH }), l),
            )
        } else {
            drop((a, inst));
            fmt::nil()
        };
        let f = fmt::append_in(cell, at(unsafe { P_NODE }), values);
        let children = call!(
            l_List_mapTR_loop___redArg,
            entry,
            call!(lean_array_to_list, b),
            obj::boxed(0)
        );
        let f = fmt::append(f, call!(l_Std_Format_join, children));
        fmt::group(paren(f))
    }
}

/// `fun â¨k, câ© => Format.line ++ Format.paren (format k ++ " => " ++ format c)`.
unsafe extern "C" fn trie_format_entry(inst: Obj, kc: Obj) -> Obj {
    let ([k, c], cell) = obj::take_ref::<2>(own(kc));
    let f = fmt::append_in(cell, key_format(k), at(unsafe { P_ARROW_SEP }));
    let f = fmt::append(f, trie_format(own(inst), c));
    fmt::append(fmt::line(), paren(f)).into_raw()
}

/// `format d` (`DiscrTree.format`): both owned.
pub fn format(inst: ObjRef, d: ObjRef) -> ObjRef {
    let step = closure(format_step as *const c_void, 4, vec![inst]);
    let r = call!(
        l_Lean_PersistentHashMap_foldl___redArg,
        d,
        step,
        closed(&FOLD_SEED)
    );
    let acc = r.field(1).clone();
    drop(r);
    fmt::group(acc)
}

/// The fold step `(first, r) k c â¦ (false, r ++ sep ++ paren (format k ++ " => " ++ format c))`.
unsafe extern "C" fn format_step(inst: Obj, p: Obj, k: Obj, c: Obj) -> Obj {
    let ([first, r], cell) = obj::take_ref::<2>(own(p));
    let sep = if lean_unbox(first.raw()) == 0 {
        fmt::line()
    } else {
        fmt::nil()
    };
    let r = fmt::append(r, sep);
    let f = fmt::append(key_format(own(k)), at(unsafe { P_ARROW_SEP }));
    let f = fmt::append(f, trie_format(own(inst), own(c)));
    let r = fmt::append(r, paren(f));
    obj::build_ref(cell, 0, [obj::boxed(0), r]).into_raw()
}

// ---------------------------------------------------------------------------------------------
// Insertion.

/// `createNodes`'s own `#[]` closed term (distinct from `instInhabitedTrie`'s, as compiled).
static CREATE_NODES_EMPTY: StaticArray<0> = StaticArray::new([]);

// The static objects that end up in results, read through pointers that a checked port aims
// at the original's objects (`local_aliases` below), so both implementations share them.
static mut P_NOINDEX: SyncPtr = SyncPtr::of(&noindex::N);
static mut P_EMPTY_ARRAY: SyncPtr = SyncPtr::of(&EMPTY_ARRAY);
static mut P_EMPTY_NODE: SyncPtr = SyncPtr::of(&EMPTY_NODE);
static mut P_CREATE_NODES_EMPTY: SyncPtr = SyncPtr::of(&CREATE_NODES_EMPTY);
static mut P_FMT_STAR: SyncPtr = SyncPtr::of(&T_FMT_STAR);
static mut P_FMT_OTHER: SyncPtr = SyncPtr::of(&T_FMT_OTHER);
static mut P_FMT_ARROW: SyncPtr = SyncPtr::of(&T_FMT_ARROW);
static mut P_FMT_DOT: SyncPtr = SyncPtr::of(&T_FMT_DOT);
static mut P_ARROW_SEP: SyncPtr = SyncPtr::of(&T_ARROW_SEP);
static mut P_LPAREN: SyncPtr = SyncPtr::of(&T_LPAREN);
static mut P_RPAREN: SyncPtr = SyncPtr::of(&T_RPAREN);
static mut P_CHAIN: SyncPtr = SyncPtr::of(&T_CHAIN);
static mut P_NODE: SyncPtr = SyncPtr::of(&T_NODE);
static mut P_SPACE: SyncPtr = SyncPtr::of(&T_SPACE);
static mut P_HASH: SyncPtr = SyncPtr::of(&T_HASH);

fn array_get(a: &ObjRef, i: usize) -> &ObjRef {
    unsafe { ObjRef::borrow(&*lean_array_cptr(a.raw()).add(i)) }
}

fn array_size(a: &ObjRef) -> usize {
    unsafe { lean_array_size(a.raw()) }
}

fn singleton(v: ObjRef) -> ObjRef {
    call!(
        lean_array_push,
        call!(lean_mk_empty_array_with_capacity, obj::boxed(1)),
        v
    )
}

/// `createNodes keys v i`: the chain of `keys[i:]` ending in `.node #[v] #[]`.
pub fn create_nodes(keys: &ObjRef, v: ObjRef, i: usize) -> ObjRef {
    if i < array_size(keys) {
        let c = create_nodes(keys, v, i + 1);
        obj::ctor(0, [array_get(keys, i).clone(), c], 0)
    } else {
        obj::ctor(1, [singleton(v), at(unsafe { P_CREATE_NODES_EMPTY })], 0)
    }
}

/// `insertVal vs v`: replaces the first `v' == v` by `v`, or pushes `v` (`beq` owned).
fn insert_val(beq: ObjRef, vs: ObjRef, v: ObjRef) -> ObjRef {
    let mut i = 0;
    while i < array_size(&vs) {
        let same = apply2(beq.clone(), v.clone(), array_get(&vs, i).clone());
        if lean_unbox(same.raw()) != 0 {
            drop(beq);
            return call!(lean_array_fset, vs, obj::boxed(i), v);
        }
        i += 1;
    }
    drop(beq);
    call!(lean_array_push, vs, v)
}

/// `Id`'s `Monad` instance, as the compiled code passes it to `Array.binInsertM`.
static ID_MAP: StaticClosure = StaticClosure::new(l_Id_instMonad___lam__0 as *const c_void, 4);
static ID_MAP_CONST: StaticClosure =
    StaticClosure::new(l_Id_instMonad___lam__1___boxed as *const c_void, 4);
static ID_PURE: StaticClosure =
    StaticClosure::new(l_Id_instMonad___lam__2___boxed as *const c_void, 2);
static ID_SEQ: StaticClosure = StaticClosure::new(l_Id_instMonad___lam__3 as *const c_void, 4);
static ID_SEQ_LEFT: StaticClosure =
    StaticClosure::new(l_Id_instMonad___lam__4___boxed as *const c_void, 4);
static ID_SEQ_RIGHT: StaticClosure =
    StaticClosure::new(l_Id_instMonad___lam__5___boxed as *const c_void, 4);
static ID_BIND: StaticClosure = StaticClosure::new(l_Id_instMonad___lam__6 as *const c_void, 4);
static ID_FUNCTOR: StaticCtor<2, 0> =
    StaticCtor::new(0, [SyncPtr::of(&ID_MAP), SyncPtr::of(&ID_MAP_CONST)], []);
static ID_APPLICATIVE: StaticCtor<5, 0> = StaticCtor::new(
    0,
    [
        SyncPtr::of(&ID_FUNCTOR),
        SyncPtr::of(&ID_PURE),
        SyncPtr::of(&ID_SEQ),
        SyncPtr::of(&ID_SEQ_LEFT),
        SyncPtr::of(&ID_SEQ_RIGHT),
    ],
    [],
);
static ID_MONAD: StaticCtor<2, 0> =
    StaticCtor::new(0, [SyncPtr::of(&ID_APPLICATIVE), SyncPtr::of(&ID_BIND)], []);

/// `fun a b => a.1 < b.1` (boxed, both owned).
unsafe extern "C" fn pair_key_lt(a: Obj, b: Obj) -> Obj {
    let (a, b) = (own(a), own(b));
    lean_box(key_lt(a.field(0), b.field(0)) as usize)
}
static PAIR_KEY_LT: StaticClosure = StaticClosure::new(pair_key_lt as *const c_void, 2);

/// `fun _ => x` (boxed): the merge of `binInsert`.
unsafe extern "C" fn const_merge(x: Obj, old: Obj) -> Obj {
    drop(own(old));
    x
}

/// `fun _ => x` (boxed): the add of `binInsert`; the unit argument is a boxed scalar.
unsafe extern "C" fn const_add(x: Obj, _unit: Obj) -> Obj {
    x
}

/// `fun _ => (k, createNodes keys v (i+1))` (boxed).
unsafe extern "C" fn add_nodes(i: Obj, keys: Obj, v: Obj, k: Obj, _unit: Obj) -> Obj {
    let (keys, i) = (own(keys), lean_unbox(i));
    let c = create_nodes(&keys, own(v), i + 1);
    obj::ctor(0, [own(k), c], 0).into_raw()
}

/// `fun â¨_, sâ© => (k, insertAux keys v (i+1) s)` (boxed): the old pair's cell is reused.
unsafe extern "C" fn merge_insert(i: Obj, beq: Obj, keys: Obj, v: Obj, k: Obj, old: Obj) -> Obj {
    let i = lean_unbox(i);
    let ([_, s], cell) = obj::take_ref::<2>(own(old));
    let c = insert_aux(own(beq), own(keys), own(v), i + 1, s);
    obj::build_ref(cell, 0, [own(k), c]).into_raw()
}

fn bin_insert(merge: ObjRef, add: ObjRef, a: ObjRef, k: ObjRef) -> ObjRef {
    call!(
        l_Array_binInsertM___redArg,
        closed(&ID_MONAD),
        closed(&PAIR_KEY_LT),
        merge,
        add,
        a,
        k
    )
}

/// `insertAux keys v i t` (`beq` is `BEq Î±`'s function; everything owned).
fn insert_aux(beq: ObjRef, keys: ObjRef, v: ObjRef, i: usize, t: ObjRef) -> ObjRef {
    let is_chain = matches!(Trie::of(&t), Trie::Chain(..));
    let ([a, b], cell) = obj::take_ref::<2>(t);
    if is_chain {
        let (key, child) = (a, b);
        if i >= array_size(&keys) {
            // `.node #[v] #[(k, c)]`: Lean shares one `#[]` literal (capacity 1) between both.
            drop((keys, beq));
            let empty = call!(lean_mk_empty_array_with_capacity, obj::boxed(1));
            let vs = call!(lean_array_push, empty.clone(), v);
            let cs = call!(lean_array_push, empty, obj::ctor(0, [key, child], 0));
            return obj::build_ref(cell, 1, [vs, cs]);
        }
        if types::beq(array_get(&keys, i), &key) {
            let c = insert_aux(beq, keys, v, i + 1, child);
            return obj::build_ref(cell, 0, [key, c]);
        }
        // `.node #[] (#[(k, c)].binInsert (Â·.1 < Â·.1) (keys[i], createNodes keys v (i+1)))`
        let ki = array_get(&keys, i).clone();
        drop(beq);
        let arr = singleton(obj::ctor(0, [key, child], 0));
        let nodes = create_nodes(&keys, v, i + 1);
        drop(keys);
        let new = obj::ctor(0, [ki, nodes], 0);
        let merge = closure(const_merge as *const c_void, 2, vec![new.clone()]);
        let add = closure(const_add as *const c_void, 2, vec![new.clone()]);
        let cs = bin_insert(merge, add, arr, new);
        obj::build_ref(cell, 1, [at(unsafe { P_EMPTY_ARRAY }), cs])
    } else {
        let (vs, children) = (a, b);
        if i >= array_size(&keys) {
            drop(keys);
            let vs = insert_val(beq, vs, v);
            return obj::build_ref(cell, 1, [vs, children]);
        }
        let k = array_get(&keys, i).clone();
        let merge = closure(
            merge_insert as *const c_void,
            6,
            vec![obj::boxed(i), beq, keys.clone(), v.clone(), k.clone()],
        );
        let add = closure(
            add_nodes as *const c_void,
            5,
            vec![obj::boxed(i), keys, v, k.clone()],
        );
        let probe = obj::ctor(0, [k, at(unsafe { P_EMPTY_NODE })], 0);
        let cs = bin_insert(merge, add, children, probe);
        obj::build_ref(cell, 1, [vs, cs])
    }
}

/// `d.root.alter k`'s function: `none â¦ createNodes keys v 1`, `some c â¦ insertAux keys v 1 c`.
unsafe extern "C" fn alter_root(keys: Obj, v: Obj, beq: Obj, x: Obj) -> Obj {
    let (keys, v, beq, x) = (own(keys), own(v), own(beq), own(x));
    if x.is_scalar() {
        drop(beq);
        let c = create_nodes(&keys, v, 1);
        drop(keys);
        obj::ctor(1, [c], 0).into_raw()
    } else {
        let ([c], cell) = obj::take_ref::<1>(x);
        let c = insert_aux(beq, keys, v, 1, c);
        obj::build_ref(cell, 1, [c]).into_raw()
    }
}

/// `PersistentHashMap`'s `BEq Key` and `Hashable Key` instances, as closures.
static KEY_BEQ: StaticClosure = StaticClosure::new(
    l_Lean_Meta_DiscrTree_instBEqKey_beq___boxed as *const c_void,
    2,
);
static KEY_HASH: StaticClosure =
    StaticClosure::new(l_Lean_Meta_DiscrTree_Key_hash___boxed as *const c_void, 1);

static S_MODULE: StaticString<26> = slean_leanobj::static_string!("Lean.Meta.DiscrTree.Basic");
static S_DECL: StaticString<35> =
    slean_leanobj::static_string!("Lean.Meta.DiscrTree.insertKeyValue");
static S_INVALID: StaticString<21> = slean_leanobj::static_string!("invalid key sequence");
static PANIC_MSG: ObjOnce = ObjOnce::new();

unsafe extern "C-unwind" fn init_panic_msg() -> Obj {
    call!(
        l_mkPanicMessageWithDecl,
        closed(&S_MODULE),
        closed(&S_DECL),
        obj::boxed(177),
        obj::boxed(23),
        closed(&S_INVALID)
    )
    .into_raw()
}

/// `insertKeyValue d keys v` (`beq` is `BEq Î±`'s function; everything owned).
pub fn insert_key_value(beq: ObjRef, d: ObjRef, keys: ObjRef, v: ObjRef) -> ObjRef {
    if array_size(&keys) == 0 {
        drop((v, keys, d, beq));
        return call!(
            l_panic___redArg,
            inst_inhabited(),
            own(PANIC_MSG.get(init_panic_msg))
        );
    }
    let k = array_get(&keys, 0).clone();
    let f = closure(alter_root as *const c_void, 4, vec![keys, v, beq]);
    let h = types::hash(&k) as usize;
    unsafe {
        own(l_Lean_PersistentHashMap_alterAux___redArg(
            SyncPtr::of(&KEY_BEQ).get(),
            SyncPtr::of(&KEY_HASH).get(),
            f.into_raw(),
            d.into_raw(),
            h,
            1,
            k.into_raw(),
        ))
    }
}

// ---------------------------------------------------------------------------------------------
// `keysAsPattern : Array Key â CoreM MessageData`, whose helpers run in
// `StateRefT (List Key) CoreM`. Monadic results are Rust `Result`s here; Lean's compiled code
// allocates an `EStateM` result cell where noted, and those heartbeats are charged.

/// The monad's arguments: the `List Key` reference, `Core.Context`, the `Core.State` reference
/// (all borrowed).
#[derive(Clone, Copy)]
struct Core {
    keys: Obj,
    ctx: Obj,
    st: Obj,
}

type M<T> = Result<T, ObjRef>;

/// `MessageData.compose a b`.
fn compose(a: ObjRef, b: ObjRef) -> ObjRef {
    obj::ctor(7, [a, b], 0)
}

fn of_format(f: ObjRef) -> ObjRef {
    call!(l_Lean_MessageData_ofFormat, f)
}

fn string_msg(s: ObjRef) -> ObjRef {
    call!(l_Lean_stringToMessageData, s)
}

static S_UNDERSCORE: StaticString<2> = slean_leanobj::static_string!("_");
static T_UNDERSCORE: StaticCtor<1, 0> = StaticCtor::new(3, [SyncPtr::of(&S_UNDERSCORE)], []);
static S_OTHER_PAT: StaticString<8> = slean_leanobj::static_string!("<other>");
static T_OTHER_PAT: StaticCtor<1, 0> = StaticCtor::new(3, [SyncPtr::of(&S_OTHER_PAT)], []);
static S_FORALL: StaticString<5> = slean_leanobj::static_string!("∀ ");
static S_EMPTY: StaticString<1> = slean_leanobj::static_string!("");
static GO_NO_ARGS: StaticArray<0> = StaticArray::new([]);

/// Closed message terms, computed on first use as in Lean.
macro_rules! closed_msg {
    ($($f:ident, $cell:ident = $init:expr;)*) => {$(
        static $cell: ObjOnce = ObjOnce::new();
        fn $f() -> ObjRef {
            unsafe extern "C-unwind" fn init() -> Obj {
                $init.into_raw()
            }
            own($cell.get(init))
        }
    )*};
}

closed_msg! {
    msg_underscore, MSG_UNDERSCORE = of_format(closed(&T_UNDERSCORE));
    msg_other, MSG_OTHER = of_format(closed(&T_OTHER_PAT));
    msg_forall, MSG_FORALL = string_msg(closed(&S_FORALL));
    msg_dot, MSG_DOT = string_msg(closed(&S_FMT_DOT));
    msg_line, MSG_LINE = of_format(fmt::line());
    msg_empty, MSG_EMPTY = string_msg(closed(&S_EMPTY));
}

/// `next?`: pops the next key. Lean allocates the `EStateM` result, and `some` around a key.
fn next(m: Core) -> Option<ObjRef> {
    let keys = unsafe { own(lean_st_ref_get(m.keys)) };
    if keys.is_scalar() {
        heartbeat::charge(1);
        return None;
    }
    let ([key, tail], _) = obj::take_ref::<2>(keys);
    drop(unsafe { own(lean_st_ref_swap(m.keys, tail.into_raw())) });
    heartbeat::charge(2);
    Some(key)
}

/// `mkApp f args parenIfNonAtomic` (`args` borrowed).
fn mk_app(f: ObjRef, args: &ObjRef, paren_if_non_atomic: bool) -> M<ObjRef> {
    if array_size(args) == 0 {
        heartbeat::charge(1);
        return Ok(f);
    }
    let mut r = msg_empty();
    for i in 0..array_size(args) {
        r = compose(compose(r, msg_line()), array_get(args, i).clone());
    }
    // The loop's result cell becomes `mkApp`'s.
    heartbeat::charge(1);
    let r = compose(f, obj::ctor(5, [obj::boxed(2), r], 0));
    Ok(if paren_if_non_atomic {
        call!(l_Lean_MessageData_paren, r)
    } else {
        obj::ctor(6, [r], 0)
    })
}

/// `goN num`: `num` patterns.
fn go_n(m: Core, num: &ObjRef) -> M<ObjRef> {
    let mut r = closed(&GO_NO_ARGS);
    let mut i = 0usize;
    while unsafe { lean_nat_dec_lt(lean_box(i), num.raw()) } != 0 {
        r = call!(lean_array_push, r, go(m, true)?);
        i += 1;
    }
    heartbeat::charge(1);
    Ok(r)
}

/// `mkConstWithLevelParams declName`, or Lean's "unknown constant" error.
fn mk_const_with_level_params(m: Core, decl: ObjRef) -> M<ObjRef> {
    let st = unsafe { own(lean_st_ref_get(m.st)) };
    let env = st.field(0).clone();
    drop(st);
    let info = call!(
        |e, n| l_Lean_Environment_findConstVal_x3f(e, n, 0),
        env,
        decl.clone()
    );
    if info.is_scalar() {
        return Err(unknown_constant(m, decl));
    }
    // `findConstVal?`'s `some` cell becomes the result of `getConstVal`, then of this.
    let val = info.field(0).clone();
    drop(info);
    let mut levels = obj::boxed(0);
    for p in slean_leanobj::obj::list_iter(val.field(1)) {
        levels = obj::ctor(1, [call!(l_Lean_mkLevelParam, p.clone()), levels], 0);
    }
    drop(val);
    let levels = call!(l_List_reverse___redArg, levels);
    Ok(call!(l_Lean_mkConst, decl, levels))
}

/// Lean's `throwUnknownConstant declName` in this monad: the error path runs the compiled
/// specialization (its message construction belongs to `Lean.Exception`, not to this module).
fn unknown_constant(m: Core, decl: ObjRef) -> ObjRef {
    unsafe extern "C" {
        // Kept under its own name in the original's object: Rust does not define it.
        fn l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2___redArg(
            decl: Obj,
            keys: Obj,
            ctx: Obj,
            st: Obj,
        ) -> Obj;
    }
    let r = unsafe {
        own(l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2___redArg(
            decl.into_raw(),
            m.keys,
            m.ctx,
            m.st,
        ))
    };
    // An `EStateM` error: the exception.
    let ([e], _) = obj::take_ref::<1>(r);
    e
}

/// `go parenIfNonAtomic`: the pattern of the next key and its arguments.
fn go(m: Core, paren_if_non_atomic: bool) -> M<ObjRef> {
    let Some(key) = next(m) else {
        // `next?`'s result cell becomes this one.
        return Ok(unsafe { ObjRef::from_borrowed(l_Lean_MessageData_nil) });
    };
    match obj::tag(&key) {
        0 => Ok(msg_underscore()),
        1 => Ok(msg_other()),
        2 => {
            let ([lit], _) = obj::take_ref::<1>(key);
            if obj::tag(&lit) == 0 {
                let ([v], cell) = obj::take_ref::<1>(lit);
                Ok(of_format(obj::build_ref(cell, 3, [fmt::nat_repr(v)])))
            } else {
                let ([s], _) = obj::take_ref::<1>(lit);
                Ok(string_msg(s))
            }
        }
        3 => {
            let ([id, nargs], _) = obj::take_ref::<2>(key);
            let args = go_n(m, &nargs)?;
            let f = call!(l_Lean_MessageData_ofExpr, call!(l_Lean_mkFVar, id));
            mk_app(f, &args, paren_if_non_atomic)
        }
        4 => {
            let ([c, nargs], _) = obj::take_ref::<2>(key);
            let e = mk_const_with_level_params(m, c)?;
            let args = go_n(m, &nargs)?;
            mk_app(
                call!(l_Lean_MessageData_ofExpr, e),
                &args,
                paren_if_non_atomic,
            )
        }
        5 => {
            let args = go_n(m, &obj::boxed(1))?;
            mk_app(msg_forall(), &args, paren_if_non_atomic)
        }
        _ => {
            let ([_, i, nargs], _) = obj::take_ref::<3>(key);
            let s = go(m, true)?;
            let args = go_n(m, &nargs)?;
            // `m!"{s}.{i+1}"`: `go`'s result cell holds the index's text.
            let s = compose(s, msg_dot());
            let i1 = call!(lean_nat_add, i, obj::boxed(1));
            let idx = obj::ctor_in_lean_cell(3, [fmt::nat_repr(i1)]);
            let f = compose(s, of_format(idx));
            mk_app(f, &args, paren_if_non_atomic)
        }
    }
}

/// `keysAsPattern keys` (`keys` owned; the `CoreM` context and state borrowed): an `EStateM`
/// result.
fn keys_as_pattern(keys: ObjRef, ctx: Obj, st: Obj) -> ObjRef {
    let list = call!(lean_array_to_list, keys);
    let r = unsafe { own(lean_st_mk_ref(list.into_raw())) };
    let m = Core {
        keys: r.raw(),
        ctx,
        st,
    };
    match go(m, false) {
        // `go`'s result cell becomes this one.
        Ok(msg) => {
            heartbeat::refund(1);
            obj::ctor(0, [msg], 0)
        }
        Err(e) => {
            heartbeat::refund(1);
            obj::ctor(1, [e], 0)
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Entry points: the compiled module's C symbols and calling conventions. Each forwards to the
// renamed original when `SLEAN_RUST` excludes the module and is compared with it under
// `SLEAN_RUST_CHECK`.

slean_leanobj::entry!(MODULE, "Lean.Meta.DiscrTree.mkNoindexAnnotation",
    fn l_Lean_Meta_DiscrTree_mkNoindexAnnotation(e: O) -> O,
    owned [e], mk_noindex_annotation(own(e)).into_raw());

slean_leanobj::entry!(MODULE, "Lean.Meta.DiscrTree.hasNoindexAnnotation",
    fn l_Lean_Meta_DiscrTree_hasNoindexAnnotation(e: O) -> u8,
    owned [], has_noindex_annotation(borrow(&e)) as u8);

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_DiscrTree_hasNoindexAnnotation___boxed(e: Obj) -> Obj {
    let r = unsafe { l_Lean_Meta_DiscrTree_hasNoindexAnnotation(e) };
    drop(own(e));
    lean_box(r as usize)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg() -> Obj {
    unsafe { P_EMPTY_NODE }.get()
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_DiscrTree_instInhabitedTrie(_alpha: Obj) -> Obj {
    unsafe { P_EMPTY_NODE }.get()
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_DiscrTree_instInhabited___redArg() -> Obj {
    empty_tree().into_raw()
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_DiscrTree_instInhabited(_alpha: Obj) -> Obj {
    inst_inhabited().into_raw()
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_DiscrTree_empty___redArg() -> Obj {
    empty_tree().into_raw()
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_DiscrTree_empty(_alpha: Obj) -> Obj {
    EMPTY.get(init_from_empty_tree)
}

/// `instance : ToExpr Key`, set by the initializer.
#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_DiscrTree_instToExprKey: Obj = std::ptr::null_mut();

slean_leanobj::entry!(MODULE, "Lean.Meta.DiscrTree.Key.lt",
    fn l_Lean_Meta_DiscrTree_Key_lt(a: O, b: O) -> u8,
    owned [], key_lt(borrow(&a), borrow(&b)) as u8);

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_DiscrTree_Key_lt___boxed(a: Obj, b: Obj) -> Obj {
    let r = unsafe { l_Lean_Meta_DiscrTree_Key_lt(a, b) };
    drop((own(b), own(a)));
    lean_box(r as usize)
}

/// `instance : LT Key`: a proposition-valued structure, erased.
#[unsafe(no_mangle)]
pub static l_Lean_Meta_DiscrTree_instLTKey: SyncPtr = SyncPtr::boxed(0);

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_DiscrTree_instDecidableLtKey(a: Obj, b: Obj) -> u8 {
    unsafe { l_Lean_Meta_DiscrTree_Key_lt(a, b) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_DiscrTree_instDecidableLtKey___boxed(a: Obj, b: Obj) -> Obj {
    let r = unsafe { l_Lean_Meta_DiscrTree_instDecidableLtKey(a, b) };
    drop((own(b), own(a)));
    lean_box(r as usize)
}

slean_leanobj::entry!(MODULE, "Lean.Meta.DiscrTree.Key.format",
    fn l_Lean_Meta_DiscrTree_Key_format(k: O) -> O,
    owned [k], key_format(own(k)).into_raw());

static INST_TO_FORMAT_KEY: StaticClosure =
    StaticClosure::new(l_Lean_Meta_DiscrTree_Key_format as *const c_void, 1);
#[unsafe(no_mangle)]
pub static l_Lean_Meta_DiscrTree_instToFormatKey: SyncPtr = SyncPtr::of(&INST_TO_FORMAT_KEY);

slean_leanobj::entry!(MODULE, "Lean.Meta.DiscrTree.Trie.format",
    fn l_Lean_Meta_DiscrTree_Trie_format(alpha: O, inst: O, t: O) -> O,
    owned [inst, t], trie_format(own(inst), own(t)).into_raw());

/// `â¨fâ©` for `f : {Î±} â [ToFormat Î±] â _ â Format`: the instance fixed in a closure.
fn format_instance(f: *const c_void, inst: Obj) -> Obj {
    closure(f, 3, vec![obj::boxed(0), own(inst)]).into_raw()
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_DiscrTree_instToFormatTrie(_alpha: Obj, inst: Obj) -> Obj {
    format_instance(l_Lean_Meta_DiscrTree_Trie_format as *const c_void, inst)
}

slean_leanobj::entry!(MODULE, "Lean.Meta.DiscrTree.format",
    fn l_Lean_Meta_DiscrTree_format___redArg(inst: O, d: O) -> O,
    owned [inst, d], format(own(inst), own(d)).into_raw());

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_DiscrTree_format(_alpha: Obj, inst: Obj, d: Obj) -> Obj {
    unsafe { l_Lean_Meta_DiscrTree_format___redArg(inst, d) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_DiscrTree_instToFormat(_alpha: Obj, inst: Obj) -> Obj {
    format_instance(l_Lean_Meta_DiscrTree_format as *const c_void, inst)
}

slean_leanobj::entry!(MODULE, "Lean.Meta.DiscrTree.createNodes",
    fn l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_createNodes(alpha: O, keys: O, v: O, i: O) -> O,
    owned [v], create_nodes(borrow(&keys), own(v), lean_unbox(i)).into_raw());

slean_leanobj::entry!(MODULE, "Lean.Meta.DiscrTree.insertKeyValue",
    fn l_Lean_Meta_DiscrTree_insertKeyValue___redArg(beq: O, d: O, keys: O, v: O) -> O,
    owned [beq, d, keys, v], insert_key_value(own(beq), own(d), own(keys), own(v)).into_raw());

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_DiscrTree_insertKeyValue(
    _alpha: Obj,
    beq: Obj,
    d: Obj,
    keys: Obj,
    v: Obj,
) -> Obj {
    unsafe { l_Lean_Meta_DiscrTree_insertKeyValue___redArg(beq, d, keys, v) }
}

/// `insertCore`: the deprecated name of `insertKeyValue`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_DiscrTree_insertCore(
    _alpha: Obj,
    beq: Obj,
    d: Obj,
    keys: Obj,
    v: Obj,
) -> Obj {
    unsafe { l_Lean_Meta_DiscrTree_insertKeyValue___redArg(beq, d, keys, v) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_DiscrTree_keysAsPattern(keys: Obj, ctx: Obj, st: Obj) -> Obj {
    const SYM: &str = "l_Lean_Meta_DiscrTree_keysAsPattern";
    if !port::enabled(MODULE) {
        return unsafe { original!(Fn3, SYM)(keys, ctx, st) };
    }
    unsafe {
        slean_leanobj::crosscheck_m::monadic(
            MODULE,
            "Lean.Meta.DiscrTree.keysAsPattern",
            &[st],
            &[keys],
            || keys_as_pattern(own(keys), ctx, st).into_raw(),
            || original!(Fn3, SYM)(keys, ctx, st),
        )
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_DiscrTree_keysAsPattern___boxed(
    keys: Obj,
    ctx: Obj,
    st: Obj,
    _world: Obj,
) -> Obj {
    let r = unsafe { l_Lean_Meta_DiscrTree_keysAsPattern(keys, ctx, st) };
    drop((own(st), own(ctx)));
    r
}

// ---------------------------------------------------------------------------------------------
// Initialization: the imports, then `instToExprKey` (shared with the original, which checks run).

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Meta_DiscrTree_Basic, meta_initialize_Lean_Meta_DiscrTree_Basic,
        initialize_Lean_Meta_DiscrTree_Basic;
    imports: [
        Lean_Meta_DiscrTree_Types: runtime_initialize_Lean_Meta_DiscrTree_Types,
            initialize_Lean_Meta_DiscrTree_Types,
        Lean_CoreM: runtime_initialize_Lean_CoreM, initialize_Lean_CoreM,
        Init_Data_Range_Polymorphic_Iterators: runtime_initialize_Init_Data_Range_Polymorphic_Iterators,
            initialize_Init_Data_Range_Polymorphic_Iterators,
        Init_Omega: runtime_initialize_Init_Omega, initialize_Init_Omega,
    ];
    globals: [l_Lean_Meta_DiscrTree_instToExprKey];
    aliases: [];
    local_aliases: [
        P_NOINDEX = "l_Lean_Meta_DiscrTree_mkNoindexAnnotation___closed__1_value",
        P_EMPTY_ARRAY = "l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg___closed__0_value",
        P_EMPTY_NODE = "l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg___closed__1_value",
        P_CREATE_NODES_EMPTY =
            "l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_createNodes___redArg___closed__0_value",
        P_FMT_STAR = "l_Lean_Meta_DiscrTree_Key_format___closed__1_value",
        P_FMT_OTHER = "l_Lean_Meta_DiscrTree_Key_format___closed__3_value",
        P_FMT_ARROW = "l_Lean_Meta_DiscrTree_Key_format___closed__5_value",
        P_FMT_DOT = "l_Lean_Meta_DiscrTree_Key_format___closed__7_value",
        P_ARROW_SEP = "l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__1_value",
        P_LPAREN = "l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__6_value",
        P_RPAREN = "l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__7_value",
        P_CHAIN = "l_Lean_Meta_DiscrTree_Trie_format___redArg___closed__1_value",
        P_NODE = "l_Lean_Meta_DiscrTree_Trie_format___redArg___closed__3_value",
        P_SPACE = "l_Lean_Meta_DiscrTree_Trie_format___redArg___closed__5_value",
        P_HASH = "l_Lean_Meta_DiscrTree_Trie_format___redArg___closed__7_value",
    ];
    once_aliases: [
        EMPTY_ENTRIES = "l_Lean_Meta_DiscrTree_instInhabited___redArg___closed__0",
        EMPTY_TREE = "l_Lean_Meta_DiscrTree_instInhabited___redArg___closed__1",
        INST_INHABITED = "l_Lean_Meta_DiscrTree_instInhabited___closed__0",
        EMPTY = "l_Lean_Meta_DiscrTree_empty___closed__0",
        C_STAR = "l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__6",
        C_OTHER = "l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__9",
        C_LIT = "l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__12",
        C_NAT_VAL = "l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__16",
        C_STR_VAL = "l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__19",
        C_FVAR = "l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__22",
        C_FVAR_ID_MK = "l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__26",
        C_CONST = "l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__29",
        C_ARROW = "l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__32",
        C_PROJ = "l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__35",
        C_KEY = "l_Lean_Meta_DiscrTree_instToExprKey___closed__2",
        MSG_LINE = "l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_mkApp_spec__0___redArg___closed__0",
        MSG_EMPTY = "l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_mkApp___closed__1",
        MSG_UNDERSCORE = "l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__2",
        MSG_OTHER = "l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__5",
        MSG_FORALL = "l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__7",
        MSG_DOT = "l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__8",
    ];
    runtime: |_| {
        unsafe {
            let v = INST_TO_EXPR_KEY.get(init_inst_to_expr_key);
            lean_mark_persistent(v);
            l_Lean_Meta_DiscrTree_instToExprKey = v;
        }
        None
    };
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_Meta_DiscrTree_mkNoindexAnnotation as *const (),
        l_Lean_Meta_DiscrTree_hasNoindexAnnotation as *const (),
        l_Lean_Meta_DiscrTree_hasNoindexAnnotation___boxed as *const (),
        l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg as *const (),
        l_Lean_Meta_DiscrTree_instInhabitedTrie as *const (),
        l_Lean_Meta_DiscrTree_instInhabited___redArg as *const (),
        l_Lean_Meta_DiscrTree_instInhabited as *const (),
        l_Lean_Meta_DiscrTree_empty___redArg as *const (),
        l_Lean_Meta_DiscrTree_empty as *const (),
        &raw const l_Lean_Meta_DiscrTree_instToExprKey as *const (),
        l_Lean_Meta_DiscrTree_Key_lt as *const (),
        l_Lean_Meta_DiscrTree_Key_lt___boxed as *const (),
        &raw const l_Lean_Meta_DiscrTree_instLTKey as *const (),
        l_Lean_Meta_DiscrTree_instDecidableLtKey as *const (),
        l_Lean_Meta_DiscrTree_instDecidableLtKey___boxed as *const (),
        l_Lean_Meta_DiscrTree_Key_format as *const (),
        &raw const l_Lean_Meta_DiscrTree_instToFormatKey as *const (),
        l_Lean_Meta_DiscrTree_Trie_format as *const (),
        l_Lean_Meta_DiscrTree_instToFormatTrie as *const (),
        l_Lean_Meta_DiscrTree_format___redArg as *const (),
        l_Lean_Meta_DiscrTree_format as *const (),
        l_Lean_Meta_DiscrTree_instToFormat as *const (),
        l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_createNodes as *const (),
        l_Lean_Meta_DiscrTree_insertKeyValue___redArg as *const (),
        l_Lean_Meta_DiscrTree_insertKeyValue as *const (),
        l_Lean_Meta_DiscrTree_insertCore as *const (),
        l_Lean_Meta_DiscrTree_keysAsPattern as *const (),
        l_Lean_Meta_DiscrTree_keysAsPattern___boxed as *const (),
        runtime_initialize_Lean_Meta_DiscrTree_Basic as *const (),
        meta_initialize_Lean_Meta_DiscrTree_Basic as *const (),
        initialize_Lean_Meta_DiscrTree_Basic as *const (),
    ]
}
