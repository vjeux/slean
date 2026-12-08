//! Port of Lean v4.36.0's `src/Lean/Meta/DiscrTree/Main.lean` (Copyright Microsoft Corporation,
//! Apache 2.0): computing the keys of expressions (`mkPath`), inserting into discrimination
//! trees, and retrieving the candidates that match or unify with an expression (`getMatch`,
//! `getMatchWithExtra`, `getMatchLiberal`, `getUnify`).
//!
//! The `MetaM` functions follow Lean's compiled code at their boundaries (see `meta_m`): a
//! callee's result cell comes back with its value, and the function builds its own result in it
//! where the compiled code does, so allocations (heartbeats) are Lean's.

use super::types::{self, Key, Trie};
use slean_leanobj::compiled::{self as obj, Cell, Got, M, O};
use slean_leanobj::meta_m::Meta;
use slean_leanobj::obj::{ObjRef, name_eq};
use slean_leanobj::statics::{ObjOnce, StaticArray, StaticCtor, StaticString, SyncPtr};
use slean_rt::lean::*;

const MODULE: &str = "Lean.Meta.DiscrTree.Main";

fn own(o: O) -> ObjRef {
    unsafe { ObjRef::from_owned(o) }
}

fn borrow(o: &O) -> &ObjRef {
    unsafe { ObjRef::borrow(o) }
}

/// A static object (persistent: references need no counting).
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

unsafe extern "C" {
    fn l_Lean_Expr_isRawNatLit(e: O) -> u8;
    fn l_Lean_Expr_getAppFn(e: O) -> O;
    fn l_Lean_Expr_getAppNumArgs(e: O) -> O;
    fn l_Lean_Expr_appArg_x21(e: O) -> O;
    fn l_Lean_Expr_appFn_x21(e: O) -> O;
    fn l_Lean_Expr_getRevArg_x21(e: O, i: O) -> O;
    fn l_Lean_Expr_isConstOf(e: O, n: O) -> u8;
    fn l_Lean_Expr_hasExprMVar(e: O) -> u8;
    fn l_Lean_Expr_isApp(e: O) -> u8;
    fn l_Lean_Expr_etaExpandedStrict_x3f(e: O) -> O;
    fn l_Lean_Meta_ParamInfo_isImplicit(i: O) -> u8;
    fn l_Lean_Meta_ParamInfo_isStrictImplicit(i: O) -> u8;
    fn l_Lean_isClass(env: O, n: O) -> u8;
    fn l_Lean_mkMVar(id: O) -> O;
    fn l_Lean_instBEqMVarId_beq(a: O, b: O) -> u8;
    fn l_Lean_Meta_DiscrTree_mkNoindexAnnotation(e: O) -> O;
    fn l_Lean_Meta_DiscrTree_hasNoindexAnnotation(e: O) -> u8;
    fn l_Lean_Meta_DiscrTree_insertKeyValue___redArg(beq: O, d: O, keys: O, v: O) -> O;
}

// ---------------------------------------------------------------------------------------------
// Expressions.

fn nat(n: usize) -> ObjRef {
    obj::boxed(n)
}

fn nat_value(n: &ObjRef) -> usize {
    lean_unbox(n.raw())
}

fn get_app_fn(e: &ObjRef) -> ObjRef {
    own(unsafe { l_Lean_Expr_getAppFn(e.raw()) })
}

fn get_app_num_args(e: &ObjRef) -> ObjRef {
    own(unsafe { l_Lean_Expr_getAppNumArgs(e.raw()) })
}

fn app_arg(e: &ObjRef) -> ObjRef {
    own(unsafe { l_Lean_Expr_appArg_x21(e.raw()) })
}

/// `e.getArg! i` for `e` with `n` arguments: `getRevArg! (n - i - 1)`.
fn get_arg(e: &ObjRef, n: usize, i: usize) -> ObjRef {
    own(unsafe { l_Lean_Expr_getRevArg_x21(e.raw(), lean_box(n - i - 1)) })
}

fn expr_kind(e: &ObjRef) -> u32 {
    obj::tag(e)
}

const LIT: u32 = 9;
const CONST: u32 = 4;
const FVAR: u32 = 1;
const MVAR: u32 = 2;
const APP: u32 = 5;
const FORALL: u32 = 7;
const PROJ: u32 = 11;

// ---------------------------------------------------------------------------------------------
// Closed names and terms.

static S_TMP: StaticString<16> = slean_leanobj::static_string!("_discr_tree_tmp");
static S_NAT: StaticString<4> = slean_leanobj::static_string!("Nat");
static S_ZERO: StaticString<5> = slean_leanobj::static_string!("zero");
static S_OF_NAT_NS: StaticString<6> = slean_leanobj::static_string!("OfNat");
static S_OF_NAT: StaticString<6> = slean_leanobj::static_string!("ofNat");
static S_SUCC: StaticString<5> = slean_leanobj::static_string!("succ");
static S_HADD_NS: StaticString<5> = slean_leanobj::static_string!("HAdd");
static S_HADD: StaticString<5> = slean_leanobj::static_string!("hAdd");
static S_ADD: StaticString<4> = slean_leanobj::static_string!("add");
static S_ADD_NS: StaticString<4> = slean_leanobj::static_string!("Add");
static S_EQ: StaticString<3> = slean_leanobj::static_string!("Eq");

const H_NAT: [u8; 8] = [155, 221, 223, 104, 58, 13, 204, 158];

slean_leanobj::static_name!(n_tmp; S_TMP, [52, 72, 223, 190, 190, 84, 146, 120]);
slean_leanobj::static_name!(n_nat_zero; S_NAT, H_NAT; S_ZERO, [51, 81, 163, 94, 71, 156, 90, 186]);
slean_leanobj::static_name!(n_of_nat; S_OF_NAT_NS, [135, 241, 166, 108, 243, 216, 193, 244];
    S_OF_NAT, [2, 108, 58, 34, 100, 49, 50, 216]);
slean_leanobj::static_name!(n_nat_succ; S_NAT, H_NAT; S_SUCC, [93, 165, 73, 246, 125, 40, 156, 223]);
slean_leanobj::static_name!(n_nat; S_NAT, H_NAT);
slean_leanobj::static_name!(n_hadd; S_HADD_NS, [221, 239, 47, 196, 170, 166, 59, 144];
    S_HADD, [134, 172, 115, 219, 189, 252, 56, 148]);
slean_leanobj::static_name!(n_add_add; S_ADD_NS, [123, 91, 0, 102, 155, 93, 69, 240];
    S_ADD, [50, 34, 112, 179, 66, 45, 192, 92]);
slean_leanobj::static_name!(n_nat_add; S_NAT, H_NAT; S_ADD, [210, 189, 86, 121, 130, 22, 242, 236]);
slean_leanobj::static_name!(n_eq; S_EQ, [143, 37, 101, 248, 9, 246, 191, 223]);

/// `some 0`, `toNatLit?.loop`'s result for `Nat.zero`.
static SOME_ZERO: StaticCtor<1, 0> = StaticCtor::new(1, [SyncPtr::boxed(0)], []);
/// `Key.const `Eq 3`, `#[Key.const `Eq 3, .star, .star, .star]` and `#[.star]`.
static KEY_EQ3: StaticCtor<2, 0> =
    StaticCtor::new(4, [SyncPtr::of(&n_eq::N), SyncPtr::boxed(3)], []);
static KEYS_EQ: StaticArray<4> = StaticArray::new([
    SyncPtr::of(&KEY_EQ3),
    SyncPtr::boxed(0),
    SyncPtr::boxed(0),
    SyncPtr::boxed(0),
]);
static KEYS_STAR: StaticArray<1> = StaticArray::new([SyncPtr::boxed(0)]);
/// `getKeyArgs`'s `#[]` and its `(.star, #[])` and `(.other, #[])`.
static NO_ARGS: StaticArray<0> = StaticArray::new([]);
static STAR_NO_ARGS: StaticCtor<2, 0> =
    StaticCtor::new(0, [SyncPtr::boxed(0), SyncPtr::of(&NO_ARGS)], []);
static OTHER_NO_ARGS: StaticCtor<2, 0> =
    StaticCtor::new(0, [SyncPtr::boxed(1), SyncPtr::of(&NO_ARGS)], []);
/// `getStarResult`'s `#[]`, and `findKey`'s `default : Trie α` (`.node #[] #[]`) built from it.
static STAR_RESULT_EMPTY: StaticArray<0> = StaticArray::new([]);
static DEFAULT_TRIE: StaticCtor<2, 0> = StaticCtor::new(
    1,
    [
        SyncPtr::of(&STAR_RESULT_EMPTY),
        SyncPtr::of(&STAR_RESULT_EMPTY),
    ],
    [],
);

// Pointers through which the static objects that end up in results are read (a checked port
// aims them at the original's: `local_aliases` below).
static mut P_SOME_ZERO: SyncPtr = SyncPtr::of(&SOME_ZERO);
static mut P_STAR_NO_ARGS: SyncPtr = SyncPtr::of(&STAR_NO_ARGS);
static mut P_OTHER_NO_ARGS: SyncPtr = SyncPtr::of(&OTHER_NO_ARGS);
static mut P_NO_ARGS: SyncPtr = SyncPtr::of(&NO_ARGS);
static mut P_STAR_RESULT_EMPTY: SyncPtr = SyncPtr::of(&STAR_RESULT_EMPTY);
static mut P_DEFAULT_TRIE: SyncPtr = SyncPtr::of(&DEFAULT_TRIE);

/// `private def tmpStar := mkMVar tmpMVarId` and `initCapacity := 8`, set by the initializer.
#[unsafe(no_mangle)]
pub static mut l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_tmpStar: O =
    std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_initCapacity: O =
    std::ptr::null_mut();

fn tmp_star() -> ObjRef {
    unsafe {
        ObjRef::from_borrowed(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_tmpStar)
    }
}

const INIT_CAPACITY: usize = 8;

// ---------------------------------------------------------------------------------------------
// Keys.

/// `Key.arity`.
pub fn key_arity(k: &ObjRef) -> ObjRef {
    match Key::of(k) {
        Key::Const(_, a) | Key::FVar(_, a) => a.clone(),
        Key::Arrow => nat(1),
        Key::Proj(_, _, a) => own(unsafe { lean_nat_add(lean_box(1), a.raw()) }),
        _ => nat(0),
    }
}

/// `Key.lit v`, `Key.const c n`, `Key.fvar f n`, `Key.proj s i n`.
fn key_lit(v: ObjRef) -> ObjRef {
    obj::ctor(2, [v], 0)
}
fn key_const(c: ObjRef, n: ObjRef) -> ObjRef {
    obj::ctor(4, [c, n], 0)
}
fn key_fvar(f: ObjRef, n: ObjRef) -> ObjRef {
    obj::ctor(3, [f, n], 0)
}
fn key_proj(s: ObjRef, i: ObjRef, n: ObjRef) -> ObjRef {
    obj::ctor(6, [s, i, n], 0)
}
const KEY_STAR: usize = 0;
const KEY_OTHER: usize = 1;
const KEY_ARROW: usize = 5;

/// `(a, b)`.
fn pair(a: ObjRef, b: ObjRef) -> ObjRef {
    obj::ctor(0, [a, b], 0)
}

// ---------------------------------------------------------------------------------------------
// Numerals and offsets.

/// `isNumeral e`: a raw natural literal, `Nat.zero`, `Nat.succ n` or `OfNat.ofNat _ n _` of a
/// numeral.
fn is_numeral(e: &ObjRef) -> bool {
    let mut e = e.clone();
    loop {
        if unsafe { l_Lean_Expr_isRawNatLit(e.raw()) } != 0 {
            return true;
        }
        let f = get_app_fn(&e);
        if expr_kind(&f) != CONST {
            return false;
        }
        let name = f.field(0);
        let n = nat_value(&get_app_num_args(&e));
        if name_eq(name, &at(SyncPtr::of(&n_nat_succ::N))) && n == 1 {
            e = app_arg(&e);
        } else if name_eq(name, &at(SyncPtr::of(&n_of_nat::N))) && n == 3 {
            e = get_arg(&e, n, 1);
        } else {
            return name_eq(name, &at(SyncPtr::of(&n_nat_zero::N))) && n == 0;
        }
    }
}

/// `toNatLit?.loop e : OptionT Id Nat`: the value of a numeral, as an `Option Nat`.
fn to_nat_lit_loop(e: &ObjRef) -> ObjRef {
    let f = get_app_fn(e);
    match expr_kind(&f) {
        LIT if obj::tag(f.field(0)) == 0 => {
            // `return n`: the literal's cell becomes the `some` when it is exclusive.
            let lit = f.field(0).clone();
            drop(f);
            let ([n], cell) = obj::take_ref::<1>(lit);
            obj::build_ref(cell, 1, [n])
        }
        CONST => {
            let name = f.field(0);
            let n = nat_value(&get_app_num_args(e));
            if name_eq(name, &at(SyncPtr::of(&n_nat_succ::N))) && n == 1 {
                // `return r+1`: in the cell of the inner `some`.
                let r = to_nat_lit_loop(&app_arg(e));
                if r.is_scalar() {
                    return r;
                }
                let ([v], cell) = obj::take_ref::<1>(r);
                let v1 = own(unsafe { lean_nat_add(v.into_raw(), lean_box(1)) });
                obj::build_ref(cell, 1, [v1])
            } else if name_eq(name, &at(SyncPtr::of(&n_of_nat::N))) && n == 3 {
                to_nat_lit_loop(&get_arg(e, n, 1))
            } else if name_eq(name, &at(SyncPtr::of(&n_nat_zero::N))) && n == 0 {
                at(unsafe { P_SOME_ZERO })
            } else {
                obj::boxed(0)
            }
        }
        _ => obj::boxed(0),
    }
}

/// `toNatLit? e : Option Literal`: `some (.natVal n)` for a numeral `e` of value `n` (the
/// `some` in the cell of `loop`'s).
fn to_nat_lit(e: &ObjRef) -> ObjRef {
    if !is_numeral(e) {
        return obj::boxed(0);
    }
    let r = to_nat_lit_loop(e);
    if r.is_scalar() {
        return r;
    }
    let ([n], cell) = obj::take_ref::<1>(r);
    let lit = obj::ctor(0, [n], 0);
    obj::build_ref(cell, 1, [lit])
}

/// `isNatType e`: `(← whnf e).isConstOf ``Nat`.
fn is_nat_type(m: &Meta, e: ObjRef) -> M<Got> {
    let g = m.whnf_cell(e)?;
    let b = unsafe { l_Lean_Expr_isConstOf(g.value.raw(), SyncPtr::of(&n_nat::N).get()) };
    obj::ret_in(g.cell, obj::boxed(b as usize))
}

/// `isOffset fName e`.
fn is_offset(m: &Meta, f_name: &ObjRef, e: &ObjRef) -> M<Got> {
    let n = nat_value(&get_app_num_args(e));
    let is = |name: &'static StaticCtor<2, 8>| name_eq(f_name, &at(SyncPtr::of(name)));
    if is(&n_nat_add::N) && n == 2 {
        obj::ret(obj::boxed(is_numeral(&app_arg(e)) as usize))
    } else if is(&n_add_add::N) && n == 4 {
        let g = is_nat_type(m, get_arg(e, n, 0))?;
        let b = lean_unbox(g.value.raw()) != 0 && is_numeral(&app_arg(e));
        obj::ret_in(g.cell, obj::boxed(b as usize))
    } else if is(&n_hadd::N) && n == 6 {
        let g = is_nat_type(m, get_arg(e, n, 1))?;
        let b = lean_unbox(g.value.raw()) != 0 && is_numeral(&app_arg(e));
        obj::ret_in(g.cell, obj::boxed(b as usize))
    } else {
        obj::ret(obj::boxed((is(&n_nat_succ::N) && n == 1) as usize))
    }
}

// ---------------------------------------------------------------------------------------------
// Reduction.

fn eta_expanded_strict(e: &ObjRef) -> Option<ObjRef> {
    let r = call!(l_Lean_Expr_etaExpandedStrict_x3f, e.clone());
    if r.is_scalar() {
        None
    } else {
        Some(r.field(0).clone())
    }
}

/// The value of an `Option`, if any.
fn option(o: ObjRef) -> Option<ObjRef> {
    if o.is_scalar() {
        None
    } else {
        Some(o.field(0).clone())
    }
}

/// `reduce e`: `whnfCore`, unfolding definitions and eta-reducing until neither applies.
pub fn reduce(m: &Meta, mut e: ObjRef) -> M<Got> {
    loop {
        let g1 = m.whnf_core_cell(e)?;
        let e1 = g1.value;
        let g2 = m.unfold_definition_cell(e1.clone())?;
        match option(g2.value) {
            Some(e2) => e = e2,
            None => match eta_expanded_strict(&e1) {
                Some(e3) => e = e3,
                None => {
                    drop(g1.cell);
                    return obj::ret_in(g2.cell, e1);
                }
            },
        }
    }
}

/// `isBadKey fn`: not a literal, constant, free variable, projection or `∀`.
fn is_bad_key(f: &ObjRef) -> bool {
    !matches!(expr_kind(f), LIT | CONST | FVAR | PROJ | FORALL)
}

/// `reduceUntilBadKey.step e`.
fn reduce_until_bad_key_step(m: &Meta, mut e: ObjRef) -> M<Got> {
    loop {
        let g1 = m.whnf_core_cell(e)?;
        let e1 = g1.value;
        let g2 = m.unfold_definition_cell(e1.clone())?;
        match option(g2.value) {
            Some(e2) if !is_bad_key(&get_app_fn(&e2)) => {
                drop(g1.cell);
                drop(g2.cell);
                e = e2;
            }
            _ => {
                drop(g1.cell);
                return obj::ret_in(g2.cell, e1);
            }
        }
    }
}

/// `reduceUntilBadKey e`.
fn reduce_until_bad_key(m: &Meta, mut e: ObjRef) -> M<Got> {
    loop {
        let g = reduce_until_bad_key_step(m, e)?;
        match eta_expanded_strict(&g.value) {
            Some(e1) => e = e1,
            None => return Ok(g),
        }
    }
}

/// `reduceDT e root`.
pub fn reduce_dt(m: &Meta, e: ObjRef, root: bool) -> M<Got> {
    if root {
        reduce_until_bad_key(m, e)
    } else {
        reduce(m, e)
    }
}

// ---------------------------------------------------------------------------------------------
// Paths.

fn array_size(a: &ObjRef) -> usize {
    unsafe { lean_array_size(a.raw()) }
}

fn array_get(a: &ObjRef, i: usize) -> &ObjRef {
    unsafe { ObjRef::borrow(&*lean_array_cptr(a.raw()).add(i)) }
}

fn push(a: ObjRef, v: ObjRef) -> ObjRef {
    call!(lean_array_push, a, v)
}

/// `pushWildcards n todo`.
fn push_wildcards(n: usize, mut todo: ObjRef) -> ObjRef {
    for _ in 0..n {
        todo = push(todo, tmp_star());
    }
    todo
}

/// `ignoreArg a i infos`: instance arguments, non-type implicit arguments and proofs are
/// ignored.
fn ignore_arg(m: &Meta, a: ObjRef, i: usize, infos: &ObjRef) -> M<Got> {
    if i < array_size(infos) {
        let info = array_get(infos, i);
        // `info.isInstance`: after the one object field, the fifth scalar byte.
        if unsafe { lean_ctor_get_uint8(info.raw(), 8 + 4) } != 0 {
            return obj::ret(obj::boxed(1));
        }
        let implicit = unsafe {
            l_Lean_Meta_ParamInfo_isImplicit(info.raw()) != 0
                || l_Lean_Meta_ParamInfo_isStrictImplicit(info.raw()) != 0
        };
        if implicit {
            let g = m.is_type_cell(a)?;
            let b = lean_unbox(g.value.raw()) == 0;
            return obj::ret_in(g.cell, obj::boxed(b as usize));
        }
    }
    m.is_proof_cell(a)
}

/// `pushArgsAux infos i e todo`: the arguments of `e` from the last, wildcards for the ignored.
fn push_args_aux(
    m: &Meta,
    infos: &ObjRef,
    mut i: usize,
    mut e: ObjRef,
    mut todo: ObjRef,
) -> M<Got> {
    while expr_kind(&e) == APP {
        let (f, a) = (e.field(0).clone(), e.field(1).clone());
        let ignored = m_bool(ignore_arg(m, a.clone(), i, infos)?);
        todo = push(todo, if ignored { tmp_star() } else { a });
        i = i.saturating_sub(1);
        e = f;
    }
    obj::ret(todo)
}

/// The `Bool` a monadic call returned (its result cell freed).
fn m_bool(g: Got) -> bool {
    lean_unbox(g.value.raw()) != 0
}

fn has_noindex_annotation(e: &ObjRef) -> bool {
    unsafe { l_Lean_Meta_DiscrTree_hasNoindexAnnotation(e.raw()) != 0 }
}

/// `return (.lit v, todo)`: the key, the pair and the result are new.
fn lit_result(v: ObjRef, todo: ObjRef) -> M<Got> {
    obj::ret(pair(key_lit(v), todo))
}

/// `pushArgs`'s `push k nargs todo`: the arguments of `e` (from `getFunInfoNArgs fn nargs`), or
/// wildcards when `noIndexAtArgs`.
fn push_key_args(
    m: &Meta,
    k: ObjRef,
    f: ObjRef,
    nargs: ObjRef,
    e: &ObjRef,
    todo: ObjRef,
    no_index: bool,
) -> M<Got> {
    let n = nat_value(&nargs);
    let info = m.get_fun_info_nargs_cell(f, nargs)?;
    let todo = if no_index {
        push_wildcards(n, todo)
    } else {
        let infos = info.value.field(0).clone();
        push_args_aux(m, &infos, n.saturating_sub(1), e.clone(), todo)?.value
    };
    drop(info);
    obj::ret(pair(k, todo))
}

/// `pushArgs root todo e noIndexAtArgs`: the key of `e` and `todo` with the arguments to visit.
fn push_args(m: &Meta, root: bool, todo: ObjRef, e: ObjRef, no_index: bool) -> M<Got> {
    if has_noindex_annotation(&e) {
        return obj::ret(pair(obj::boxed(KEY_STAR), todo));
    }
    let Got { value: e, cell } = reduce_dt(m, e, root)?;
    let f = get_app_fn(&e);
    match expr_kind(&f) {
        LIT => {
            drop(cell);
            lit_result(f.field(0).clone(), todo)
        }
        CONST => {
            drop(cell);
            if !root {
                let v = to_nat_lit(&e);
                if !v.is_scalar() {
                    return lit_result(v.field(0).clone(), todo);
                }
                let star = is_offset(m, f.field(0), &e)?;
                if m_bool_ref(&star.value) {
                    return obj::ret_in(star.cell, pair(obj::boxed(KEY_STAR), todo));
                }
            }
            let nargs = get_app_num_args(&e);
            let k = key_const(f.field(0).clone(), nargs.clone());
            push_key_args(m, k, f, nargs, &e, todo, no_index)
        }
        PROJ => {
            drop(cell);
            let (s, i, a) = (f.field(0).clone(), f.field(1).clone(), f.field(2).clone());
            let a = if unsafe { l_Lean_isClass(m.env().into_raw(), s.raw()) } != 0 {
                call!(l_Lean_Meta_DiscrTree_mkNoindexAnnotation, a)
            } else {
                a
            };
            let nargs = get_app_num_args(&e);
            let k = key_proj(s, i, nargs.clone());
            let todo = push(todo, a);
            push_key_args(m, k, f, nargs, &e, todo, no_index)
        }
        FVAR => {
            drop(cell);
            let nargs = get_app_num_args(&e);
            let k = key_fvar(f.field(0).clone(), nargs.clone());
            push_key_args(m, k, f, nargs, &e, todo, no_index)
        }
        MVAR => {
            let id = f.field(0);
            if unsafe { l_Lean_instBEqMVarId_beq(id.raw(), SyncPtr::of(&n_tmp::N).get()) } != 0 {
                return obj::ret_in(cell, pair(obj::boxed(KEY_STAR), todo));
            }
            drop(cell);
            let g = m.is_read_only_or_synthetic_opaque_cell(id.clone())?;
            let k = if m_bool_ref(&g.value) {
                KEY_OTHER
            } else {
                KEY_STAR
            };
            obj::ret_in(g.cell, pair(obj::boxed(k), todo))
        }
        FORALL => {
            let todo = push(todo, f.field(1).clone());
            obj::ret_in(cell, pair(obj::boxed(KEY_ARROW), todo))
        }
        _ => obj::ret_in(cell, pair(obj::boxed(KEY_OTHER), todo)),
    }
}

fn m_bool_ref(b: &ObjRef) -> bool {
    lean_unbox(b.raw()) != 0
}

/// `mkPathAux root todo keys noIndexAtArgs`.
pub fn mk_path_aux(
    m: &Meta,
    mut root: bool,
    mut todo: ObjRef,
    mut keys: ObjRef,
    no_index: bool,
) -> M<Got> {
    loop {
        let n = array_size(&todo);
        if n == 0 {
            return obj::ret(keys);
        }
        let e = array_get(&todo, n - 1).clone();
        todo = call!(lean_array_pop, todo);
        let g = push_args(m, root, todo, e, no_index)?;
        let ([k, rest], _) = obj::take_ref::<2>(g.value);
        keys = push(keys, k);
        todo = rest;
        root = false;
    }
}

/// `mkPath e noIndexAtArgs`: the keys of `e`, at reducible transparency.
pub fn mk_path(m: &Meta, e: ObjRef, no_index: bool) -> M<Got> {
    // One `.mkEmpty initCapacity` for both `todo` and `keys`, as compiled.
    let empty = call!(lean_mk_empty_array_with_capacity, obj::boxed(INIT_CAPACITY));
    let todo = push(empty.clone(), e);
    m.with_reducible(|m| {
        let g = mk_path_aux(m, true, todo, empty, no_index)?;
        obj::ret_in(g.cell, g.value)
    })
}

fn insert_key_value(beq: ObjRef, d: ObjRef, keys: ObjRef, v: ObjRef) -> ObjRef {
    call!(
        l_Lean_Meta_DiscrTree_insertKeyValue___redArg,
        beq,
        d,
        keys,
        v
    )
}

/// `d.insert e v noIndexAtArgs`.
pub fn insert(m: &Meta, beq: ObjRef, d: ObjRef, e: ObjRef, v: ObjRef, no_index: bool) -> M<Got> {
    let g = mk_path(m, e, no_index)?;
    obj::ret_in(g.cell, insert_key_value(beq, d, g.value, v))
}

fn keys_eq(a: &ObjRef, b: &ObjRef) -> bool {
    array_size(a) == array_size(b)
        && (0..array_size(a)).all(|i| types::beq(array_get(a, i), array_get(b, i)))
}

/// `d.insertIfSpecific e v noIndexAtArgs`: not for the keys `#[*]` and `#[Eq, *, *, *]`.
pub fn insert_if_specific(
    m: &Meta,
    beq: ObjRef,
    d: ObjRef,
    e: ObjRef,
    v: ObjRef,
    no_index: bool,
) -> M<Got> {
    let g = mk_path(m, e, no_index)?;
    let keys = g.value;
    if keys_eq(&keys, &at(SyncPtr::of(&KEYS_STAR))) || keys_eq(&keys, &at(SyncPtr::of(&KEYS_EQ))) {
        drop(g.cell);
        return obj::ret(d);
    }
    obj::ret_in(g.cell, insert_key_value(beq, d, keys, v))
}

// ---------------------------------------------------------------------------------------------
// Retrieval keys.

unsafe extern "C" {
    fn l_Lean_getReducibilityStatusCore(env: O, n: O) -> u8;
    fn l_Lean_isRecCore(env: O, n: O) -> u8;
    fn l_Lean_Meta_isMatcherAppCore_x3f(env: O, e: O) -> O;
    fn l_Lean_Meta_Match_MatcherInfo_getFirstDiscrPos(info: O) -> O;
    fn l_Array_toSubarray___redArg(a: O, start: O, stop: O) -> O;
    fn l_Lean_Expr_sort___override(l: O) -> O;
    fn l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(e: O, args: O, i: O) -> O;
    fn l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(e: O, args: O) -> O;
    fn l_Array_append___redArg(a: O, b: O) -> O;
}

/// `ReducibilityStatus.reducible`.
const STATUS_REDUCIBLE: u8 = 0;

/// `getKeyArgs`'s `default : Expr` for `getAppArgs` (`.sort levelZero`), computed once.
static DUMMY_EXPR: ObjOnce = ObjOnce::new();

unsafe extern "C-unwind" fn init_dummy_expr() -> O {
    unsafe { l_Lean_Expr_sort___override(lean_box(0)) }
}

/// The result cell a compiled `MetaM` call allocates and its caller frees right away.
fn allocated_result() {
    drop(Cell::fresh(1));
}

/// `isReducible c` (Lean's specialization in this module: one result allocated).
fn is_reducible(m: &Meta, c: &ObjRef) -> bool {
    let status =
        unsafe { l_Lean_getReducibilityStatusCore(m.env().into_raw(), c.clone().into_raw()) };
    allocated_result();
    status == STATUS_REDUCIBLE
}

/// `isRec c` (likewise).
fn is_rec(m: &Meta, c: &ObjRef) -> bool {
    let r = unsafe { l_Lean_isRecCore(m.env().into_raw(), c.clone().into_raw()) } != 0;
    allocated_result();
    r
}

/// `e.getAppRevArgs`.
fn get_app_rev_args(e: &ObjRef, nargs: &ObjRef) -> ObjRef {
    let a = call!(lean_mk_empty_array_with_capacity, nargs.clone());
    call!(
        l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux,
        e.clone(),
        a
    )
}

/// The `isDefEqStuck` checks of `getKeyArgs` for `c ...` with metavariables when
/// `isDefEqStuckEx` is set: a reducible `c`, a matcher with a discriminant that has
/// metavariables, or a recursor, are stuck.
fn check_stuck(m: &Meta, c: &ObjRef, e: &ObjRef) -> M<()> {
    if is_reducible(m, c) {
        return m.throw_is_def_eq_stuck_cell();
    }
    let info = call!(l_Lean_Meta_isMatcherAppCore_x3f, m.env(), e.clone());
    if info.is_scalar() {
        if is_rec(m, c) {
            return m.throw_is_def_eq_stuck_cell();
        }
        return Ok(());
    }
    let info = info.field(0).clone();
    let nargs = get_app_num_args(e);
    let n = nat_value(&nargs);
    let dummy = unsafe { ObjRef::from_borrowed(DUMMY_EXPR.get(init_dummy_expr)) };
    let args = call!(lean_mk_array, nargs, dummy);
    let args = call!(
        l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux,
        e.clone(),
        args,
        nat(n.saturating_sub(1))
    );
    let first = own(unsafe { l_Lean_Meta_Match_MatcherInfo_getFirstDiscrPos(info.raw()) });
    let stop = own(unsafe { lean_nat_add(first.raw(), info.field(1).raw()) });
    // `for arg in args[first:stop] do if arg.hasExprMVar then throwIsDefEqStuck`: the
    // subarray's cell is reused at each step, and the loop's `ok ()` is new.
    let sub = call!(l_Array_toSubarray___redArg, args, first, stop);
    let (start, stop) = (nat_value(sub.field(1)), nat_value(sub.field(2)));
    for i in start..stop {
        if unsafe { l_Lean_Expr_hasExprMVar(array_get(sub.field(0), i).raw()) } != 0 {
            return m.throw_is_def_eq_stuck_cell();
        }
    }
    allocated_result();
    Ok(())
}

/// `getKeyArgs e isMatch root`: the key of `e` (after `reduceDT`) and its arguments, last first.
fn get_key_args(m: &Meta, e: ObjRef, is_match: bool, root: bool) -> M<Got> {
    let Got { value: e, cell } = reduce_dt(m, e, root)?;
    if !root {
        let v = to_nat_lit(&e);
        if !v.is_scalar() {
            drop(cell);
            // `.lit v` in the cell of `toNatLit?`'s `some`.
            let ([lit], vcell) = obj::take_ref::<1>(v);
            let k = obj::build_ref(vcell, 2, [lit]);
            return obj::ret(pair(k, at(unsafe { P_NO_ARGS })));
        }
    }
    let f = get_app_fn(&e);
    match expr_kind(&f) {
        LIT => {
            drop(cell);
            obj::ret(pair(key_lit(f.field(0).clone()), at(unsafe { P_NO_ARGS })))
        }
        CONST => {
            let c = f.field(0);
            let stuck_ex = unsafe { lean_ctor_get_uint8(m.config().raw(), 4) } != 0;
            if stuck_ex && unsafe { l_Lean_Expr_hasExprMVar(e.raw()) } != 0 {
                check_stuck(m, c, &e)?;
            }
            let nargs = get_app_num_args(&e);
            let k = key_const(c.clone(), nargs.clone());
            obj::ret_in(cell, pair(k, get_app_rev_args(&e, &nargs)))
        }
        FVAR => {
            drop(cell);
            let nargs = get_app_num_args(&e);
            let k = key_fvar(f.field(0).clone(), nargs.clone());
            obj::ret(pair(k, get_app_rev_args(&e, &nargs)))
        }
        MVAR => {
            drop(cell);
            if is_match {
                return obj::ret(at(unsafe { P_OTHER_NO_ARGS }));
            }
            if unsafe { lean_ctor_get_uint8(m.config().raw(), 4) } != 0 {
                return obj::ret(at(unsafe { P_STAR_NO_ARGS }));
            }
            let g = m.is_read_only_or_synthetic_opaque_cell(f.field(0).clone())?;
            let r = unsafe {
                if m_bool_ref(&g.value) {
                    P_OTHER_NO_ARGS
                } else {
                    P_STAR_NO_ARGS
                }
            };
            obj::ret_in(g.cell, at(r))
        }
        PROJ => {
            drop(cell);
            let nargs = get_app_num_args(&e);
            let k = key_proj(f.field(0).clone(), f.field(1).clone(), nargs.clone());
            let first = push(
                call!(lean_mk_empty_array_with_capacity, nat(1)),
                f.field(2).clone(),
            );
            let args = call!(l_Array_append___redArg, first, get_app_rev_args(&e, &nargs));
            obj::ret(pair(k, args))
        }
        FORALL => {
            drop(cell);
            let args = push(
                call!(lean_mk_empty_array_with_capacity, nat(1)),
                f.field(1).clone(),
            );
            obj::ret(pair(obj::boxed(KEY_ARROW), args))
        }
        _ => {
            drop(cell);
            obj::ret(at(unsafe { P_OTHER_NO_ARGS }))
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Retrieval.

unsafe extern "C" {
    fn l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg() -> O;
}

/// `d.root.find? k` (`Lean.PersistentHashMap.find?` as this module specializes it, hashing with
/// `Key.hash` unboxed): an `Option (Trie α)` whose `some` is new. The root is the hash map's
/// node itself (single-field structures are represented by their field).
fn find_root(d: &ObjRef, k: &ObjRef) -> ObjRef {
    const SHIFT: u32 = 5;
    const MASK: usize = (1 << SHIFT) - 1;
    let mut h = types::hash(k) as usize;
    let mut node = d.clone();
    loop {
        if obj::tag(&node) == 1 {
            // `collision keys vals _`: `findAtAux`.
            let (ks, vs) = (node.field(0), node.field(1));
            for i in 0..array_size(ks) {
                if types::beq(k, array_get(ks, i)) {
                    return obj::ctor(1, [array_get(vs, i).clone()], 0);
                }
            }
            return obj::boxed(0);
        }
        // `entries es`: the entry at `h`'s low bits.
        let entry = array_get(node.field(0), h & MASK).clone();
        if entry.is_scalar() {
            return obj::boxed(0);
        }
        if obj::tag(&entry) == 0 {
            if types::beq(k, entry.field(0)) {
                return obj::ctor(1, [entry.field(1).clone()], 0);
            }
            return obj::boxed(0);
        }
        node = entry.field(0).clone();
        h >>= SHIFT;
    }
}

/// `getStarResult`'s value for a `.chain` under `*` (`mkEmpty 8 ++ #[]`), computed once.
static STAR_CHAIN_RESULT: ObjOnce = ObjOnce::new();

unsafe extern "C-unwind" fn init_star_chain_result() -> O {
    let empty = call!(lean_mk_empty_array_with_capacity, nat(INIT_CAPACITY));
    call!(
        l_Array_append___redArg,
        empty,
        at(unsafe { P_STAR_RESULT_EMPTY })
    )
    .into_raw()
}

/// `getStarResult d`: the values under the root key `*`.
fn get_star_result(d: &ObjRef) -> ObjRef {
    let result = call!(lean_mk_empty_array_with_capacity, nat(INIT_CAPACITY));
    let c = find_root(d, &obj::boxed(KEY_STAR));
    if c.is_scalar() {
        return result;
    }
    let t = c.field(0);
    match Trie::of(t) {
        Trie::Chain(..) => unsafe {
            ObjRef::from_borrowed(STAR_CHAIN_RESULT.get(init_star_chain_result))
        },
        Trie::Node(vs, _) => call!(l_Array_append___redArg, result, vs.clone()),
    }
}

/// `getMatchLoop`'s `cs[0]!` default, `(default : Key × Trie α)`, computed once.
static FIRST_DEFAULT: ObjOnce = ObjOnce::new();

unsafe extern "C-unwind" fn init_first_default() -> O {
    let t = own(unsafe { l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg() });
    pair(obj::boxed(KEY_STAR), t).into_raw()
}

/// `findKey cs k` inlined in `getMatchLoop`: the binary search for `(k, default)`, the probe
/// built in `cell` (the cell of the `(k, args)` pair) when there is one.
fn find_key_in(cs: &ObjRef, k: ObjRef, cell: Option<Cell>) -> Option<ObjRef> {
    let n = array_size(cs);
    if n == 0 {
        drop(cell);
        return None;
    }
    let probe = obj::build_ref(cell, 0, [k, at(unsafe { P_DEFAULT_TRIE })]);
    let key = probe.field(0);
    let (mut lo, mut hi) = (0usize, n - 1);
    loop {
        let mid = (lo + hi) / 2;
        let a = array_get(cs, mid);
        if super::basic::key_lt(a.field(0), key) {
            lo = mid + 1;
        } else if super::basic::key_lt(key, a.field(0)) {
            if mid == 0 {
                return None;
            }
            hi = mid - 1;
        } else {
            // `some a`, new.
            let r = obj::ctor(1, [a.clone()], 0);
            return Some(r);
        }
        if lo > hi {
            return None;
        }
    }
}

/// `getMatchLoop todo c result`.
fn get_match_loop(m: &Meta, mut todo: ObjRef, mut c: ObjRef, mut result: ObjRef) -> M<Got> {
    loop {
        let is_chain = matches!(Trie::of(&c), Trie::Chain(..));
        if is_chain {
            let (key, child) = (c.field(0).clone(), c.field(1).clone());
            let n = array_size(&todo);
            if n == 0 {
                return obj::ret(result);
            }
            let e = array_get(&todo, n - 1).clone();
            todo = call!(lean_array_pop, todo);
            let Got { value: ka, cell } = get_key_args(m, e, true, false)?;
            let ([k, args], _) = obj::take_ref::<2>(ka);
            if obj::tag(&key) == KEY_STAR as u32 && key.is_scalar() {
                drop(cell);
                c = child;
            } else if types::beq(&key, &k) {
                drop(cell);
                todo = call!(l_Array_append___redArg, todo, args);
                c = child;
            } else {
                return obj::ret_in(cell, result);
            }
        } else {
            let (vs, cs) = (c.field(0).clone(), c.field(1).clone());
            let n = array_size(&todo);
            if n == 0 {
                return obj::ret(call!(l_Array_append___redArg, result, vs));
            }
            if array_size(&cs) == 0 {
                return obj::ret(result);
            }
            let e = array_get(&todo, n - 1).clone();
            todo = call!(lean_array_pop, todo);
            FIRST_DEFAULT.get(init_first_default);
            let first = array_get(&cs, 0).clone();
            let Got { value: ka, cell } = get_key_args(m, e, true, false)?;
            let ([k, args], pcell) = obj::take_ref::<2>(ka);
            // `visitStar`: `*` edges are always visited.
            let r = if first.field(0).is_scalar() && obj::tag(first.field(0)) == KEY_STAR as u32 {
                drop(cell);
                get_match_loop(m, todo.clone(), first.field(1).clone(), result)?
            } else {
                Got {
                    value: result,
                    cell: Some(cell.unwrap_or_else(|| Cell::fresh(1))),
                }
            };
            if k.is_scalar() && obj::tag(&k) == KEY_STAR as u32 {
                drop(pcell);
                return Ok(r);
            }
            match find_key_in(&cs, k, pcell) {
                None => return Ok(r),
                Some(found) => {
                    drop(r.cell);
                    result = r.value;
                    todo = call!(l_Array_append___redArg, todo, args);
                    c = found.field(0).field(1).clone();
                }
            }
        }
    }
}

/// `getMatchRoot d k args result`.
fn get_match_root(m: &Meta, d: &ObjRef, k: &ObjRef, args: ObjRef, result: ObjRef) -> M<Got> {
    let c = find_root(d, k);
    if c.is_scalar() {
        return obj::ret(result);
    }
    get_match_loop(m, args, c.field(0).clone(), result)
}

/// `getMatchCore d e`: the key of `e` and the values that match it, at reducible transparency.
fn get_match_core(m: &Meta, d: &ObjRef, e: ObjRef) -> M<Got> {
    let result = get_star_result(d);
    m.with_reducible(|m| {
        let Got { value: ka, cell } = get_key_args(m, e, true, true)?;
        let ([k, args], pcell) = obj::take_ref::<2>(ka);
        if k.is_scalar() && obj::tag(&k) == KEY_STAR as u32 {
            return obj::ret_in(cell, obj::build_ref(pcell, 0, [k, result]));
        }
        drop(cell);
        let r = get_match_root(m, d, &k, args, result)?;
        obj::ret_in(r.cell, obj::build_ref(pcell, 0, [k, r.value]))
    })
}

/// `d.getMatch e`.
pub fn get_match(m: &Meta, d: &ObjRef, e: ObjRef) -> M<Got> {
    let g = get_match_core(m, d, e)?;
    let ([_, r], _) = obj::take_ref::<2>(g.value);
    obj::ret_in(g.cell, r)
}

/// `result.map (·, n)` (one pair per value).
fn with_extra(result: ObjRef, n: usize) -> ObjRef {
    let size = array_size(&result);
    let mut a = result;
    for i in 0..size {
        let v = array_get(&a, i).clone();
        a = call!(lean_array_fset, a, nat(i), pair(v, nat(n)));
    }
    a
}

/// `getMatchWithExtra.mayMatchPrefix k`: whether a strict prefix application of `k`'s head is a
/// root key.
fn may_match_prefix(d: &ObjRef, mut k: ObjRef) -> M<Got> {
    loop {
        let tag = obj::tag(&k);
        let n_field = match tag {
            4 | 3 => 1,
            6 => 2,
            _ => return obj::ret(obj::boxed(0)),
        };
        let n = nat_value(k.field(n_field));
        if k.is_scalar() || n == 0 {
            return obj::ret(obj::boxed(0));
        }
        // The key with one argument fewer, in `k`'s cell.
        k = if tag == 6 {
            let ([s, i, _], cell) = obj::take_ref::<3>(k);
            obj::build_ref(cell, 6, [s, i, nat(n - 1)])
        } else {
            let ([f, _], cell) = obj::take_ref::<2>(k);
            obj::build_ref(cell, tag as u8, [f, nat(n - 1)])
        };
        let c = find_root(d, &k);
        if !c.is_scalar() {
            // `return true` in the cell of `find?`'s `some`.
            let ([_], cell) = obj::take_ref::<1>(c);
            return obj::ret_in(cell, obj::boxed(1));
        }
    }
}

/// `getMatchWithExtra.go e numExtra result`.
fn get_match_with_extra_go(
    m: &Meta,
    d: &ObjRef,
    mut e: ObjRef,
    mut num_extra: usize,
    mut result: ObjRef,
) -> M<Got> {
    loop {
        let g = get_match_core(m, d, e.clone())?;
        let ([_, r], _) = obj::take_ref::<2>(g.value);
        result = call!(l_Array_append___redArg, result, with_extra(r, num_extra));
        if unsafe { l_Lean_Expr_isApp(e.raw()) } == 0 {
            return obj::ret_in(g.cell, result);
        }
        drop(g.cell);
        e = own(unsafe { l_Lean_Expr_appFn_x21(e.raw()) });
        num_extra += 1;
    }
}

/// `d.getMatchWithExtra e`: also the values that match prefix applications of `e`, with the
/// number of extra arguments.
pub fn get_match_with_extra(m: &Meta, d: &ObjRef, e: ObjRef) -> M<Got> {
    let g = get_match_core(m, d, e.clone())?;
    let ([k, r], _) = obj::take_ref::<2>(g.value);
    let result = with_extra(r, 0);
    if unsafe { l_Lean_Expr_isApp(e.raw()) } == 0 {
        return obj::ret_in(g.cell, result);
    }
    drop(g.cell);
    let p = may_match_prefix(d, k)?;
    if !m_bool_ref(&p.value) {
        return obj::ret_in(p.cell, result);
    }
    drop(p.cell);
    let f = own(unsafe { l_Lean_Expr_appFn_x21(e.raw()) });
    get_match_with_extra_go(m, d, f, 1, result)
}

/// `getMatchKeyRootFor e`: the root key of `e` and its number of arguments.
pub fn get_match_key_root_for(m: &Meta, e: ObjRef) -> M<Got> {
    let Got { value: e, cell } = reduce_dt(m, e, true)?;
    let n = get_app_num_args(&e);
    let f = get_app_fn(&e);
    let key = match expr_kind(&f) {
        LIT => key_lit(f.field(0).clone()),
        FVAR => key_fvar(f.field(0).clone(), n.clone()),
        MVAR => obj::boxed(KEY_OTHER),
        PROJ => key_proj(f.field(0).clone(), f.field(1).clone(), n.clone()),
        FORALL => obj::boxed(KEY_ARROW),
        CONST => key_const(f.field(0).clone(), n.clone()),
        _ => obj::boxed(KEY_OTHER),
    };
    obj::ret_in(cell, pair(key, n))
}

/// `getAllValuesForKey.go trie result`.
fn get_all_values_go(t: &ObjRef, mut result: ObjRef) -> ObjRef {
    let mut t = t.clone();
    loop {
        match Trie::of(&t) {
            Trie::Chain(_, c) => {
                let c = c.clone();
                t = c;
            }
            Trie::Node(vs, cs) => {
                result = call!(l_Array_append___redArg, result, vs.clone());
                for i in 0..array_size(cs) {
                    result = get_all_values_go(array_get(cs, i).field(1), result);
                }
                return result;
            }
        }
    }
}

/// `getAllValuesForKey d k result`.
fn get_all_values_for_key(d: &ObjRef, k: &ObjRef, result: ObjRef) -> ObjRef {
    let c = find_root(d, k);
    if c.is_scalar() {
        return result;
    }
    get_all_values_go(c.field(0), result)
}

/// `d.getMatchLiberal e`: every value under `e`'s root key, and the number of arguments.
pub fn get_match_liberal(m: &Meta, d: &ObjRef, e: ObjRef) -> M<Got> {
    let result = get_star_result(d);
    m.with_reducible(|m| {
        let Got { value: kn, cell } = get_match_key_root_for(m, e)?;
        let ([k, n], pcell) = obj::take_ref::<2>(kn);
        let values = if k.is_scalar() && obj::tag(&k) == KEY_STAR as u32 {
            result
        } else {
            get_all_values_for_key(d, &k, result)
        };
        obj::ret_in(cell, obj::build_ref(pcell, 0, [values, n]))
    })
}

/// `t.nodeValues`: a chain has none (`getStarResult`'s `#[]`).
fn node_values(t: &ObjRef) -> ObjRef {
    match Trie::of(t) {
        Trie::Chain(..) => at(unsafe { P_STAR_RESULT_EMPTY }),
        Trie::Node(vs, _) => vs.clone(),
    }
}

/// `t.nodeChildren`: a chain's `#[(k, c)]` (the pair in the chain's cell when it is exclusive:
/// same layout), a node's children.
fn node_children(t: ObjRef) -> ObjRef {
    if obj::tag(&t) == 0 {
        let ([k, c], cell) = obj::take_ref::<2>(t);
        let p = obj::build_ref(cell, 0, [k, c]);
        push(call!(lean_mk_empty_array_with_capacity, nat(1)), p)
    } else {
        t.field(1).clone()
    }
}

/// `findKey cs k` in `getUnify.process`: there the default trie and the probe are new.
fn find_key_new(cs: &ObjRef, k: ObjRef) -> Option<ObjRef> {
    if array_size(cs) == 0 {
        return None;
    }
    let empty = call!(lean_mk_empty_array_with_capacity, nat(0));
    let default = obj::ctor(1, [empty.clone(), empty], 0);
    let probe = obj::ctor(0, [k, default], 0);
    let key = probe.field(0);
    let (mut lo, mut hi) = (0usize, array_size(cs) - 1);
    loop {
        let mid = (lo + hi) / 2;
        let a = array_get(cs, mid);
        if super::basic::key_lt(a.field(0), key) {
            lo = mid + 1;
        } else if super::basic::key_lt(key, a.field(0)) {
            if mid == 0 {
                return None;
            }
            hi = mid - 1;
        } else {
            return Some(obj::ctor(1, [a.clone()], 0));
        }
        if lo > hi {
            return None;
        }
    }
}

fn key_arity_value(k: &ObjRef) -> usize {
    nat_value(&key_arity(k))
}

/// `cs.foldlM (init := result) fun result ⟨k, c⟩ => process (skip + k.arity) todo c result`.
fn process_children(
    m: &Meta,
    skip: usize,
    todo: &ObjRef,
    cs: &ObjRef,
    mut result: ObjRef,
) -> M<Got> {
    for i in 0..array_size(cs) {
        let kc = array_get(cs, i);
        let g = process(
            m,
            skip + key_arity_value(kc.field(0)),
            todo,
            kc.field(1).clone(),
            result,
        )?;
        result = g.value;
    }
    obj::ret(result)
}

/// `getUnify.process skip todo c result`.
fn process(m: &Meta, mut skip: usize, todo: &ObjRef, mut c: ObjRef, mut result: ObjRef) -> M<Got> {
    let mut todo = todo.clone();
    loop {
        if skip > 0 {
            match Trie::of(&c) {
                Trie::Chain(key, child) => {
                    skip = skip - 1 + key_arity_value(key);
                    let child = child.clone();
                    c = child;
                    continue;
                }
                Trie::Node(_, cs) => {
                    if array_size(cs) == 0 {
                        return obj::ret(result);
                    }
                    let cs = cs.clone();
                    return process_children(m, skip - 1, &todo, &cs, result);
                }
            }
        }
        let n = array_size(&todo);
        if n == 0 {
            return obj::ret(call!(l_Array_append___redArg, result, node_values(&c)));
        }
        let cs = node_children(c);
        if array_size(&cs) == 0 {
            return obj::ret(result);
        }
        let e = array_get(&todo, n - 1).clone();
        todo = call!(lean_array_pop, todo);
        FIRST_DEFAULT.get(init_first_default);
        let first = array_get(&cs, 0).clone();
        let Got { value: ka, cell } = get_key_args(m, e, false, false)?;
        let ([k, args], _) = obj::take_ref::<2>(ka);
        if k.is_scalar() && obj::tag(&k) == KEY_STAR as u32 {
            drop(cell);
            return process_children(m, 0, &todo, &cs, result);
        }
        let r = if first.field(0).is_scalar() && obj::tag(first.field(0)) == KEY_STAR as u32 {
            drop(cell);
            process(m, 0, &todo, first.field(1).clone(), result)?
        } else {
            Got {
                value: result,
                cell: Some(cell.unwrap_or_else(|| Cell::fresh(1))),
            }
        };
        match find_key_new(&cs, k) {
            None => return Ok(r),
            Some(found) => {
                drop(r.cell);
                result = r.value;
                todo = call!(l_Array_append___redArg, todo, args);
                c = found.field(0).field(1).clone();
                skip = 0;
            }
        }
    }
}

/// `d.root.foldlM (init := result) fun result k c => process k.arity #[] c result`, through
/// the hash map's nodes as Lean's specialization goes (`node` owned).
fn fold_root(m: &Meta, node: ObjRef, mut b: ObjRef) -> M<Got> {
    if obj::tag(&node) == 0 {
        if array_size(node.field(0)) == 0 {
            let ([_], cell) = obj::take_ref::<1>(node);
            return obj::ret_in(cell, b);
        }
        let es = node.field(0).clone();
        drop(node);
        for i in 0..array_size(&es) {
            let entry = array_get(&es, i);
            if entry.is_scalar() {
                continue;
            }
            b = if obj::tag(entry) == 0 {
                let arity = key_arity_value(entry.field(0));
                process(
                    m,
                    arity,
                    &at(unsafe { P_NO_ARGS }),
                    entry.field(1).clone(),
                    b,
                )?
                .value
            } else {
                fold_root(m, entry.field(0).clone(), b)?.value
            };
        }
        obj::ret(b)
    } else {
        let (ks, vs) = (node.field(0).clone(), node.field(1).clone());
        drop(node);
        for i in 0..array_size(&ks) {
            let arity = key_arity_value(array_get(&ks, i));
            b = process(
                m,
                arity,
                &at(unsafe { P_NO_ARGS }),
                array_get(&vs, i).clone(),
                b,
            )?
            .value;
        }
        obj::ret(b)
    }
}

/// `d.getUnify e`: the values whose keys may unify with `e`'s, at reducible transparency.
pub fn get_unify(m: &Meta, d: ObjRef, e: ObjRef) -> M<Got> {
    m.with_reducible(|m| {
        let Got { value: ka, cell } = get_key_args(m, e, false, true)?;
        let ([k, args], _) = obj::take_ref::<2>(ka);
        if k.is_scalar() && obj::tag(&k) == KEY_STAR as u32 {
            drop(cell);
            return fold_root(m, d, at(unsafe { P_STAR_RESULT_EMPTY }));
        }
        let result = get_star_result(&d);
        let c = find_root(&d, &k);
        if c.is_scalar() {
            return obj::ret_in(cell, result);
        }
        drop(cell);
        process(m, 0, &args, c.field(0).clone(), result)
    })
}

// ---------------------------------------------------------------------------------------------
// Entry points: the compiled module's C symbols and calling conventions (`___boxed`: every
// argument owned, plus the erased world).

use slean_leanobj::meta_entry;

fn release(objs: &[O]) {
    for &o in objs {
        unsafe { lean_dec(o) };
    }
}

slean_leanobj::entry!(MODULE, "Lean.Meta.DiscrTree.Key.arity",
    fn l_Lean_Meta_DiscrTree_Key_arity(k: O) -> O, owned [], key_arity(borrow(&k)).into_raw());

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_DiscrTree_Key_arity___boxed(k: O) -> O {
    let r = unsafe { l_Lean_Meta_DiscrTree_Key_arity(k) };
    release(&[k]);
    r
}

meta_entry!(MODULE, "Lean.Meta.DiscrTree.reduce", fn l_Lean_Meta_DiscrTree_reduce(e: O), m,
    owned [e], reduce(&m, own(e)));
meta_entry!(MODULE, "Lean.Meta.DiscrTree.reduceDT",
    fn l_Lean_Meta_DiscrTree_reduceDT(e: O, root: u8), m, owned [e], reduce_dt(&m, own(e), root != 0));
meta_entry!(MODULE, "Lean.Meta.DiscrTree.mkPathAux",
    fn l_Lean_Meta_DiscrTree_mkPathAux(root: u8, todo: O, keys: O, no_index: u8), m,
    owned [todo, keys], mk_path_aux(&m, root != 0, own(todo), own(keys), no_index != 0));
meta_entry!(MODULE, "Lean.Meta.DiscrTree.mkPath",
    fn l_Lean_Meta_DiscrTree_mkPath(e: O, no_index: u8), m, owned [e], mk_path(&m, own(e), no_index != 0));
meta_entry!(MODULE, "Lean.Meta.DiscrTree.insert",
    fn l_Lean_Meta_DiscrTree_insert(alpha: O, beq: O, d: O, e: O, v: O, no_index: u8), m,
    owned [beq, d, e, v], insert(&m, own(beq), own(d), own(e), own(v), no_index != 0));
meta_entry!(MODULE, "Lean.Meta.DiscrTree.insertIfSpecific",
    fn l_Lean_Meta_DiscrTree_insertIfSpecific(alpha: O, beq: O, d: O, e: O, v: O, no_index: u8), m,
    owned [beq, d, e, v], insert_if_specific(&m, own(beq), own(d), own(e), own(v), no_index != 0));
meta_entry!(MODULE, "Lean.Meta.DiscrTree.getMatch",
    fn l_Lean_Meta_DiscrTree_getMatch___redArg(d: O, e: O), m, owned [e], get_match(&m, borrow(&d), own(e)));
meta_entry!(MODULE, "Lean.Meta.DiscrTree.getMatch",
    fn l_Lean_Meta_DiscrTree_getMatch(alpha: O, d: O, e: O), m, owned [e], get_match(&m, borrow(&d), own(e)));
meta_entry!(MODULE, "Lean.Meta.DiscrTree.getMatchWithExtra",
    fn l_Lean_Meta_DiscrTree_getMatchWithExtra___redArg(d: O, e: O), m, owned [e],
    get_match_with_extra(&m, borrow(&d), own(e)));
meta_entry!(MODULE, "Lean.Meta.DiscrTree.getMatchWithExtra",
    fn l_Lean_Meta_DiscrTree_getMatchWithExtra(alpha: O, d: O, e: O), m, owned [e],
    get_match_with_extra(&m, borrow(&d), own(e)));
meta_entry!(MODULE, "Lean.Meta.DiscrTree.getMatchKeyRootFor",
    fn l_Lean_Meta_DiscrTree_getMatchKeyRootFor(e: O), m, owned [e], get_match_key_root_for(&m, own(e)));
meta_entry!(MODULE, "Lean.Meta.DiscrTree.getMatchLiberal",
    fn l_Lean_Meta_DiscrTree_getMatchLiberal___redArg(d: O, e: O), m, owned [e],
    get_match_liberal(&m, borrow(&d), own(e)));
meta_entry!(MODULE, "Lean.Meta.DiscrTree.getMatchLiberal",
    fn l_Lean_Meta_DiscrTree_getMatchLiberal(alpha: O, d: O, e: O), m, owned [e],
    get_match_liberal(&m, borrow(&d), own(e)));
meta_entry!(MODULE, "Lean.Meta.DiscrTree.getUnify",
    fn l_Lean_Meta_DiscrTree_getUnify___redArg(d: O, e: O), m, owned [d, e], get_unify(&m, own(d), own(e)));
meta_entry!(MODULE, "Lean.Meta.DiscrTree.getUnify",
    fn l_Lean_Meta_DiscrTree_getUnify(alpha: O, d: O, e: O), m, owned [d, e], get_unify(&m, own(d), own(e)));

/// The `___boxed` form of a `MetaM` entry point: everything owned (the context too) and the
/// erased world; the borrowed arguments are released after the call.
macro_rules! meta_boxed {
    ($($boxed:ident => $f:ident($($a:ident: $conv:tt),*) borrowed [$($b:ident),*];)*) => {$(
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $boxed($($a: O,)* ctx: O, st: O, cctx: O, cst: O, _world: O) -> O {
            let r = unsafe { $f($(meta_boxed!(@conv $conv, $a)),*, ctx, st, cctx, cst) };
            release(&[$($b,)* ctx, st, cctx, cst]);
            r
        }
    )*};
    (@conv o, $a:ident) => { $a };
    (@conv b, $a:ident) => { lean_unbox($a) as u8 };
}

meta_boxed! {
    l_Lean_Meta_DiscrTree_reduce___boxed => l_Lean_Meta_DiscrTree_reduce(e: o) borrowed [];
    l_Lean_Meta_DiscrTree_reduceDT___boxed => l_Lean_Meta_DiscrTree_reduceDT(e: o, root: b) borrowed [];
    l_Lean_Meta_DiscrTree_mkPathAux___boxed =>
        l_Lean_Meta_DiscrTree_mkPathAux(root: b, todo: o, keys: o, no_index: b) borrowed [];
    l_Lean_Meta_DiscrTree_mkPath___boxed => l_Lean_Meta_DiscrTree_mkPath(e: o, no_index: b) borrowed [];
    l_Lean_Meta_DiscrTree_insert___boxed =>
        l_Lean_Meta_DiscrTree_insert(alpha: o, beq: o, d: o, e: o, v: o, no_index: b) borrowed [];
    l_Lean_Meta_DiscrTree_insertIfSpecific___boxed =>
        l_Lean_Meta_DiscrTree_insertIfSpecific(alpha: o, beq: o, d: o, e: o, v: o, no_index: b) borrowed [];
    l_Lean_Meta_DiscrTree_getMatch___boxed => l_Lean_Meta_DiscrTree_getMatch(alpha: o, d: o, e: o) borrowed [d];
    l_Lean_Meta_DiscrTree_getMatchWithExtra___boxed =>
        l_Lean_Meta_DiscrTree_getMatchWithExtra(alpha: o, d: o, e: o) borrowed [d];
    l_Lean_Meta_DiscrTree_getMatchKeyRootFor___boxed => l_Lean_Meta_DiscrTree_getMatchKeyRootFor(e: o) borrowed [];
    l_Lean_Meta_DiscrTree_getMatchLiberal___boxed =>
        l_Lean_Meta_DiscrTree_getMatchLiberal(alpha: o, d: o, e: o) borrowed [d];
    l_Lean_Meta_DiscrTree_getUnify___boxed => l_Lean_Meta_DiscrTree_getUnify(alpha: o, d: o, e: o) borrowed [];
}

// ---------------------------------------------------------------------------------------------
// Initialization: the imports, then `tmpStar` and `initCapacity` (shared with the original).

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Meta_DiscrTree_Main, meta_initialize_Lean_Meta_DiscrTree_Main,
        initialize_Lean_Meta_DiscrTree_Main;
    imports: [
        Lean_Meta_Basic: runtime_initialize_Lean_Meta_Basic, initialize_Lean_Meta_Basic,
        Lean_Meta_DiscrTree_Util: runtime_initialize_Lean_Meta_DiscrTree_Util,
            initialize_Lean_Meta_DiscrTree_Util,
        Lean_Meta_WHNF: runtime_initialize_Lean_Meta_WHNF, initialize_Lean_Meta_WHNF,
    ];
    globals: [
        l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_tmpStar,
        l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_initCapacity,
    ];
    aliases: [];
    local_aliases: [
        P_SOME_ZERO = "l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_toNatLit_x3f_loop___closed__0_value",
        P_NO_ARGS = "l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__0_value",
        P_STAR_NO_ARGS = "l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__2_value",
        P_OTHER_NO_ARGS = "l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__3_value",
        P_STAR_RESULT_EMPTY = "l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__0_value",
        P_DEFAULT_TRIE = "l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_findKey___redArg___closed__1_value",
    ];
    once_aliases: [
        DUMMY_EXPR = "l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__1",
        STAR_CHAIN_RESULT = "l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__1",
        FIRST_DEFAULT = "l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop___redArg___closed__1",
    ];
    runtime: |_| {
        unsafe {
            let star = l_Lean_mkMVar(SyncPtr::of(&n_tmp::N).get());
            lean_mark_persistent(star);
            l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_tmpStar = star;
            l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_initCapacity = lean_box(INIT_CAPACITY);
        }
        None
    };
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_Meta_DiscrTree_Key_arity as *const (),
        l_Lean_Meta_DiscrTree_Key_arity___boxed as *const (),
        l_Lean_Meta_DiscrTree_reduce as *const (),
        l_Lean_Meta_DiscrTree_reduce___boxed as *const (),
        l_Lean_Meta_DiscrTree_reduceDT as *const (),
        l_Lean_Meta_DiscrTree_reduceDT___boxed as *const (),
        l_Lean_Meta_DiscrTree_mkPathAux as *const (),
        l_Lean_Meta_DiscrTree_mkPathAux___boxed as *const (),
        l_Lean_Meta_DiscrTree_mkPath as *const (),
        l_Lean_Meta_DiscrTree_mkPath___boxed as *const (),
        l_Lean_Meta_DiscrTree_insert as *const (),
        l_Lean_Meta_DiscrTree_insert___boxed as *const (),
        l_Lean_Meta_DiscrTree_insertIfSpecific as *const (),
        l_Lean_Meta_DiscrTree_insertIfSpecific___boxed as *const (),
        l_Lean_Meta_DiscrTree_getMatch___redArg as *const (),
        l_Lean_Meta_DiscrTree_getMatch as *const (),
        l_Lean_Meta_DiscrTree_getMatch___boxed as *const (),
        l_Lean_Meta_DiscrTree_getMatchWithExtra___redArg as *const (),
        l_Lean_Meta_DiscrTree_getMatchWithExtra as *const (),
        l_Lean_Meta_DiscrTree_getMatchWithExtra___boxed as *const (),
        l_Lean_Meta_DiscrTree_getMatchKeyRootFor as *const (),
        l_Lean_Meta_DiscrTree_getMatchKeyRootFor___boxed as *const (),
        l_Lean_Meta_DiscrTree_getMatchLiberal___redArg as *const (),
        l_Lean_Meta_DiscrTree_getMatchLiberal as *const (),
        l_Lean_Meta_DiscrTree_getMatchLiberal___boxed as *const (),
        l_Lean_Meta_DiscrTree_getUnify___redArg as *const (),
        l_Lean_Meta_DiscrTree_getUnify as *const (),
        l_Lean_Meta_DiscrTree_getUnify___boxed as *const (),
        runtime_initialize_Lean_Meta_DiscrTree_Main as *const (),
        meta_initialize_Lean_Meta_DiscrTree_Main as *const (),
        initialize_Lean_Meta_DiscrTree_Main as *const (),
    ]
}
