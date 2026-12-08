//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/Util.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): the arithmetic solvers' helpers: numeral and type tests
//! on expressions, `gcdExt`, resizing `PArray Rat`, the decision-variable collector's state,
//! the `IntModule` virtual parent and `split`.
//!
//! The expression tests are the compiled `let_expr`/`match_expr` matchers: `cleanupAnnotations`,
//! then one `isApp`/`appFnCleanup` step per argument, holding only the arguments the pattern
//! uses (see [`peel`]), so reference counts, and with them the one cell reuse (`isNatNum?`), are
//! the compiled module's.

use crate::entry::{boxed_obj, boxed_u8};
use crate::util::ID_MONAD;
use slean_leanobj::compiled::{O, build, take};
use slean_leanobj::containers::hash_map;
use slean_leanobj::statics::{ObjOnce, StaticArray};
use slean_rt::lean::*;
use std::ffi::c_void;

const MODULE: &str = "Lean.Meta.Tactic.Grind.Arith.Util";

unsafe extern "C" {
    // `Lean.Expr`, `Lean.Message`, `Lean.Data.PersistentArray`, `Init.Data.Rat`, `Lean.Data.FVarId`
    // sets, and the kernel's `Expr` equality.
    fn l_Lean_Expr_cleanupAnnotations(e: O) -> O;
    fn l_Lean_Expr_isApp(e: O) -> u8;
    fn l_Lean_Expr_appFnCleanup___redArg(e: O) -> O;
    fn l_Lean_Expr_isConstOf(e: O, n: O) -> u8;
    fn l_Lean_MessageData_ofExpr(e: O) -> O;
    fn l_Lean_aquote(m: O) -> O;
    fn l_Lean_PersistentArray_pop___redArg(a: O) -> O;
    fn l_Lean_PersistentArray_push___redArg(a: O, v: O) -> O;
    fn l_Lean_PersistentArray_forIn___redArg(m: O, a: O, init: O, f: O) -> O;
    fn l_Rat_ofInt(i: O) -> O;
    fn l_Lean_FVarIdSet_insert(s: O, x: O) -> O;
    fn l_Lean_mkConst(n: O, ls: O) -> O;
    fn lean_expr_eqv(a: O, b: O) -> u8;
}

slean_leanobj::static_name!(OF_NAT = "OfNat.ofNat");
slean_leanobj::static_name!(INST_OF_NAT_NAT = "instOfNatNat");
slean_leanobj::static_name!(INST_OF_NAT = "instOfNat");
slean_leanobj::static_name!(NEG = "Neg.neg");
slean_leanobj::static_name!(INST_NEG_INT = "Int.instNegInt");
slean_leanobj::static_name!(NAT = "Nat");
slean_leanobj::static_name!(INT = "Int");
slean_leanobj::static_name!(INST_HADD = "instHAdd");
slean_leanobj::static_name!(INST_ADD_NAT = "instAddNat");
slean_leanobj::static_name!(INST_LE_NAT = "instLENat");
slean_leanobj::static_name!(HADD = "HAdd.hAdd");
slean_leanobj::static_name!(INT_CAST = "IntCast.intCast");
slean_leanobj::static_name!(NAT_CAST = "NatCast.natCast");
slean_leanobj::static_name!(HSMUL = "HSMul.hSMul");
slean_leanobj::static_name!(HPOW = "HPow.hPow");
slean_leanobj::static_name!(HMOD = "HMod.hMod");
slean_leanobj::static_name!(HDIV = "HDiv.hDiv");
slean_leanobj::static_name!(HMUL = "HMul.hMul");
slean_leanobj::static_name!(HSUB = "HSub.hSub");
slean_leanobj::static_name!(
    INT_MODULE_MARKER = "_private.Lean.Meta.Tactic.Grind.Arith.Util.0.Lean.Meta.Grind.Arith.____intModuleMarker____"
);

/// The compiled matcher's walk down an application spine: `e.cleanupAnnotations` (owned), then for
/// each of the `N` arguments, last first, `isApp` and `appFnCleanup`, taking a reference to the
/// argument first when `keep[i]` (`i = 0` is the last argument). Returns the head (owned) and the
/// kept arguments (owned; null elsewhere), or `None`, everything released, when a step is not an
/// application.
unsafe fn peel<const N: usize>(e: O, keep: [bool; N]) -> Option<(O, [O; N])> {
    unsafe {
        let mut args = [std::ptr::null_mut(); N];
        let mut f = l_Lean_Expr_cleanupAnnotations(e);
        for i in 0..N {
            if l_Lean_Expr_isApp(f) == 0 {
                lean_dec_ref(f);
                release(&args);
                return None;
            }
            if keep[i] {
                let a = lean_ctor_get(f, 1);
                lean_inc_ref(a);
                args[i] = a;
            }
            f = l_Lean_Expr_appFnCleanup___redArg(f);
        }
        Some((f, args))
    }
}

unsafe fn release(args: &[O]) {
    for &a in args.iter().rev() {
        if !a.is_null() {
            unsafe { lean_dec_ref(a) };
        }
    }
}

/// `isConstOf head n`, consuming `head`.
unsafe fn head_is(head: O, n: O) -> bool {
    unsafe {
        let r = l_Lean_Expr_isConstOf(head, n) != 0;
        lean_dec_ref(head);
        r
    }
}

/// `let_expr C _ … _ := e` for a constant `C` with `N` arguments: the kept arguments when `e` is
/// such an application, everything released otherwise.
unsafe fn match_app<const N: usize>(e: O, c: O, keep: [bool; N]) -> Option<[O; N]> {
    unsafe {
        let (head, args) = peel(e, keep)?;
        if head_is(head, c) {
            Some(args)
        } else {
            release(&args);
            None
        }
    }
}

/// `isNatNum e`: `OfNat.ofNat _ _ (instOfNatNat _)` (`e` owned).
unsafe fn is_nat_num(e: O) -> bool {
    unsafe {
        let Some([inst, _, _]) = match_app(e, OF_NAT.get(), [true, false, false]) else {
            return false;
        };
        match_app(inst, INST_OF_NAT_NAT.get(), [false]).is_some()
    }
}

/// `isNonnegIntNum e`: `OfNat.ofNat _ _ (instOfNat _)` (`e` owned).
unsafe fn is_nonneg_int_num(e: O) -> bool {
    unsafe {
        let Some([inst, _, _]) = match_app(e, OF_NAT.get(), [true, false, false]) else {
            return false;
        };
        match_app(inst, INST_OF_NAT.get(), [false]).is_some()
    }
}

/// `isIntNum e`: `Neg.neg _ Int.instNegInt e'` with `e'` a nonnegative numeral, or a nonnegative
/// numeral (`e` owned).
unsafe fn is_int_num(e: O) -> bool {
    unsafe {
        lean_inc_ref(e);
        let Some([arg, inst, _]) = match_app(e, NEG.get(), [true, true, false]) else {
            return is_nonneg_int_num(e);
        };
        lean_dec_ref(e);
        let inst = l_Lean_Expr_cleanupAnnotations(inst);
        if !head_is(inst, INST_NEG_INT.get()) {
            lean_dec_ref(arg);
            return false;
        }
        is_nonneg_int_num(arg)
    }
}

/// `isNum e` (`e` owned).
unsafe fn is_num(e: O) -> bool {
    unsafe {
        lean_inc_ref(e);
        if is_nat_num(e) {
            lean_dec_ref(e);
            return true;
        }
        is_int_num(e)
    }
}

/// `isInstAddNat e`: `instHAdd Nat instAddNat` (`e` owned).
unsafe fn is_inst_add_nat(e: O) -> bool {
    unsafe {
        let Some([b, a]) = match_app(e, INST_HADD.get(), [true, true]) else {
            return false;
        };
        let nat = l_Lean_Expr_isConstOf(a, NAT.get()) != 0;
        lean_dec_ref(a);
        if !nat {
            lean_dec_ref(b);
            return false;
        }
        head_is(b, INST_ADD_NAT.get())
    }
}

/// `isNatAdd? e`: `some (a, b)` for `@HAdd.hAdd Nat Nat Nat (instHAdd Nat instAddNat) a b` (`e`
/// owned).
unsafe fn is_nat_add_opt(e: O) -> O {
    unsafe {
        let Some([b, a, i, _, _, _]) =
            match_app(e, HADD.get(), [true, true, true, false, false, false])
        else {
            return lean_box(0);
        };
        if !is_inst_add_nat(i) {
            lean_dec_ref(a);
            lean_dec_ref(b);
            return lean_box(0);
        }
        let pair = build(None, 0, &[a, b]);
        build(None, 1, &[pair])
    }
}

/// `isNatAdd e` (`e` owned).
unsafe fn is_nat_add(e: O) -> bool {
    unsafe {
        let Some([_, _, i, _, _, _]) =
            match_app(e, HADD.get(), [false, false, true, false, false, false])
        else {
            return false;
        };
        is_inst_add_nat(i)
    }
}

/// `isNatNum? e`: `some k` for `OfNat.ofNat _ _ (instOfNatNat (.lit (.natVal k)))` (`e` owned).
/// The literal's cell becomes the `some` when it is exclusive, as compiled.
unsafe fn is_nat_num_opt(e: O) -> O {
    unsafe {
        let Some([inst, _, _]) = match_app(e, OF_NAT.get(), [true, false, false]) else {
            return lean_box(0);
        };
        let Some([k]) = match_app(inst, INST_OF_NAT_NAT.get(), [true]) else {
            return lean_box(0);
        };
        if lean_obj_tag(k) != 9 {
            lean_dec_ref(k);
            return lean_box(0);
        }
        let lit = lean_ctor_get(k, 0);
        lean_inc_ref(lit);
        lean_dec_ref(k);
        if lean_obj_tag(lit) != 0 {
            lean_dec_ref(lit);
            return lean_box(0);
        }
        let (cell, [n]) = take::<1>(lit);
        build(cell, 1, &[n])
    }
}

/// `isArithTerm e`: an application of one of the arithmetic operations, numerals or casts (`e`
/// owned).
unsafe fn is_arith_term(e: O) -> bool {
    unsafe {
        let Some((head, _)) = peel(e, [false; 3]) else {
            return false;
        };
        for c in [INT_CAST.get(), NAT_CAST.get(), OF_NAT.get(), NEG.get()] {
            if l_Lean_Expr_isConstOf(head, c) != 0 {
                lean_dec_ref(head);
                return true;
            }
        }
        let Some((head, _)) = peel_cleaned(head, [false; 3]) else {
            return false;
        };
        let r = [
            HSMUL.get(),
            HPOW.get(),
            HMOD.get(),
            HDIV.get(),
            HMUL.get(),
            HSUB.get(),
            HADD.get(),
        ]
        .into_iter()
        .any(|c| l_Lean_Expr_isConstOf(head, c) != 0);
        lean_dec_ref(head);
        r
    }
}

/// [`peel`] continuing from a head that `appFnCleanup` already cleaned (no `cleanupAnnotations`
/// first), as the compiled `match_expr` continues with its longer patterns.
unsafe fn peel_cleaned<const N: usize>(mut f: O, keep: [bool; N]) -> Option<(O, [O; N])> {
    unsafe {
        let mut args = [std::ptr::null_mut(); N];
        for i in 0..N {
            if l_Lean_Expr_isApp(f) == 0 {
                lean_dec_ref(f);
                release(&args);
                return None;
            }
            if keep[i] {
                let a = lean_ctor_get(f, 1);
                lean_inc_ref(a);
                args[i] = a;
            }
            f = l_Lean_Expr_appFnCleanup___redArg(f);
        }
        Some((f, args))
    }
}

/// `quoteIfArithTerm e` (`e` owned).
unsafe fn quote_if_arith_term(e: O) -> O {
    unsafe {
        lean_inc_ref(e);
        if !is_arith_term(e) {
            return l_Lean_MessageData_ofExpr(e);
        }
        l_Lean_aquote(l_Lean_MessageData_ofExpr(e))
    }
}

static INT_ZERO: ObjOnce = ObjOnce::new();
unsafe extern "C-unwind" fn int_zero() -> O {
    unsafe { lean_nat_to_int(lean_unsigned_to_nat(0)) }
}

/// `gcdExt a b` (both borrowed): `(g, α, β)` with `g = gcd a b ≥ 0` and `g = α * a + β * b`.
unsafe fn gcd_ext(a: O, b: O) -> O {
    unsafe {
        let zero = INT_ZERO.get(int_zero);
        if lean_int_dec_eq(b, zero) != 0 {
            let g = lean_nat_to_int(lean_nat_abs(a));
            let alpha = if lean_int_dec_eq(a, zero) != 0 {
                zero
            } else {
                lean_int_ediv(a, g)
            };
            let rest = build(None, 0, &[alpha, zero]);
            return build(None, 0, &[g, rest]);
        }
        let r = lean_int_emod(a, b);
        let t = gcd_ext(b, r);
        lean_dec(r);
        let (t_cell, [g, rest]) = take::<2>(t);
        let (rest_cell, [alpha, beta]) = take::<2>(rest);
        let q = lean_int_ediv(a, b);
        let qb = lean_int_mul(q, beta);
        lean_dec(q);
        let beta2 = lean_int_sub(alpha, qb);
        lean_dec(qb);
        lean_dec(alpha);
        let rest = build(rest_cell, 0, &[beta, beta2]);
        build(t_cell, 0, &[g, rest])
    }
}

/// `shrink a sz` (`a` owned, `sz` borrowed): pops until `a.size ≤ sz`.
unsafe fn shrink(mut a: O, sz: O) -> O {
    unsafe {
        while lean_nat_dec_lt(sz, lean_ctor_get(a, 2)) != 0 {
            a = l_Lean_PersistentArray_pop___redArg(a);
        }
        a
    }
}

static RAT_ZERO: ObjOnce = ObjOnce::new();
unsafe extern "C-unwind" fn rat_zero() -> O {
    unsafe { l_Rat_ofInt(lean_nat_to_int(lean_unsigned_to_nat(0))) }
}

/// `resize a sz` (`a` owned, `sz` borrowed): pops, or pushes zeros, until `a.size = sz`.
unsafe fn resize(mut a: O, sz: O) -> O {
    unsafe {
        if lean_nat_dec_lt(sz, lean_ctor_get(a, 2)) != 0 {
            return shrink(a, sz);
        }
        while lean_nat_dec_lt(lean_ctor_get(a, 2), sz) != 0 {
            a = l_Lean_PersistentArray_push___redArg(a, RAT_ZERO.get(rat_zero));
        }
        a
    }
}

/// `CollectDecVars.alreadyVisited c` on the state `s` (`c` borrowed, `s` owned): whether `c`'s
/// address is in `visited`, adding it if not; `(b, s')`.
unsafe fn already_visited(c: O, s: O) -> O {
    unsafe {
        let visited = lean_ctor_get(s, 0);
        let addr = (c as usize as u64) >> 2;
        let found = hash_map::contains_u64(visited, addr);
        if found {
            return build(None, 0, &[lean_box(1), s]);
        }
        let (cell, [visited, decvars]) = take::<2>(s);
        let visited = hash_map::insert_if_new_u64(visited, addr, lean_box(0));
        let s = build(cell, 0, &[visited, decvars]);
        build(None, 0, &[lean_box(0), s])
    }
}

/// `CollectDecVars.markAsFound fvarId` on the state `s` (both owned): `((), s')`.
unsafe fn mark_as_found(fvar_id: O, s: O) -> O {
    unsafe {
        let (cell, [visited, found]) = take::<2>(s);
        let found = l_Lean_FVarIdSet_insert(found, fvar_id);
        let s = build(cell, 0, &[visited, found]);
        build(None, 0, &[lean_box(0), s])
    }
}

// `CollectDecVarsM.run`'s initial state: `{ visited := {}, found := {} }` (an empty `HashSet` of 16
// buckets and the empty `RBTree`, `box 1`).
static RUN_BUCKETS: ObjOnce = ObjOnce::new();
static RUN_VISITED: ObjOnce = ObjOnce::new();
static RUN_STATE: ObjOnce = ObjOnce::new();
unsafe extern "C-unwind" fn run_buckets() -> O {
    unsafe { lean_mk_array(lean_unsigned_to_nat(16), lean_box(0)) }
}
unsafe extern "C-unwind" fn run_visited() -> O {
    unsafe {
        let b = RUN_BUCKETS.get(run_buckets);
        build(None, 0, &[lean_unsigned_to_nat(0), b])
    }
}
unsafe extern "C-unwind" fn run_state() -> O {
    unsafe {
        let v = RUN_VISITED.get(run_visited);
        build(None, 0, &[v, lean_box(1)])
    }
}

/// `CollectDecVarsM.run x decVars` (both owned): the `found` set after running `x`.
unsafe fn run(x: O, dec_vars: O) -> O {
    unsafe {
        let r = lean_apply_2(x, dec_vars, RUN_STATE.get(run_state));
        let s = lean_ctor_get(r, 1);
        lean_inc(s);
        lean_dec_ref(r);
        let found = lean_ctor_get(s, 1);
        lean_inc(found);
        lean_dec(s);
        found
    }
}

static VIRTUAL_PARENT: ObjOnce = ObjOnce::new();
unsafe extern "C-unwind" fn virtual_parent() -> O {
    unsafe { l_Lean_mkConst(INT_MODULE_MARKER.get(), lean_box(0)) }
}

/// `getIntModuleVirtualParent`, set by the initializer.
#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_Grind_Arith_getIntModuleVirtualParent: O = std::ptr::null_mut();

/// `isIntModuleVirtualParent parent?` (borrowed).
unsafe fn is_int_module_virtual_parent(p: O) -> bool {
    unsafe {
        !lean_is_scalar(p)
            && lean_expr_eqv(
                lean_ctor_get(p, 0),
                l_Lean_Meta_Grind_Arith_getIntModuleVirtualParent,
            ) != 0
    }
}

// `split`'s closed terms: the empty `PArray` and the initial `(cs', todo)`.
static EMPTY_TODO: StaticArray<0> = StaticArray::new([]);
static SPLIT_ROOT: ObjOnce = ObjOnce::new();
static SPLIT_EMPTY: ObjOnce = ObjOnce::new();
static SPLIT_INIT: ObjOnce = ObjOnce::new();
unsafe extern "C-unwind" fn split_root() -> O {
    unsafe {
        let a = lean_mk_empty_array_with_capacity(lean_unsigned_to_nat(32));
        build(None, 0, &[a])
    }
}
unsafe extern "C-unwind" fn split_empty() -> O {
    unsafe {
        let tail = lean_mk_empty_array_with_capacity(lean_unsigned_to_nat(32));
        let root = SPLIT_ROOT.get(split_root);
        let p = lean_alloc_ctor(0, 4, std::mem::size_of::<usize>() as u32);
        lean_ctor_set(p, 0, root);
        lean_ctor_set(p, 1, tail);
        lean_ctor_set(p, 2, lean_unsigned_to_nat(0));
        lean_ctor_set(p, 3, lean_unsigned_to_nat(0));
        lean_ctor_set_usize(p, 4, 5);
        p
    }
}
unsafe extern "C-unwind" fn split_init() -> O {
    unsafe {
        let cs = SPLIT_EMPTY.get(split_empty);
        build(None, 0, &[cs, EMPTY_TODO.get()])
    }
}

/// `split`'s loop body (`getCoeff`, `zero` fixed; `c`, `s` owned): `c` goes to `cs'` when its
/// coefficient is zero, else `(b, c)` to `todo`; `ForInStep.yield`.
unsafe extern "C" fn split_step(get_coeff: O, zero: O, c: O, s: O) -> O {
    unsafe {
        let (cell, [cs, todo]) = take::<2>(s);
        lean_inc(c);
        let b = lean_apply_1(get_coeff, c);
        let z = lean_nat_to_int(zero);
        let is_zero = lean_int_dec_eq(b, z) != 0;
        lean_dec(z);
        if !is_zero {
            let entry = build(cell, 0, &[b, c]);
            let todo = lean_array_push(todo, entry);
            let s = build(None, 0, &[cs, todo]);
            return build(None, 1, &[s]);
        }
        lean_dec(b);
        let cs = l_Lean_PersistentArray_push___redArg(cs, c);
        let s = build(cell, 0, &[cs, todo]);
        build(None, 1, &[s])
    }
}

/// `split cs getCoeff` (`cs` borrowed, `getCoeff` owned).
unsafe fn split(cs: O, get_coeff: O) -> O {
    unsafe {
        let f = lean_alloc_closure(split_step as *mut c_void, 4, 2);
        lean_closure_set(f, 0, get_coeff);
        lean_closure_set(f, 1, lean_unsigned_to_nat(0));
        let r = l_Lean_PersistentArray_forIn___redArg(
            ID_MONAD.get(),
            cs,
            SPLIT_INIT.get(split_init),
            f,
        );
        let (cell, [a, b]) = take::<2>(r);
        build(cell, 0, &[a, b])
    }
}

slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Arith.isNatNum",
    fn l_Lean_Meta_Grind_Arith_isNatNum(e: O) -> u8, owned [e], u8::from(is_nat_num(e)));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Arith.isNonnegIntNum",
    fn l_Lean_Meta_Grind_Arith_isNonnegIntNum(e: O) -> u8, owned [e], u8::from(is_nonneg_int_num(e)));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Arith.isIntNum",
    fn l_Lean_Meta_Grind_Arith_isIntNum(e: O) -> u8, owned [e], u8::from(is_int_num(e)));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Arith.isNum",
    fn l_Lean_Meta_Grind_Arith_isNum(e: O) -> u8, owned [e], u8::from(is_num(e)));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Arith.isNatType",
    fn l_Lean_Meta_Grind_Arith_isNatType(e: O) -> u8, owned [], l_Lean_Expr_isConstOf(e, NAT.get()));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Arith.isIntType",
    fn l_Lean_Meta_Grind_Arith_isIntType(e: O) -> u8, owned [], l_Lean_Expr_isConstOf(e, INT.get()));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Arith.isInstAddNat",
    fn l_Lean_Meta_Grind_Arith_isInstAddNat(e: O) -> u8, owned [e], u8::from(is_inst_add_nat(e)));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Arith.isInstLENat",
    fn l_Lean_Meta_Grind_Arith_isInstLENat(e: O) -> u8, owned [], l_Lean_Expr_isConstOf(e, INST_LE_NAT.get()));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Arith.isNatAdd?",
    fn l_Lean_Meta_Grind_Arith_isNatAdd_x3f(e: O) -> O, owned [e], is_nat_add_opt(e));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Arith.isNatAdd",
    fn l_Lean_Meta_Grind_Arith_isNatAdd(e: O) -> u8, owned [e], u8::from(is_nat_add(e)));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Arith.isNatNum?",
    fn l_Lean_Meta_Grind_Arith_isNatNum_x3f(e: O) -> O, owned [e], is_nat_num_opt(e));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Arith.isArithTerm",
    fn l_Lean_Meta_Grind_Arith_isArithTerm(e: O) -> u8, owned [e], u8::from(is_arith_term(e)));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Arith.quoteIfArithTerm",
    fn l_Lean_Meta_Grind_Arith_quoteIfArithTerm(e: O) -> O, owned [e], quote_if_arith_term(e));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Arith.gcdExt",
    fn l_Lean_Meta_Grind_Arith_gcdExt(a: O, b: O) -> O, owned [], gcd_ext(a, b));
boxed_obj!(l_Lean_Meta_Grind_Arith_gcdExt___boxed, l_Lean_Meta_Grind_Arith_gcdExt, (a, b), dec: [b, a]);
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Arith.shrink",
    fn l_Lean_Meta_Grind_Arith_shrink(a: O, sz: O) -> O, owned [a], shrink(a, sz));
boxed_obj!(l_Lean_Meta_Grind_Arith_shrink___boxed, l_Lean_Meta_Grind_Arith_shrink, (a, sz), dec: [sz]);
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Arith.resize",
    fn l_Lean_Meta_Grind_Arith_resize(a: O, sz: O) -> O, owned [a], resize(a, sz));
boxed_obj!(l_Lean_Meta_Grind_Arith_resize___boxed, l_Lean_Meta_Grind_Arith_resize, (a, sz), dec: [sz]);
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Arith.CollectDecVars.alreadyVisited._redArg",
    fn l_Lean_Meta_Grind_Arith_CollectDecVars_alreadyVisited___redArg(c: O, s: O) -> O, owned [s],
    already_visited(c, s));
boxed_obj!(
    l_Lean_Meta_Grind_Arith_CollectDecVars_alreadyVisited___redArg___boxed,
    l_Lean_Meta_Grind_Arith_CollectDecVars_alreadyVisited___redArg,
    (c, s),
    dec: [c]
);
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Arith.CollectDecVars.alreadyVisited",
    fn l_Lean_Meta_Grind_Arith_CollectDecVars_alreadyVisited(alpha: O, c: O, decvars: O, s: O) -> O,
    owned [s], already_visited(c, s));
boxed_obj!(
    l_Lean_Meta_Grind_Arith_CollectDecVars_alreadyVisited___boxed,
    l_Lean_Meta_Grind_Arith_CollectDecVars_alreadyVisited,
    (alpha, c, decvars, s),
    dec: [decvars, c]
);
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Arith.CollectDecVars.markAsFound._redArg",
    fn l_Lean_Meta_Grind_Arith_CollectDecVars_markAsFound___redArg(fvar_id: O, s: O) -> O,
    owned [fvar_id, s], mark_as_found(fvar_id, s));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Arith.CollectDecVars.markAsFound",
    fn l_Lean_Meta_Grind_Arith_CollectDecVars_markAsFound(fvar_id: O, decvars: O, s: O) -> O,
    owned [fvar_id, s], mark_as_found(fvar_id, s));
boxed_obj!(
    l_Lean_Meta_Grind_Arith_CollectDecVars_markAsFound___boxed,
    l_Lean_Meta_Grind_Arith_CollectDecVars_markAsFound,
    (fvar_id, decvars, s),
    dec: [decvars]
);
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Arith.CollectDecVars.CollectDecVarsM.run",
    fn l_Lean_Meta_Grind_Arith_CollectDecVars_CollectDecVarsM_run(x: O, dec_vars: O) -> O,
    owned [x, dec_vars], run(x, dec_vars));
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Arith.isIntModuleVirtualParent",
    fn l_Lean_Meta_Grind_Arith_isIntModuleVirtualParent(p: O) -> u8, owned [],
    u8::from(is_int_module_virtual_parent(p)));
boxed_u8!(
    l_Lean_Meta_Grind_Arith_isIntModuleVirtualParent___boxed,
    l_Lean_Meta_Grind_Arith_isIntModuleVirtualParent,
    (p),
    dec: [p]
);
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Arith.split._redArg",
    fn l_Lean_Meta_Grind_Arith_split___redArg(cs: O, get_coeff: O) -> O, owned [get_coeff],
    split(cs, get_coeff));
boxed_obj!(l_Lean_Meta_Grind_Arith_split___redArg___boxed, l_Lean_Meta_Grind_Arith_split___redArg, (cs, get_coeff), dec: [cs]);
slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.Arith.split",
    fn l_Lean_Meta_Grind_Arith_split(alpha: O, cs: O, get_coeff: O) -> O, owned [get_coeff],
    split(cs, get_coeff));
boxed_obj!(l_Lean_Meta_Grind_Arith_split___boxed, l_Lean_Meta_Grind_Arith_split, (alpha, cs, get_coeff), dec: [cs]);

/// The `_boxed` forms of the `UInt8` tests that consume their argument (nothing to release).
macro_rules! owned_u8_boxed {
    ($($boxed:ident = $name:ident;)*) => {$(
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $boxed(e: O) -> O {
            unsafe { lean_box(usize::from($name(e))) }
        }
    )*};
}
owned_u8_boxed! {
    l_Lean_Meta_Grind_Arith_isNatNum___boxed = l_Lean_Meta_Grind_Arith_isNatNum;
    l_Lean_Meta_Grind_Arith_isNonnegIntNum___boxed = l_Lean_Meta_Grind_Arith_isNonnegIntNum;
    l_Lean_Meta_Grind_Arith_isIntNum___boxed = l_Lean_Meta_Grind_Arith_isIntNum;
    l_Lean_Meta_Grind_Arith_isNum___boxed = l_Lean_Meta_Grind_Arith_isNum;
    l_Lean_Meta_Grind_Arith_isInstAddNat___boxed = l_Lean_Meta_Grind_Arith_isInstAddNat;
    l_Lean_Meta_Grind_Arith_isNatAdd___boxed = l_Lean_Meta_Grind_Arith_isNatAdd;
    l_Lean_Meta_Grind_Arith_isArithTerm___boxed = l_Lean_Meta_Grind_Arith_isArithTerm;
}
boxed_u8!(l_Lean_Meta_Grind_Arith_isNatType___boxed, l_Lean_Meta_Grind_Arith_isNatType, (e), dec: [e]);
boxed_u8!(l_Lean_Meta_Grind_Arith_isIntType___boxed, l_Lean_Meta_Grind_Arith_isIntType, (e), dec: [e]);
boxed_u8!(l_Lean_Meta_Grind_Arith_isInstLENat___boxed, l_Lean_Meta_Grind_Arith_isInstLENat, (e), dec: [e]);

/// `____intModuleMarker____ : Bool := true` (private), which compiled code reads by name: defined
/// here and set by the port's initializer, as Lean's initializer sets it.
#[unsafe(no_mangle)]
pub static mut l___private_Lean_Meta_Tactic_Grind_Arith_Util_0__Lean_Meta_Grind_Arith_________intModuleMarker________: u8 = 0;

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Util, meta_initialize_Lean_Meta_Tactic_Grind_Arith_Util, initialize_Lean_Meta_Tactic_Grind_Arith_Util;
    imports: [
        Init_Grind_Ring_Basic: runtime_initialize_Init_Grind_Ring_Basic, initialize_Init_Grind_Ring_Basic,
        Lean_Meta_SynthInstance: runtime_initialize_Lean_Meta_SynthInstance, initialize_Lean_Meta_SynthInstance,
    ];
    globals: [l_Lean_Meta_Grind_Arith_getIntModuleVirtualParent];
    scalar_globals: [l___private_Lean_Meta_Tactic_Grind_Arith_Util_0__Lean_Meta_Grind_Arith_________intModuleMarker________: u8];
    aliases: [];
    once_aliases: [
        INT_ZERO = "l_Lean_Meta_Grind_Arith_gcdExt___closed__0",
        RAT_ZERO = "l___private_Lean_Meta_Tactic_Grind_Arith_Util_0__Lean_Meta_Grind_Arith_resize_go___closed__0",
        RUN_BUCKETS = "l_Lean_Meta_Grind_Arith_CollectDecVars_CollectDecVarsM_run___closed__0",
        RUN_VISITED = "l_Lean_Meta_Grind_Arith_CollectDecVars_CollectDecVarsM_run___closed__1",
        RUN_STATE = "l_Lean_Meta_Grind_Arith_CollectDecVars_CollectDecVarsM_run___closed__2",
        VIRTUAL_PARENT = "l_Lean_Meta_Grind_Arith_getIntModuleVirtualParent___closed__21",
        SPLIT_ROOT = "l_Lean_Meta_Grind_Arith_split___redArg___closed__10",
        SPLIT_EMPTY = "l_Lean_Meta_Grind_Arith_split___redArg___closed__11",
        SPLIT_INIT = "l_Lean_Meta_Grind_Arith_split___redArg___closed__13",
    ];
    runtime: |_| {
        unsafe {
            let p = VIRTUAL_PARENT.get(virtual_parent);
            l_Lean_Meta_Grind_Arith_getIntModuleVirtualParent = p;
            l___private_Lean_Meta_Tactic_Grind_Arith_Util_0__Lean_Meta_Grind_Arith_________intModuleMarker________ = 1;
        }
        None
    };
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_Meta_Grind_Arith_isNatNum as *const (),
        l_Lean_Meta_Grind_Arith_isNatNum___boxed as *const (),
        l_Lean_Meta_Grind_Arith_isNonnegIntNum as *const (),
        l_Lean_Meta_Grind_Arith_isNonnegIntNum___boxed as *const (),
        l_Lean_Meta_Grind_Arith_isIntNum as *const (),
        l_Lean_Meta_Grind_Arith_isIntNum___boxed as *const (),
        l_Lean_Meta_Grind_Arith_isNum as *const (),
        l_Lean_Meta_Grind_Arith_isNum___boxed as *const (),
        l_Lean_Meta_Grind_Arith_isNatType as *const (),
        l_Lean_Meta_Grind_Arith_isNatType___boxed as *const (),
        l_Lean_Meta_Grind_Arith_isIntType as *const (),
        l_Lean_Meta_Grind_Arith_isIntType___boxed as *const (),
        l_Lean_Meta_Grind_Arith_isInstAddNat as *const (),
        l_Lean_Meta_Grind_Arith_isInstAddNat___boxed as *const (),
        l_Lean_Meta_Grind_Arith_isInstLENat as *const (),
        l_Lean_Meta_Grind_Arith_isInstLENat___boxed as *const (),
        l_Lean_Meta_Grind_Arith_isNatAdd_x3f as *const (),
        l_Lean_Meta_Grind_Arith_isNatAdd as *const (),
        l_Lean_Meta_Grind_Arith_isNatAdd___boxed as *const (),
        l_Lean_Meta_Grind_Arith_isNatNum_x3f as *const (),
        l_Lean_Meta_Grind_Arith_isArithTerm as *const (),
        l_Lean_Meta_Grind_Arith_isArithTerm___boxed as *const (),
        l_Lean_Meta_Grind_Arith_quoteIfArithTerm as *const (),
        l_Lean_Meta_Grind_Arith_gcdExt as *const (),
        l_Lean_Meta_Grind_Arith_gcdExt___boxed as *const (),
        l_Lean_Meta_Grind_Arith_shrink as *const (),
        l_Lean_Meta_Grind_Arith_shrink___boxed as *const (),
        l_Lean_Meta_Grind_Arith_resize as *const (),
        l_Lean_Meta_Grind_Arith_resize___boxed as *const (),
        l_Lean_Meta_Grind_Arith_CollectDecVars_alreadyVisited___redArg as *const (),
        l_Lean_Meta_Grind_Arith_CollectDecVars_alreadyVisited___redArg___boxed as *const (),
        l_Lean_Meta_Grind_Arith_CollectDecVars_alreadyVisited as *const (),
        l_Lean_Meta_Grind_Arith_CollectDecVars_alreadyVisited___boxed as *const (),
        l_Lean_Meta_Grind_Arith_CollectDecVars_markAsFound___redArg as *const (),
        l_Lean_Meta_Grind_Arith_CollectDecVars_markAsFound as *const (),
        l_Lean_Meta_Grind_Arith_CollectDecVars_markAsFound___boxed as *const (),
        l_Lean_Meta_Grind_Arith_CollectDecVars_CollectDecVarsM_run as *const (),
        l_Lean_Meta_Grind_Arith_isIntModuleVirtualParent as *const (),
        l_Lean_Meta_Grind_Arith_isIntModuleVirtualParent___boxed as *const (),
        l_Lean_Meta_Grind_Arith_split___redArg as *const (),
        l_Lean_Meta_Grind_Arith_split___redArg___boxed as *const (),
        l_Lean_Meta_Grind_Arith_split as *const (),
        l_Lean_Meta_Grind_Arith_split___boxed as *const (),
        &raw const l_Lean_Meta_Grind_Arith_getIntModuleVirtualParent as *const (),
        runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Util as *const (),
        meta_initialize_Lean_Meta_Tactic_Grind_Arith_Util as *const (),
        initialize_Lean_Meta_Tactic_Grind_Arith_Util as *const (),
    ]
}
