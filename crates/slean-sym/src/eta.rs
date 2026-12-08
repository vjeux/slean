//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Eta.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): eta-reduction of `Sym` terms. `etaReduceWithCache` and
//! `etaReduceAll` (`CoreM`, with `withIncRecDepth`) still forward to Lean's compiled code.

use slean_leanobj::compiled::O;
use slean_rt::lean::*;

const MODULE: &str = "Lean.Meta.Sym.Eta";

unsafe extern "C" {
    fn lean_expr_lower_loose_bvars(e: O, s: O, d: O) -> O;
    fn lean_expr_has_loose_bvar(e: O, i: O) -> u8;
}

fn tag(e: O) -> u32 {
    unsafe { lean_obj_tag(e) }
}

fn field(e: O, i: u32) -> O {
    unsafe { lean_ctor_get(e, i) }
}

fn has_loose_bvars(e: O) -> bool {
    let e = unsafe { &*(&e as *const O as *const slean_leanobj::obj::Expr) };
    e.has_loose_bvars()
}

/// `hasLooseBVarsInRange e n`: a loose bound variable with index below `n`.
pub fn has_loose_bvars_in_range(e: O, n: usize) -> bool {
    has_loose_bvars(e)
        && (0..n)
            .rev()
            .any(|i| unsafe { lean_expr_has_loose_bvar(e, lean_box(i)) != 0 })
}

/// `etaReduceAux body n i default`: `f` when `body` is `f (.bvar (n-1)) ... (.bvar 0)` (after
/// `i` of them) and `f` has no loose bound variable below `n`, lowered by `n`; else `default`.
fn eta_reduce_aux(mut body: O, n: usize, mut i: usize, default: O) -> O {
    let mut m = n;
    loop {
        if m == 0 {
            return unsafe {
                if has_loose_bvars_in_range(body, n) {
                    lean_inc(default);
                    default
                } else {
                    lean_expr_lower_loose_bvars(body, lean_usize_to_nat(n), lean_usize_to_nat(n))
                }
            };
        }
        // `.app f (.bvar j)` with `j == i`.
        if tag(body) != 5 || tag(field(body, 1)) != 0 {
            unsafe { lean_inc(default) };
            return default;
        }
        let j = field(field(body, 1), 0);
        if !lean_is_scalar(j) || lean_unbox(j) != i {
            unsafe { lean_inc(default) };
            return default;
        }
        body = field(body, 0);
        m -= 1;
        i += 1;
    }
}

/// `etaReduce e`: `f` for `fun x₁ ... xₙ => f x₁ ... xₙ` with `f` free of the `xᵢ`, else `e`
/// itself (so pointer equality tells whether it reduced).
pub fn eta_reduce(e: O) -> O {
    if tag(e) != 6 {
        unsafe { lean_inc(e) };
        return e;
    }
    let mut body = e;
    let mut n = 0;
    while tag(body) == 6 {
        body = field(body, 2);
        n += 1;
    }
    eta_reduce_aux(body, n, 0, e)
}

/// `isEtaReducible e`.
pub fn is_eta_reducible(e: O) -> bool {
    let r = eta_reduce(e);
    let same = std::ptr::eq(r, e);
    unsafe { lean_dec(r) };
    !same
}

slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.etaReduce",
    fn l_Lean_Meta_Sym_etaReduce(e: O) -> O, owned [], eta_reduce(e));
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.isEtaReducible",
    fn l_Lean_Meta_Sym_isEtaReducible(e: O) -> u8, owned [], u8::from(is_eta_reducible(e)));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_Sym_etaReduce___boxed(e: O) -> O {
    unsafe {
        let r = l_Lean_Meta_Sym_etaReduce(e);
        lean_dec(e);
        r
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_Sym_isEtaReducible___boxed(e: O) -> O {
    unsafe {
        let r = l_Lean_Meta_Sym_isEtaReducible(e);
        lean_dec(e);
        lean_box(r as usize)
    }
}

slean_leanobj::forward! {
    fn l_Lean_Meta_Sym_etaReduceWithCache(e: O, c: O, cctx: O, cst: O) -> O;
    fn l_Lean_Meta_Sym_etaReduceWithCache___boxed(e: O, c: O, cctx: O, cst: O) -> O;
    fn l_Lean_Meta_Sym_etaReduceAll(e: O, cctx: O, cst: O) -> O;
    fn l_Lean_Meta_Sym_etaReduceAll___boxed(e: O, cctx: O, cst: O) -> O;
}

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Meta_Sym_Eta, meta_initialize_Lean_Meta_Sym_Eta, initialize_Lean_Meta_Sym_Eta;
    imports: [
        Lean_Meta_Sym_ExprPtr: runtime_initialize_Lean_Meta_Sym_ExprPtr, initialize_Lean_Meta_Sym_ExprPtr,
        Lean_Meta_Basic: runtime_initialize_Lean_Meta_Basic, initialize_Lean_Meta_Basic,
        Lean_Meta_Transform: runtime_initialize_Lean_Meta_Transform, initialize_Lean_Meta_Transform,
    ];
    globals: [];
    aliases: [];
    runtime: |_| None;
    meta: |_| None;
}

/// Every entry point (the forwarders included), referenced from the binary so the linker keeps
/// them.
pub fn entry_points() -> Vec<*const ()> {
    let mut v = vec![
        l_Lean_Meta_Sym_etaReduce as *const (),
        l_Lean_Meta_Sym_etaReduce___boxed as *const (),
        l_Lean_Meta_Sym_isEtaReducible as *const (),
        l_Lean_Meta_Sym_isEtaReducible___boxed as *const (),
        runtime_initialize_Lean_Meta_Sym_Eta as *const (),
        meta_initialize_Lean_Meta_Sym_Eta as *const (),
        initialize_Lean_Meta_Sym_Eta as *const (),
    ];
    v.extend(forwarders());
    v
}
