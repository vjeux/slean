//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Eta.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): eta-reduction of `Sym` terms. `etaReduceWithCache` and
//! `etaReduceAll` (`CoreM`, with `withIncRecDepth`) still forward to Lean's compiled code.
//!
//! On lean-types' handles (SAFETY.md): the entry points below still take raw pointers until IR's
//! `export!`, and Lean's two runtime functions are `import!`ed here until lean-calls has them.

use lean_obj::Nat;
use lean_obj::ffi::{borrow, into_raw};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::prelude::*;
use slean_leanobj::compiled::O;
use slean_rt::lean::*;

const MODULE: &str = "Lean.Meta.Sym.Eta";

lean_obj::import! {
    /// `Expr.lowerLooseBVars e s d`.
    pub fn lower_loose_bvars(e: &Expr, s: &Nat, d: &Nat) -> Expr = "lean_expr_lower_loose_bvars";
    /// `Expr.hasLooseBVar e i`.
    pub fn has_loose_bvar(e: &Expr, i: &Nat) -> bool = "lean_expr_has_loose_bvar";
}

/// `hasLooseBVarsInRange e n`: a loose bound variable with index below `n`.
pub fn has_loose_bvars_in_range(e: &Expr, n: usize) -> bool {
    e.loose_bvar_range() > 0 && (0..n).rev().any(|i| has_loose_bvar(e, &Nat::small(i)))
}

/// `etaReduceAux body n i default`: `f` when `body` is `f (.bvar (n-1)) ... (.bvar 0)` (after
/// `i` of them) and `f` has no loose bound variable below `n`, lowered by `n`; else `default`.
fn eta_reduce_aux(mut body: &Expr, n: usize, mut i: usize, default: &Expr) -> Expr {
    let mut m = n;
    loop {
        if m == 0 {
            return if has_loose_bvars_in_range(body, n) {
                default.clone()
            } else {
                lower_loose_bvars(body, &Nat::small(n), &Nat::small(n))
            };
        }
        // `.app f (.bvar j)` with `j == i`.
        let ExprView::App { r#fn: f, arg } = body.view() else {
            return default.clone();
        };
        let ExprView::Bvar { de_bruijn_index: j } = arg.view() else {
            return default.clone();
        };
        if j.to_small() != Some(i) {
            return default.clone();
        }
        body = f;
        m -= 1;
        i += 1;
    }
}

/// `etaReduce e`: `f` for `fun x₁ ... xₙ => f x₁ ... xₙ` with `f` free of the `xᵢ`, else `e`
/// itself (so pointer equality tells whether it reduced).
pub fn eta_reduce(e: &Expr) -> Expr {
    if !matches!(e.view(), ExprView::Lam { .. }) {
        return e.clone();
    }
    let mut body = e;
    let mut n = 0;
    while let ExprView::Lam { body: b, .. } = body.view() {
        body = b;
        n += 1;
    }
    eta_reduce_aux(body, n, 0, e)
}

/// `isEtaReducible e`.
pub fn is_eta_reducible(e: &Expr) -> bool {
    !eta_reduce(e).ptr_eq(e)
}

slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.etaReduce",
    fn l_Lean_Meta_Sym_etaReduce(e: O) -> O, owned [], into_raw(eta_reduce(borrow(&e))));
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.isEtaReducible",
    fn l_Lean_Meta_Sym_isEtaReducible(e: O) -> u8, owned [], u8::from(is_eta_reducible(borrow(&e))));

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
