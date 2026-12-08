//! `Lean.Expr.instantiateLevelParams` (Lean v4.36.0 `src/Lean/Util/InstantiateLevelParams.lean`),
//! behind the hook of `lean-patches/0050-meta-instantiate-level-params.patch`.
//!
//! Lean's version is `Expr.replace` (C++ `lean_replace_expr`, `src/kernel/replace_fn.cpp`) calling
//! the Lean closure `instantiateLevelParamsCore.replaceFn` on every visited node. This one walks the
//! term the same way (shared nodes cached by address, children in the same order, nodes rebuilt
//! with the same constructors only when a child changed) without the closure: the universe levels
//! of `const` and `sort` nodes are still substituted by Lean's own `Level.substParams.go`, and the
//! `Option` the closure allocates for every visited node is charged as a heartbeat instead. So
//! results, sharing and heartbeat counts are Lean's; `SLEAN_CROSSCHECK=1` compares them with
//! Lean's implementation call by call.

use crate::heartbeat;
use crate::mode::{self, Mode};
use crate::ptrmap::PtrMap;
use slean_leanobj::crosscheck;
use slean_leanobj::obj::*;
use slean_rt::lean::*;
use std::ffi::c_void;

unsafe extern "C" {
    /// `Level.substParams.go (s : Name → Option Level) (u : Level) : Level`, both owned.
    #[link_name = "l___private_Lean_Level_0__Lean_Level_substParams_go"]
    fn level_subst_params_go(s: *mut lean_object, u: *mut lean_object) -> *mut lean_object;
    /// `getParamSubst ps us p` boxed (every argument owned): the closure Lean passes to `go`.
    #[link_name = "l___private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_getParamSubst___boxed"]
    fn get_param_subst_boxed(
        ps: *mut lean_object,
        us: *mut lean_object,
        p: *mut lean_object,
    ) -> *mut lean_object;
    /// Lean's own implementation (the hook's C default calls it), every argument owned.
    fn slean_meta_lean_instantiate_level_params(
        e: *mut lean_object,
        ps: *mut lean_object,
        us: *mut lean_object,
    ) -> *mut lean_object;
}

struct Ilp {
    ps: ObjRef,
    us: ObjRef,
    /// `pap getParamSubst._boxed ps us`, made on first use.
    subst: Option<ObjRef>,
    /// Results for shared nodes, by address (`replace_fn`'s cache).
    cache: PtrMap,
    /// Heartbeats of the allocations Lean's closure makes (its `Option.some` results).
    charges: u64,
}

impl Ilp {
    /// `Level.substParams.go s u`, `u` borrowed from the node being visited.
    fn subst_level(&mut self, u: &ObjRef) -> ObjRef {
        let s = self.subst.get_or_insert_with(|| unsafe {
            let c = lean_alloc_closure(get_param_subst_boxed as *mut c_void, 3, 2);
            lean_closure_set(c, 0, self.ps.to_obj_arg());
            lean_closure_set(c, 1, self.us.to_obj_arg());
            ObjRef::from_owned(c)
        });
        // Lean passes a fresh closure and the level owned while the node still holds it.
        unsafe { ObjRef::from_owned(level_subst_params_go(s.to_obj_arg(), u.to_obj_arg())) }
    }

    /// `List.map (Level.substParams · s) us`: Lean's `List.mapTR` allocates a new cell for each
    /// element (the input list is shared with the node) and reverses its accumulator in place.
    fn subst_levels(&mut self, us: &ObjRef) -> ObjRef {
        let mut out: Vec<ObjRef> = Vec::new();
        let mut l = us;
        while !l.is_scalar() {
            out.push(self.subst_level(l.field(0)));
            l = l.field(1);
        }
        let mut acc = lean_box(0);
        for x in out.into_iter().rev() {
            unsafe {
                let c = lean_alloc_ctor(1, 2, 0);
                lean_ctor_set(c, 0, x.into_raw());
                lean_ctor_set(c, 1, acc);
                acc = c;
            }
        }
        unsafe { ObjRef::from_owned(acc) }
    }

    fn visit(&mut self, e: &Expr) -> Expr {
        let shared = e.is_shared();
        if shared && let Some(r) = self.cache.get(e.raw() as usize) {
            return unsafe { Expr::borrow(&(r as *mut lean_object)).clone() };
        }
        let r = self.visit_core(e);
        if shared {
            self.cache
                .insert(e.raw() as usize, r.clone().into_raw() as usize);
        }
        r
    }

    fn visit_core(&mut self, e: &Expr) -> Expr {
        if !e.has_univ_param() {
            // replaceFn: `some e`
            self.charges += 1;
            return e.clone();
        }
        match e.kind() {
            ExprKind::Const => {
                let us = e.const_levels();
                let us2 = self.subst_levels(us);
                self.charges += 1;
                if ptr_eq_list(us, &us2) {
                    e.clone()
                } else {
                    mk_const(e.const_name(), &us2)
                }
            }
            ExprKind::Sort => {
                let u = e.sort_level();
                let u2 = self.subst_level(u);
                self.charges += 1;
                if u2.ptr_eq(u) {
                    e.clone()
                } else {
                    mk_sort(&u2)
                }
            }
            // replaceFn: `none`: `replace_fn` visits the children and rebuilds the node only if
            // one of them changed.
            ExprKind::MData => {
                let b = self.visit(e.mdata_expr());
                update_mdata(e, &b)
            }
            ExprKind::Proj => {
                let b = self.visit(e.proj_expr());
                update_proj(e, &b)
            }
            ExprKind::App => {
                let f = self.visit(e.app_fn());
                let a = self.visit(e.app_arg());
                update_app(e, &f, &a)
            }
            ExprKind::Lambda | ExprKind::Pi => {
                let d = self.visit(e.binding_domain());
                let b = self.visit(e.binding_body());
                update_binding(e, &d, &b)
            }
            ExprKind::Let => {
                let t = self.visit(e.let_type());
                let v = self.visit(e.let_value());
                let b = self.visit(e.let_body());
                update_let(e, &t, &v, &b)
            }
            // Leaves without universe parameters were handled above.
            ExprKind::BVar | ExprKind::FVar | ExprKind::MVar | ExprKind::Lit => e.clone(),
        }
    }
}

/// `ptrEqList`: the same length and pointer-equal elements.
fn ptr_eq_list(mut a: &ObjRef, mut b: &ObjRef) -> bool {
    loop {
        match (a.is_scalar(), b.is_scalar()) {
            (true, true) => return true,
            (false, false) => {
                if !a.field(0).ptr_eq(b.field(0)) {
                    return false;
                }
                a = a.field(1);
                b = b.field(1);
            }
            _ => return false,
        }
    }
}

thread_local! {
    /// One cache per thread, reused by every call (cleared in O(1)); a nested call on the same
    /// thread finds it taken and uses its own.
    static CACHE: std::cell::Cell<Option<PtrMap>> = const { std::cell::Cell::new(None) };
}

/// The replacement: `e` borrowed, `ps` and `us` owned and non-empty.
unsafe fn instantiate(e: *mut lean_object, ps: *mut lean_object, us: *mut lean_object) -> Expr {
    let mut st = unsafe {
        Ilp {
            ps: ObjRef::from_owned(ps),
            us: ObjRef::from_owned(us),
            subst: None,
            cache: CACHE.take().unwrap_or_default(),
            charges: 0,
        }
    };
    let r = st.visit(unsafe { Expr::borrow(&e) });
    for v in st.cache.values() {
        unsafe { lean_dec(v as *mut lean_object) };
    }
    st.cache.clear();
    CACHE.set(Some(std::mem::take(&mut st.cache)));
    heartbeat::charge(st.charges);
    r
}

/// `SLEAN_META_VERIFY=1`: compare every call with Lean's implementation by structural equality
/// (`Expr.equal`) and heartbeat deltas, reporting differences on stderr without aborting. Unlike
/// `SLEAN_CROSSCHECK`, it does not compare sharing, so it is immune to reference counts that other
/// threads change concurrently.
fn verify_enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("SLEAN_META_VERIFY").is_some())
}

unsafe extern "C" {
    fn lean_expr_equal(a: *mut lean_object, b: *mut lean_object) -> u8;
}

unsafe fn verify(
    e: *mut lean_object,
    ps: *mut lean_object,
    us: *mut lean_object,
) -> *mut lean_object {
    use slean_leanobj::abi::{heartbeats, set_heartbeats};
    use std::sync::atomic::{AtomicU64, Ordering};
    static CALLS: AtomicU64 = AtomicU64::new(0);
    static BAD: AtomicU64 = AtomicU64::new(0);
    unsafe {
        lean_inc(ps);
        lean_inc(us);
        lean_inc(e);
        let h0 = heartbeats();
        let lean = slean_meta_lean_instantiate_level_params(e, ps, us);
        let h1 = heartbeats();
        let rust = instantiate(e, ps, us).into_raw();
        let h2 = heartbeats();
        let equal = lean_expr_equal(lean, rust) != 0;
        set_heartbeats(h2);
        let n = CALLS.fetch_add(1, Ordering::Relaxed) + 1;
        if !equal || h1 - h0 != h2 - h1 {
            let bad = BAD.fetch_add(1, Ordering::Relaxed) + 1;
            if bad <= 20 {
                eprintln!(
                    "slean-meta verify: instantiateLevelParams call {n}: results {}, heartbeats Lean {} Rust {}",
                    if equal { "equal" } else { "DIFFER" },
                    h1 - h0,
                    h2 - h1
                );
            }
        }
        if n.is_power_of_two() && n >= 1 << 16 {
            eprintln!(
                "slean-meta verify: instantiateLevelParams {n} calls, {} different",
                BAD.load(Ordering::Relaxed)
            );
        }
        // Continue with the replacement's result and heartbeats.
        set_heartbeats(h0 + (h2 - h1));
        lean_dec(lean);
        rust
    }
}

/// The hook `Lean.Expr.instantiateLevelParamsHook`: `e` borrowed, the lists owned and non-empty.
///
/// # Safety
/// Called by compiled Lean code with valid objects.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn slean_meta_instantiate_level_params(
    e: *mut lean_object,
    ps: *mut lean_object,
    us: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        if mode::config().mode_of("instantiateLevelParams") == Mode::Off {
            lean_inc(e);
            return slean_meta_lean_instantiate_level_params(e, ps, us);
        }
        if !crosscheck::enabled() {
            if verify_enabled() {
                return verify(e, ps, us);
            }
            return instantiate(e, ps, us).into_raw();
        }
        // Each run takes its own references to the lists; the caller's are released after.
        let r = crosscheck::object_call_with(
            "slean_meta_instantiate_level_params",
            crosscheck::Shape::DiffFrom(e),
            || {
                lean_inc(ps);
                lean_inc(us);
                instantiate(e, ps, us).into_raw()
            },
            || {
                lean_inc(e);
                lean_inc(ps);
                lean_inc(us);
                Some(slean_meta_lean_instantiate_level_params(e, ps, us))
            },
        );
        lean_dec(ps);
        lean_dec(us);
        r
    }
}
