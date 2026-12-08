//! `Lean.Expr.instantiateLevelParams` (Lean v4.36.0 `src/Lean/Util/InstantiateLevelParams.lean`),
//! behind the hook of `lean-patches/0050-meta-instantiate-level-params.patch`.
//!
//! Lean's version is `Expr.replace` (C++ `lean_replace_expr`, `src/kernel/replace_fn.cpp`) calling
//! the Lean closure `instantiateLevelParamsCore.replaceFn` on every visited node. This one walks the
//! term the same way (shared nodes cached by address, children in the same order, nodes rebuilt
//! with the same constructors only when a child changed) without the closure: the universe levels
//! of `const` and `sort` nodes are still substituted by Lean's own `Level.substParams.go`, and the
//! `Option` the closure allocates for every visited node is charged as a heartbeat instead. So
//! results, sharing and heartbeat counts are Lean's. The hook honors its module's switches
//! (PORTING.md, "Function hooks"): `SLEAN_RUST` without `Lean.Util.InstantiateLevelParams` runs
//! Lean's body, and `SLEAN_RUST_CHECK` compares the two call by call.

use crate::heartbeat;
use crate::ptrmap::PtrMap;
use slean_leanobj::crosscheck::Shape;
use slean_leanobj::obj::*;
use slean_leanobj::port;
use slean_rt::lean::*;
use std::ffi::c_void;

const MODULE: &str = "Lean.Util.InstantiateLevelParams";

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
    fn dlsym(handle: *mut c_void, symbol: *const std::ffi::c_char) -> *mut c_void;
}

type Fn3 =
    unsafe extern "C" fn(*mut lean_object, *mut lean_object, *mut lean_object) -> *mut lean_object;

/// Lean's own implementation (the hook's C default calls it), every argument owned. Only a
/// build with lean-patches/0050 exports it, so it is looked up when first needed: a stock Lean
/// build still links (it never calls the hook).
fn lean_original() -> Fn3 {
    static F: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    let p = *F.get_or_init(|| {
        // SAFETY: RTLD_DEFAULT (null) searches the executable, which is linked with -rdynamic.
        let p = unsafe {
            dlsym(
                std::ptr::null_mut(),
                c"slean_meta_lean_instantiate_level_params".as_ptr(),
            )
        };
        if p.is_null() {
            eprintln!(
                "slean: slean_meta_lean_instantiate_level_params is not linked (lean-patches/0050)"
            );
            std::process::abort();
        }
        p as usize
    });
    // SAFETY: the symbol is the exported `instantiateLevelParamsLean`, with this signature.
    unsafe { std::mem::transmute::<usize, Fn3>(p) }
}

unsafe fn slean_meta_lean_instantiate_level_params(
    e: *mut lean_object,
    ps: *mut lean_object,
    us: *mut lean_object,
) -> *mut lean_object {
    unsafe { lean_original()(e, ps, us) }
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
        if !port::enabled(MODULE) {
            lean_inc(e);
            return slean_meta_lean_instantiate_level_params(e, ps, us);
        }
        if !port::checked(MODULE) {
            return instantiate(e, ps, us).into_raw();
        }
        // The port runs on its own references to the lists, Lean's body on the caller's.
        port::object(
            MODULE,
            "Lean.Expr.instantiateLevelParams",
            Shape::DiffFrom(e),
            || {
                lean_inc(ps);
                lean_inc(us);
                instantiate(e, ps, us).into_raw()
            },
            || {
                lean_inc(e);
                slean_meta_lean_instantiate_level_params(e, ps, us)
            },
        )
    }
}
