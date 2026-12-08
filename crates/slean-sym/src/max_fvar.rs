//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/MaxFVar.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): the maximal free variable of a term, cached by address in
//! `Sym.State.maxFVar`.

use crate::expr_ptr::EXPR_PTR;
use crate::monad::{SymM, SymResult, eio};
use lean_abi::lean::meta::sym::sym_m::SymState;
use lean_abi::lean::metavar_context::MetavarDecl;
use lean_abi::monad::MetaM;
use lean_abi::{Handle, Obj, lean_object};
use slean_leanobj::containers::phash_map;
use slean_leanobj::statics::ObjOnce;
use slean_rt::lean::*;

type O = *mut lean_object;

const MODULE: &str = "Lean.Meta.Sym.MaxFVar";

unsafe extern "C" {
    fn l_Lean_FVarId_getDecl(fvar_id: O, ctx: O, st: O, cctx: O, cst: O) -> O;
    fn l_Lean_LocalDecl_index(decl: O) -> O;
    fn l_Lean_MVarId_getDecl(mvar_id: O, ctx: O, st: O, cctx: O, cst: O) -> O;
    fn l_Lean_LocalContext_lastDecl(lctx: O) -> O;
    fn l_Lean_LocalDecl_fvarId(decl: O) -> O;
}

fn tag(e: O) -> u32 {
    unsafe { lean_obj_tag(e) }
}

fn field(e: O, i: u32) -> O {
    unsafe { lean_ctor_get(e, i) }
}

fn some(v: O) -> O {
    unsafe {
        let o = lean_alloc_ctor(1, 1, 0);
        lean_ctor_set(o, 0, v);
        o
    }
}

/// A `MetaM` call's value.
fn meta_call(m: &MetaM, f: unsafe extern "C" fn(O, O, O, O, O) -> O, a: O) -> SymResult<Obj> {
    let [c, s, cc, cs] = m.abi_args();
    unsafe { eio(f(a, c, s, cc, cs)) }
}

/// `max fvarId1? fvarId2?`: the later of the two in the local context (`Option FVarId`, owned).
fn max(m: &MetaM, a: O, b: O) -> SymResult<O> {
    unsafe {
        if lean_is_scalar(a) {
            return Ok(b);
        }
        if lean_is_scalar(b) {
            return Ok(a);
        }
        let (x, y) = (field(a, 0), field(b, 0));
        if lean_name_eq(x, y) != 0 {
            lean_dec(b);
            return Ok(a);
        }
        lean_inc(x);
        let d1 = meta_call(m, l_Lean_FVarId_getDecl, x);
        let d1 = match d1 {
            Ok(d) => d,
            Err(e) => {
                lean_dec(a);
                lean_dec(b);
                return Err(e);
            }
        };
        lean_inc(y);
        let d2 = match meta_call(m, l_Lean_FVarId_getDecl, y) {
            Ok(d) => d,
            Err(e) => {
                lean_dec(a);
                lean_dec(b);
                return Err(e);
            }
        };
        let i1 = Obj::from_raw(l_Lean_LocalDecl_index(d1.as_raw()));
        let i2 = Obj::from_raw(l_Lean_LocalDecl_index(d2.as_raw()));
        if lean_nat_dec_lt(i2.as_raw(), i1.as_raw()) != 0 {
            lean_dec(b);
            Ok(a)
        } else {
            lean_dec(a);
            Ok(b)
        }
    }
}

static EMPTY_ENTRIES: ObjOnce = ObjOnce::new();

fn has_fvar_or_mvar(e: O) -> bool {
    let e = unsafe { &*(&e as *const O as *const slean_leanobj::obj::Expr) };
    e.has_fvar() || e.has_mvar()
}

/// `check e k`: the cached maximal free variable of `e`, or `k`'s, cached; `none` when `e` has no
/// free or meta variables.
fn check(s: &SymM, e: O, k: impl FnOnce() -> SymResult<O>) -> SymResult<O> {
    if !has_fvar_or_mvar(e) {
        return Ok(lean_box(0));
    }
    unsafe {
        let st = SymState::from_raw(lean_st_ref_get(s.st.as_raw()));
        let r = phash_map::find(&EXPR_PTR, st.max_f_var().as_raw(), e);
        drop(st);
        if !lean_is_scalar(r) {
            let v = field(r, 0);
            lean_inc(v);
            lean_dec(r);
            return Ok(v);
        }
        let v = k()?;
        let st = SymState::from_raw(lean_st_ref_take(s.st.as_raw()));
        let m = st.max_f_var().clone().into_raw();
        let st = st.with_max_f_var(Obj::boxed(0));
        lean_inc(e);
        lean_inc(v);
        let m = phash_map::insert(&EXPR_PTR, phash_map::REUSE, &EMPTY_ENTRIES, m, e, v);
        let st = st.with_max_f_var(Obj::from_raw(m));
        lean_dec(lean_st_ref_put(s.st.as_raw(), st.into_raw()));
        Ok(v)
    }
}

/// `getMaxFVar? e`.
pub fn get_max_fvar(s: &SymM, e: O) -> SymResult<O> {
    let rec = |x: O| get_max_fvar(s, x);
    let m = s.meta;
    match tag(e) {
        // `.fvar fvarId`
        1 => {
            let id = field(e, 0);
            unsafe { lean_inc(id) };
            Ok(some(id))
        }
        // `.const`, `.bvar`, `.sort`, `.lit`
        0 | 3 | 4 | 9 => Ok(lean_box(0)),
        5 => check(s, e, || {
            let f = rec(field(e, 0))?;
            let a = rec(field(e, 1))?;
            max(&m, f, a)
        }),
        11 => check(s, e, || rec(field(e, 2))),
        6 | 7 => check(s, e, || {
            let d = rec(field(e, 1))?;
            let b = rec(field(e, 2))?;
            max(&m, d, b)
        }),
        8 => check(s, e, || {
            let t = rec(field(e, 1))?;
            let v = rec(field(e, 2))?;
            let tv = max(&m, t, v)?;
            let b = rec(field(e, 3))?;
            max(&m, tv, b)
        }),
        10 => check(s, e, || rec(field(e, 1))),
        // `.mvar mvarId`
        _ => check(s, e, || unsafe {
            let id = field(e, 0);
            lean_inc(id);
            let decl = meta_call(&m, l_Lean_MVarId_getDecl, id)?;
            let decl = MetavarDecl::from_raw(decl.into_raw());
            let lctx = decl.lctx();
            if lctx.decls().size().small() == Some(0) {
                return Ok(lean_box(0));
            }
            let last = Obj::from_raw(l_Lean_LocalContext_lastDecl(lctx.as_raw()));
            if last.is_scalar() {
                unreachable!("SymM local contexts do not have holes");
            }
            Ok(some(l_Lean_LocalDecl_fvarId(field(last.as_raw(), 0))))
        }),
    }
}

crate::sym_entry!(MODULE, "Lean.Meta.Sym.getMaxFVar?",
fn l_Lean_Meta_Sym_getMaxFVar_x3f(e), boxed l_Lean_Meta_Sym_getMaxFVar_x3f___boxed, s,
owned [e], borrowed [], {
    let r = get_max_fvar(&s, e);
    lean_dec(e);
    r
});

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Meta_Sym_MaxFVar, meta_initialize_Lean_Meta_Sym_MaxFVar, initialize_Lean_Meta_Sym_MaxFVar;
    imports: [
        Lean_Meta_Sym_SymM: runtime_initialize_Lean_Meta_Sym_SymM, initialize_Lean_Meta_Sym_SymM,
    ];
    globals: [];
    aliases: [];
    runtime: |_| None;
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_Meta_Sym_getMaxFVar_x3f as *const (),
        l_Lean_Meta_Sym_getMaxFVar_x3f___boxed as *const (),
        runtime_initialize_Lean_Meta_Sym_MaxFVar as *const (),
        meta_initialize_Lean_Meta_Sym_MaxFVar as *const (),
        initialize_Lean_Meta_Sym_MaxFVar as *const (),
    ]
}
