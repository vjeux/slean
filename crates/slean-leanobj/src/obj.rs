//! Typed views of Lean objects for the C++ replacements, mirroring Lean's C++ `object_ref`,
//! `expr`, `level` and `name` (`src/runtime/object_ref.h`, `src/kernel/expr.h`,
//! `src/kernel/level.h`, `src/util/name.h`).
//!
//! Reference counts are observable: `is_shared`/`is_likely_unshared` decide what Lean's C++
//! caches, and so how many objects it allocates, which `maxHeartbeats` counts. Ports keep the
//! C++ code's reference operations: an [`ObjRef`] value is a C++ value (`expr`), `&ObjRef` a
//! C++ `expr const &` (no count change), `clone()` a C++ copy.

#![allow(clippy::missing_safety_doc)]

use slean_rt::lean::*;

/// An owned reference to a Lean object (C++ `object_ref`): `clone` increments the reference
/// count, `drop` decrements it.
#[repr(transparent)]
pub struct ObjRef(*mut lean_object);

impl ObjRef {
    /// Takes ownership of `o` (an owned argument or result).
    #[inline]
    pub unsafe fn from_owned(o: *mut lean_object) -> ObjRef {
        ObjRef(o)
    }

    /// A new reference to the borrowed `o`.
    #[inline]
    pub unsafe fn from_borrowed(o: *mut lean_object) -> ObjRef {
        unsafe { lean_inc(o) };
        ObjRef(o)
    }

    /// Views a borrowed object pointer, stored somewhere that outlives `'a`, as a reference
    /// (C++ `TO_REF`).
    #[inline]
    pub unsafe fn borrow(o: &*mut lean_object) -> &ObjRef {
        // SAFETY: `ObjRef` is a transparent wrapper of the pointer.
        unsafe { &*(o as *const *mut lean_object as *const ObjRef) }
    }

    #[inline]
    pub fn raw(&self) -> *mut lean_object {
        self.0
    }

    /// Gives up ownership (C++ `steal`).
    #[inline]
    pub fn into_raw(self) -> *mut lean_object {
        let o = self.0;
        std::mem::forget(self);
        o
    }

    /// A new owned reference to pass as an owned argument (C++ `to_obj_arg`).
    #[inline]
    pub fn to_obj_arg(&self) -> *mut lean_object {
        unsafe { lean_inc(self.0) };
        self.0
    }

    /// Field `i` of a constructor object, borrowed (C++ `cnstr_get_ref`).
    #[inline]
    pub fn field(&self, i: u32) -> &ObjRef {
        // SAFETY: the field lives as long as `self` keeps the object alive.
        unsafe { &*(lean_ctor_obj_cptr(self.0).add(i as usize) as *const ObjRef) }
    }

    #[inline]
    pub fn is_scalar(&self) -> bool {
        lean_is_scalar(self.0)
    }

    /// `!lean_is_exclusive`.
    #[inline]
    pub fn is_shared(&self) -> bool {
        !unsafe { lean_is_exclusive(self.0) }
    }

    /// C++ `is_likely_unshared`: reference count 1, or a unique multi-threaded reference.
    #[inline]
    pub fn is_likely_unshared(&self) -> bool {
        let rc = unsafe { lean_internal_get_rc(self.0) };
        rc == 1 || rc == -1
    }

    /// Pointer equality (C++ `is_eqp`).
    #[inline]
    pub fn ptr_eq(&self, other: &ObjRef) -> bool {
        self.0 == other.0
    }

    /// Constructor tag.
    #[inline]
    pub fn tag(&self) -> u8 {
        unsafe { lean_ptr_tag(self.0) }
    }
}

impl Clone for ObjRef {
    #[inline]
    fn clone(&self) -> ObjRef {
        unsafe { lean_inc(self.0) };
        ObjRef(self.0)
    }
}

impl Drop for ObjRef {
    #[inline]
    fn drop(&mut self) {
        unsafe { lean_dec(self.0) }
    }
}

/// Expression kinds, in `Lean.Expr`'s constructor order (C++ `expr_kind`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum ExprKind {
    BVar = 0,
    FVar,
    MVar,
    Sort,
    Const,
    App,
    Lambda,
    Pi,
    Let,
    Lit,
    MData,
    Proj,
}

/// A `Lean.Expr` (C++ `expr`).
#[repr(transparent)]
#[derive(Clone)]
pub struct Expr(pub ObjRef);

impl Expr {
    #[inline]
    pub unsafe fn from_owned(o: *mut lean_object) -> Expr {
        Expr(unsafe { ObjRef::from_owned(o) })
    }

    #[inline]
    pub unsafe fn borrow(o: &*mut lean_object) -> &Expr {
        // SAFETY: `Expr` is a transparent wrapper of `ObjRef`.
        unsafe { &*(ObjRef::borrow(o) as *const ObjRef as *const Expr) }
    }

    #[inline]
    fn field_expr(&self, i: u32) -> &Expr {
        // SAFETY: `Expr` is a transparent wrapper of `ObjRef`.
        unsafe { &*(self.0.field(i) as *const ObjRef as *const Expr) }
    }

    #[inline]
    pub fn raw(&self) -> *mut lean_object {
        self.0.raw()
    }

    #[inline]
    pub fn into_raw(self) -> *mut lean_object {
        self.0.into_raw()
    }

    #[inline]
    pub fn kind(&self) -> ExprKind {
        let t = self.0.tag();
        debug_assert!(t <= ExprKind::Proj as u8);
        // SAFETY: `Expr` objects have tags 0..=11.
        unsafe { std::mem::transmute::<u8, ExprKind>(t) }
    }

    /// The cached `Expr.Data` word (C++ `get_data`).
    #[inline]
    pub fn data(&self) -> u64 {
        unsafe {
            let o = self.raw();
            lean_ctor_get_uint64(
                o,
                lean_ctor_num_objs(o) * size_of::<*mut lean_object>() as u32,
            )
        }
    }

    #[inline]
    pub fn hash(&self) -> u32 {
        self.data() as u32
    }

    #[inline]
    pub fn has_fvar(&self) -> bool {
        (self.data() >> 40) & 1 == 1
    }

    #[inline]
    pub fn has_expr_mvar(&self) -> bool {
        (self.data() >> 41) & 1 == 1
    }

    #[inline]
    pub fn has_univ_mvar(&self) -> bool {
        (self.data() >> 42) & 1 == 1
    }

    #[inline]
    pub fn has_univ_param(&self) -> bool {
        (self.data() >> 43) & 1 == 1
    }

    #[inline]
    pub fn has_mvar(&self) -> bool {
        self.has_expr_mvar() || self.has_univ_mvar()
    }

    /// C++ `get_loose_bvar_range` (`Expr.looseBVarRange`).
    #[inline]
    pub fn loose_bvar_range(&self) -> u32 {
        (self.data() >> 44) as u32
    }

    #[inline]
    pub fn has_loose_bvars(&self) -> bool {
        self.loose_bvar_range() > 0
    }

    #[inline]
    pub fn is_shared(&self) -> bool {
        self.0.is_shared()
    }

    #[inline]
    pub fn is_likely_unshared(&self) -> bool {
        self.0.is_likely_unshared()
    }

    #[inline]
    pub fn ptr_eq(&self, other: &Expr) -> bool {
        self.0.ptr_eq(&other.0)
    }

    // Accessors (C++ `bvar_idx`, `app_fn`, ...). Fields are borrowed from `self`.

    /// The de Bruijn index (a `Nat`) of a `bvar`.
    #[inline]
    pub fn bvar_idx(&self) -> &ObjRef {
        debug_assert_eq!(self.kind(), ExprKind::BVar);
        self.0.field(0)
    }

    #[inline]
    pub fn fvar_name(&self) -> &ObjRef {
        self.0.field(0)
    }

    #[inline]
    pub fn mvar_name(&self) -> &ObjRef {
        self.0.field(0)
    }

    #[inline]
    pub fn sort_level(&self) -> &ObjRef {
        self.0.field(0)
    }

    #[inline]
    pub fn const_name(&self) -> &ObjRef {
        self.0.field(0)
    }

    #[inline]
    pub fn const_levels(&self) -> &ObjRef {
        self.0.field(1)
    }

    #[inline]
    pub fn app_fn(&self) -> &Expr {
        debug_assert_eq!(self.kind(), ExprKind::App);
        self.field_expr(0)
    }

    #[inline]
    pub fn app_arg(&self) -> &Expr {
        debug_assert_eq!(self.kind(), ExprKind::App);
        self.field_expr(1)
    }

    #[inline]
    pub fn binding_name(&self) -> &ObjRef {
        self.0.field(0)
    }

    #[inline]
    pub fn binding_domain(&self) -> &Expr {
        self.field_expr(1)
    }

    #[inline]
    pub fn binding_body(&self) -> &Expr {
        self.field_expr(2)
    }

    /// The binder info byte of a `lam`/`forallE`, stored after the three fields and the data.
    #[inline]
    pub fn binding_info(&self) -> u8 {
        unsafe { lean_ctor_get_uint8(self.raw(), 3 * size_of::<*mut lean_object>() as u32 + 8) }
    }

    #[inline]
    pub fn let_name(&self) -> &ObjRef {
        self.0.field(0)
    }

    #[inline]
    pub fn let_type(&self) -> &Expr {
        self.field_expr(1)
    }

    #[inline]
    pub fn let_value(&self) -> &Expr {
        self.field_expr(2)
    }

    #[inline]
    pub fn let_body(&self) -> &Expr {
        self.field_expr(3)
    }

    /// The `nondep` flag of a `letE`.
    #[inline]
    pub fn let_nondep(&self) -> bool {
        unsafe {
            lean_ctor_get_uint8(self.raw(), 4 * size_of::<*mut lean_object>() as u32 + 8) != 0
        }
    }

    #[inline]
    pub fn lit_value(&self) -> &ObjRef {
        self.0.field(0)
    }

    #[inline]
    pub fn mdata_data(&self) -> &ObjRef {
        self.0.field(0)
    }

    #[inline]
    pub fn mdata_expr(&self) -> &Expr {
        self.field_expr(1)
    }

    #[inline]
    pub fn proj_sname(&self) -> &ObjRef {
        self.0.field(0)
    }

    #[inline]
    pub fn proj_idx(&self) -> &ObjRef {
        self.0.field(1)
    }

    #[inline]
    pub fn proj_expr(&self) -> &Expr {
        self.field_expr(2)
    }
}

// Lean's exported constructors (`src/Lean/Expr.lean`, `@[export lean_expr_mk_*]`): owned
// arguments, owned result. The C++ `mk_*` functions call them; so do the ports, which keeps
// allocations identical.
unsafe extern "C-unwind" {
    fn lean_expr_mk_bvar(idx: *mut lean_object) -> *mut lean_object;
    fn lean_expr_mk_sort(l: *mut lean_object) -> *mut lean_object;
    fn lean_expr_mk_const(n: *mut lean_object, ls: *mut lean_object) -> *mut lean_object;
    fn lean_expr_mk_app(f: *mut lean_object, a: *mut lean_object) -> *mut lean_object;
    fn lean_expr_mk_lambda(
        n: *mut lean_object,
        t: *mut lean_object,
        b: *mut lean_object,
        bi: u8,
    ) -> *mut lean_object;
    fn lean_expr_mk_forall(
        n: *mut lean_object,
        t: *mut lean_object,
        b: *mut lean_object,
        bi: u8,
    ) -> *mut lean_object;
    fn lean_expr_mk_let(
        n: *mut lean_object,
        t: *mut lean_object,
        v: *mut lean_object,
        b: *mut lean_object,
        nondep: u8,
    ) -> *mut lean_object;
    fn lean_expr_mk_mdata(d: *mut lean_object, e: *mut lean_object) -> *mut lean_object;
    fn lean_expr_mk_proj(
        s: *mut lean_object,
        idx: *mut lean_object,
        e: *mut lean_object,
    ) -> *mut lean_object;
}

/// C++ `mk_bvar(nat const &)`.
pub fn mk_bvar(idx: &ObjRef) -> Expr {
    unsafe { Expr::from_owned(lean_expr_mk_bvar(idx.to_obj_arg())) }
}

/// C++ `mk_sort`.
pub fn mk_sort(l: &ObjRef) -> Expr {
    unsafe { Expr::from_owned(lean_expr_mk_sort(l.to_obj_arg())) }
}

/// C++ `mk_const`.
pub fn mk_const(n: &ObjRef, ls: &ObjRef) -> Expr {
    unsafe { Expr::from_owned(lean_expr_mk_const(n.to_obj_arg(), ls.to_obj_arg())) }
}

/// C++ `mk_app(expr const &, expr const &)`.
pub fn mk_app(f: &Expr, a: &Expr) -> Expr {
    unsafe { Expr::from_owned(lean_expr_mk_app(f.0.to_obj_arg(), a.0.to_obj_arg())) }
}

/// C++ `mk_binding`: a `forallE` for `ExprKind::Pi`, else a `lam`.
pub fn mk_binding(kind: ExprKind, n: &ObjRef, t: &Expr, b: &Expr, bi: u8) -> Expr {
    unsafe {
        let r = if kind == ExprKind::Pi {
            lean_expr_mk_forall(n.to_obj_arg(), t.0.to_obj_arg(), b.0.to_obj_arg(), bi)
        } else {
            lean_expr_mk_lambda(n.to_obj_arg(), t.0.to_obj_arg(), b.0.to_obj_arg(), bi)
        };
        Expr::from_owned(r)
    }
}

/// C++ `mk_let`.
pub fn mk_let(n: &ObjRef, t: &Expr, v: &Expr, b: &Expr, nondep: bool) -> Expr {
    unsafe {
        Expr::from_owned(lean_expr_mk_let(
            n.to_obj_arg(),
            t.0.to_obj_arg(),
            v.0.to_obj_arg(),
            b.0.to_obj_arg(),
            nondep as u8,
        ))
    }
}

/// C++ `mk_mdata`.
pub fn mk_mdata(d: &ObjRef, e: &Expr) -> Expr {
    unsafe { Expr::from_owned(lean_expr_mk_mdata(d.to_obj_arg(), e.0.to_obj_arg())) }
}

/// C++ `mk_proj`.
pub fn mk_proj(s: &ObjRef, idx: &ObjRef, e: &Expr) -> Expr {
    unsafe {
        Expr::from_owned(lean_expr_mk_proj(
            s.to_obj_arg(),
            idx.to_obj_arg(),
            e.0.to_obj_arg(),
        ))
    }
}

// Updates (C++ `update_*`, `src/kernel/expr.cpp`): rebuild only when a child changed.

pub fn update_mdata(e: &Expr, t: &Expr) -> Expr {
    if !e.mdata_expr().ptr_eq(t) {
        mk_mdata(e.mdata_data(), t)
    } else {
        e.clone()
    }
}

pub fn update_proj(e: &Expr, t: &Expr) -> Expr {
    if !e.proj_expr().ptr_eq(t) {
        mk_proj(e.proj_sname(), e.proj_idx(), t)
    } else {
        e.clone()
    }
}

pub fn update_app(e: &Expr, new_fn: &Expr, new_arg: &Expr) -> Expr {
    if !e.app_fn().ptr_eq(new_fn) || !e.app_arg().ptr_eq(new_arg) {
        mk_app(new_fn, new_arg)
    } else {
        e.clone()
    }
}

pub fn update_binding(e: &Expr, new_domain: &Expr, new_body: &Expr) -> Expr {
    if !e.binding_domain().ptr_eq(new_domain) || !e.binding_body().ptr_eq(new_body) {
        mk_binding(
            e.kind(),
            e.binding_name(),
            new_domain,
            new_body,
            e.binding_info(),
        )
    } else {
        e.clone()
    }
}

pub fn update_let(e: &Expr, new_type: &Expr, new_value: &Expr, new_body: &Expr) -> Expr {
    if !e.let_type().ptr_eq(new_type)
        || !e.let_value().ptr_eq(new_value)
        || !e.let_body().ptr_eq(new_body)
    {
        mk_let(e.let_name(), new_type, new_value, new_body, e.let_nondep())
    } else {
        e.clone()
    }
}

pub fn update_sort(e: &Expr, new_level: &Level) -> Expr {
    if !e.sort_level().ptr_eq(&new_level.0) {
        mk_sort(&new_level.0)
    } else {
        e.clone()
    }
}

pub fn update_const(e: &Expr, new_levels: &ObjRef) -> Expr {
    if !e.const_levels().ptr_eq(new_levels) {
        mk_const(e.const_name(), new_levels)
    } else {
        e.clone()
    }
}

/// C++ `get_app_fn`: the head of an application spine.
pub fn get_app_fn(e: &Expr) -> &Expr {
    let mut it = e;
    while it.kind() == ExprKind::App {
        it = it.app_fn();
    }
    it
}

/// C++ `get_app_num_args`.
pub fn get_app_num_args(e: &Expr) -> usize {
    let mut it = e;
    let mut n = 0;
    while it.kind() == ExprKind::App {
        it = it.app_fn();
        n += 1;
    }
    n
}

/// C++ `mk_rev_app(f, n, args)`: `f args[n-1] ... args[0]`.
pub fn mk_rev_app(f: &Expr, args: &[Expr]) -> Expr {
    let mut r = f.clone();
    for a in args.iter().rev() {
        r = mk_app(&r, a);
    }
    r
}

/// Universe level kinds, in `Lean.Level`'s constructor order (C++ `level_kind`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum LevelKind {
    Zero = 0,
    Succ,
    Max,
    IMax,
    Param,
    MVar,
}

/// A `Lean.Level` (C++ `level`).
#[repr(transparent)]
#[derive(Clone)]
pub struct Level(pub ObjRef);

impl Level {
    #[inline]
    pub unsafe fn borrow(o: &*mut lean_object) -> &Level {
        // SAFETY: `Level` is a transparent wrapper of `ObjRef`.
        unsafe { &*(ObjRef::borrow(o) as *const ObjRef as *const Level) }
    }

    /// Views a borrowed field holding a level.
    #[inline]
    pub fn of(o: &ObjRef) -> &Level {
        // SAFETY: `Level` is a transparent wrapper of `ObjRef`.
        unsafe { &*(o as *const ObjRef as *const Level) }
    }

    #[inline]
    pub fn raw(&self) -> *mut lean_object {
        self.0.raw()
    }

    #[inline]
    /// `Level.zero` is a boxed scalar; other levels are constructor objects.
    pub fn kind(&self) -> LevelKind {
        if self.0.is_scalar() {
            return LevelKind::Zero;
        }
        let t = self.0.tag();
        debug_assert!(t <= LevelKind::MVar as u8);
        // SAFETY: `Level` objects have tags 0..=5.
        unsafe { std::mem::transmute::<u8, LevelKind>(t) }
    }

    /// The cached `Level.Data` word of a level object (not `Level.zero`, a scalar whose data
    /// Lean computes on the fly; [`Level::hash`] and friends handle it).
    #[inline]
    fn object_data(&self) -> u64 {
        unsafe {
            let o = self.raw();
            lean_ctor_get_uint64(
                o,
                lean_ctor_num_objs(o) * size_of::<*mut lean_object>() as u32,
            )
        }
    }

    /// C++ `level::hash` (`Level.hashEx`).
    #[inline]
    pub fn hash(&self) -> u32 {
        if self.0.is_scalar() {
            return unsafe { lean_level_hash(self.raw()) };
        }
        self.object_data() as u32
    }

    /// C++ `get_depth` (`Level.depthEx`).
    #[inline]
    pub fn depth(&self) -> u32 {
        if self.0.is_scalar() {
            return unsafe { lean_level_depth(self.raw()) };
        }
        (self.object_data() >> 40) as u32
    }

    #[inline]
    pub fn has_mvar(&self) -> bool {
        if self.0.is_scalar() {
            return unsafe { lean_level_has_mvar(self.raw()) != 0 };
        }
        (self.object_data() >> 32) & 1 == 1
    }

    #[inline]
    pub fn has_param(&self) -> bool {
        if self.0.is_scalar() {
            return unsafe { lean_level_has_param(self.raw()) != 0 };
        }
        (self.object_data() >> 33) & 1 == 1
    }

    #[inline]
    pub fn ptr_eq(&self, other: &Level) -> bool {
        self.0.ptr_eq(&other.0)
    }

    #[inline]
    pub fn succ_of(&self) -> &Level {
        Level::of(self.0.field(0))
    }

    #[inline]
    pub fn lhs(&self) -> &Level {
        Level::of(self.0.field(0))
    }

    #[inline]
    pub fn rhs(&self) -> &Level {
        Level::of(self.0.field(1))
    }

    /// The name of a `param` or the id of an `mvar` (C++ `level_id`).
    #[inline]
    pub fn id(&self) -> &ObjRef {
        self.0.field(0)
    }
}

/// C++ `name == name` (`lean_name_eq`).
#[inline]
pub fn name_eq(a: &ObjRef, b: &ObjRef) -> bool {
    unsafe { lean_name_eq(a.raw(), b.raw()) != 0 }
}

/// C++ `nat == nat`.
#[inline]
pub fn nat_eq(a: &ObjRef, b: &ObjRef) -> bool {
    unsafe { lean_nat_dec_eq(a.raw(), b.raw()) != 0 }
}

/// The elements of a Lean `List`, borrowed.
pub fn list_iter(l: &ObjRef) -> impl Iterator<Item = &ObjRef> {
    let mut it = l;
    std::iter::from_fn(move || {
        if it.is_scalar() {
            None
        } else {
            let head = it.field(0);
            it = it.field(1);
            Some(head)
        }
    })
}

// Lean's exported `Level` accessors (`src/Lean/Level.lean`), for `Level.zero`, which is a
// boxed scalar without a stored data word.
unsafe extern "C-unwind" {
    fn lean_level_hash(l: *mut lean_object) -> u32;
    fn lean_level_depth(l: *mut lean_object) -> u32;
    fn lean_level_has_mvar(l: *mut lean_object) -> u8;
    fn lean_level_has_param(l: *mut lean_object) -> u8;
}
