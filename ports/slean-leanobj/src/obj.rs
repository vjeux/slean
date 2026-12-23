//! Typed views of Lean objects for the C++ replacements, mirroring Lean's C++ `object_ref`,
//! `expr`, `level` and `name` (`src/runtime/object_ref.h`, `src/kernel/expr.h`,
//! `src/kernel/level.h`, `src/util/name.h`), on lean-obj's safe API (spec 003 DEC-4).
//!
//! Reference counts are observable: `is_shared`/`is_likely_unshared` decide what Lean's C++
//! caches, and so how many objects it allocates, which `maxHeartbeats` counts. Ports keep the
//! C++ code's reference operations: an [`ObjRef`] value is a C++ value (`expr`), `&ObjRef` a
//! C++ `expr const &` (no count change), `clone()` a C++ copy.

use lean_obj::{Nat, Value};

/// An owned reference to a Lean object (C++ `object_ref`): `clone` increments the reference
/// count, `drop` decrements it.
pub type ObjRef = lean_obj::Obj;

/// A `Lean.Expr` (C++ `expr`).
pub type Expr = lean_types::lean::expr::Expr;

/// A `Lean.Level` (C++ `level`).
pub type Level = lean_types::lean::level::Level;

/// C++ `object_ref`'s queries on an object.
pub trait ObjRefExt {
    /// Field `i` of a constructor object, borrowed (C++ `cnstr_get_ref`).
    fn field(&self, i: u32) -> &ObjRef;
    /// The constructor tag.
    fn ctor_tag(&self) -> u8;
    /// `!lean_is_exclusive`.
    fn is_shared(&self) -> bool;
}

impl ObjRefExt for ObjRef {
    #[inline(always)]
    fn field(&self, i: u32) -> &ObjRef {
        match self.ctor() {
            Some(c) => c.field(i as usize),
            None => not_a_ctor(),
        }
    }
    #[inline(always)]
    fn ctor_tag(&self) -> u8 {
        match self.tag() {
            Some(t) => t,
            None => not_a_ctor(),
        }
    }
    #[inline]
    fn is_shared(&self) -> bool {
        !self.is_exclusive()
    }
}

/// The accessors' panic on a scalar or runtime object, out of line so the reads inline.
#[cold]
#[inline(never)]
fn not_a_ctor() -> ! {
    panic!("a constructor object expected")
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

const EXPR_KINDS: [ExprKind; 12] = [
    ExprKind::BVar,
    ExprKind::FVar,
    ExprKind::MVar,
    ExprKind::Sort,
    ExprKind::Const,
    ExprKind::App,
    ExprKind::Lambda,
    ExprKind::Pi,
    ExprKind::Let,
    ExprKind::Lit,
    ExprKind::MData,
    ExprKind::Proj,
];

/// C++ `expr`'s accessors (fields borrowed from the expression).
pub trait ExprExt {
    fn kind(&self) -> ExprKind;
    /// The cached `Expr.Data` word (C++ `get_data`).
    fn data(&self) -> u64;
    fn hash(&self) -> u32 {
        self.data() as u32
    }
    fn has_fvar(&self) -> bool {
        (self.data() >> 40) & 1 == 1
    }
    fn has_expr_mvar(&self) -> bool {
        (self.data() >> 41) & 1 == 1
    }
    fn has_univ_mvar(&self) -> bool {
        (self.data() >> 42) & 1 == 1
    }
    fn has_univ_param(&self) -> bool {
        (self.data() >> 43) & 1 == 1
    }
    fn has_mvar(&self) -> bool {
        self.has_expr_mvar() || self.has_univ_mvar()
    }
    /// C++ `get_loose_bvar_range` (`Expr.looseBVarRange`).
    fn loose_bvar_range(&self) -> u32 {
        (self.data() >> 44) as u32
    }
    fn has_loose_bvars(&self) -> bool {
        self.loose_bvar_range() > 0
    }
    fn is_shared(&self) -> bool;
    fn is_likely_unshared(&self) -> bool;
    fn obj_field(&self, i: u32) -> &ObjRef;
    fn expr_field(&self, i: u32) -> &Expr {
        Expr::cast_ref(self.obj_field(i))
    }
    /// The de Bruijn index (a `Nat`) of a `bvar`.
    fn bvar_idx(&self) -> &ObjRef {
        debug_assert_eq!(self.kind(), ExprKind::BVar);
        self.obj_field(0)
    }
    fn fvar_name(&self) -> &ObjRef {
        self.obj_field(0)
    }
    fn mvar_name(&self) -> &ObjRef {
        self.obj_field(0)
    }
    fn sort_level(&self) -> &ObjRef {
        self.obj_field(0)
    }
    fn const_name(&self) -> &ObjRef {
        self.obj_field(0)
    }
    fn const_levels(&self) -> &ObjRef {
        self.obj_field(1)
    }
    fn app_fn(&self) -> &Expr {
        debug_assert_eq!(self.kind(), ExprKind::App);
        self.expr_field(0)
    }
    fn app_arg(&self) -> &Expr {
        debug_assert_eq!(self.kind(), ExprKind::App);
        self.expr_field(1)
    }
    fn binding_name(&self) -> &ObjRef {
        self.obj_field(0)
    }
    fn binding_domain(&self) -> &Expr {
        self.expr_field(1)
    }
    fn binding_body(&self) -> &Expr {
        self.expr_field(2)
    }
    /// The binder info byte of a `lam`/`forallE`, stored after the data word.
    fn binding_info(&self) -> u8;
    fn let_name(&self) -> &ObjRef {
        self.obj_field(0)
    }
    fn let_type(&self) -> &Expr {
        self.expr_field(1)
    }
    fn let_value(&self) -> &Expr {
        self.expr_field(2)
    }
    fn let_body(&self) -> &Expr {
        self.expr_field(3)
    }
    /// The `nondep` flag of a `letE`, stored after the data word.
    fn let_nondep(&self) -> bool;
    fn lit_value(&self) -> &ObjRef {
        self.obj_field(0)
    }
    fn mdata_data(&self) -> &ObjRef {
        self.obj_field(0)
    }
    fn mdata_expr(&self) -> &Expr {
        self.expr_field(1)
    }
    fn proj_sname(&self) -> &ObjRef {
        self.obj_field(0)
    }
    fn proj_idx(&self) -> &ObjRef {
        self.obj_field(1)
    }
    fn proj_expr(&self) -> &Expr {
        self.expr_field(2)
    }
}

impl ExprExt for Expr {
    #[inline(always)]
    fn kind(&self) -> ExprKind {
        EXPR_KINDS[self.obj().ctor_tag() as usize]
    }
    #[inline(always)]
    fn data(&self) -> u64 {
        match self.obj().ctor() {
            Some(c) => c.u64(0),
            None => not_a_ctor(),
        }
    }
    #[inline]
    fn is_shared(&self) -> bool {
        self.obj().is_shared()
    }
    #[inline]
    fn is_likely_unshared(&self) -> bool {
        self.obj().is_likely_unshared()
    }
    #[inline(always)]
    fn obj_field(&self, i: u32) -> &ObjRef {
        self.obj().field(i)
    }
    #[inline]
    fn binding_info(&self) -> u8 {
        self.obj().ctor().expect("a binder").u8(8)
    }
    #[inline]
    fn let_nondep(&self) -> bool {
        self.obj().ctor().expect("a let").u8(8) != 0
    }
}

/// One expression node read once: its kind, cached `Expr.Data` word and object fields. Each
/// [`ExprExt`] accessor checks the constructor's shape again (spec 003 DEC-4's checked reads);
/// the traversals read a node through one view instead, so its fields cost one length test.
#[derive(Clone, Copy)]
pub struct ExprNode<'a> {
    pub kind: ExprKind,
    /// The cached `Expr.Data` word (C++ `get_data`).
    pub data: u64,
    /// The object fields, in `Lean.Expr`'s constructor order.
    pub fields: &'a [ObjRef],
}

impl<'a> ExprNode<'a> {
    #[inline(always)]
    pub fn of(e: &'a Expr) -> ExprNode<'a> {
        let Some(c) = e.obj().ctor() else {
            not_a_ctor()
        };
        ExprNode {
            kind: EXPR_KINDS[c.tag() as usize],
            data: c.u64(0),
            fields: c.fields(),
        }
    }
    /// Field `i` as an expression.
    #[inline(always)]
    pub fn expr(&self, i: usize) -> &'a Expr {
        Expr::cast_ref(&self.fields[i])
    }
    /// C++ `get_loose_bvar_range`.
    #[inline]
    pub fn loose_bvar_range(&self) -> u32 {
        (self.data >> 44) as u32
    }
    #[inline]
    pub fn has_fvar(&self) -> bool {
        (self.data >> 40) & 1 == 1
    }
    /// `has_expr_mvar || has_univ_mvar`.
    #[inline]
    pub fn has_mvar(&self) -> bool {
        (self.data >> 41) & 3 != 0
    }
}

// Direct pure-Rust constructors (`lean_types::computed::expr_*`): identical layout, data word, and
// allocations to Lean's `@[export lean_expr_mk_*]` without an `extern "C"` crossing.

/// C++ `mk_bvar(nat const &)`.
#[inline]
pub fn mk_bvar(idx: &ObjRef) -> Expr {
    lean_types::computed::expr_bvar(Nat::from_obj(idx.clone()))
}

/// C++ `mk_sort`.
#[inline]
pub fn mk_sort(l: &ObjRef) -> Expr {
    lean_types::computed::expr_sort(Level::from_obj(l.clone()))
}

/// C++ `mk_const`.
#[inline]
pub fn mk_const(n: &ObjRef, ls: &ObjRef) -> Expr {
    lean_types::computed::expr_const(
        lean_types::init::prelude::Name::from_obj(n.clone()),
        lean_types::List::from_obj(ls.clone()),
    )
}

/// C++ `mk_app(expr const &, expr const &)`.
#[inline]
pub fn mk_app(f: &Expr, a: &Expr) -> Expr {
    lean_types::computed::expr_app(f.clone(), a.clone())
}

/// Owned-move `Expr.app` (avoids cloning + dropping freshly built children).
#[inline]
pub fn mk_app_owned(f: Expr, a: Expr) -> Expr {
    lean_types::computed::expr_app(f, a)
}

/// C++ `mk_binding`: a `forallE` for `ExprKind::Pi`, else a `lam`.
#[inline]
pub fn mk_binding(kind: ExprKind, n: &ObjRef, t: &Expr, b: &Expr, bi: u8) -> Expr {
    mk_binding_owned(kind, n, t.clone(), b.clone(), bi)
}

/// Owned-move `Expr.lam` / `Expr.forallE`.
#[inline]
pub fn mk_binding_owned(kind: ExprKind, n: &ObjRef, t: Expr, b: Expr, bi: u8) -> Expr {
    let name = lean_types::init::prelude::Name::from_obj(n.clone());
    let bi = lean_types::lean::expr::BinderInfo::from_repr(bi);
    if kind == ExprKind::Pi {
        lean_types::computed::expr_forall_e(name, t, b, bi)
    } else {
        lean_types::computed::expr_lam(name, t, b, bi)
    }
}

/// C++ `mk_let`.
#[inline]
pub fn mk_let(n: &ObjRef, t: &Expr, v: &Expr, b: &Expr, nondep: bool) -> Expr {
    mk_let_owned(n, t.clone(), v.clone(), b.clone(), nondep)
}

/// Owned-move `Expr.letE`.
#[inline]
pub fn mk_let_owned(n: &ObjRef, t: Expr, v: Expr, b: Expr, nondep: bool) -> Expr {
    lean_types::computed::expr_let_e(
        lean_types::init::prelude::Name::from_obj(n.clone()),
        t,
        v,
        b,
        nondep,
    )
}

/// C++ `mk_mdata`.
#[inline]
pub fn mk_mdata(d: &ObjRef, e: &Expr) -> Expr {
    mk_mdata_owned(d, e.clone())
}

/// Owned-move `Expr.mdata`.
#[inline]
pub fn mk_mdata_owned(d: &ObjRef, e: Expr) -> Expr {
    lean_types::computed::expr_mdata(
        lean_types::lean::data::kv_map::KVMap::from_obj(d.clone()),
        e,
    )
}

/// C++ `mk_proj`.
#[inline]
pub fn mk_proj(s: &ObjRef, idx: &ObjRef, e: &Expr) -> Expr {
    mk_proj_owned(s, idx, e.clone())
}

/// Owned-move `Expr.proj`.
#[inline]
pub fn mk_proj_owned(s: &ObjRef, idx: &ObjRef, e: Expr) -> Expr {
    lean_types::computed::expr_proj(
        lean_types::init::prelude::Name::from_obj(s.clone()),
        Nat::from_obj(idx.clone()),
        e,
    )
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

/// C++ `update_mdata`, `update_proj`, `update_app`, `update_binding` and `update_let` on the node
/// `n` of `e` ([`ExprNode::of`]): `e` rebuilt with the new children `cs` (in field order, after
/// the name and index fields), or `e` itself when every child is the same object.
pub fn update_node(e: &Expr, n: &ExprNode<'_>, cs: &[Expr]) -> Expr {
    match (n.kind, n.fields, cs) {
        (ExprKind::MData, [d, x], [t]) => {
            if !Expr::cast_ref(x).ptr_eq(t) {
                mk_mdata(d, t)
            } else {
                e.clone()
            }
        }
        (ExprKind::Proj, [s, i, x], [t]) => {
            if !Expr::cast_ref(x).ptr_eq(t) {
                mk_proj(s, i, t)
            } else {
                e.clone()
            }
        }
        (ExprKind::App, [f, a], [new_f, new_a]) => {
            if !Expr::cast_ref(f).ptr_eq(new_f) || !Expr::cast_ref(a).ptr_eq(new_a) {
                mk_app(new_f, new_a)
            } else {
                e.clone()
            }
        }
        (ExprKind::Lambda | ExprKind::Pi, [name, d, b], [new_d, new_b]) => {
            if !Expr::cast_ref(d).ptr_eq(new_d) || !Expr::cast_ref(b).ptr_eq(new_b) {
                mk_binding(n.kind, name, new_d, new_b, e.binding_info())
            } else {
                e.clone()
            }
        }
        (ExprKind::Let, [name, t, v, b], [new_t, new_v, new_b]) => {
            if !Expr::cast_ref(t).ptr_eq(new_t)
                || !Expr::cast_ref(v).ptr_eq(new_v)
                || !Expr::cast_ref(b).ptr_eq(new_b)
            {
                mk_let(name, new_t, new_v, new_b, e.let_nondep())
            } else {
                e.clone()
            }
        }
        _ => unreachable!("update_node: {:?} with {} new children", n.kind, cs.len()),
    }
}

pub fn update_sort(e: &Expr, new_level: &Level) -> Expr {
    if !e.sort_level().ptr_eq(new_level.obj()) {
        mk_sort(new_level.obj())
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

const LEVEL_KINDS: [LevelKind; 6] = [
    LevelKind::Zero,
    LevelKind::Succ,
    LevelKind::Max,
    LevelKind::IMax,
    LevelKind::Param,
    LevelKind::MVar,
];

// Lean's exported `Level` accessors (`src/Lean/Level.lean`), for `Level.zero`, which is a
// boxed scalar without a stored data word.
lean_obj::import! {
    fn lean_level_hash(l: Level) -> u32 = "lean_level_hash";
    fn lean_level_depth(l: Level) -> u32 = "lean_level_depth";
    fn lean_level_has_mvar(l: Level) -> bool = "lean_level_has_mvar";
    fn lean_level_has_param(l: Level) -> bool = "lean_level_has_param";
}

/// C++ `level`'s accessors.
pub trait LevelExt {
    /// Views a borrowed field holding a level.
    fn of(o: &ObjRef) -> &Level {
        Level::cast_ref(o)
    }
    /// `Level.zero` is a boxed scalar; other levels are constructor objects.
    fn kind(&self) -> LevelKind;
    /// C++ `level::hash` (`Level.hashEx`).
    fn hash(&self) -> u32;
    /// C++ `get_depth` (`Level.depthEx`).
    fn depth(&self) -> u32;
    fn has_mvar(&self) -> bool;
    fn has_param(&self) -> bool;
    fn succ_of(&self) -> &Level;
    fn lhs(&self) -> &Level;
    fn rhs(&self) -> &Level;
    /// The name of a `param` or the id of an `mvar` (C++ `level_id`).
    fn id(&self) -> &ObjRef;
}

/// The cached `Level.Data` word of a level object (not `Level.zero`, a scalar whose data Lean
/// computes on the fly).
#[inline]
fn level_object_data(l: &Level) -> u64 {
    l.obj().ctor().expect("a level object").u64(0)
}

/// `Level.zero`'s hash, depth and flags: the only scalar level, whose `Level.data` Lean computes
/// on every call (an export call chain per read, about 3% of big_omega's instructions); read once
/// through Lean's own functions.
fn zero_data() -> (u32, u32, bool, bool) {
    static ZERO: slean_base::sync::OnceLock<(u32, u32, bool, bool)> =
        slean_base::sync::OnceLock::new();
    *ZERO.get_or_init(|| {
        let zero = ObjRef::boxed(0);
        let z = Level::cast_ref(&zero);
        (
            lean_level_hash(z.clone()),
            lean_level_depth(z.clone()),
            lean_level_has_mvar(z.clone()),
            lean_level_has_param(z.clone()),
        )
    })
}

impl LevelExt for Level {
    #[inline]
    fn kind(&self) -> LevelKind {
        if self.obj().is_scalar() {
            return LevelKind::Zero;
        }
        LEVEL_KINDS[self.obj().ctor_tag() as usize]
    }
    #[inline]
    fn hash(&self) -> u32 {
        if self.obj().is_scalar() {
            return zero_data().0;
        }
        level_object_data(self) as u32
    }
    #[inline]
    fn depth(&self) -> u32 {
        if self.obj().is_scalar() {
            return zero_data().1;
        }
        (level_object_data(self) >> 40) as u32
    }
    #[inline]
    fn has_mvar(&self) -> bool {
        if self.obj().is_scalar() {
            return zero_data().2;
        }
        (level_object_data(self) >> 32) & 1 == 1
    }
    #[inline]
    fn has_param(&self) -> bool {
        if self.obj().is_scalar() {
            return zero_data().3;
        }
        (level_object_data(self) >> 33) & 1 == 1
    }
    #[inline]
    fn succ_of(&self) -> &Level {
        Level::cast_ref(self.obj().field(0))
    }
    #[inline]
    fn lhs(&self) -> &Level {
        Level::cast_ref(self.obj().field(0))
    }
    #[inline]
    fn rhs(&self) -> &Level {
        Level::cast_ref(self.obj().field(1))
    }
    #[inline]
    fn id(&self) -> &ObjRef {
        self.obj().field(0)
    }
}

/// C++ `name == name`: the runtime's `lean_name_eq` (pointer, then hash, then components).
#[inline]
pub fn name_eq(a: &ObjRef, b: &ObjRef) -> bool {
    lean_name_eq(a, b)
}

lean_obj::import! {
    fn lean_name_eq(a: &ObjRef, b: &ObjRef) -> bool = "lean_name_eq";
}

/// C++ `nat == nat`.
#[inline]
pub fn nat_eq(a: &ObjRef, b: &ObjRef) -> bool {
    Nat::cast_ref(a) == Nat::cast_ref(b)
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
