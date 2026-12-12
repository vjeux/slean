//! Expressions over Lean objects (`kernel/expr.h`, `kernel/expr.cpp` of Lean v4.36.0).
//!
//! Constructors go through Lean's exported `lean_expr_mk_*` functions (so cached data and
//! hashes are Lean's), each consuming copies of its arguments like the C++ `to_obj_arg`.

use crate::nat::Nat;
use crate::obj::{Obj, list_is_nil, list_iter};
use slean_rt::lean::*;

unsafe extern "C-unwind" {
    fn lean_expr_mk_lit(l: *mut lean_object) -> *mut lean_object;
    fn lean_expr_mk_mdata(m: *mut lean_object, e: *mut lean_object) -> *mut lean_object;
    fn lean_expr_mk_proj(
        s: *mut lean_object,
        idx: *mut lean_object,
        e: *mut lean_object,
    ) -> *mut lean_object;
    fn lean_expr_mk_bvar(idx: *mut lean_object) -> *mut lean_object;
    fn lean_expr_mk_fvar(n: *mut lean_object) -> *mut lean_object;
    fn lean_expr_mk_const(n: *mut lean_object, ls: *mut lean_object) -> *mut lean_object;
    fn lean_expr_mk_app(f: *mut lean_object, a: *mut lean_object) -> *mut lean_object;
    fn lean_expr_mk_sort(l: *mut lean_object) -> *mut lean_object;
    fn lean_expr_mk_lambda(
        n: *mut lean_object,
        t: *mut lean_object,
        e: *mut lean_object,
        bi: u8,
    ) -> *mut lean_object;
    fn lean_expr_mk_forall(
        n: *mut lean_object,
        t: *mut lean_object,
        e: *mut lean_object,
        bi: u8,
    ) -> *mut lean_object;
    fn lean_expr_mk_let(
        n: *mut lean_object,
        t: *mut lean_object,
        v: *mut lean_object,
        b: *mut lean_object,
        nondep: u8,
    ) -> *mut lean_object;
    fn lean_lit_type(l: *mut lean_object) -> *mut lean_object;
    fn lean_expr_consume_type_annotations(e: *mut lean_object) -> *mut lean_object;
}

/// `expr_kind`, the constructor tags of `Expr`.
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

/// `binder_info`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum BinderInfo {
    Default = 0,
    Implicit,
    StrictImplicit,
    InstImplicit,
}

impl BinderInfo {
    pub fn from_u8(b: u8) -> BinderInfo {
        match b {
            1 => BinderInfo::Implicit,
            2 => BinderInfo::StrictImplicit,
            3 => BinderInfo::InstImplicit,
            _ => BinderInfo::Default,
        }
    }
    /// `is_explicit`.
    pub fn is_explicit(self) -> bool {
        self == BinderInfo::Default
    }
    /// `is_inst_implicit`.
    pub fn is_inst_implicit(self) -> bool {
        self == BinderInfo::InstImplicit
    }
}

/// The kind of `e`.
#[inline]
pub fn expr_kind(e: &Obj) -> ExprKind {
    match e.tag() {
        0 => ExprKind::BVar,
        1 => ExprKind::FVar,
        2 => ExprKind::MVar,
        3 => ExprKind::Sort,
        4 => ExprKind::Const,
        5 => ExprKind::App,
        6 => ExprKind::Lambda,
        7 => ExprKind::Pi,
        8 => ExprKind::Let,
        9 => ExprKind::Lit,
        10 => ExprKind::MData,
        11 => ExprKind::Proj,
        t => panic!("not an expression (constructor tag {t})"),
    }
}

/// `get_data`.
#[inline]
pub fn expr_data(e: &Obj) -> u64 {
    e.get_u64(e.num_objs() * 8)
}

/// `hash` (Lean's 32-bit structural hash, from the cached data).
#[inline]
pub fn expr_hash(e: &Obj) -> u32 {
    expr_data(e) as u32
}

/// `has_fvar`.
#[inline]
pub fn has_fvar(e: &Obj) -> bool {
    (expr_data(e) >> 40) & 1 == 1
}

/// `has_expr_mvar`.
#[inline]
pub fn has_expr_mvar(e: &Obj) -> bool {
    (expr_data(e) >> 41) & 1 == 1
}

/// `has_univ_mvar`.
#[inline]
pub fn has_univ_mvar(e: &Obj) -> bool {
    (expr_data(e) >> 42) & 1 == 1
}

/// `has_mvar`.
#[inline]
pub fn has_mvar(e: &Obj) -> bool {
    has_expr_mvar(e) || has_univ_mvar(e)
}

/// `has_univ_param`.
#[inline]
pub fn has_univ_param(e: &Obj) -> bool {
    (expr_data(e) >> 43) & 1 == 1
}

/// `get_loose_bvar_range`.
#[inline]
pub fn get_loose_bvar_range(e: &Obj) -> u32 {
    (expr_data(e) >> 44) as u32
}

/// `has_loose_bvars`.
#[inline]
pub fn has_loose_bvars(e: &Obj) -> bool {
    get_loose_bvar_range(e) > 0
}

macro_rules! is_kind {
    ($f:ident, $k:ident) => {
        #[inline]
        pub fn $f(e: &Obj) -> bool {
            expr_kind(e) == ExprKind::$k
        }
    };
}
is_kind!(is_bvar, BVar);
is_kind!(is_fvar, FVar);
is_kind!(is_mvar, MVar);
is_kind!(is_sort, Sort);
is_kind!(is_const, Const);
is_kind!(is_app, App);
is_kind!(is_lambda, Lambda);
is_kind!(is_pi, Pi);
is_kind!(is_let, Let);
is_kind!(is_lit, Lit);
is_kind!(is_mdata, MData);
is_kind!(is_proj, Proj);

/// `is_binding`.
#[inline]
pub fn is_binding(e: &Obj) -> bool {
    is_lambda(e) || is_pi(e)
}

// Accessors (borrowed fields, like the C++ `const &` accessors).
#[inline]
pub fn lit_value(e: &Obj) -> &Obj {
    e.field(0)
}
#[inline]
pub fn mdata_data(e: &Obj) -> &Obj {
    e.field(0)
}
#[inline]
pub fn mdata_expr(e: &Obj) -> &Obj {
    e.field(1)
}
#[inline]
pub fn proj_sname(e: &Obj) -> &Obj {
    e.field(0)
}
#[inline]
pub fn proj_idx(e: &Obj) -> &Obj {
    e.field(1)
}
#[inline]
pub fn proj_expr(e: &Obj) -> &Obj {
    e.field(2)
}
#[inline]
pub fn bvar_idx(e: &Obj) -> &Obj {
    e.field(0)
}
#[inline]
pub fn fvar_name(e: &Obj) -> &Obj {
    e.field(0)
}
#[inline]
pub fn mvar_name(e: &Obj) -> &Obj {
    e.field(0)
}
#[inline]
pub fn sort_level(e: &Obj) -> &Obj {
    e.field(0)
}
#[inline]
pub fn const_name(e: &Obj) -> &Obj {
    e.field(0)
}
#[inline]
pub fn const_levels(e: &Obj) -> &Obj {
    e.field(1)
}
#[inline]
pub fn app_fn(e: &Obj) -> &Obj {
    e.field(0)
}
#[inline]
pub fn app_arg(e: &Obj) -> &Obj {
    e.field(1)
}
#[inline]
pub fn binding_name(e: &Obj) -> &Obj {
    e.field(0)
}
#[inline]
pub fn binding_domain(e: &Obj) -> &Obj {
    e.field(1)
}
#[inline]
pub fn binding_body(e: &Obj) -> &Obj {
    e.field(2)
}
/// `binding_info`: the scalar after the three object fields and the data.
#[inline]
pub fn binding_info(e: &Obj) -> BinderInfo {
    BinderInfo::from_u8(e.get_u8(3 * 8 + 8))
}
#[inline]
pub fn let_name(e: &Obj) -> &Obj {
    e.field(0)
}
#[inline]
pub fn let_type(e: &Obj) -> &Obj {
    e.field(1)
}
#[inline]
pub fn let_value(e: &Obj) -> &Obj {
    e.field(2)
}
#[inline]
pub fn let_body(e: &Obj) -> &Obj {
    e.field(3)
}
/// `let_nondep`.
#[inline]
pub fn let_nondep(e: &Obj) -> bool {
    e.get_u8(4 * 8 + 8) != 0
}

/// `is_bvar(e, i)`.
pub fn is_bvar_idx(e: &Obj, i: u32) -> bool {
    is_bvar(e) && {
        let n = Nat::view(bvar_idx(e));
        n.is_small() && n.get_small_value() == i as usize
    }
}

/// `is_const(e, n)`.
pub fn is_const_named(e: &Obj, n: &Obj) -> bool {
    is_const(e) && crate::name::name_eq(const_name(e), n)
}

/// `is_eqp`.
#[inline]
pub fn is_eqp(a: &Obj, b: &Obj) -> bool {
    a.ptr_eq(b)
}

// Literals: `Literal.natVal n` (tag 0) and `Literal.strVal s` (tag 1).

/// `literal::kind() == Nat`.
pub fn literal_is_nat(l: &Obj) -> bool {
    l.tag() == 0
}
/// `literal::get_nat`.
pub fn lit_value_nat(l: &Obj) -> &Obj {
    l.field(0)
}
/// `literal::get_string`.
pub fn lit_value_string(l: &Obj) -> &Obj {
    l.field(0)
}
/// `literal::is_zero`.
pub fn literal_is_zero(l: &Obj) -> bool {
    literal_is_nat(l) && Nat::view(lit_value_nat(l)).is_zero()
}
/// `operator==` on literals.
pub fn literal_eq(a: &Obj, b: &Obj) -> bool {
    if a.tag() != b.tag() {
        return false;
    }
    if literal_is_nat(a) {
        Nat::eq(lit_value_nat(a), lit_value_nat(b))
    } else {
        unsafe { lean_string_eq(lit_value_string(a).raw(), lit_value_string(b).raw()) }
    }
}
/// `literal(nat)`.
pub fn mk_literal_nat(v: Obj) -> Obj {
    Obj::mk_cnstr(0, &[&v])
}
/// `is_nat_lit`.
pub fn is_nat_lit(e: &Obj) -> bool {
    is_lit(e) && literal_is_nat(lit_value(e))
}
/// `is_string_lit`.
pub fn is_string_lit(e: &Obj) -> bool {
    is_lit(e) && !literal_is_nat(lit_value(e))
}
/// `lit_type`.
pub fn lit_type(l: &Obj) -> Obj {
    unsafe { Obj::from_owned(lean_lit_type(l.to_obj_arg())) }
}

// Constructors.

pub fn mk_lit(l: &Obj) -> Obj {
    unsafe { Obj::from_owned(lean_expr_mk_lit(l.to_obj_arg())) }
}
pub fn mk_mdata(m: &Obj, e: &Obj) -> Obj {
    unsafe { Obj::from_owned(lean_expr_mk_mdata(m.to_obj_arg(), e.to_obj_arg())) }
}
pub fn mk_proj(s: &Obj, idx: &Obj, e: &Obj) -> Obj {
    unsafe {
        Obj::from_owned(lean_expr_mk_proj(
            s.to_obj_arg(),
            idx.to_obj_arg(),
            e.to_obj_arg(),
        ))
    }
}
pub fn mk_bvar(idx: &Obj) -> Obj {
    unsafe { Obj::from_owned(lean_expr_mk_bvar(idx.to_obj_arg())) }
}
pub fn mk_fvar(n: &Obj) -> Obj {
    unsafe { Obj::from_owned(lean_expr_mk_fvar(n.to_obj_arg())) }
}
pub fn mk_const(n: &Obj, ls: &Obj) -> Obj {
    unsafe { Obj::from_owned(lean_expr_mk_const(n.to_obj_arg(), ls.to_obj_arg())) }
}
pub fn mk_app(f: &Obj, a: &Obj) -> Obj {
    unsafe { Obj::from_owned(lean_expr_mk_app(f.to_obj_arg(), a.to_obj_arg())) }
}
pub fn mk_sort(l: &Obj) -> Obj {
    unsafe { Obj::from_owned(lean_expr_mk_sort(l.to_obj_arg())) }
}
pub fn mk_lambda(n: &Obj, t: &Obj, e: &Obj, bi: BinderInfo) -> Obj {
    unsafe {
        Obj::from_owned(lean_expr_mk_lambda(
            n.to_obj_arg(),
            t.to_obj_arg(),
            e.to_obj_arg(),
            bi as u8,
        ))
    }
}
pub fn mk_pi(n: &Obj, t: &Obj, e: &Obj, bi: BinderInfo) -> Obj {
    unsafe {
        Obj::from_owned(lean_expr_mk_forall(
            n.to_obj_arg(),
            t.to_obj_arg(),
            e.to_obj_arg(),
            bi as u8,
        ))
    }
}
pub fn mk_binding(k: ExprKind, n: &Obj, t: &Obj, e: &Obj, bi: BinderInfo) -> Obj {
    if k == ExprKind::Pi {
        mk_pi(n, t, e, bi)
    } else {
        mk_lambda(n, t, e, bi)
    }
}
pub fn mk_let(n: &Obj, t: &Obj, v: &Obj, b: &Obj, nondep: bool) -> Obj {
    unsafe {
        Obj::from_owned(lean_expr_mk_let(
            n.to_obj_arg(),
            t.to_obj_arg(),
            v.to_obj_arg(),
            b.to_obj_arg(),
            u8::from(nondep),
        ))
    }
}

/// `mk_app(f, num_args, args)`.
pub fn mk_app_n(f: &Obj, args: &[Obj]) -> Obj {
    let mut r = f.clone();
    for a in args {
        r = mk_app(&r, a);
    }
    r
}

/// `mk_rev_app(f, num_args, args)`.
pub fn mk_rev_app(f: &Obj, args: &[Obj]) -> Obj {
    let mut r = f.clone();
    for a in args.iter().rev() {
        r = mk_app(&r, a);
    }
    r
}

/// The C++ kernel's `buffer<expr>`: up to 16 elements inline, so collecting the arguments of an
/// application allocates nothing in the common case.
pub type Args = smallvec::SmallVec<[Obj; 16]>;

/// A buffer `get_app_args` and `get_app_rev_args` append to.
pub trait ArgBuf {
    fn push_arg(&mut self, a: Obj);
    fn args_mut(&mut self) -> &mut [Obj];
}

impl ArgBuf for Vec<Obj> {
    #[inline]
    fn push_arg(&mut self, a: Obj) {
        self.push(a);
    }
    #[inline]
    fn args_mut(&mut self) -> &mut [Obj] {
        self
    }
}

impl ArgBuf for Args {
    #[inline]
    fn push_arg(&mut self, a: Obj) {
        self.push(a);
    }
    #[inline]
    fn args_mut(&mut self) -> &mut [Obj] {
        self
    }
}

/// `get_app_args`: appends copies of the arguments, returns the head (borrowed).
pub fn get_app_args<'a>(e: &'a Obj, args: &mut impl ArgBuf) -> &'a Obj {
    let sz = args.args_mut().len();
    let mut it = e;
    while is_app(it) {
        args.push_arg(app_arg(it).clone());
        it = app_fn(it);
    }
    args.args_mut()[sz..].reverse();
    it
}

/// `get_app_rev_args`.
pub fn get_app_rev_args<'a>(e: &'a Obj, args: &mut impl ArgBuf) -> &'a Obj {
    let mut it = e;
    while is_app(it) {
        args.push_arg(app_arg(it).clone());
        it = app_fn(it);
    }
    it
}

/// `get_app_fn`.
pub fn get_app_fn(e: &Obj) -> &Obj {
    let mut it = e;
    while is_app(it) {
        it = app_fn(it);
    }
    it
}

/// `get_app_num_args`.
pub fn get_app_num_args(e: &Obj) -> usize {
    let mut it = e;
    let mut n = 0;
    while is_app(it) {
        it = app_fn(it);
        n += 1;
    }
    n
}

// Updates (return `e` itself, copied, when the children are pointer-equal).

pub fn update_mdata(e: &Obj, t: &Obj) -> Obj {
    if !is_eqp(mdata_expr(e), t) {
        mk_mdata(mdata_data(e), t)
    } else {
        e.clone()
    }
}
pub fn update_proj(e: &Obj, t: &Obj) -> Obj {
    if !is_eqp(proj_expr(e), t) {
        mk_proj(proj_sname(e), proj_idx(e), t)
    } else {
        e.clone()
    }
}
pub fn update_app(e: &Obj, new_fn: &Obj, new_arg: &Obj) -> Obj {
    if !is_eqp(app_fn(e), new_fn) || !is_eqp(app_arg(e), new_arg) {
        mk_app(new_fn, new_arg)
    } else {
        e.clone()
    }
}
pub fn update_binding(e: &Obj, new_domain: &Obj, new_body: &Obj) -> Obj {
    if !is_eqp(binding_domain(e), new_domain) || !is_eqp(binding_body(e), new_body) {
        mk_binding(
            expr_kind(e),
            binding_name(e),
            new_domain,
            new_body,
            binding_info(e),
        )
    } else {
        e.clone()
    }
}
pub fn update_binding_bi(e: &Obj, new_domain: &Obj, new_body: &Obj, bi: BinderInfo) -> Obj {
    if !is_eqp(binding_domain(e), new_domain)
        || !is_eqp(binding_body(e), new_body)
        || bi != binding_info(e)
    {
        mk_binding(expr_kind(e), binding_name(e), new_domain, new_body, bi)
    } else {
        e.clone()
    }
}
pub fn update_sort(e: &Obj, new_level: &Obj) -> Obj {
    if !is_eqp(sort_level(e), new_level) {
        mk_sort(new_level)
    } else {
        e.clone()
    }
}
pub fn update_const(e: &Obj, new_levels: &Obj) -> Obj {
    if !is_eqp(const_levels(e), new_levels) {
        mk_const(const_name(e), new_levels)
    } else {
        e.clone()
    }
}
pub fn update_let(e: &Obj, new_type: &Obj, new_value: &Obj, new_body: &Obj) -> Obj {
    if !is_eqp(let_type(e), new_type)
        || !is_eqp(let_value(e), new_value)
        || !is_eqp(let_body(e), new_body)
    {
        mk_let(let_name(e), new_type, new_value, new_body, let_nondep(e))
    } else {
        e.clone()
    }
}

/// `consume_type_annotations`.
pub fn consume_type_annotations(e: &Obj) -> Obj {
    unsafe { Obj::from_owned(lean_expr_consume_type_annotations(e.to_obj_arg())) }
}

/// The number of elements of a `levels` list (convenience).
pub fn levels_len(ls: &Obj) -> usize {
    list_iter(ls).count()
}

/// `is_nil(levels)`.
pub fn levels_is_nil(ls: &Obj) -> bool {
    list_is_nil(ls)
}

struct ExprGlobals {
    default_name: Obj,
    prop: Obj,
}
// SAFETY: persistent objects.
unsafe impl Send for ExprGlobals {}
unsafe impl Sync for ExprGlobals {}
static EXPR_GLOBALS: std::sync::OnceLock<ExprGlobals> = std::sync::OnceLock::new();

/// `initialize_expr`.
pub fn initialize_expr() {
    EXPR_GLOBALS.get_or_init(|| {
        let default_name = crate::name::mk_name(&["a"]);
        default_name.mark_persistent();
        let prop = mk_sort(crate::level::mk_level_zero());
        prop.mark_persistent();
        ExprGlobals { default_name, prop }
    });
}

fn expr_globals() -> &'static ExprGlobals {
    initialize_expr();
    EXPR_GLOBALS.get().expect("initialized")
}

/// `mk_Prop` (a copy of the persistent `Sort 0`).
pub fn mk_prop() -> Obj {
    expr_globals().prop.clone()
}

/// `mk_arrow(t, e)`.
pub fn mk_arrow(t: &Obj, e: &Obj) -> Obj {
    mk_pi(&expr_globals().default_name, t, e, BinderInfo::Default)
}
