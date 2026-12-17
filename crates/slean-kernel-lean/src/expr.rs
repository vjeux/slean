//! Expressions over Lean objects (`kernel/expr.h`, `kernel/expr.cpp` of Lean v4.36.0).
//!
//! Constructors are lean-types' (`Expr::app` and the rest compute the cached data and hashes as
//! Lean does), each consuming copies of its arguments like the C++ `to_obj_arg`.

use crate::obj::Obj;
use crate::obj::ObjExt as _;
use lean_obj::Value as _;
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprApi as _, Literal};
use lean_types::lean::level::Level;

lean_obj::import! {
    fn lean_lit_type(l: Obj) -> Obj = "lean_lit_type";
    fn lean_expr_consume_type_annotations(e: Obj) -> Obj = "lean_expr_consume_type_annotations";
}

fn expr(e: &Obj) -> Expr {
    Expr::cast_ref(e).clone()
}

fn name(n: &Obj) -> Name {
    Name::cast_ref(n).clone()
}

fn binder_info(bi: BinderInfo) -> lean_types::lean::expr::BinderInfo {
    lean_types::lean::expr::BinderInfo::from_repr(bi as u8)
}

/// `expr_kind`, the constructor tags of `Expr`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub(crate) enum ExprKind {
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
pub(crate) enum BinderInfo {
    Default = 0,
    Implicit,
    StrictImplicit,
    InstImplicit,
}

impl BinderInfo {
    pub(crate) fn from_u8(b: u8) -> BinderInfo {
        match b {
            1 => BinderInfo::Implicit,
            2 => BinderInfo::StrictImplicit,
            3 => BinderInfo::InstImplicit,
            _ => BinderInfo::Default,
        }
    }
}

/// The kind of `e`.
#[inline]
pub(crate) fn expr_kind(e: &Obj) -> ExprKind {
    match e.obj_tag() {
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
pub(crate) fn expr_data(e: &Obj) -> u64 {
    e.get_u64(e.num_objs() * 8)
}

/// `has_fvar`.
#[inline]
pub(crate) fn has_fvar(e: &Obj) -> bool {
    (expr_data(e) >> 40) & 1 == 1
}

/// `has_expr_mvar`.
#[inline]
pub(crate) fn has_expr_mvar(e: &Obj) -> bool {
    (expr_data(e) >> 41) & 1 == 1
}

/// `has_univ_mvar`.
#[inline]
pub(crate) fn has_univ_mvar(e: &Obj) -> bool {
    (expr_data(e) >> 42) & 1 == 1
}

/// `has_mvar`.
#[inline]
pub(crate) fn has_mvar(e: &Obj) -> bool {
    has_expr_mvar(e) || has_univ_mvar(e)
}

macro_rules! is_kind {
    ($f:ident, $k:ident) => {
        #[inline]
        pub(crate) fn $f(e: &Obj) -> bool {
            expr_kind(e) == ExprKind::$k
        }
    };
}
is_kind!(is_fvar, FVar);
is_kind!(is_app, App);
// Accessors (borrowed fields, like the C++ `const &` accessors).
#[inline]
pub(crate) fn lit_value(e: &Obj) -> &Obj {
    e.field(0)
}
#[inline]
pub(crate) fn mdata_data(e: &Obj) -> &Obj {
    e.field(0)
}
#[inline]
pub(crate) fn mdata_expr(e: &Obj) -> &Obj {
    e.field(1)
}
#[inline]
pub(crate) fn proj_sname(e: &Obj) -> &Obj {
    e.field(0)
}
#[inline]
pub(crate) fn proj_idx(e: &Obj) -> &Obj {
    e.field(1)
}
#[inline]
pub(crate) fn proj_expr(e: &Obj) -> &Obj {
    e.field(2)
}
#[inline]
pub(crate) fn bvar_idx(e: &Obj) -> &Obj {
    e.field(0)
}
#[inline]
pub(crate) fn fvar_name(e: &Obj) -> &Obj {
    e.field(0)
}
#[inline]
pub(crate) fn mvar_name(e: &Obj) -> &Obj {
    e.field(0)
}
#[inline]
pub(crate) fn sort_level(e: &Obj) -> &Obj {
    e.field(0)
}
#[inline]
pub(crate) fn const_name(e: &Obj) -> &Obj {
    e.field(0)
}
#[inline]
pub(crate) fn const_levels(e: &Obj) -> &Obj {
    e.field(1)
}
#[inline]
pub(crate) fn app_fn(e: &Obj) -> &Obj {
    e.field(0)
}
#[inline]
pub(crate) fn app_arg(e: &Obj) -> &Obj {
    e.field(1)
}
#[inline]
pub(crate) fn binding_name(e: &Obj) -> &Obj {
    e.field(0)
}
#[inline]
pub(crate) fn binding_domain(e: &Obj) -> &Obj {
    e.field(1)
}
#[inline]
pub(crate) fn binding_body(e: &Obj) -> &Obj {
    e.field(2)
}
/// `binding_info`: the scalar after the three object fields and the data.
#[inline]
pub(crate) fn binding_info(e: &Obj) -> BinderInfo {
    BinderInfo::from_u8(e.get_u8(3 * 8 + 8))
}
#[inline]
pub(crate) fn let_name(e: &Obj) -> &Obj {
    e.field(0)
}
#[inline]
pub(crate) fn let_type(e: &Obj) -> &Obj {
    e.field(1)
}
#[inline]
pub(crate) fn let_value(e: &Obj) -> &Obj {
    e.field(2)
}
#[inline]
pub(crate) fn let_body(e: &Obj) -> &Obj {
    e.field(3)
}
/// `let_nondep`.
#[inline]
pub(crate) fn let_nondep(e: &Obj) -> bool {
    e.get_u8(4 * 8 + 8) != 0
}

// Literals: `Literal.natVal n` (tag 0) and `Literal.strVal s` (tag 1).

/// `literal::kind() == Nat`.
pub(crate) fn literal_is_nat(l: &Obj) -> bool {
    l.obj_tag() == 0
}
/// `literal::get_nat`.
pub(crate) fn lit_value_nat(l: &Obj) -> &Obj {
    l.field(0)
}
/// `literal::get_string`.
pub(crate) fn lit_value_string(l: &Obj) -> &Obj {
    l.field(0)
}
/// `literal(nat)`.
pub(crate) fn mk_literal_nat(v: Obj) -> Obj {
    Obj::mk_cnstr(0, &[&v])
}
// Constructors.

pub(crate) fn mk_lit(l: &Obj) -> Obj {
    Expr::lit(Literal::cast_ref(l).clone()).into_obj()
}
pub(crate) fn mk_mdata(m: &Obj, e: &Obj) -> Obj {
    Expr::mdata(
        lean_types::lean::data::kv_map::KVMap::cast_ref(m).clone(),
        expr(e),
    )
    .into_obj()
}
pub(crate) fn mk_proj(s: &Obj, idx: &Obj, e: &Obj) -> Obj {
    Expr::proj(name(s), lean_obj::Nat::cast_ref(idx).clone(), expr(e)).into_obj()
}
pub(crate) fn mk_bvar(idx: &Obj) -> Obj {
    Expr::bvar(lean_obj::Nat::cast_ref(idx).clone()).into_obj()
}
pub(crate) fn mk_fvar(n: &Obj) -> Obj {
    Expr::fvar(lean_types::lean::expr::FVarId::cast_ref(n).clone()).into_obj()
}
pub(crate) fn mk_const(n: &Obj, ls: &Obj) -> Obj {
    Expr::r#const(name(n), List::<Level>::cast_ref(ls).clone()).into_obj()
}
pub(crate) fn mk_app(f: &Obj, a: &Obj) -> Obj {
    Expr::app(expr(f), expr(a)).into_obj()
}
pub(crate) fn mk_sort(l: &Obj) -> Obj {
    Expr::sort(Level::cast_ref(l).clone()).into_obj()
}
pub(crate) fn mk_lambda(n: &Obj, t: &Obj, e: &Obj, bi: BinderInfo) -> Obj {
    Expr::lam(name(n), expr(t), expr(e), binder_info(bi)).into_obj()
}
pub(crate) fn mk_pi(n: &Obj, t: &Obj, e: &Obj, bi: BinderInfo) -> Obj {
    Expr::forall_e(name(n), expr(t), expr(e), binder_info(bi)).into_obj()
}
pub(crate) fn mk_let(n: &Obj, t: &Obj, v: &Obj, b: &Obj, nondep: bool) -> Obj {
    Expr::let_e(name(n), expr(t), expr(v), expr(b), nondep).into_obj()
}

/// `mk_app(f, num_args, args)`.
pub(crate) fn mk_app_n(f: &Obj, args: &[Obj]) -> Obj {
    let mut r = f.clone();
    for a in args {
        r = mk_app(&r, a);
    }
    r
}

/// `get_app_fn`.
pub(crate) fn get_app_fn(e: &Obj) -> &Obj {
    let mut it = e;
    while is_app(it) {
        it = app_fn(it);
    }
    it
}

// Updates (return `e` itself, copied, when the children are pointer-equal).
// `initialize_expr`'s persistent objects (C++ builds them at initialization, outside any
// heartbeat budget; `LeanLazy` builds them on first use under a heartbeat save/restore).
static DEFAULT_NAME: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| crate::name::mk_name(&["a"]));
static PROP: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| mk_sort(crate::level::mk_level_zero()));

/// `initialize_expr`.
pub(crate) fn initialize_expr() {
    DEFAULT_NAME.get();
    PROP.get();
}
