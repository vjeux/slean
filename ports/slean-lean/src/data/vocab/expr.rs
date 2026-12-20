//! Lean/Expr.lean, part 1: binder infos, the cached data, the constructors (their computed
//! `data` through the compiled constructors), the predicates, the panicking and optional
//! accessors (a mismatch panics as the original does), and the application spine helpers.

use super::closed;
use lean_obj::{LArray, LString, Nat, Value};
use lean_types::expr_data::ExprDataApi;
use lean_types::init::prelude::{Name, NameApi};
use lean_types::lean::data::kv_map::KVMap;
use lean_types::lean::expr::{
    BinderInfo, Expr, ExprApi, ExprView, FVarId, Literal, LiteralApi, LiteralView, MVarId,
};
use lean_types::lean::level::{Level, LevelView};
use lean_types::prelude::*;
use lean_types::{List, Prod, ProdApi};

type LOption<T> = lean_types::Option<T>;

fn nat(n: u64) -> Nat {
    Nat::from_u64(n)
}
fn none<T: Value>() -> LOption<T> {
    LOption::from_option(None)
}
fn some<T: Value>(x: T) -> LOption<T> {
    LOption::from_option(Some(x))
}
/// The `Inhabited Expr` instance (a one-field class is its field: ``Expr.const `_inhabitedExprDummy
/// []``), the value a panicking `Expr` function returns.
fn inhabited_expr() -> lean_types::init::prelude::Inhabited<Expr> {
    lean_types::init::prelude::Inhabited::from_obj(
        super::expr_consts::inst_inhabited_expr().into_obj(),
    )
}
/// Lean's `panic! msg` in the `Lean.Expr` declaration `decl` at `line:col`: the message, then the
/// default expression.
pub(crate) fn expr_panic(decl: &str, line: usize, col: usize, msg: &str) -> Expr {
    let m = slean_init::system::init::util::mk_panic_message_with_decl(
        &LString::new("Lean.Expr"),
        &LString::new(decl),
        Nat::small(line),
        Nat::small(col),
        &LString::new(msg),
    );
    lean_types::externs::init::prelude::panic_core(&inhabited_expr(), m)
}
/// `args[i]!` past the end of an array of expressions (`lean_array_get_panic`): the runtime's
/// message, then the default expression.
pub(crate) fn expr_out_of_bounds() -> Expr {
    lean_types::externs::init::prelude::panic_core(
        &inhabited_expr(),
        LString::new("Error: index out of bounds"),
    )
}

// ----- BinderInfo -----

/// `BinderInfo.hash`.
#[lean_obj::lean_export("Lean.BinderInfo.hash", boxed, repr(x0 = u8))]
pub fn binder_info_hash(bi: BinderInfo) -> u64 {
    match bi {
        BinderInfo::Default => 947,
        BinderInfo::Implicit => 1019,
        BinderInfo::StrictImplicit => 1087,
        BinderInfo::InstImplicit => 1153,
    }
}
/// `BinderInfo.isExplicit`.
#[lean_obj::lean_export("Lean.BinderInfo.isExplicit", boxed, repr(x0 = u8))]
pub fn is_explicit(bi: BinderInfo) -> bool {
    bi == BinderInfo::Default
}
/// `BinderInfo.isInstImplicit`.
#[lean_obj::lean_export("Lean.BinderInfo.isInstImplicit", boxed, repr(x0 = u8))]
pub fn is_inst_implicit(bi: BinderInfo) -> bool {
    bi == BinderInfo::InstImplicit
}
/// `BinderInfo.isImplicit`.
#[lean_obj::lean_export("Lean.BinderInfo.isImplicit", boxed, repr(x0 = u8))]
pub fn is_implicit(bi: BinderInfo) -> bool {
    bi == BinderInfo::Implicit
}
/// `BinderInfo.isStrictImplicit`.
#[lean_obj::lean_export("Lean.BinderInfo.isStrictImplicit", boxed, repr(x0 = u8))]
pub fn is_strict_implicit(bi: BinderInfo) -> bool {
    bi == BinderInfo::StrictImplicit
}

// ----- Expr.Data -----

/// `Expr.Data.hash` (`UInt32` from v4.37, `UInt64` up to v4.36, spec 036 FR3).

#[lean_obj::lean_export("Lean.Expr.Data.hash", boxed)]
pub fn data_hash(c: u64) -> u32 {
    c as u32
}

/// `Expr.Data.approxDepth`.
#[lean_obj::lean_export("Lean.Expr.Data.approxDepth", boxed)]
pub fn data_approx_depth(c: u64) -> u8 {
    ((c >> 32) & 255) as u8
}
/// `Expr.Data.looseBVarRange`.
#[lean_obj::lean_export("Lean.Expr.Data.looseBVarRange", boxed)]
pub fn data_loose_bvar_range(c: u64) -> u32 {
    (c >> 44) as u32
}
/// `Expr.Data.hasFVar`.
#[lean_obj::lean_export("Lean.Expr.Data.hasFVar", boxed)]
pub fn data_has_fvar(c: u64) -> bool {
    (c >> 40) & 1 == 1
}
/// `Expr.Data.hasExprMVar`.
#[lean_obj::lean_export("Lean.Expr.Data.hasExprMVar", boxed)]
pub fn data_has_expr_mvar(c: u64) -> bool {
    (c >> 41) & 1 == 1
}
/// `Expr.Data.hasLevelMVar`.
#[lean_obj::lean_export("Lean.Expr.Data.hasLevelMVar", boxed)]
pub fn data_has_level_mvar(c: u64) -> bool {
    (c >> 42) & 1 == 1
}
/// `Expr.Data.hasLevelParam`.
#[lean_obj::lean_export("Lean.Expr.Data.hasLevelParam", boxed)]
pub fn data_has_level_param(c: u64) -> bool {
    (c >> 43) & 1 == 1
}

// ----- the cached data of an expression -----

/// `Expr.ctorName e`.
#[lean_obj::lean_export("Lean.Expr.ctorName", boxed)]
pub fn ctor_name(e: &Expr) -> LString {
    let s = match e.view() {
        ExprView::Bvar { .. } => &closed::BVAR,
        ExprView::Fvar { .. } => &closed::FVAR,
        ExprView::Mvar { .. } => &closed::MVAR,
        ExprView::Sort { .. } => &closed::SORT,
        ExprView::Const { .. } => &closed::CONST,
        ExprView::App { .. } => &closed::APP,
        ExprView::Lam { .. } => &closed::LAM,
        ExprView::ForallE { .. } => &closed::FORALL_E,
        ExprView::LetE { .. } => &closed::LET_E,
        ExprView::Lit { .. } => &closed::LIT,
        ExprView::Mdata { .. } => &closed::MDATA,
        ExprView::Proj { .. } => &closed::PROJ,
        _ => unreachable!(),
    };
    s.get().clone()
}
/// `Expr.hash e`.
#[lean_obj::lean_export("Lean.Expr.hash", boxed)]
pub fn hash(e: &Expr) -> u64 {
    e.hash()
}
/// `Expr.hasFVar e`.
#[lean_obj::lean_export("Lean.Expr.hasFVar", boxed)]
pub fn has_fvar(e: &Expr) -> bool {
    e.has_fvar()
}
/// `Expr.hasExprMVar e`.
#[lean_obj::lean_export("Lean.Expr.hasExprMVar", boxed)]
pub fn has_expr_mvar(e: &Expr) -> bool {
    e.has_expr_mvar()
}
/// `Expr.hasLevelMVar e`.
#[lean_obj::lean_export("Lean.Expr.hasLevelMVar", boxed)]
pub fn has_level_mvar(e: &Expr) -> bool {
    e.has_level_mvar()
}
/// `Expr.hasMVar e`.
#[lean_obj::lean_export("Lean.Expr.hasMVar", boxed)]
pub fn has_mvar(e: &Expr) -> bool {
    e.has_expr_mvar() || e.has_level_mvar()
}
/// `Expr.hasLevelParam e`.
#[lean_obj::lean_export("Lean.Expr.hasLevelParam", boxed)]
pub fn has_level_param(e: &Expr) -> bool {
    e.has_level_param()
}
/// `Expr.approxDepth e`.
#[lean_obj::lean_export("Lean.Expr.approxDepth", boxed)]
pub fn approx_depth(e: &Expr) -> u32 {
    e.approx_depth() as u32
}
/// `Expr.looseBVarRange e`.
#[lean_obj::lean_export("Lean.Expr.looseBVarRange", boxed)]
pub fn loose_bvar_range(e: &Expr) -> Nat {
    nat(e.loose_bvar_range() as u64)
}
/// `Expr.binderInfo e`: a binder's, else `default`.
#[lean_obj::lean_export("Lean.Expr.binderInfo", boxed, ret_repr = u8)]
pub fn binder_info(e: &Expr) -> BinderInfo {
    match e.view() {
        ExprView::ForallE { binder_info, .. } | ExprView::Lam { binder_info, .. } => binder_info,
        _ => BinderInfo::Default,
    }
}
/// `Expr.hashEx` (`lean_expr_hash`).
#[lean_obj::lean_export("Lean.Expr.hashEx", symbol = "lean_expr_hash", boxed)]
pub fn hash_ex(e: Expr) -> u64 {
    e.hash()
}
/// `Expr.hasFVarEx` (`lean_expr_has_fvar`).
#[lean_obj::lean_export("Lean.Expr.hasFVarEx", symbol = "lean_expr_has_fvar", boxed)]
pub fn has_fvar_ex(e: Expr) -> bool {
    e.has_fvar()
}
/// `Expr.hasExprMVarEx` (`lean_expr_has_expr_mvar`).
#[lean_obj::lean_export("Lean.Expr.hasExprMVarEx", symbol = "lean_expr_has_expr_mvar", boxed)]
pub fn has_expr_mvar_ex(e: Expr) -> bool {
    e.has_expr_mvar()
}
/// `Expr.hasLevelMVarEx` (`lean_expr_has_level_mvar`).
#[lean_obj::lean_export("Lean.Expr.hasLevelMVarEx", symbol = "lean_expr_has_level_mvar", boxed)]
pub fn has_level_mvar_ex(e: Expr) -> bool {
    e.has_level_mvar()
}
/// `Expr.hasLevelParamEx` (`lean_expr_has_level_param`).
#[lean_obj::lean_export(
    "Lean.Expr.hasLevelParamEx",
    symbol = "lean_expr_has_level_param",
    boxed
)]
pub fn has_level_param_ex(e: Expr) -> bool {
    e.has_level_param()
}
/// `Expr.looseBVarRangeEx` (`lean_expr_loose_bvar_range`).
#[lean_obj::lean_export(
    "Lean.Expr.looseBVarRangeEx",
    symbol = "lean_expr_loose_bvar_range",
    boxed
)]
pub fn loose_bvar_range_ex(e: Expr) -> u32 {
    e.loose_bvar_range()
}
/// `Expr.binderInfoEx` (`lean_expr_binder_info`).
#[lean_obj::lean_export("Lean.Expr.binderInfoEx", symbol = "lean_expr_binder_info", boxed, ret_repr = u8)]
pub fn binder_info_ex(e: Expr) -> BinderInfo {
    binder_info(&e)
}

// ----- constructors -----

/// `mkConst declName us`.
#[lean_obj::lean_export("Lean.mkConst")]
pub fn mk_const(n: Name, us: List<Level>) -> Expr {
    Expr::r#const(n, us)
}
/// `Literal.type l`: `Nat`, `String`, or `ByteArray`.
#[lean_obj::lean_export("Lean.Literal.type", boxed)]
pub fn literal_type(l: &Literal) -> Expr {
    match l.view() {
        LiteralView::NatVal { .. } => closed::C_NAT.get().clone(),
        LiteralView::StrVal { .. } => closed::C_STRING.get().clone(),
        LiteralView::ByteArrayVal { .. } => Expr::r#const(
            Name::str(Name::anonymous(), LString::new("ByteArray")),
            List::nil(),
        ),
        _ => unreachable!(),
    }
}
/// `Literal.typeEx` (`lean_lit_type`).
#[lean_obj::lean_export("Lean.Literal.typeEx", symbol = "lean_lit_type", boxed)]
pub fn literal_type_ex(l: &Literal) -> Expr {
    let l = l.clone();
    literal_type(&l)
}
/// `mkBVar idx`.
#[lean_obj::lean_export("Lean.mkBVar")]
pub fn mk_bvar(i: Nat) -> Expr {
    Expr::bvar(i)
}
/// `mkSort u`.
#[lean_obj::lean_export("Lean.mkSort")]
pub fn mk_sort(u: Level) -> Expr {
    Expr::sort(u)
}
/// `mkFVar fvarId`.
#[lean_obj::lean_export("Lean.mkFVar")]
pub fn mk_fvar(f: FVarId) -> Expr {
    Expr::fvar(f)
}
/// `mkMVar mvarId`.
#[lean_obj::lean_export("Lean.mkMVar")]
pub fn mk_mvar(m: MVarId) -> Expr {
    Expr::mvar(m)
}
/// `mkMData m e`.
#[lean_obj::lean_export("Lean.mkMData")]
pub fn mk_mdata(m: KVMap, e: Expr) -> Expr {
    Expr::mdata(m, e)
}
/// `mkProj structName idx struct`.
#[lean_obj::lean_export("Lean.mkProj")]
pub fn mk_proj(s: Name, i: Nat, e: Expr) -> Expr {
    Expr::proj(s, i, e)
}
/// `mkApp f a`.
#[lean_obj::lean_export("Lean.mkApp")]
pub fn mk_app(f: Expr, a: Expr) -> Expr {
    Expr::app(f, a)
}
/// `mkLambda x bi t b`.
#[lean_obj::lean_export("Lean.mkLambda", boxed, repr(x1 = u8))]
pub fn mk_lambda(x: Name, bi: BinderInfo, t: Expr, b: Expr) -> Expr {
    Expr::lam(x, t, b, bi)
}
/// `mkForall x bi t b`.
#[lean_obj::lean_export("Lean.mkForall", boxed, repr(x1 = u8))]
pub fn mk_forall(x: Name, bi: BinderInfo, t: Expr, b: Expr) -> Expr {
    Expr::forall_e(x, t, b, bi)
}
fn unit_binder() -> Name {
    closed::UNDERSCORE.get().clone()
}
/// `mkSimpleThunkType type`: `Unit → type`.
#[lean_obj::lean_export("Lean.mkSimpleThunkType")]
pub fn mk_simple_thunk_type(t: Expr) -> Expr {
    Expr::forall_e(
        unit_binder(),
        closed::C_UNIT.get().clone(),
        t,
        BinderInfo::Default,
    )
}
/// `mkSimpleThunk type`: `fun _ : Unit => type`.
#[lean_obj::lean_export("Lean.mkSimpleThunk")]
pub fn mk_simple_thunk(t: Expr) -> Expr {
    Expr::lam(
        unit_binder(),
        closed::C_UNIT.get().clone(),
        t,
        BinderInfo::Default,
    )
}
/// `mkLet x t v b nondep`.
#[lean_obj::lean_export("Lean.mkLet", boxed)]
pub fn mk_let(x: Name, t: Expr, v: Expr, b: Expr, nondep: bool) -> Expr {
    Expr::let_e(x, t, v, b, nondep)
}
/// `mkHave x t v b`.
#[lean_obj::lean_export("Lean.mkHave")]
pub fn mk_have(x: Name, t: Expr, v: Expr, b: Expr) -> Expr {
    Expr::let_e(x, t, v, b, true)
}
/// `mkAppB f a b`.
#[lean_obj::lean_export("Lean.mkAppB")]
pub fn mk_app_b(f: Expr, a: Expr, b: Expr) -> Expr {
    Expr::app(Expr::app(f, a), b)
}
/// `mkApp2 f a b`.
#[lean_obj::lean_export("Lean.mkApp2")]
pub fn mk_app2(f: Expr, a: Expr, b: Expr) -> Expr {
    mk_app_b(f, a, b)
}
fn apps(f: Expr, args: Vec<Expr>) -> Expr {
    args.into_iter().fold(f, Expr::app)
}
/// `mkApp3`.
#[lean_obj::lean_export("Lean.mkApp3")]
pub fn mk_app3(f: Expr, a: Expr, b: Expr, c: Expr) -> Expr {
    apps(f, vec![a, b, c])
}
/// `mkApp4`.
#[lean_obj::lean_export("Lean.mkApp4")]
pub fn mk_app4(f: Expr, a: Expr, b: Expr, c: Expr, d: Expr) -> Expr {
    apps(f, vec![a, b, c, d])
}
/// `mkApp5`.
#[lean_obj::lean_export("Lean.mkApp5")]
pub fn mk_app5(f: Expr, a: Expr, b: Expr, c: Expr, d: Expr, e: Expr) -> Expr {
    apps(f, vec![a, b, c, d, e])
}
/// `mkApp6`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.mkApp6")]
pub fn mk_app6(f: Expr, a: Expr, b: Expr, c: Expr, d: Expr, e1: Expr, e2: Expr) -> Expr {
    apps(f, vec![a, b, c, d, e1, e2])
}
/// `mkApp7`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.mkApp7")]
pub fn mk_app7(f: Expr, a: Expr, b: Expr, c: Expr, d: Expr, e1: Expr, e2: Expr, e3: Expr) -> Expr {
    apps(f, vec![a, b, c, d, e1, e2, e3])
}
/// `mkApp8`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.mkApp8")]
pub fn mk_app8(
    f: Expr,
    a: Expr,
    b: Expr,
    c: Expr,
    d: Expr,
    e1: Expr,
    e2: Expr,
    e3: Expr,
    e4: Expr,
) -> Expr {
    apps(f, vec![a, b, c, d, e1, e2, e3, e4])
}
/// `mkApp9`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.mkApp9")]
pub fn mk_app9(
    f: Expr,
    a: Expr,
    b: Expr,
    c: Expr,
    d: Expr,
    e1: Expr,
    e2: Expr,
    e3: Expr,
    e4: Expr,
    e5: Expr,
) -> Expr {
    apps(f, vec![a, b, c, d, e1, e2, e3, e4, e5])
}
/// `mkApp10`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.mkApp10")]
pub fn mk_app10(
    f: Expr,
    a: Expr,
    b: Expr,
    c: Expr,
    d: Expr,
    e1: Expr,
    e2: Expr,
    e3: Expr,
    e4: Expr,
    e5: Expr,
    e6: Expr,
) -> Expr {
    apps(f, vec![a, b, c, d, e1, e2, e3, e4, e5, e6])
}
/// `mkLit l`.
#[lean_obj::lean_export("Lean.mkLit")]
pub fn mk_lit(l: Literal) -> Expr {
    Expr::lit(l)
}
/// `mkRawNatLit n`.
#[lean_obj::lean_export("Lean.mkRawNatLit")]
pub fn mk_raw_nat_lit(n: Nat) -> Expr {
    Expr::lit(Literal::nat_val(n))
}
/// `mkInstOfNatNat n`.
#[lean_obj::lean_export("Lean.mkInstOfNatNat")]
pub fn mk_inst_of_nat_nat(n: Expr) -> Expr {
    Expr::app(closed::C_INST_OF_NAT_NAT.get().clone(), n)
}
/// `mkNatLitCore n`: `OfNat.ofNat Nat n (instOfNatNat n)`.
#[lean_obj::lean_export("Lean.mkNatLitCore")]
pub fn mk_nat_lit_core(n: Expr) -> Expr {
    let of_nat = closed::C_OF_NAT_OF_NAT_0.get().clone();
    let inst = mk_inst_of_nat_nat(n.clone());
    apps(of_nat, vec![closed::C_NAT.get().clone(), n, inst])
}
/// `mkNatLit n`.
#[lean_obj::lean_export("Lean.mkNatLit")]
pub fn mk_nat_lit(n: Nat) -> Expr {
    mk_nat_lit_core(mk_raw_nat_lit(n))
}
/// `mkStrLit s`.
#[lean_obj::lean_export("Lean.mkStrLit")]
pub fn mk_str_lit(s: LString) -> Expr {
    Expr::lit(Literal::str_val(s))
}
/// `mkBVarEx` (`lean_expr_mk_bvar`).
#[lean_obj::lean_export("Lean.mkBVarEx", symbol = "lean_expr_mk_bvar")]
pub fn mk_bvar_ex(i: Nat) -> Expr {
    Expr::bvar(i)
}
/// `mkFVarEx` (`lean_expr_mk_fvar`).
#[lean_obj::lean_export("Lean.mkFVarEx", symbol = "lean_expr_mk_fvar")]
pub fn mk_fvar_ex(f: FVarId) -> Expr {
    Expr::fvar(f)
}
/// `mkSortEx` (`lean_expr_mk_sort`).
#[lean_obj::lean_export("Lean.mkSortEx", symbol = "lean_expr_mk_sort")]
pub fn mk_sort_ex(u: Level) -> Expr {
    Expr::sort(u)
}
/// `mkConstEx` (`lean_expr_mk_const`).
#[lean_obj::lean_export("Lean.mkConstEx", symbol = "lean_expr_mk_const")]
pub fn mk_const_ex(c: Name, us: List<Level>) -> Expr {
    Expr::r#const(c, us)
}
/// `mkAppEx` (`lean_expr_mk_app`).
#[lean_obj::lean_export("Lean.mkAppEx", symbol = "lean_expr_mk_app")]
pub fn mk_app_ex(f: Expr, a: Expr) -> Expr {
    Expr::app(f, a)
}
/// `mkLambdaEx n d b bi` (`lean_expr_mk_lambda`).
#[lean_obj::lean_export("Lean.mkLambdaEx", symbol = "lean_expr_mk_lambda", boxed, repr(x3 = u8))]
pub fn mk_lambda_ex(n: Name, d: Expr, b: Expr, bi: BinderInfo) -> Expr {
    Expr::lam(n, d, b, bi)
}
/// `mkForallEx n d b bi` (`lean_expr_mk_forall`).
#[lean_obj::lean_export("Lean.mkForallEx", symbol = "lean_expr_mk_forall", boxed, repr(x3 = u8))]
pub fn mk_forall_ex(n: Name, d: Expr, b: Expr, bi: BinderInfo) -> Expr {
    Expr::forall_e(n, d, b, bi)
}
/// `mkLetEx n t v b nondep` (`lean_expr_mk_let`).
#[lean_obj::lean_export("Lean.mkLetEx", symbol = "lean_expr_mk_let", boxed)]
pub fn mk_let_ex(n: Name, t: Expr, v: Expr, b: Expr, nondep: bool) -> Expr {
    Expr::let_e(n, t, v, b, nondep)
}
/// `mkLitEx` (`lean_expr_mk_lit`).
#[lean_obj::lean_export("Lean.mkLitEx", symbol = "lean_expr_mk_lit")]
pub fn mk_lit_ex(l: Literal) -> Expr {
    Expr::lit(l)
}
/// `mkMDataEx` (`lean_expr_mk_mdata`).
#[lean_obj::lean_export("Lean.mkMDataEx", symbol = "lean_expr_mk_mdata")]
pub fn mk_mdata_ex(m: KVMap, e: Expr) -> Expr {
    Expr::mdata(m, e)
}
/// `mkProjEx` (`lean_expr_mk_proj`).
#[lean_obj::lean_export("Lean.mkProjEx", symbol = "lean_expr_mk_proj")]
pub fn mk_proj_ex(s: Name, i: Nat, e: Expr) -> Expr {
    Expr::proj(s, i, e)
}
/// `mkAppN f args`.
#[lean_obj::lean_export("Lean.mkAppN", boxed)]
pub fn mk_app_n(f: Expr, args: &LArray<Expr>) -> Expr {
    args.iter().cloned().fold(f, Expr::app)
}
/// `mkAppRange f i j args`: `f args[i] .. args[j-1]` (`mkAppRangeAux`); each index past the end
/// panics as `args[i]!` does and applies the default expression.
#[lean_obj::lean_export("Lean.mkAppRange", boxed)]
pub fn mk_app_range(f: Expr, i: Nat, j: &Nat, args: &LArray<Expr>) -> Expr {
    let (lo, hi) = (
        i.to_u64().unwrap_or(u64::MAX),
        j.to_u64().unwrap_or(u64::MAX),
    );
    (lo..hi.max(lo)).fold(f, |e, k| {
        let a = match usize::try_from(k).ok().and_then(|k| args.get(k)) {
            Some(a) => a.clone(),
            None => expr_out_of_bounds(),
        };
        Expr::app(e, a)
    })
}
/// `mkAppRangeAux n args i e` (private, Expr.lean; compiled code inlining `mkAppRange` calls it):
/// `e` applied to `args[i]`, ..., `args[n-1]`.
#[lean_obj::lean_export("_private.Lean.Expr.0.Lean.mkAppRangeAux", boxed)]
pub fn mk_app_range_aux(n: &Nat, args: &LArray<Expr>, i: Nat, e: Expr) -> Expr {
    mk_app_range(e, i, n, args)
}
/// `mkAppRev fn revArgs`.
#[lean_obj::lean_export("Lean.mkAppRev", boxed)]
pub fn mk_app_rev(f: Expr, rev_args: &LArray<Expr>) -> Expr {
    let v: Vec<Expr> = rev_args.iter().cloned().collect();
    v.into_iter().rev().fold(f, Expr::app)
}

// ----- predicates -----

/// `Expr.isSort`.
#[lean_obj::lean_export("Lean.Expr.isSort", boxed)]
pub fn is_sort(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Sort { .. })
}
/// `Expr.isType`: `Sort (succ _)`.
#[lean_obj::lean_export("Lean.Expr.isType", boxed)]
pub fn is_type(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Sort { u } if matches!(u.view(), LevelView::Succ { .. }))
}
/// `Expr.isType0`: `Sort 1`.
#[lean_obj::lean_export("Lean.Expr.isType0", boxed)]
pub fn is_type0(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Sort { u }
        if matches!(u.view(), LevelView::Succ { a0 } if matches!(a0.view(), LevelView::Zero)))
}
/// `Expr.isProp`: `Sort 0`.
#[lean_obj::lean_export("Lean.Expr.isProp", boxed)]
pub fn is_prop(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Sort { u } if matches!(u.view(), LevelView::Zero))
}
/// `Expr.isBVar`.
#[lean_obj::lean_export("Lean.Expr.isBVar", boxed)]
pub fn is_bvar(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Bvar { .. })
}
/// `Expr.isMVar`.
#[lean_obj::lean_export("Lean.Expr.isMVar", boxed)]
pub fn is_mvar(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Mvar { .. })
}
/// `Expr.isFVar`.
#[lean_obj::lean_export("Lean.Expr.isFVar", boxed)]
pub fn is_fvar(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Fvar { .. })
}
/// `Expr.isApp`.
#[lean_obj::lean_export("Lean.Expr.isApp", boxed)]
pub fn is_app(e: &Expr) -> bool {
    matches!(e.view(), ExprView::App { .. })
}
/// `Expr.isProj`.
#[lean_obj::lean_export("Lean.Expr.isProj", boxed)]
pub fn is_proj(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Proj { .. })
}
/// `Expr.isConst`.
#[lean_obj::lean_export("Lean.Expr.isConst", boxed)]
pub fn is_const(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Const { .. })
}
/// `Expr.isConstOf e n`.
#[lean_obj::lean_export("Lean.Expr.isConstOf", boxed)]
pub fn is_const_of(e: &Expr, n: &Name) -> bool {
    matches!(e.view(), ExprView::Const { decl_name, .. } if decl_name == n)
}
/// `Expr.isFVarOf e fvarId`.
#[lean_obj::lean_export("Lean.Expr.isFVarOf", boxed)]
pub fn is_fvar_of(e: &Expr, f: &FVarId) -> bool {
    matches!(e.view(), ExprView::Fvar { fvar_id } if fvar_id == f)
}
/// `Expr.isForall`.
#[lean_obj::lean_export("Lean.Expr.isForall", boxed)]
pub fn is_forall(e: &Expr) -> bool {
    matches!(e.view(), ExprView::ForallE { .. })
}
/// `Expr.isLambda`.
#[lean_obj::lean_export("Lean.Expr.isLambda", boxed)]
pub fn is_lambda(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Lam { .. })
}
/// `Expr.isBinding`.
#[lean_obj::lean_export("Lean.Expr.isBinding", boxed)]
pub fn is_binding(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Lam { .. } | ExprView::ForallE { .. })
}
/// `Expr.isLet`.
#[lean_obj::lean_export("Lean.Expr.isLet", boxed)]
pub fn is_let(e: &Expr) -> bool {
    matches!(e.view(), ExprView::LetE { .. })
}
/// `Expr.isHave`.
#[lean_obj::lean_export("Lean.Expr.isHave", boxed)]
pub fn is_have(e: &Expr) -> bool {
    matches!(e.view(), ExprView::LetE { nondep: true, .. })
}
/// `Expr.isHaveEx` (`lean_expr_is_have`).
#[lean_obj::lean_export("Lean.Expr.isHaveEx", symbol = "lean_expr_is_have", boxed)]
pub fn is_have_ex(e: Expr) -> bool {
    is_have(&e)
}
/// `Expr.isMData`.
#[lean_obj::lean_export("Lean.Expr.isMData", boxed)]
pub fn is_mdata(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Mdata { .. })
}
/// `Expr.isLit`.
#[lean_obj::lean_export("Lean.Expr.isLit", boxed)]
pub fn is_lit(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Lit { .. })
}
/// `Expr.isRawNatLit`.
#[lean_obj::lean_export("Lean.Expr.isRawNatLit", boxed)]
pub fn is_raw_nat_lit(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Lit { a0 } if matches!(a0.view(), LiteralView::NatVal { .. }))
}
/// `Expr.rawNatLit? e`.
#[lean_obj::lean_export("Lean.Expr.rawNatLit?")]
pub fn raw_nat_lit_q(e: Expr) -> LOption<Nat> {
    match e.view() {
        ExprView::Lit { a0 } => match a0.view() {
            LiteralView::NatVal { val } => some(val.clone()),
            _ => none(),
        },
        _ => none(),
    }
}
/// `Expr.isStringLit`.
#[lean_obj::lean_export("Lean.Expr.isStringLit", boxed)]
pub fn is_string_lit(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Lit { a0 } if matches!(a0.view(), LiteralView::StrVal { .. }))
}
/// `Expr.isCharLit`: `Char.ofNat n` with a raw literal.
#[lean_obj::lean_export("Lean.Expr.isCharLit", boxed)]
pub fn is_char_lit(e: &Expr) -> bool {
    match e.view() {
        ExprView::App { r#fn, arg } => {
            matches!(r#fn.view(), ExprView::Const { decl_name, .. } if decl_name == closed::CHAR_OF_NAT.get())
                && is_raw_nat_lit(arg)
        }
        _ => false,
    }
}

// ----- accessors -----
// Their entries are held compiled (hot accessors): a fallback must not call the compiled accessor,
// which is the entry itself when held entries are on (the all-Rust binary). Each panics as the
// source's `panic!` (Lean/Expr.lean, the compiled code's line and column) with the same default.

fn accessor_panic<T: Value>(default: T, decl: &str, line: u64, col: u64, msg: &str) -> T {
    crate::data::panic::panic_with_pos(default, "Lean.Expr", decl, line, col, msg)
}
fn expr_default() -> Expr {
    super::expr_consts::inst_inhabited_expr()
}

/// `Expr.appFn! e`.
#[lean_obj::lean_export("Lean.Expr.appFn!", boxed)]
pub fn app_fn_bang(e: &Expr) -> Expr {
    match e.view() {
        ExprView::App { r#fn, .. } => r#fn.clone(),
        _ => accessor_panic(
            expr_default(),
            "Lean.Expr.appFn!",
            974,
            15,
            "application expected",
        ),
    }
}
/// `Expr.appArg! e`.
#[lean_obj::lean_export("Lean.Expr.appArg!", boxed)]
pub fn app_arg_bang(e: &Expr) -> Expr {
    match e.view() {
        ExprView::App { arg, .. } => arg.clone(),
        _ => accessor_panic(
            expr_default(),
            "Lean.Expr.appArg!",
            978,
            15,
            "application expected",
        ),
    }
}
fn skip_mdata(mut e: &Expr) -> &Expr {
    while let ExprView::Mdata { expr, .. } = e.view() {
        e = expr;
    }
    e
}
/// `Expr.appFn!' e`: through metadata.
#[lean_obj::lean_export("Lean.Expr.appFn!'", boxed)]
pub fn app_fn_bang_prime(e: &Expr) -> Expr {
    match skip_mdata(e).view() {
        ExprView::App { r#fn, .. } => r#fn.clone(),
        _ => accessor_panic(
            expr_default(),
            "Lean.Expr.appFn!'",
            983,
            17,
            "application expected",
        ),
    }
}
/// `Expr.appArg!' e`: through metadata.
#[lean_obj::lean_export("Lean.Expr.appArg!'", boxed)]
pub fn app_arg_bang_prime(e: &Expr) -> Expr {
    match skip_mdata(e).view() {
        ExprView::App { arg, .. } => arg.clone(),
        _ => accessor_panic(
            expr_default(),
            "Lean.Expr.appArg!'",
            988,
            17,
            "application expected",
        ),
    }
}
/// `Expr.sortLevel! e` (default `Level.zero`).
#[lean_obj::lean_export("Lean.Expr.sortLevel!", boxed)]
pub fn sort_level_bang(e: &Expr) -> Level {
    match e.view() {
        ExprView::Sort { u } => u.clone(),
        _ => accessor_panic(
            Level::from_obj(lean_obj::Obj::boxed(0)),
            "Lean.Expr.sortLevel!",
            1000,
            14,
            "sort expected",
        ),
    }
}
/// `Expr.litValue! e`.
#[lean_obj::lean_export("Lean.Expr.litValue!", boxed)]
pub fn lit_value_bang(e: &Expr) -> Literal {
    match e.view() {
        ExprView::Lit { a0 } => a0.clone(),
        _ => accessor_panic(
            ::lean_types::lean::expr::lean_inst_inhabited_literal_default::<
                crate::data::derive_rt::Rt,
            >(),
            "Lean.Expr.litValue!",
            1004,
            13,
            "literal expected",
        ),
    }
}
/// `Expr.constName! e`.
#[lean_obj::lean_export("Lean.Expr.constName!", boxed)]
pub fn const_name_bang(e: &Expr) -> Name {
    match e.view() {
        ExprView::Const { decl_name, .. } => decl_name.clone(),
        _ => accessor_panic(
            Name::anonymous(),
            "Lean.Expr.constName!",
            1028,
            17,
            "constant expected",
        ),
    }
}
/// `Expr.constName? e`.
#[lean_obj::lean_export("Lean.Expr.constName?", boxed)]
pub fn const_name_q(e: &Expr) -> LOption<Name> {
    match e.view() {
        ExprView::Const { decl_name, .. } => some(decl_name.clone()),
        _ => none(),
    }
}
/// `Expr.constName e`: else anonymous.
#[lean_obj::lean_export("Lean.Expr.constName", boxed)]
pub fn const_name(e: &Expr) -> Name {
    match e.view() {
        ExprView::Const { decl_name, .. } => decl_name.clone(),
        _ => Name::anonymous(),
    }
}
/// `Expr.constLevels! e`.
#[lean_obj::lean_export("Lean.Expr.constLevels!", boxed)]
pub fn const_levels_bang(e: &Expr) -> List<Level> {
    match e.view() {
        ExprView::Const { us, .. } => us.clone(),
        _ => accessor_panic(
            List::nil(),
            "Lean.Expr.constLevels!",
            1048,
            18,
            "constant expected",
        ),
    }
}
/// `Expr.bvarIdx! e`.
#[lean_obj::lean_export("Lean.Expr.bvarIdx!", boxed)]
pub fn bvar_idx_bang(e: &Expr) -> Nat {
    match e.view() {
        ExprView::Bvar { de_bruijn_index } => de_bruijn_index.clone(),
        _ => accessor_panic(
            Nat::small(0),
            "Lean.Expr.bvarIdx!",
            1052,
            16,
            "bvar expected",
        ),
    }
}
/// `Expr.fvarId! e` (default: the anonymous id).
#[lean_obj::lean_export("Lean.Expr.fvarId!", boxed)]
pub fn fvar_id_bang(e: &Expr) -> FVarId {
    match e.view() {
        ExprView::Fvar { fvar_id } => fvar_id.clone(),
        _ => accessor_panic(
            FVarId::from_obj(lean_obj::Obj::boxed(0)),
            "Lean.Expr.fvarId!",
            1056,
            14,
            "fvar expected",
        ),
    }
}
/// `Expr.fvarId? e`.
#[lean_obj::lean_export("Lean.Expr.fvarId?", boxed)]
pub fn fvar_id_q(e: &Expr) -> LOption<FVarId> {
    match e.view() {
        ExprView::Fvar { fvar_id } => some(fvar_id.clone()),
        _ => none(),
    }
}
/// `Expr.mvarId! e` (default: the anonymous id).
#[lean_obj::lean_export("Lean.Expr.mvarId!", boxed)]
pub fn mvar_id_bang(e: &Expr) -> MVarId {
    match e.view() {
        ExprView::Mvar { mvar_id } => mvar_id.clone(),
        _ => accessor_panic(
            MVarId::from_obj(lean_obj::Obj::boxed(0)),
            "Lean.Expr.mvarId!",
            1064,
            14,
            "mvar expected",
        ),
    }
}
/// `Expr.bindingName! e`.
#[lean_obj::lean_export("Lean.Expr.bindingName!", boxed)]
pub fn binding_name_bang(e: &Expr) -> Name {
    match e.view() {
        ExprView::ForallE { binder_name, .. } | ExprView::Lam { binder_name, .. } => {
            binder_name.clone()
        }
        _ => accessor_panic(
            Name::anonymous(),
            "Lean.Expr.bindingName!",
            1069,
            23,
            "binding expected",
        ),
    }
}
/// `Expr.bindingDomain! e`.
#[lean_obj::lean_export("Lean.Expr.bindingDomain!", boxed)]
pub fn binding_domain_bang(e: &Expr) -> Expr {
    match e.view() {
        ExprView::ForallE { binder_type, .. } | ExprView::Lam { binder_type, .. } => {
            binder_type.clone()
        }
        _ => accessor_panic(
            expr_default(),
            "Lean.Expr.bindingDomain!",
            1074,
            23,
            "binding expected",
        ),
    }
}
/// `Expr.bindingBody! e`.
#[lean_obj::lean_export("Lean.Expr.bindingBody!", boxed)]
pub fn binding_body_bang(e: &Expr) -> Expr {
    match e.view() {
        ExprView::ForallE { body, .. } | ExprView::Lam { body, .. } => body.clone(),
        _ => accessor_panic(
            expr_default(),
            "Lean.Expr.bindingBody!",
            1079,
            23,
            "binding expected",
        ),
    }
}
/// `Expr.bindingInfo! e` (default `BinderInfo.default`).
#[lean_obj::lean_export("Lean.Expr.bindingInfo!", boxed, ret_repr = u8)]
pub fn binding_info_bang(e: &Expr) -> BinderInfo {
    match e.view() {
        ExprView::ForallE { binder_info, .. } | ExprView::Lam { binder_info, .. } => binder_info,
        _ => {
            accessor_panic(
                lean_obj::Obj::boxed(0),
                "Lean.Expr.bindingInfo!",
                1084,
                24,
                "binding expected",
            );
            BinderInfo::Default
        }
    }
}
/// `Expr.letName! e`.
#[lean_obj::lean_export("Lean.Expr.letName!", boxed)]
pub fn let_name_bang(e: &Expr) -> Name {
    match e.view() {
        ExprView::LetE { decl_name, .. } => decl_name.clone(),
        _ => accessor_panic(
            Name::anonymous(),
            "Lean.Expr.letName!",
            1100,
            17,
            "let expression expected",
        ),
    }
}
/// `Expr.letType! e`.
#[lean_obj::lean_export("Lean.Expr.letType!", boxed)]
pub fn let_type_bang(e: &Expr) -> Expr {
    match e.view() {
        ExprView::LetE { r#type, .. } => r#type.clone(),
        _ => accessor_panic(
            expr_default(),
            "Lean.Expr.letType!",
            1104,
            19,
            "let expression expected",
        ),
    }
}
/// `Expr.letValue! e`.
#[lean_obj::lean_export("Lean.Expr.letValue!", boxed)]
pub fn let_value_bang(e: &Expr) -> Expr {
    match e.view() {
        ExprView::LetE { value, .. } => value.clone(),
        _ => accessor_panic(
            expr_default(),
            "Lean.Expr.letValue!",
            1108,
            21,
            "let expression expected",
        ),
    }
}
/// `Expr.letBody! e`.
#[lean_obj::lean_export("Lean.Expr.letBody!", boxed)]
pub fn let_body_bang(e: &Expr) -> Expr {
    match e.view() {
        ExprView::LetE { body, .. } => body.clone(),
        _ => accessor_panic(
            expr_default(),
            "Lean.Expr.letBody!",
            1112,
            23,
            "let expression expected",
        ),
    }
}
/// `Expr.letNondep! e` (default `false`).
#[lean_obj::lean_export("Lean.Expr.letNondep!", boxed)]
pub fn let_nondep_bang(e: &Expr) -> bool {
    match e.view() {
        ExprView::LetE { nondep, .. } => nondep,
        _ => {
            accessor_panic(
                lean_obj::Obj::boxed(0),
                "Lean.Expr.letNondep!",
                1116,
                27,
                "let expression expected",
            );
            false
        }
    }
}
/// `Expr.consumeMData e`.
#[lean_obj::lean_export("Lean.Expr.consumeMData", boxed)]
pub fn consume_mdata(e: &Expr) -> Expr {
    skip_mdata(e).clone()
}
/// `Expr.mdataExpr! e`.
#[lean_obj::lean_export("Lean.Expr.mdataExpr!", boxed)]
pub fn mdata_expr_bang(e: &Expr) -> Expr {
    match e.view() {
        ExprView::Mdata { expr, .. } => expr.clone(),
        _ => accessor_panic(
            expr_default(),
            "Lean.Expr.mdataExpr!",
            1124,
            17,
            "mdata expression expected",
        ),
    }
}
/// `Expr.projExpr! e`.
#[lean_obj::lean_export("Lean.Expr.projExpr!", boxed)]
pub fn proj_expr_bang(e: &Expr) -> Expr {
    match e.view() {
        ExprView::Proj { r#struct, .. } => r#struct.clone(),
        _ => accessor_panic(
            expr_default(),
            "Lean.Expr.projExpr!",
            1128,
            18,
            "proj expression expected",
        ),
    }
}
/// `Expr.projIdx! e`.
#[lean_obj::lean_export("Lean.Expr.projIdx!", boxed)]
pub fn proj_idx_bang(e: &Expr) -> Nat {
    match e.view() {
        ExprView::Proj { idx, .. } => idx.clone(),
        _ => accessor_panic(
            Nat::small(0),
            "Lean.Expr.projIdx!",
            1132,
            18,
            "proj expression expected",
        ),
    }
}
/// `Expr.getForallBody e`.
#[lean_obj::lean_export("Lean.Expr.getForallBody", boxed)]
pub fn get_forall_body(e: &Expr) -> Expr {
    let mut e = e;
    while let ExprView::ForallE { body, .. } = e.view() {
        e = body;
    }
    e.clone()
}
/// `Expr.getForallBodyMaxDepth maxDepth e`.
#[lean_obj::lean_export("Lean.Expr.getForallBodyMaxDepth", boxed)]
pub fn get_forall_body_max_depth(max_depth: Nat, e: &Expr) -> Expr {
    let mut k = max_depth.to_u64().unwrap_or(u64::MAX);
    let mut e = e;
    while k > 0 {
        match e.view() {
            ExprView::ForallE { body, .. } => {
                e = body;
                k -= 1;
            }
            _ => break,
        }
    }
    e.clone()
}
/// `Expr.getForallBinderNames e`.
#[lean_obj::lean_export("Lean.Expr.getForallBinderNames", boxed)]
pub fn get_forall_binder_names(e: &Expr) -> List<Name> {
    let mut v = Vec::new();
    let mut e = e;
    while let ExprView::ForallE {
        binder_name, body, ..
    } = e.view()
    {
        v.push(binder_name.clone());
        e = body;
    }
    List::from_vec(v)
}
/// `Expr.getNumHeadForalls e`: through metadata.
#[lean_obj::lean_export("Lean.Expr.getNumHeadForalls", boxed)]
pub fn get_num_head_foralls(e: &Expr) -> Nat {
    let mut n = 0u64;
    let mut e = e;
    loop {
        match e.view() {
            ExprView::Mdata { expr, .. } => e = expr,
            ExprView::ForallE { body, .. } => {
                n += 1;
                e = body;
            }
            _ => return nat(n),
        }
    }
}
fn app_fn(mut e: &Expr) -> &Expr {
    while let ExprView::App { r#fn, .. } = e.view() {
        e = r#fn;
    }
    e
}
/// `Expr.getAppFn e`.
#[lean_obj::lean_export("Lean.Expr.getAppFn", boxed)]
pub fn get_app_fn(e: &Expr) -> Expr {
    app_fn(e).clone()
}
/// `Expr.getAppFn' e`: through metadata.
#[lean_obj::lean_export("Lean.Expr.getAppFn'", boxed)]
pub fn get_app_fn_prime(e: &Expr) -> Expr {
    let mut e = e;
    loop {
        match e.view() {
            ExprView::App { r#fn, .. } => e = r#fn,
            ExprView::Mdata { expr, .. } => e = expr,
            _ => return e.clone(),
        }
    }
}
/// `Expr.isAppOf e n`.
#[lean_obj::lean_export("Lean.Expr.isAppOf", boxed)]
pub fn is_app_of(e: &Expr, n: &Name) -> bool {
    is_const_of(app_fn(e), n)
}
fn of_arity(e: &Expr, n: &Name, k: u64, mdata: bool) -> bool {
    match e.view() {
        ExprView::Mdata { expr, .. } if mdata => of_arity(expr, n, k, mdata),
        ExprView::Const { decl_name, .. } => k == 0 && decl_name == n,
        ExprView::App { r#fn, .. } => k > 0 && of_arity(r#fn, n, k - 1, mdata),
        _ => false,
    }
}
/// `Expr.isAppOfArity e n k`.
#[lean_obj::lean_export("Lean.Expr.isAppOfArity", boxed)]
pub fn is_app_of_arity(e: &Expr, n: &Name, k: Nat) -> bool {
    of_arity(e, n, k.to_u64().unwrap_or(u64::MAX), false)
}
/// `Expr.isAppOfArity' e n k`: through metadata.
#[lean_obj::lean_export("Lean.Expr.isAppOfArity'", boxed)]
pub fn is_app_of_arity_prime(e: &Expr, n: &Name, k: Nat) -> bool {
    of_arity(e, n, k.to_u64().unwrap_or(u64::MAX), true)
}
fn num_args(mut e: &Expr) -> usize {
    let mut n = 0;
    while let ExprView::App { r#fn, .. } = e.view() {
        n += 1;
        e = r#fn;
    }
    n
}
/// `Expr.getAppNumArgs e`.
#[lean_obj::lean_export("Lean.Expr.getAppNumArgs", boxed)]
pub fn get_app_num_args(e: &Expr) -> Nat {
    nat(num_args(e) as u64)
}
/// `Expr.getAppNumArgs' e`: through metadata.
#[lean_obj::lean_export("Lean.Expr.getAppNumArgs'", boxed)]
pub fn get_app_num_args_prime(e: &Expr) -> Nat {
    let mut n = 0u64;
    let mut e = e;
    loop {
        match e.view() {
            ExprView::Mdata { expr, .. } => e = expr,
            ExprView::App { r#fn, .. } => {
                n += 1;
                e = r#fn;
            }
            _ => return nat(n),
        }
    }
}
/// `Expr.getBoundedAppFn maxArgs e`.
#[lean_obj::lean_export("Lean.Expr.getBoundedAppFn", boxed)]
pub fn get_bounded_app_fn(max_args: Nat, e: &Expr) -> Expr {
    let mut k = max_args.to_u64().unwrap_or(u64::MAX);
    let mut e = e;
    while k > 0 {
        match e.view() {
            ExprView::App { r#fn, .. } => {
                e = r#fn;
                k -= 1;
            }
            _ => break,
        }
    }
    e.clone()
}
fn args(e: &Expr) -> Vec<Expr> {
    let mut v = Vec::new();
    let mut e = e;
    while let ExprView::App { r#fn, arg } = e.view() {
        v.push(arg.clone());
        e = r#fn;
    }
    v.reverse();
    v
}
/// `Expr.getAppArgs e`.
#[lean_obj::lean_export("Lean.Expr.getAppArgs")]
pub fn get_app_args(e: Expr) -> LArray<Expr> {
    LArray::from_vec(args(&e))
}
/// `Expr.getBoundedAppArgs maxArgs e`: the last (at most) `maxArgs` arguments.
#[lean_obj::lean_export("Lean.Expr.getBoundedAppArgs")]
pub fn get_bounded_app_args(max_args: Nat, e: Expr) -> LArray<Expr> {
    let all = args(&e);
    let k = (max_args.to_u64().unwrap_or(u64::MAX) as usize).min(all.len());
    LArray::from_vec(all[all.len() - k..].to_vec())
}
/// `Expr.getAppRevArgs e`.
#[lean_obj::lean_export("Lean.Expr.getAppRevArgs")]
pub fn get_app_rev_args(e: Expr) -> LArray<Expr> {
    let mut v = args(&e);
    v.reverse();
    LArray::from_vec(v)
}
/// `Expr.getAppFnArgs e`: the head constant's name (else anonymous) and the arguments.
#[lean_obj::lean_export("Lean.Expr.getAppFnArgs")]
pub fn get_app_fn_args(e: Expr) -> Prod<Name, LArray<Expr>> {
    Prod::new(const_name(app_fn(&e)), LArray::from_vec(args(&e)))
}
/// `Expr.stripArgsN e n`.
#[lean_obj::lean_export("Lean.Expr.stripArgsN", boxed)]
pub fn strip_args_n(e: &Expr, n: Nat) -> Expr {
    let mut k = n.to_u64().unwrap_or(u64::MAX);
    let mut e = e;
    while k > 0 {
        match e.view() {
            ExprView::App { r#fn, .. } => {
                e = r#fn;
                k -= 1;
            }
            _ => break,
        }
    }
    e.clone()
}
/// `Expr.getAppPrefix e n`.
#[lean_obj::lean_export("Lean.Expr.getAppPrefix", boxed)]
pub fn get_app_prefix(e: &Expr, n: &Nat) -> Expr {
    let k = (num_args(e) as u64).saturating_sub(n.to_u64().unwrap_or(u64::MAX));
    strip_args_n(e, nat(k))
}
/// `Expr.getRevArgD e i v`.
#[lean_obj::lean_export("Lean.Expr.getRevArgD", boxed)]
pub fn get_rev_arg_d(e: &Expr, i: Nat, v: &Expr) -> Expr {
    let mut k = i.to_u64().unwrap_or(u64::MAX);
    let mut e = e;
    loop {
        match e.view() {
            ExprView::App { r#fn, arg } => {
                if k == 0 {
                    return arg.clone();
                }
                k -= 1;
                e = r#fn;
            }
            _ => return v.clone(),
        }
    }
}
/// `Expr.getRevArg! e i`.
#[lean_obj::lean_export("Lean.Expr.getRevArg!", boxed)]
pub fn get_rev_arg_bang(e: &Expr, i: Nat) -> Expr {
    let mut k = i.to_u64().unwrap_or(u64::MAX);
    let mut c = e;
    loop {
        match c.view() {
            ExprView::App { r#fn, arg } => {
                if k == 0 {
                    return arg.clone();
                }
                k -= 1;
                c = r#fn;
            }
            // `| _, _ => panic! "invalid index"` (Expr.lean)
            _ => return expr_panic("Lean.Expr.getRevArg!", 1330, 20, "invalid index"),
        }
    }
}
/// `Expr.getRevArg!' e i`: through metadata.
#[lean_obj::lean_export("Lean.Expr.getRevArg!'", boxed)]
pub fn get_rev_arg_bang_prime(e: &Expr, i: Nat) -> Expr {
    let mut k = i.to_u64().unwrap_or(u64::MAX);
    let mut c = e;
    loop {
        match c.view() {
            ExprView::Mdata { expr, .. } => c = expr,
            ExprView::App { r#fn, arg } => {
                if k == 0 {
                    return arg.clone();
                }
                k -= 1;
                c = r#fn;
            }
            // `| _, _ => panic! "invalid index"` (Expr.lean)
            _ => return expr_panic("Lean.Expr.getRevArg!'", 1337, 20, "invalid index"),
        }
    }
}
/// `Expr.hasLooseBVars e`.
#[lean_obj::lean_export("Lean.Expr.hasLooseBVars", boxed)]
pub fn has_loose_bvars(e: &Expr) -> bool {
    e.loose_bvar_range() > 0
}
/// `Expr.isArrow e`.
#[lean_obj::lean_export("Lean.Expr.isArrow", boxed)]
pub fn is_arrow(e: &Expr) -> bool {
    matches!(e.view(), ExprView::ForallE { body, .. } if body.loose_bvar_range() == 0)
}

// ----- The constructors with their computed `data` (`Expr.data`, `_override`) -----
//
// The exports of `Lean.Expr.<c>._override`, which compiled code calls: lean-types' constructors,
// which build the object with Lean/Expr.lean's computed `data` (spec 016; one implementation
// of each formula, `lean_types::computed`).

use lean_types::computed;

/// `Expr.bvar idx`.
#[lean_obj::lean_export("Lean.Expr.bvar._override")]
pub fn bvar_override(idx: Nat) -> Expr {
    computed::expr_bvar(idx)
}

/// `Expr.fvar fvarId`.
#[lean_obj::lean_export("Lean.Expr.fvar._override")]
pub fn fvar_override(id: FVarId) -> Expr {
    computed::expr_fvar(id)
}

/// `Expr.mvar mvarId`.
#[lean_obj::lean_export("Lean.Expr.mvar._override")]
pub fn mvar_override(id: MVarId) -> Expr {
    computed::expr_mvar(id)
}

/// `Expr.sort u`.
#[lean_obj::lean_export("Lean.Expr.sort._override")]
pub fn sort_override(u: Level) -> Expr {
    computed::expr_sort(u)
}

/// `Expr.const declName us`.
#[lean_obj::lean_export("Lean.Expr.const._override")]
pub fn const_override(n: Name, us: List<Level>) -> Expr {
    computed::expr_const(n, us)
}

/// `Expr.app f a`: `mkAppData f.data a.data`.
#[lean_obj::lean_export("Lean.Expr.app._override")]
pub fn app_override(f: Expr, a: Expr) -> Expr {
    computed::expr_app(f, a)
}

/// `Expr.lam binderName binderType body binderInfo`.
#[lean_obj::lean_export("Lean.Expr.lam._override", boxed, repr(x3 = u8))]
pub fn lam_override(n: Name, t: Expr, b: Expr, bi: BinderInfo) -> Expr {
    computed::expr_lam(n, t, b, bi)
}

/// `Expr.forallE binderName binderType body binderInfo`.
#[lean_obj::lean_export("Lean.Expr.forallE._override", boxed, repr(x3 = u8))]
pub fn forall_e_override(n: Name, t: Expr, b: Expr, bi: BinderInfo) -> Expr {
    computed::expr_forall_e(n, t, b, bi)
}

/// `Expr.letE declName type value body nondep`.
#[lean_obj::lean_export("Lean.Expr.letE._override", boxed)]
pub fn let_e_override(n: Name, t: Expr, v: Expr, b: Expr, nondep: bool) -> Expr {
    computed::expr_let_e(n, t, v, b, nondep)
}

/// `Expr.lit l`.
#[lean_obj::lean_export("Lean.Expr.lit._override")]
pub fn lit_override(l: Literal) -> Expr {
    computed::expr_lit(l)
}

/// `Expr.mdata data expr`.
#[lean_obj::lean_export("Lean.Expr.mdata._override")]
pub fn mdata_override(m: KVMap, e: Expr) -> Expr {
    computed::expr_mdata(m, e)
}

/// `Expr.proj typeName idx struct`.
#[lean_obj::lean_export("Lean.Expr.proj._override")]
pub fn proj_override(s: Name, i: Nat, e: Expr) -> Expr {
    computed::expr_proj(s, i, e)
}

// ----- Sets of identifiers and the application-spine helpers -----

type FVarIdSet = lean_types::lean_std::data::tree_set::basic::TreeSet<FVarId>;

/// `instSingletonFVarIdFVarIdSet`'s function: `fun fvarId => ∅.insert fvarId`.
#[lean_obj::lean_export("Lean.instSingletonFVarIdFVarIdSet._lam_0")]
pub fn inst_singleton_fvar_id_fvar_id_set_lam_0(id: lean_obj::Obj) -> lean_obj::Obj {
    use slean_rt::containers::TreeSetExt;
    crate::data::vocab::expr_odb::fvar_id_set_insert(FVarIdSet::empty(), FVarId::from_obj(id))
        .into_obj()
}

/// `Expr.appFnCleanup e h`: the function of an application, without annotations.
#[lean_obj::lean_export(
    "Lean.Expr.appFnCleanup",
    erased = [1],
    boxed,
    red_arg(x0 borrowed),
    red_arg_boxed,
    types(x0 = "&lean_types::lean::expr::Expr")
)]
pub fn app_fn_cleanup(e: impl std::borrow::Borrow<Expr>) -> Expr {
    // `h : e.isApp`: an application (tag 5), its function in field 0
    let o = e.borrow().as_obj();
    assert_eq!(o.tag(), Some(5), "appFnCleanup of a non-application");
    let f = o.ctor().expect("an application").field(0);
    super::expr2::cleanup_annotations(Expr::cast_ref(f).clone())
}
/// `Expr.getArg!' e i n` (src/Lean/Expr.lean:1301): `getRevArg!' e (n - i - 1)`, `Nat`
/// subtraction truncating at zero.
#[lean_obj::lean_export("Lean.Expr.getArg!'", boxed)]
pub fn get_arg_bang_prime(e: &Expr, i: &Nat, n: &Nat) -> Expr {
    // An index past `u64` names no argument of a real application: `getRevArg!'`'s panic.
    let r = match (n.to_u64(), i.to_u64()) {
        (Some(n), Some(i)) => n.saturating_sub(i).saturating_sub(1),
        (Some(_), None) => 0,
        (None, _) => u64::MAX,
    };
    get_rev_arg_bang_prime(e, Nat::from_u64(r))
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, obj};
    lean_obj::import! {
        pap fn p_l_lean_binderinfo_hash_boxed_0() -> lean_obj::closure::Closure = "l_Lean_BinderInfo_hash___boxed" / 1;
        pap fn p_l_lean_expr_hash_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Expr_hash___boxed" / 1;
        pap fn p_l_lean_instcoeexprexprstructeq_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instCoeExprExprStructEq___lam__0___boxed" / 1;
        pap fn p_l_lean_instreprdata_1_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instReprData__1___lam__0___boxed" / 2;
        pap fn p_l_lean_literal_hash_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Literal_hash___boxed" / 1;
        pap fn p_l_lean_name_reprprec_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Name_reprPrec___boxed" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Expr.instHashable", module = "Lean.Expr")] pub c_l_lean_expr_insthashable "Lean.Expr.instHashable" = { obj(p_l_lean_expr_hash_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instCoeExprExprStructEq", module = "Lean.Expr")] pub c_l_lean_instcoeexprexprstructeq "Lean.instCoeExprExprStructEq" = { obj(p_l_lean_instcoeexprexprstructeq_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instHashableBinderInfo", module = "Lean.Expr")] pub c_l_lean_insthashablebinderinfo "Lean.instHashableBinderInfo" = { obj(p_l_lean_binderinfo_hash_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instHashableLiteral", module = "Lean.Expr")] pub c_l_lean_insthashableliteral "Lean.instHashableLiteral" = { obj(p_l_lean_literal_hash_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instLTLiteral", module = "Lean.Expr")] pub c_l_lean_instltliteral "Lean.instLTLiteral" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instReprData_1", module = "Lean.Expr")] pub c_l_lean_instreprdata_1 "Lean.instReprData_1" = { obj(p_l_lean_instreprdata_1_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instReprFVarId", module = "Lean.Expr")] pub c_l_lean_instreprfvarid "Lean.instReprFVarId" = { c_l_lean_instreprfvarid_closed_0() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_instreprfvarid_closed_0 "Lean.instReprFVarId._closed_0" = { obj(p_l_lean_name_reprprec_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instReprMVarId", module = "Lean.Expr")] pub c_l_lean_instreprmvarid "Lean.instReprMVarId" = { c_l_lean_instreprfvarid_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.MData.empty", module = "Lean.Expr")] pub c_l_lean_mdata_empty "Lean.MData.empty" = { boxed(0) } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "expr/derived.rs"]
pub mod derived;
