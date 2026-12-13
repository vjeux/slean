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
    let m = lean_calls::init::util::mk_panic_message_with_decl(
        &LString::new("Lean.Expr"),
        &LString::new(decl),
        Nat::small(line),
        Nat::small(col),
        &LString::new(msg),
    );
    lean_calls::init::prelude::panic_core(&inhabited_expr(), m)
}
/// `args[i]!` past the end of an array of expressions (`lean_array_get_panic`): the runtime's
/// message, then the default expression.
pub(crate) fn expr_out_of_bounds() -> Expr {
    lean_calls::init::prelude::panic_core(
        &inhabited_expr(),
        LString::new("Error: index out of bounds"),
    )
}

// ----- BinderInfo -----

/// `BinderInfo.hash`.
pub fn binder_info_hash(bi: BinderInfo) -> u64 {
    match bi {
        BinderInfo::Default => 947,
        BinderInfo::Implicit => 1019,
        BinderInfo::StrictImplicit => 1087,
        BinderInfo::InstImplicit => 1153,
    }
}
/// `BinderInfo.isExplicit`.
pub fn is_explicit(bi: BinderInfo) -> bool {
    bi == BinderInfo::Default
}
/// `BinderInfo.isInstImplicit`.
pub fn is_inst_implicit(bi: BinderInfo) -> bool {
    bi == BinderInfo::InstImplicit
}
/// `BinderInfo.isImplicit`.
pub fn is_implicit(bi: BinderInfo) -> bool {
    bi == BinderInfo::Implicit
}
/// `BinderInfo.isStrictImplicit`.
pub fn is_strict_implicit(bi: BinderInfo) -> bool {
    bi == BinderInfo::StrictImplicit
}

// ----- Expr.Data -----

/// `Expr.Data.hash`.
pub fn data_hash(c: u64) -> u64 {
    c as u32 as u64
}
/// `Expr.Data.approxDepth`.
pub fn data_approx_depth(c: u64) -> u8 {
    ((c >> 32) & 255) as u8
}
/// `Expr.Data.looseBVarRange`.
pub fn data_loose_bvar_range(c: u64) -> u32 {
    (c >> 44) as u32
}
/// `Expr.Data.hasFVar`.
pub fn data_has_fvar(c: u64) -> bool {
    (c >> 40) & 1 == 1
}
/// `Expr.Data.hasExprMVar`.
pub fn data_has_expr_mvar(c: u64) -> bool {
    (c >> 41) & 1 == 1
}
/// `Expr.Data.hasLevelMVar`.
pub fn data_has_level_mvar(c: u64) -> bool {
    (c >> 42) & 1 == 1
}
/// `Expr.Data.hasLevelParam`.
pub fn data_has_level_param(c: u64) -> bool {
    (c >> 43) & 1 == 1
}

// ----- the cached data of an expression -----

/// `Expr.ctorName e`.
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
pub fn hash(e: &Expr) -> u64 {
    e.hash()
}
/// `Expr.hasFVar e`.
pub fn has_fvar(e: &Expr) -> bool {
    e.has_fvar()
}
/// `Expr.hasExprMVar e`.
pub fn has_expr_mvar(e: &Expr) -> bool {
    e.has_expr_mvar()
}
/// `Expr.hasLevelMVar e`.
pub fn has_level_mvar(e: &Expr) -> bool {
    e.has_level_mvar()
}
/// `Expr.hasMVar e`.
pub fn has_mvar(e: &Expr) -> bool {
    e.has_expr_mvar() || e.has_level_mvar()
}
/// `Expr.hasLevelParam e`.
pub fn has_level_param(e: &Expr) -> bool {
    e.has_level_param()
}
/// `Expr.approxDepth e`.
pub fn approx_depth(e: &Expr) -> u32 {
    e.approx_depth() as u32
}
/// `Expr.looseBVarRange e`.
pub fn loose_bvar_range(e: &Expr) -> Nat {
    nat(e.loose_bvar_range() as u64)
}
/// `Expr.binderInfo e`: a binder's, else `default`.
pub fn binder_info(e: &Expr) -> BinderInfo {
    match e.view() {
        ExprView::ForallE { binder_info, .. } | ExprView::Lam { binder_info, .. } => binder_info,
        _ => BinderInfo::Default,
    }
}
/// `Expr.hashEx` (`lean_expr_hash`).
pub fn hash_ex(e: Expr) -> u64 {
    e.hash()
}
/// `Expr.hasFVarEx` (`lean_expr_has_fvar`).
pub fn has_fvar_ex(e: Expr) -> bool {
    e.has_fvar()
}
/// `Expr.hasExprMVarEx` (`lean_expr_has_expr_mvar`).
pub fn has_expr_mvar_ex(e: Expr) -> bool {
    e.has_expr_mvar()
}
/// `Expr.hasLevelMVarEx` (`lean_expr_has_level_mvar`).
pub fn has_level_mvar_ex(e: Expr) -> bool {
    e.has_level_mvar()
}
/// `Expr.hasLevelParamEx` (`lean_expr_has_level_param`).
pub fn has_level_param_ex(e: Expr) -> bool {
    e.has_level_param()
}
/// `Expr.looseBVarRangeEx` (`lean_expr_loose_bvar_range`).
pub fn loose_bvar_range_ex(e: Expr) -> u32 {
    e.loose_bvar_range()
}
/// `Expr.binderInfoEx` (`lean_expr_binder_info`).
pub fn binder_info_ex(e: Expr) -> BinderInfo {
    binder_info(&e)
}

// ----- constructors -----

/// `mkConst declName us`.
pub fn mk_const(n: Name, us: List<Level>) -> Expr {
    Expr::r#const(n, us)
}
/// `Literal.type l`: `Nat` or `String`.
pub fn literal_type(l: &Literal) -> Expr {
    match l.view() {
        LiteralView::NatVal { .. } => closed::C_NAT.get().clone(),
        _ => closed::C_STRING.get().clone(),
    }
}
/// `Literal.typeEx` (`lean_lit_type`).
pub fn literal_type_ex(l: Literal) -> Expr {
    literal_type(&l)
}
/// `mkBVar idx`.
pub fn mk_bvar(i: Nat) -> Expr {
    Expr::bvar(i)
}
/// `mkSort u`.
pub fn mk_sort(u: Level) -> Expr {
    Expr::sort(u)
}
/// `mkFVar fvarId`.
pub fn mk_fvar(f: FVarId) -> Expr {
    Expr::fvar(f)
}
/// `mkMVar mvarId`.
pub fn mk_mvar(m: MVarId) -> Expr {
    Expr::mvar(m)
}
/// `mkMData m e`.
pub fn mk_mdata(m: KVMap, e: Expr) -> Expr {
    Expr::mdata(m, e)
}
/// `mkProj structName idx struct`.
pub fn mk_proj(s: Name, i: Nat, e: Expr) -> Expr {
    Expr::proj(s, i, e)
}
/// `mkApp f a`.
pub fn mk_app(f: Expr, a: Expr) -> Expr {
    Expr::app(f, a)
}
/// `mkLambda x bi t b`.
pub fn mk_lambda(x: Name, bi: BinderInfo, t: Expr, b: Expr) -> Expr {
    Expr::lam(x, t, b, bi)
}
/// `mkForall x bi t b`.
pub fn mk_forall(x: Name, bi: BinderInfo, t: Expr, b: Expr) -> Expr {
    Expr::forall_e(x, t, b, bi)
}
fn unit_binder() -> Name {
    closed::UNDERSCORE.get().clone()
}
/// `mkSimpleThunkType type`: `Unit → type`.
pub fn mk_simple_thunk_type(t: Expr) -> Expr {
    Expr::forall_e(
        unit_binder(),
        closed::C_UNIT.get().clone(),
        t,
        BinderInfo::Default,
    )
}
/// `mkSimpleThunk type`: `fun _ : Unit => type`.
pub fn mk_simple_thunk(t: Expr) -> Expr {
    Expr::lam(
        unit_binder(),
        closed::C_UNIT.get().clone(),
        t,
        BinderInfo::Default,
    )
}
/// `mkLet x t v b nondep`.
pub fn mk_let(x: Name, t: Expr, v: Expr, b: Expr, nondep: bool) -> Expr {
    Expr::let_e(x, t, v, b, nondep)
}
/// `mkHave x t v b`.
pub fn mk_have(x: Name, t: Expr, v: Expr, b: Expr) -> Expr {
    Expr::let_e(x, t, v, b, true)
}
/// `mkAppB f a b`.
pub fn mk_app_b(f: Expr, a: Expr, b: Expr) -> Expr {
    Expr::app(Expr::app(f, a), b)
}
/// `mkApp2 f a b`.
pub fn mk_app2(f: Expr, a: Expr, b: Expr) -> Expr {
    mk_app_b(f, a, b)
}
fn apps(f: Expr, args: Vec<Expr>) -> Expr {
    args.into_iter().fold(f, Expr::app)
}
/// `mkApp3`.
pub fn mk_app3(f: Expr, a: Expr, b: Expr, c: Expr) -> Expr {
    apps(f, vec![a, b, c])
}
/// `mkApp4`.
pub fn mk_app4(f: Expr, a: Expr, b: Expr, c: Expr, d: Expr) -> Expr {
    apps(f, vec![a, b, c, d])
}
/// `mkApp5`.
pub fn mk_app5(f: Expr, a: Expr, b: Expr, c: Expr, d: Expr, e: Expr) -> Expr {
    apps(f, vec![a, b, c, d, e])
}
/// `mkApp6`.
#[allow(clippy::too_many_arguments)]
pub fn mk_app6(f: Expr, a: Expr, b: Expr, c: Expr, d: Expr, e1: Expr, e2: Expr) -> Expr {
    apps(f, vec![a, b, c, d, e1, e2])
}
/// `mkApp7`.
#[allow(clippy::too_many_arguments)]
pub fn mk_app7(f: Expr, a: Expr, b: Expr, c: Expr, d: Expr, e1: Expr, e2: Expr, e3: Expr) -> Expr {
    apps(f, vec![a, b, c, d, e1, e2, e3])
}
/// `mkApp8`.
#[allow(clippy::too_many_arguments)]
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
pub fn mk_lit(l: Literal) -> Expr {
    Expr::lit(l)
}
/// `mkRawNatLit n`.
pub fn mk_raw_nat_lit(n: Nat) -> Expr {
    Expr::lit(Literal::nat_val(n))
}
/// `mkInstOfNatNat n`.
pub fn mk_inst_of_nat_nat(n: Expr) -> Expr {
    Expr::app(closed::C_INST_OF_NAT_NAT.get().clone(), n)
}
/// `mkNatLitCore n`: `OfNat.ofNat Nat n (instOfNatNat n)`.
pub fn mk_nat_lit_core(n: Expr) -> Expr {
    let of_nat = closed::C_OF_NAT_OF_NAT_0.get().clone();
    let inst = mk_inst_of_nat_nat(n.clone());
    apps(of_nat, vec![closed::C_NAT.get().clone(), n, inst])
}
/// `mkNatLit n`.
pub fn mk_nat_lit(n: Nat) -> Expr {
    mk_nat_lit_core(mk_raw_nat_lit(n))
}
/// `mkStrLit s`.
pub fn mk_str_lit(s: LString) -> Expr {
    Expr::lit(Literal::str_val(s))
}
/// `mkBVarEx` (`lean_expr_mk_bvar`).
pub fn mk_bvar_ex(i: Nat) -> Expr {
    Expr::bvar(i)
}
/// `mkFVarEx` (`lean_expr_mk_fvar`).
pub fn mk_fvar_ex(f: FVarId) -> Expr {
    Expr::fvar(f)
}
/// `mkSortEx` (`lean_expr_mk_sort`).
pub fn mk_sort_ex(u: Level) -> Expr {
    Expr::sort(u)
}
/// `mkConstEx` (`lean_expr_mk_const`).
pub fn mk_const_ex(c: Name, us: List<Level>) -> Expr {
    Expr::r#const(c, us)
}
/// `mkAppEx` (`lean_expr_mk_app`).
pub fn mk_app_ex(f: Expr, a: Expr) -> Expr {
    Expr::app(f, a)
}
/// `mkLambdaEx n d b bi` (`lean_expr_mk_lambda`).
pub fn mk_lambda_ex(n: Name, d: Expr, b: Expr, bi: BinderInfo) -> Expr {
    Expr::lam(n, d, b, bi)
}
/// `mkForallEx n d b bi` (`lean_expr_mk_forall`).
pub fn mk_forall_ex(n: Name, d: Expr, b: Expr, bi: BinderInfo) -> Expr {
    Expr::forall_e(n, d, b, bi)
}
/// `mkLetEx n t v b nondep` (`lean_expr_mk_let`).
pub fn mk_let_ex(n: Name, t: Expr, v: Expr, b: Expr, nondep: bool) -> Expr {
    Expr::let_e(n, t, v, b, nondep)
}
/// `mkLitEx` (`lean_expr_mk_lit`).
pub fn mk_lit_ex(l: Literal) -> Expr {
    Expr::lit(l)
}
/// `mkMDataEx` (`lean_expr_mk_mdata`).
pub fn mk_mdata_ex(m: KVMap, e: Expr) -> Expr {
    Expr::mdata(m, e)
}
/// `mkProjEx` (`lean_expr_mk_proj`).
pub fn mk_proj_ex(s: Name, i: Nat, e: Expr) -> Expr {
    Expr::proj(s, i, e)
}
/// `mkAppN f args`.
pub fn mk_app_n(f: Expr, args: &LArray<Expr>) -> Expr {
    args.iter().cloned().fold(f, Expr::app)
}
/// `mkAppRange f i j args`: `f args[i] .. args[j-1]` (`mkAppRangeAux`); each index past the end
/// panics as `args[i]!` does and applies the default expression.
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
pub fn mk_app_range_aux(n: &Nat, args: &LArray<Expr>, i: Nat, e: Expr) -> Expr {
    mk_app_range(e, i, n, args)
}
/// `mkAppRev fn revArgs`.
pub fn mk_app_rev(f: Expr, rev_args: &LArray<Expr>) -> Expr {
    let v: Vec<Expr> = rev_args.iter().cloned().collect();
    v.into_iter().rev().fold(f, Expr::app)
}

// ----- predicates -----

/// `Expr.isSort`.
pub fn is_sort(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Sort { .. })
}
/// `Expr.isType`: `Sort (succ _)`.
pub fn is_type(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Sort { u } if matches!(u.view(), LevelView::Succ { .. }))
}
/// `Expr.isType0`: `Sort 1`.
pub fn is_type0(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Sort { u }
        if matches!(u.view(), LevelView::Succ { a0 } if matches!(a0.view(), LevelView::Zero)))
}
/// `Expr.isProp`: `Sort 0`.
pub fn is_prop(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Sort { u } if matches!(u.view(), LevelView::Zero))
}
/// `Expr.isBVar`.
pub fn is_bvar(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Bvar { .. })
}
/// `Expr.isMVar`.
pub fn is_mvar(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Mvar { .. })
}
/// `Expr.isFVar`.
pub fn is_fvar(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Fvar { .. })
}
/// `Expr.isApp`.
pub fn is_app(e: &Expr) -> bool {
    matches!(e.view(), ExprView::App { .. })
}
/// `Expr.isProj`.
pub fn is_proj(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Proj { .. })
}
/// `Expr.isConst`.
pub fn is_const(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Const { .. })
}
/// `Expr.isConstOf e n`.
pub fn is_const_of(e: &Expr, n: &Name) -> bool {
    matches!(e.view(), ExprView::Const { decl_name, .. } if decl_name == n)
}
/// `Expr.isFVarOf e fvarId`.
pub fn is_fvar_of(e: &Expr, f: &FVarId) -> bool {
    matches!(e.view(), ExprView::Fvar { fvar_id } if fvar_id == f)
}
/// `Expr.isForall`.
pub fn is_forall(e: &Expr) -> bool {
    matches!(e.view(), ExprView::ForallE { .. })
}
/// `Expr.isLambda`.
pub fn is_lambda(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Lam { .. })
}
/// `Expr.isBinding`.
pub fn is_binding(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Lam { .. } | ExprView::ForallE { .. })
}
/// `Expr.isLet`.
pub fn is_let(e: &Expr) -> bool {
    matches!(e.view(), ExprView::LetE { .. })
}
/// `Expr.isHave`.
pub fn is_have(e: &Expr) -> bool {
    matches!(e.view(), ExprView::LetE { nondep: true, .. })
}
/// `Expr.isHaveEx` (`lean_expr_is_have`).
pub fn is_have_ex(e: Expr) -> bool {
    is_have(&e)
}
/// `Expr.isMData`.
pub fn is_mdata(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Mdata { .. })
}
/// `Expr.isLit`.
pub fn is_lit(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Lit { .. })
}
/// `Expr.isRawNatLit`.
pub fn is_raw_nat_lit(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Lit { a0 } if matches!(a0.view(), LiteralView::NatVal { .. }))
}
/// `Expr.rawNatLit? e`.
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
pub fn is_string_lit(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Lit { a0 } if matches!(a0.view(), LiteralView::StrVal { .. }))
}
/// `Expr.isCharLit`: `Char.ofNat n` with a raw literal.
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
    crate::panic::panic_with_pos(default, "Lean.Expr", decl, line, col, msg)
}
fn expr_default() -> Expr {
    super::expr_consts::inst_inhabited_expr()
}

/// `Expr.appFn! e`.
pub fn app_fn_bang(e: &Expr) -> Expr {
    match e.view() {
        ExprView::App { r#fn, .. } => r#fn.clone(),
        _ => accessor_panic(
            expr_default(),
            "Lean.Expr.appFn!",
            931,
            15,
            "application expected",
        ),
    }
}
/// `Expr.appArg! e`.
pub fn app_arg_bang(e: &Expr) -> Expr {
    match e.view() {
        ExprView::App { arg, .. } => arg.clone(),
        _ => accessor_panic(
            expr_default(),
            "Lean.Expr.appArg!",
            935,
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
pub fn app_fn_bang_prime(e: &Expr) -> Expr {
    match skip_mdata(e).view() {
        ExprView::App { r#fn, .. } => r#fn.clone(),
        _ => accessor_panic(
            expr_default(),
            "Lean.Expr.appFn!'",
            940,
            17,
            "application expected",
        ),
    }
}
/// `Expr.appArg!' e`: through metadata.
pub fn app_arg_bang_prime(e: &Expr) -> Expr {
    match skip_mdata(e).view() {
        ExprView::App { arg, .. } => arg.clone(),
        _ => accessor_panic(
            expr_default(),
            "Lean.Expr.appArg!'",
            945,
            17,
            "application expected",
        ),
    }
}
/// `Expr.sortLevel! e` (default `Level.zero`).
pub fn sort_level_bang(e: &Expr) -> Level {
    match e.view() {
        ExprView::Sort { u } => u.clone(),
        _ => accessor_panic(
            Level::from_obj(lean_obj::Obj::boxed(0)),
            "Lean.Expr.sortLevel!",
            957,
            14,
            "sort expected",
        ),
    }
}
/// `Expr.litValue! e`.
pub fn lit_value_bang(e: &Expr) -> Literal {
    match e.view() {
        ExprView::Lit { a0 } => a0.clone(),
        _ => accessor_panic(
            crate::derived::lean_inst_inhabited_literal_default(),
            "Lean.Expr.litValue!",
            961,
            13,
            "literal expected",
        ),
    }
}
/// `Expr.constName! e`.
pub fn const_name_bang(e: &Expr) -> Name {
    match e.view() {
        ExprView::Const { decl_name, .. } => decl_name.clone(),
        _ => accessor_panic(
            Name::anonymous(),
            "Lean.Expr.constName!",
            985,
            17,
            "constant expected",
        ),
    }
}
/// `Expr.constName? e`.
pub fn const_name_q(e: &Expr) -> LOption<Name> {
    match e.view() {
        ExprView::Const { decl_name, .. } => some(decl_name.clone()),
        _ => none(),
    }
}
/// `Expr.constName e`: else anonymous.
pub fn const_name(e: &Expr) -> Name {
    match e.view() {
        ExprView::Const { decl_name, .. } => decl_name.clone(),
        _ => Name::anonymous(),
    }
}
/// `Expr.constLevels! e`.
pub fn const_levels_bang(e: &Expr) -> List<Level> {
    match e.view() {
        ExprView::Const { us, .. } => us.clone(),
        _ => accessor_panic(
            List::nil(),
            "Lean.Expr.constLevels!",
            1005,
            18,
            "constant expected",
        ),
    }
}
/// `Expr.bvarIdx! e`.
pub fn bvar_idx_bang(e: &Expr) -> Nat {
    match e.view() {
        ExprView::Bvar { de_bruijn_index } => de_bruijn_index.clone(),
        _ => accessor_panic(
            Nat::small(0),
            "Lean.Expr.bvarIdx!",
            1009,
            16,
            "bvar expected",
        ),
    }
}
/// `Expr.fvarId! e` (default: the anonymous id).
pub fn fvar_id_bang(e: &Expr) -> FVarId {
    match e.view() {
        ExprView::Fvar { fvar_id } => fvar_id.clone(),
        _ => accessor_panic(
            FVarId::from_obj(lean_obj::Obj::boxed(0)),
            "Lean.Expr.fvarId!",
            1013,
            14,
            "fvar expected",
        ),
    }
}
/// `Expr.fvarId? e`.
pub fn fvar_id_q(e: &Expr) -> LOption<FVarId> {
    match e.view() {
        ExprView::Fvar { fvar_id } => some(fvar_id.clone()),
        _ => none(),
    }
}
/// `Expr.mvarId! e` (default: the anonymous id).
pub fn mvar_id_bang(e: &Expr) -> MVarId {
    match e.view() {
        ExprView::Mvar { mvar_id } => mvar_id.clone(),
        _ => accessor_panic(
            MVarId::from_obj(lean_obj::Obj::boxed(0)),
            "Lean.Expr.mvarId!",
            1021,
            14,
            "mvar expected",
        ),
    }
}
/// `Expr.bindingName! e`.
pub fn binding_name_bang(e: &Expr) -> Name {
    match e.view() {
        ExprView::ForallE { binder_name, .. } | ExprView::Lam { binder_name, .. } => {
            binder_name.clone()
        }
        _ => accessor_panic(
            Name::anonymous(),
            "Lean.Expr.bindingName!",
            1026,
            23,
            "binding expected",
        ),
    }
}
/// `Expr.bindingDomain! e`.
pub fn binding_domain_bang(e: &Expr) -> Expr {
    match e.view() {
        ExprView::ForallE { binder_type, .. } | ExprView::Lam { binder_type, .. } => {
            binder_type.clone()
        }
        _ => accessor_panic(
            expr_default(),
            "Lean.Expr.bindingDomain!",
            1031,
            23,
            "binding expected",
        ),
    }
}
/// `Expr.bindingBody! e`.
pub fn binding_body_bang(e: &Expr) -> Expr {
    match e.view() {
        ExprView::ForallE { body, .. } | ExprView::Lam { body, .. } => body.clone(),
        _ => accessor_panic(
            expr_default(),
            "Lean.Expr.bindingBody!",
            1036,
            23,
            "binding expected",
        ),
    }
}
/// `Expr.bindingInfo! e` (default `BinderInfo.default`).
pub fn binding_info_bang(e: &Expr) -> BinderInfo {
    match e.view() {
        ExprView::ForallE { binder_info, .. } | ExprView::Lam { binder_info, .. } => binder_info,
        _ => {
            accessor_panic(
                lean_obj::Obj::boxed(0),
                "Lean.Expr.bindingInfo!",
                1041,
                24,
                "binding expected",
            );
            BinderInfo::Default
        }
    }
}
/// `Expr.letName! e`.
pub fn let_name_bang(e: &Expr) -> Name {
    match e.view() {
        ExprView::LetE { decl_name, .. } => decl_name.clone(),
        _ => accessor_panic(
            Name::anonymous(),
            "Lean.Expr.letName!",
            1057,
            17,
            "let expression expected",
        ),
    }
}
/// `Expr.letType! e`.
pub fn let_type_bang(e: &Expr) -> Expr {
    match e.view() {
        ExprView::LetE { r#type, .. } => r#type.clone(),
        _ => accessor_panic(
            expr_default(),
            "Lean.Expr.letType!",
            1061,
            19,
            "let expression expected",
        ),
    }
}
/// `Expr.letValue! e`.
pub fn let_value_bang(e: &Expr) -> Expr {
    match e.view() {
        ExprView::LetE { value, .. } => value.clone(),
        _ => accessor_panic(
            expr_default(),
            "Lean.Expr.letValue!",
            1065,
            21,
            "let expression expected",
        ),
    }
}
/// `Expr.letBody! e`.
pub fn let_body_bang(e: &Expr) -> Expr {
    match e.view() {
        ExprView::LetE { body, .. } => body.clone(),
        _ => accessor_panic(
            expr_default(),
            "Lean.Expr.letBody!",
            1069,
            23,
            "let expression expected",
        ),
    }
}
/// `Expr.letNondep! e` (default `false`).
pub fn let_nondep_bang(e: &Expr) -> bool {
    match e.view() {
        ExprView::LetE { nondep, .. } => nondep,
        _ => {
            accessor_panic(
                lean_obj::Obj::boxed(0),
                "Lean.Expr.letNondep!",
                1073,
                27,
                "let expression expected",
            );
            false
        }
    }
}
/// `Expr.consumeMData e`.
pub fn consume_mdata(e: &Expr) -> Expr {
    skip_mdata(e).clone()
}
/// `Expr.mdataExpr! e`.
pub fn mdata_expr_bang(e: &Expr) -> Expr {
    match e.view() {
        ExprView::Mdata { expr, .. } => expr.clone(),
        _ => accessor_panic(
            expr_default(),
            "Lean.Expr.mdataExpr!",
            1081,
            17,
            "mdata expression expected",
        ),
    }
}
/// `Expr.projExpr! e`.
pub fn proj_expr_bang(e: &Expr) -> Expr {
    match e.view() {
        ExprView::Proj { r#struct, .. } => r#struct.clone(),
        _ => accessor_panic(
            expr_default(),
            "Lean.Expr.projExpr!",
            1085,
            18,
            "proj expression expected",
        ),
    }
}
/// `Expr.projIdx! e`.
pub fn proj_idx_bang(e: &Expr) -> Nat {
    match e.view() {
        ExprView::Proj { idx, .. } => idx.clone(),
        _ => accessor_panic(
            Nat::small(0),
            "Lean.Expr.projIdx!",
            1089,
            18,
            "proj expression expected",
        ),
    }
}
/// `Expr.getForallBody e`.
pub fn get_forall_body(e: &Expr) -> Expr {
    let mut e = e;
    while let ExprView::ForallE { body, .. } = e.view() {
        e = body;
    }
    e.clone()
}
/// `Expr.getForallBodyMaxDepth maxDepth e`.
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
pub fn get_app_fn(e: &Expr) -> Expr {
    app_fn(e).clone()
}
/// `Expr.getAppFn' e`: through metadata.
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
pub fn is_app_of_arity(e: &Expr, n: &Name, k: Nat) -> bool {
    of_arity(e, n, k.to_u64().unwrap_or(u64::MAX), false)
}
/// `Expr.isAppOfArity' e n k`: through metadata.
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
pub fn get_app_num_args(e: &Expr) -> Nat {
    nat(num_args(e) as u64)
}
/// `Expr.getAppNumArgs' e`: through metadata.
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
pub fn get_app_args(e: Expr) -> LArray<Expr> {
    LArray::from_vec(args(&e))
}
/// `Expr.getBoundedAppArgs maxArgs e`: the last (at most) `maxArgs` arguments.
pub fn get_bounded_app_args(max_args: Nat, e: Expr) -> LArray<Expr> {
    let all = args(&e);
    let k = (max_args.to_u64().unwrap_or(u64::MAX) as usize).min(all.len());
    LArray::from_vec(all[all.len() - k..].to_vec())
}
/// `Expr.getAppRevArgs e`.
pub fn get_app_rev_args(e: Expr) -> LArray<Expr> {
    let mut v = args(&e);
    v.reverse();
    LArray::from_vec(v)
}
/// `Expr.getAppFnArgs e`: the head constant's name (else anonymous) and the arguments.
pub fn get_app_fn_args(e: Expr) -> Prod<Name, LArray<Expr>> {
    Prod::new(const_name(app_fn(&e)), LArray::from_vec(args(&e)))
}
/// `Expr.stripArgsN e n`.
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
pub fn get_app_prefix(e: &Expr, n: &Nat) -> Expr {
    let k = (num_args(e) as u64).saturating_sub(n.to_u64().unwrap_or(u64::MAX));
    strip_args_n(e, nat(k))
}
/// `Expr.getRevArgD e i v`.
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
            // `| _, _ => panic! "invalid index"` (Expr.lean 1287:20)
            _ => return expr_panic("Lean.Expr.getRevArg!", 1287, 20, "invalid index"),
        }
    }
}
/// `Expr.getRevArg!' e i`: through metadata.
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
            // `| _, _ => panic! "invalid index"` (Expr.lean 1294:20)
            _ => return expr_panic("Lean.Expr.getRevArg!'", 1294, 20, "invalid index"),
        }
    }
}
/// `Expr.hasLooseBVars e`.
pub fn has_loose_bvars(e: &Expr) -> bool {
    e.loose_bvar_range() > 0
}
/// `Expr.isArrow e`.
pub fn is_arrow(e: &Expr) -> bool {
    matches!(e.view(), ExprView::ForallE { body, .. } if body.loose_bvar_range() == 0)
}

// ----- The constructors with their computed `data` (`Expr.data`, `_override`) -----
//
// Each builds the constructor object (`Lean.Expr.<c>._impl`: the fields, then the `data` word at
// scalar offset 0, then a binder's `BinderInfo` or a `let`'s `nondep` byte at offset 8) with the
// `data` of Lean/Expr.lean's computed field, as the compiled `Lean.Expr.<c>._override` does.
// They must not call `Expr::<c>`, which is the compiled override's symbol.

use lean_types::hash_eq::mix_hash;

/// `UInt64.ofNat n`: `n` modulo 2^64 (its lowest limb when big).
fn u64_of_nat(n: &Nat) -> u64 {
    match n.to_u64() {
        Some(v) => v,
        None => n.limbs().and_then(|l| l.first().copied()).unwrap_or(0),
    }
}

/// `Expr.mkData h looseBVarRange approxDepth hasFVar hasExprMVar hasLevelMVar hasLevelParam`: the hash a
/// `UInt64` until v4.36 (its low 32 bits kept), a `UInt32` from v4.37 (spec 036 FR3).
#[allow(clippy::too_many_arguments)]
fn mk_data(h: u64, range: Nat, depth: u32, fv: bool, em: bool, lm: bool, lp: bool) -> u64 {
    lean_calls::lean::expr::mk_data(h as _, range, depth, fv, em, lm, lp)
}

/// v4.37's `Expr.data` hashes (Lean/Expr.lean, spec 036 FR3): `mixHash32` over the children's 32-bit
/// hashes, where v4.36 mixed `UInt64`s.
const V4_37: bool = slean_version::HAS_EXPR_APP_MIX_HASH;

/// `mixHash32` (`lean_uint32_mix_hash`).
fn mix32(h: u32, k: u32) -> u32 {
    slean_leanobj::expr::uint32_mix_hash(h, k)
}

fn ctor_expr<const N: usize>(tag: u8, fields: [lean_obj::Obj; N], data: u64) -> Expr {
    Expr::from_obj(
        lean_obj::Obj::new_ctor(tag, fields, 8)
            .u64(0, data)
            .finish(),
    )
}

fn ctor_expr_byte<const N: usize>(tag: u8, fields: [lean_obj::Obj; N], data: u64, b: u8) -> Expr {
    Expr::from_obj(
        lean_obj::Obj::new_ctor(tag, fields, 9)
            .u64(0, data)
            .u8(8, b)
            .finish(),
    )
}

/// `hash fvarId` (the derived `instHashableFVarId`: `mixHash 0 (hash id.name)`).
fn fvar_id_hash(id: &FVarId) -> u64 {
    mix_hash(0, id.name().hash())
}

/// `hash mvarId` (the derived `instHashableMVarId`: `mixHash 0 (hash id.name)`).
fn mvar_id_hash(id: &MVarId) -> u64 {
    mix_hash(0, id.name().hash())
}

/// `Expr.bvar idx`.
pub fn bvar_override(idx: Nat) -> Expr {
    let h = mix_hash(7, u64_of_nat(&idx));
    let range = Nat::add(&idx, &Nat::small(1));
    let d = mk_data(h, range, 0, false, false, false, false);
    ctor_expr(0, [idx.into_obj()], d)
}

/// `Expr.fvar fvarId`.
pub fn fvar_override(id: FVarId) -> Expr {
    let h = mix_hash(13, fvar_id_hash(&id));
    let d = mk_data(h, Nat::small(0), 0, true, false, false, false);
    ctor_expr(1, [id.into_obj()], d)
}

/// `Expr.mvar mvarId`.
pub fn mvar_override(id: MVarId) -> Expr {
    let h = mix_hash(17, mvar_id_hash(&id));
    let d = mk_data(h, Nat::small(0), 0, false, true, false, false);
    ctor_expr(2, [id.into_obj()], d)
}

/// `Expr.sort u`.
pub fn sort_override(u: Level) -> Expr {
    let h = mix_hash(11, super::level::hash(&u));
    let d = mk_data(
        h,
        Nat::small(0),
        0,
        false,
        false,
        super::level::has_mvar(&u),
        super::level::has_param(&u),
    );
    ctor_expr(3, [u.into_obj()], d)
}

/// `Expr.const declName us`: `hash us` is `List.foldl (mixHash · <| hash ·) 7`.
pub fn const_override(n: Name, us: List<Level>) -> Expr {
    let mut hl: u64 = 7;
    let mut lm = false;
    let mut lp = false;
    for u in us.iter() {
        hl = mix_hash(hl, super::level::hash(u));
        lm = lm || super::level::has_mvar(u);
        lp = lp || super::level::has_param(u);
    }
    let h = mix_hash(5, mix_hash(n.hash(), hl));
    let d = mk_data(h, Nat::small(0), 0, false, false, lm, lp);
    ctor_expr(4, [n.into_obj(), us.into_obj()], d)
}

/// `Expr.app f a`: `mkAppData f.data a.data`.
pub fn app_override(f: Expr, a: Expr) -> Expr {
    let d = lean_calls::lean::expr::mk_app_data(f.data(), a.data());
    ctor_expr(5, [f.into_obj(), a.into_obj()], d)
}

/// The data of a binder over `t` and `b` (`mkDataForBinder`); v4.37 seeds its hash with `seed` (29 for
/// `lam`, 31 for `forallE`).
fn binder_data(seed: u32, t: &Expr, b: &Expr) -> u64 {
    let d = (t.approx_depth() as u32).max(b.approx_depth() as u32) + 1;
    let h = if V4_37 {
        mix32(mix32(seed, t.hash() as u32), b.hash() as u32) as u64
    } else {
        mix_hash(d as u64, mix_hash(t.hash(), b.hash()))
    };
    let range = (t.loose_bvar_range() as u64).max((b.loose_bvar_range() as u64).saturating_sub(1));
    mk_data(
        h,
        Nat::from_u64(range),
        d,
        t.has_fvar() || b.has_fvar(),
        t.has_expr_mvar() || b.has_expr_mvar(),
        t.has_level_mvar() || b.has_level_mvar(),
        t.has_level_param() || b.has_level_param(),
    )
}

/// `Expr.lam binderName binderType body binderInfo`.
pub fn lam_override(n: Name, t: Expr, b: Expr, bi: BinderInfo) -> Expr {
    let d = binder_data(29, &t, &b);
    ctor_expr_byte(6, [n.into_obj(), t.into_obj(), b.into_obj()], d, bi as u8)
}

/// `Expr.forallE binderName binderType body binderInfo`.
pub fn forall_e_override(n: Name, t: Expr, b: Expr, bi: BinderInfo) -> Expr {
    let d = binder_data(31, &t, &b);
    ctor_expr_byte(7, [n.into_obj(), t.into_obj(), b.into_obj()], d, bi as u8)
}

/// `Expr.letE declName type value body nondep` (`mkDataForLet`).
pub fn let_e_override(n: Name, t: Expr, v: Expr, b: Expr, nondep: bool) -> Expr {
    let d = (t.approx_depth() as u32)
        .max(v.approx_depth() as u32)
        .max(b.approx_depth() as u32)
        + 1;
    let h = if V4_37 {
        let seed = if nondep { 41 } else { 37 };
        mix32(
            mix32(mix32(seed, t.hash() as u32), v.hash() as u32),
            b.hash() as u32,
        ) as u64
    } else {
        mix_hash(d as u64, mix_hash(t.hash(), mix_hash(v.hash(), b.hash())))
    };
    let range = (t.loose_bvar_range() as u64)
        .max(v.loose_bvar_range() as u64)
        .max((b.loose_bvar_range() as u64).saturating_sub(1));
    let data = mk_data(
        h,
        Nat::from_u64(range),
        d,
        t.has_fvar() || v.has_fvar() || b.has_fvar(),
        t.has_expr_mvar() || v.has_expr_mvar() || b.has_expr_mvar(),
        t.has_level_mvar() || v.has_level_mvar() || b.has_level_mvar(),
        t.has_level_param() || v.has_level_param() || b.has_level_param(),
    );
    ctor_expr_byte(
        8,
        [n.into_obj(), t.into_obj(), v.into_obj(), b.into_obj()],
        data,
        nondep as u8,
    )
}

/// `Expr.lit l`.
pub fn lit_override(l: Literal) -> Expr {
    let h = mix_hash(3, crate::vocab::expr_odb::literal_hash(&l));
    let d = mk_data(h, Nat::small(0), 0, false, false, false, false);
    ctor_expr(9, [l.into_obj()], d)
}

/// `Expr.mdata data expr`.
pub fn mdata_override(m: KVMap, e: Expr) -> Expr {
    let d = e.approx_depth() as u32 + 1;
    let h = if V4_37 {
        mix32(19, e.hash() as u32) as u64
    } else {
        mix_hash(d as u64, e.hash())
    };
    let data = mk_data(
        h,
        Nat::from_u64(e.loose_bvar_range() as u64),
        d,
        e.has_fvar(),
        e.has_expr_mvar(),
        e.has_level_mvar(),
        e.has_level_param(),
    );
    ctor_expr(10, [m.into_obj(), e.into_obj()], data)
}

/// `Expr.proj typeName idx struct`.
pub fn proj_override(s: Name, i: Nat, e: Expr) -> Expr {
    let d = e.approx_depth() as u32 + 1;
    let h = if V4_37 {
        let si = mix_hash(23, mix_hash(s.hash(), u64_of_nat(&i)));
        mix32(si as u32, e.hash() as u32) as u64
    } else {
        mix_hash(
            d as u64,
            mix_hash(s.hash(), mix_hash(u64_of_nat(&i), e.hash())),
        )
    };
    let data = mk_data(
        h,
        Nat::from_u64(e.loose_bvar_range() as u64),
        d,
        e.has_fvar(),
        e.has_expr_mvar(),
        e.has_level_mvar(),
        e.has_level_param(),
    );
    ctor_expr(11, [s.into_obj(), i.into_obj(), e.into_obj()], data)
}

// ----- Sets of identifiers and the application-spine helpers -----

type FVarIdSet = lean_types::lean_std::data::tree_set::basic::TreeSet<FVarId>;

/// `instSingletonFVarIdFVarIdSet`'s function: `fun fvarId => ∅.insert fvarId`.
pub fn inst_singleton_fvar_id_fvar_id_set_lam_0(id: lean_obj::Obj) -> lean_obj::Obj {
    use lean_containers::TreeSetExt;
    crate::vocab::expr_odb::fvar_id_set_insert(FVarIdSet::empty(), FVarId::from_obj(id)).into_obj()
}

/// `Expr.appFnCleanup e h`: the function of an application, without annotations.
pub fn app_fn_cleanup(e: impl std::borrow::Borrow<Expr>) -> Expr {
    // `h : e.isApp`: an application (tag 5), its function in field 0
    let o = e.borrow().as_obj();
    assert_eq!(o.tag(), Some(5), "appFnCleanup of a non-application");
    let f = o.ctor().expect("an application").field(0);
    super::expr2::cleanup_annotations(Expr::cast_ref(f).clone())
}
/// `Expr.getArg!' e i n` (src/Lean/Expr.lean:1301): `getRevArg!' e (n - i - 1)`, `Nat`
/// subtraction truncating at zero.
pub fn get_arg_bang_prime(e: &Expr, i: &Nat, n: &Nat) -> Expr {
    // An index past `u64` names no argument of a real application: `getRevArg!'`'s panic.
    let r = match (n.to_u64(), i.to_u64()) {
        (Some(n), Some(i)) => n.saturating_sub(i).saturating_sub(1),
        (Some(_), None) => 0,
        (None, _) => u64::MAX,
    };
    get_rev_arg_bang_prime(e, Nat::from_u64(r))
}
