//! Helpers the ports of this crate share: names and closed expressions built once
//! (`tactic_do_name!`, `expr!`; spec 002 FR16), the `MetaM` handle under a `TacticM` one, Lean's `panic!`,
//! the `mkConst`/`mkApp` shapes the proof-mode code writes, and the `binderIdent` patterns.

use lean_obj::{LArray, LString, Nat, Obj};
use lean_types::List;
use lean_types::init::prelude::{Name, NameApi, Syntax, SyntaxView};
use lean_types::lean::expr::{Expr, ExprApi, ExprView};
use lean_types::lean::level::Level;
use lean_types::monad::{MetaM, TacticM};
use lean_types::prelude::*;

/// `match_expr e with | c a₁ … aₙ => …`: the `n` arguments of an application of the constant `c`,
/// annotations cleaned up at each step (`cleanupAnnotations`, `appFnCleanup`).
pub fn match_expr(e: &Expr, c: &Name, n: usize) -> Option<Vec<Expr>> {
    let mut e = crate::data::vocab::expr2::cleanup_annotations(e.clone());
    let mut args = Vec::with_capacity(n);
    for _ in 0..n {
        let (f, a) = match e.view() {
            ExprView::App { r#fn, arg } => (r#fn.clone(), arg.clone()),
            _ => return None,
        };
        args.push(a);
        e = crate::data::vocab::expr2::cleanup_annotations(f);
    }
    if !matches!(e.view(), ExprView::Const { decl_name, .. } if name_eq(decl_name, c)) {
        return None;
    }
    args.reverse();
    Some(args)
}

/// The name with these dot-separated string components (`Name.mkStr` of each).
pub fn make_name(s: &str) -> Name {
    // `Name.anonymous` is the scalar 0.
    let anonymous = Name::from_obj(Obj::boxed(0));
    s.split('.')
        .fold(anonymous, |n, c| Name::str(n, LString::new(c)))
}

/// `tactic_do_name!(SPRED = "Std.Do.SPred")`: a `LeanLazy<Name>` built on first use (a closed term).
#[macro_export]
macro_rules! tactic_do_name {
    ($($id:ident = $s:literal),* $(,)?) => {$(
        static $id: lean_obj::statics::LeanLazy<lean_types::init::prelude::Name> =
            lean_obj::statics::LeanLazy::new(|| $crate::tactic_do::util::make_name($s));
    )*};
}

/// `expr!(TRUE = "True")`: `mkConst c []` as a `LeanLazy<Expr>` built on first use (a closed
/// term).
#[macro_export]
macro_rules! cexpr {
    ($($id:ident = $s:literal),* $(,)?) => {$(
        static $id: lean_obj::statics::LeanLazy<lean_types::lean::expr::Expr> =
            lean_obj::statics::LeanLazy::new(|| $crate::tactic_do::util::mk_const0(&$crate::tactic_do::util::make_name($s)));
    )*};
}

/// The `MetaM` handle under a `TacticM` one.
pub fn meta<'a, 'b>(t: &'a mut TacticM<'b>) -> &'a mut MetaM<'b> {
    t.inner_mut().inner_mut()
}

/// `mkConst c []`.
pub fn mk_const0(c: &Name) -> Expr {
    Expr::r#const(c.clone(), List::nil())
}

/// `mkConst c [u]`.
pub fn mk_const1(c: &Name, u: &Level) -> Expr {
    Expr::r#const(c.clone(), List::cons(u.clone(), List::nil()))
}

/// `mkConst c [u, v]`.
pub fn mk_const2(c: &Name, u: &Level, v: &Level) -> Expr {
    Expr::r#const(
        c.clone(),
        List::cons(u.clone(), List::cons(v.clone(), List::nil())),
    )
}

/// `mkConst c us`.
pub fn mk_const_levels(c: &Name, us: &List<Level>) -> Expr {
    Expr::r#const(c.clone(), us.clone())
}

/// `mkAppN f args`.
pub fn mk_app_n(f: Expr, args: &[Expr]) -> Expr {
    args.iter().cloned().fold(f, Expr::app)
}

/// `mkAppN (mkConst c [u]) args`.
pub fn app_c1(c: &Name, u: &Level, args: &[Expr]) -> Expr {
    mk_app_n(mk_const1(c, u), args)
}

/// `Level.succ u`.
pub fn succ(u: &Level) -> Level {
    Level::succ(u.clone())
}

/// `e.getAppFn`.
pub fn get_app_fn(e: &Expr) -> &Expr {
    let mut f = e;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
    }
    f
}

/// `e.getAppArgs`.
pub fn get_app_args(e: &Expr) -> Vec<Expr> {
    let mut args = Vec::new();
    let mut f = e;
    while let ExprView::App { r#fn, arg } = f.view() {
        args.push(arg.clone());
        f = r#fn;
    }
    args.reverse();
    args
}

/// `e.getAppNumArgs`.
pub fn get_app_num_args(e: &Expr) -> usize {
    let mut n = 0;
    let mut f = e;
    while let ExprView::App { r#fn, .. } = f.view() {
        n += 1;
        f = r#fn;
    }
    n
}

/// `e.isAppOfArity c n`.
pub fn is_app_of_arity(e: &Expr, c: &Name, n: usize) -> bool {
    let mut k = 0;
    let mut f = e;
    while let ExprView::App { r#fn, .. } = f.view() {
        k += 1;
        f = r#fn;
    }
    k == n && matches!(f.view(), ExprView::Const { decl_name, .. } if name_eq(decl_name, c))
}

/// `e.isAppOf c`.
pub fn is_app_of(e: &Expr, c: &Name) -> bool {
    matches!(get_app_fn(e).view(), ExprView::Const { decl_name, .. } if name_eq(decl_name, c))
}

/// `e.isConstOf c`.
pub fn is_const_of(e: &Expr, c: &Name) -> bool {
    matches!(e.view(), ExprView::Const { decl_name, .. } if name_eq(decl_name, c))
}

/// `e.constLevels!` of a constant (`[]` otherwise, where Lean panics).
pub fn const_levels(e: &Expr) -> List<Level> {
    match e.view() {
        ExprView::Const { us, .. } => us.clone(),
        _ => List::nil(),
    }
}

/// `us[0]!`: the first level (`Level.zero`, the default, when there is none).
pub fn first_level(us: &List<Level>) -> Level {
    us.iter().next().cloned().unwrap_or_else(Level::zero)
}

/// `e.app2? c`: the two arguments of `c a b`.
pub fn app2_q(e: &Expr, c: &Name) -> Option<(Expr, Expr)> {
    if !is_app_of_arity(e, c, 2) {
        return None;
    }
    let args = get_app_args(e);
    Some((args[0].clone(), args[1].clone()))
}

/// `e.app3? c`: the three arguments of `c a b d`.
pub fn app3_q(e: &Expr, c: &Name) -> Option<(Expr, Expr, Expr)> {
    if !is_app_of_arity(e, c, 3) {
        return None;
    }
    let args = get_app_args(e);
    Some((args[0].clone(), args[1].clone(), args[2].clone()))
}

/// `e.consumeMData`.
pub fn consume_mdata(e: &Expr) -> Expr {
    let mut e = e;
    while let ExprView::Mdata { expr, .. } = e.view() {
        e = expr;
    }
    e.clone()
}

/// `n₁ == n₂` (`Name.beq`).
pub fn name_eq(a: &Name, b: &Name) -> bool {
    crate::tactic::calls::name_beq(a, b)
}

/// `n.hasMacroScopes`.
pub fn has_macro_scopes(n: &Name) -> bool {
    crate::tactic::calls::has_macro_scopes(n)
}

/// `f.betaRev revArgs` (`useZeta := false`, `preserveMData := false`).
pub fn beta_rev(f: Expr, rev_args: &[Expr]) -> Expr {
    crate::data::vocab::expr2::beta_rev(f, &LArray::from_vec(rev_args.to_vec()), false, false)
}

/// `f.beta args`.
pub fn beta(f: Expr, args: &[Expr]) -> Expr {
    let rev: Vec<Expr> = args.iter().rev().cloned().collect();
    beta_rev(f, &rev)
}

/// `e.instantiate1 subst`.
pub fn instantiate1(e: &Expr, subst: &Expr) -> Expr {
    crate::tactic::calls::instantiate1(e, subst)
}

/// `n` as a `Nat`.
pub fn nat(n: usize) -> Nat {
    Nat::small(n)
}

tactic_do_name!(BINDER_IDENT_KIND = "Lean.binderIdent");

/// `(binderIdent| $name:ident)`: the identifier of a `binderIdent` node that holds one.
pub fn binder_ident_ident(stx: &Syntax) -> Option<Syntax> {
    // `binderIdent := ident <|> hole`: a node of kind `Lean.binderIdent` with one argument.
    match stx.view() {
        SyntaxView::Node { kind, args, .. }
            if args.len() == 1 && name_eq(kind, BINDER_IDENT_KIND.get()) =>
        {
            let a = args.get(0).cloned().unwrap();
            matches!(a.view(), SyntaxView::Ident { .. }).then_some(a)
        }
        _ => None,
    }
}

/// `panic! msg` with the position Lean's `panic!` reports (`mkPanicMessageWithDecl`): the
/// message, then the default value the caller returns.
pub fn panic_at(module: &str, decl: &str, line: usize, col: usize, msg: &str) {
    let msg = slean_init::system::init::util::mk_panic_message_with_decl(
        &LString::new(module),
        &LString::new(decl),
        Nat::small(line),
        Nat::small(col),
        &LString::new(msg),
    );
    crate::tactic::calls::lean_panic(msg.as_str());
}

/// `toString e` for an expression (`Expr.dbgToString`).
pub fn expr_to_string(e: &Expr) -> String {
    slean_leanobj::print::dbg_to_string(e).as_str().to_string()
}

/// `withLocalDeclD n ty k`.
pub fn with_local_decl_d<R>(
    m: &mut MetaM<'_>,
    n: Name,
    ty: Expr,
    k: impl FnOnce(&mut MetaM<'_>, Expr) -> crate::meta::imports::MetaResult<R>,
) -> crate::meta::imports::MetaResult<R> {
    use crate::meta::basic::MetaOps;
    m.with_local_decl(n, lean_types::lean::expr::BinderInfo::Default, ty, k)
}

/// `withLocalDeclD n ty k` with a `TacticM` continuation: `k` runs in the `MetaM` context that
/// `withLocalDeclD` builds (the new local declaration and its local instances).
pub fn with_local_decl_d_tactic<R>(
    t: &mut TacticM<'_>,
    n: Name,
    ty: Expr,
    k: impl FnOnce(&mut TacticM<'_>, Expr) -> crate::meta::imports::MetaResult<R>,
) -> crate::meta::imports::MetaResult<R> {
    use crate::meta::basic::MetaOps;
    use crate::tactic::runtime::TacticOps;
    let (ctx, x) = with_local_decl_d(meta(t), n, ty, |m, x| Ok((m.context().clone(), x)))?;
    t.with_meta_ctx(&ctx, |t| k(t, x))
}

/// `mkFreshExprSyntheticOpaqueMVar ty` (anonymous).
pub fn mk_synthetic_opaque(m: &mut MetaM<'_>, ty: Expr) -> crate::meta::imports::MetaResult<Expr> {
    crate::tactic::calls::mk_fresh_expr_synthetic_opaque_mvar(m, ty, Name::anonymous())
}

/// `e.mvarId!`.
pub fn mvar_id_bang(e: &Expr) -> lean_types::lean::expr::MVarId {
    match e.view() {
        ExprView::Mvar { mvar_id } => mvar_id.clone(),
        _ => unreachable!("mvarId!: a metavariable expected"),
    }
}

/// `stx.isOfKind k`.
pub fn is_of_kind(stx: &Syntax, k: &Name) -> bool {
    crate::tactic::syntax::is_of_kind(stx, k)
}

/// `stx[i]`.
pub fn arg(stx: &Syntax, i: usize) -> Syntax {
    crate::tactic::syntax::arg(stx, i)
}

/// `stx.getArgs`.
pub fn args(stx: &Syntax) -> LArray<Syntax> {
    crate::tactic::syntax::args(stx)
}

/// `Syntax.matchesNull stx n`: a null node with `n` arguments.
pub fn matches_null(stx: &Syntax, n: usize) -> bool {
    crate::tactic::syntax::is_node_of(stx, crate::tactic::syntax::null_kind(), n)
}

/// `$[...]?` on an optional node of `k` arguments: its argument `i` when present.
pub fn optional_arg(stx: &Syntax, i: usize) -> Option<Syntax> {
    if crate::tactic::syntax::num_args(stx) == 0 {
        None
    } else {
        Some(arg(stx, i))
    }
}

/// Builds the closed terms of the slean-tactic helpers these ports call (`init_ports`, once):
/// every generated entry runs it first.
pub fn init() {
    crate::tactic::init_ports();
}

/// What `trySynthInstance` answers.
pub enum TrySynth {
    Some(Expr),
    None,
    Undef,
}

/// `trySynthInstance type` (through the compiled symbol: elaborator core's port when it is
/// switched on).
pub fn try_synth_instance(
    m: &mut MetaM<'_>,
    ty: Expr,
) -> crate::meta::imports::MetaResult<TrySynth> {
    use lean_types::lean::data::l_option::LOptionView;
    let r = crate::meta::synth_instance::exports::try_synth_instance(
        m,
        ty,
        lean_types::Option::none(),
    )?;
    Ok(match r.view() {
        LOptionView::Some { a0 } => TrySynth::Some(a0.clone()),
        LOptionView::None => TrySynth::None,
        _ => TrySynth::Undef,
    })
}

/// `u matches .zero` (the constructor itself, not `Level.isZero`'s normalization).
pub fn level_is_zero(u: &lean_types::lean::level::Level) -> bool {
    matches!(u.view(), lean_types::lean::level::LevelView::Zero)
}

/// `withConfig f k` at `MetaM`: `k` with the configuration replaced by `f config` (its key
/// recomputed by `Config.toConfigWithKey`).
pub fn with_config<R>(
    m: &mut MetaM<'_>,
    f: impl FnOnce(lean_types::lean::meta::basic::Config) -> lean_types::lean::meta::basic::Config,
    k: impl FnOnce(&mut MetaM<'_>) -> R,
) -> R {
    use lean_types::lean::meta::basic::{ConfigWithKeyApi, ContextApi};
    let config = m.ctx().keyed_config().config().clone();
    let keyed = crate::meta::basic_state::exports::config_to_config_with_key(f(config));
    let ctx = crate::core::rt::core_m::copy_of(m.ctx()).with_keyed_config(keyed);
    m.with_ctx(&ctx, k)
}

/// `approxDefEq k` at `MetaM`: `foApprox`, `ctxApprox` and `quasiPatternApprox` on.
pub fn approx_def_eq<R>(m: &mut MetaM<'_>, k: impl FnOnce(&mut MetaM<'_>) -> R) -> R {
    use lean_types::lean::meta::basic::ConfigApi;
    with_config(
        m,
        |c| {
            c.with_fo_approx(true)
                .with_ctx_approx(true)
                .with_quasi_pattern_approx(true)
        },
        k,
    )
}

/// `fullApproxDefEq k` at `MetaM`: `approxDefEq` and `constApprox` on.
pub fn full_approx_def_eq<R>(m: &mut MetaM<'_>, k: impl FnOnce(&mut MetaM<'_>) -> R) -> R {
    use lean_types::lean::meta::basic::ConfigApi;
    with_config(
        m,
        |c| {
            c.with_fo_approx(true)
                .with_ctx_approx(true)
                .with_quasi_pattern_approx(true)
                .with_const_approx(true)
        },
        k,
    )
}

/// `e.app4? c`: the four arguments of `c a b c' d`.
pub fn app_q4(e: &Expr, c: &Name) -> Option<(Expr, Expr, Expr, Expr)> {
    if !is_app_of_arity(e, c, 4) {
        return None;
    }
    let a = get_app_args(e);
    Some((a[0].clone(), a[1].clone(), a[2].clone(), a[3].clone()))
}

/// `stx.getOptional?`: the child of a one-element null node.
pub fn get_optional_q(stx: &Syntax) -> Option<Syntax> {
    use lean_types::init::prelude::SyntaxView;
    match stx.view() {
        SyntaxView::Node { kind, args, .. } if name_eq(kind, &null_kind()) && args.len() == 1 => {
            args.iter().next().cloned()
        }
        _ => None,
    }
}

/// `stx.getArgs`.
pub fn get_args(stx: &Syntax) -> Vec<Syntax> {
    use lean_types::init::prelude::SyntaxView;
    match stx.view() {
        SyntaxView::Node { args, .. } => args.iter().cloned().collect(),
        _ => Vec::new(),
    }
}

/// `stx.setArg i arg`.
pub fn set_arg(stx: &Syntax, i: usize, arg: Syntax) -> Syntax {
    use lean_types::init::prelude::{SyntaxApi, SyntaxView};
    match stx.view() {
        SyntaxView::Node { info, kind, args } if i < args.len() => {
            let mut a: Vec<Syntax> = args.iter().cloned().collect();
            a[i] = arg;
            Syntax::node(info.clone(), kind.clone(), lean_obj::LArray::from_vec(a))
        }
        _ => stx.clone(),
    }
}

/// `nullKind`.
pub fn null_kind() -> Name {
    use lean_types::init::prelude::NameApi;
    Name::str(Name::anonymous(), LString::new("null"))
}

/// `SourceInfo.fromRef (← getRef) false` at `TacticM`: the info a syntax quotation gives the
/// nodes it builds.
pub fn quot_info_tactic(t: &TacticM<'_>) -> lean_types::init::prelude::SourceInfo {
    use lean_types::lean::core_m::ContextApi as CoreContextApi;
    let r = t.inner().inner().inner().ctx().r#ref().clone();
    slean_init::core_data::init::prelude::source_info_from_ref(&r, false)
}
