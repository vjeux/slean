//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/AlphaShareBuilder.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): building maximally shared terms from maximally shared
//! terms (`Lean.Meta.Sym.Internal`). `MonadShareCommon` is the trait [`ShareCommon`],
//! implemented for `SymM`, and the builders (`mkAppS`, `mkLambdaS`, ...) are generic over it.
//!
//! The builders' compiled symbols are monad-generic (an instance dictionary argument) and stay
//! Lean's; `Sym.share1`, `Sym.assertShared`, `Builder.share1` and `Builder.assertShared` are
//! ported entries. Safe code over lean-types handles and lean-containers; its C entries are
//! generated (by its `#[lean_export]` attributes).

use crate::sym::alpha_share_common_safe::{Set, find, key, save_inc_set};
use crate::sym::expr_ptr::is_same_expr;
use lean_obj::{LArray, Nat, Value};
use lean_types::init::prelude::{Name, Result as EResult};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView, FVarId, Literal, MVarId};
use lean_types::lean::level::Level;
use lean_types::lean::meta::sym::alpha_share_common::{AlphaShareCommonState, Context as ShareCtx};
use lean_types::lean::meta::sym::expr_ptr::ExprPtr;
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::monad::SymM;
use lean_types::prelude::*;
use slean_rt::containers::PersistentHashSetExt;

type Res<T> = Result<T, Exception>;
type Cache = HashMap<ExprPtr, Expr>;

/// `MonadShareCommon m`: the monads in which maximally shared terms are built, with their
/// error type (`Exception` for `SymM`, the cache for `AlphaShareBuilderM`).
pub trait ShareCommon {
    type Error;
    /// `share1 e`: the shared copy of `e`, whose children are shared already.
    fn share1(&mut self, e: Expr) -> Result<Expr, Self::Error>;
    /// `assertShared e`.
    fn assert_shared(&mut self, e: &Expr) -> Result<(), Self::Error>;
    /// `isDebugEnabled`.
    fn is_debug_enabled(&mut self) -> Result<bool, Self::Error>;
    /// `panic! msg` at type `m α`: Lean's panic message `msg`, then the monad's `default`.
    fn panic_default<T>(&mut self, msg: &str) -> Result<T, Self::Error>;
}

impl ShareCommon for SymM<'_> {
    type Error = Exception;
    fn share1(&mut self, e: Expr) -> Res<Expr> {
        sym_share1(self, e)
    }
    fn assert_shared(&mut self, e: &Expr) -> Res<()> {
        sym_assert_shared(self, e)
    }
    fn is_debug_enabled(&mut self) -> Res<bool> {
        crate::sym::sym_m::is_debug_enabled(self)
    }
    fn panic_default<T>(&mut self, msg: &str) -> Res<T> {
        crate::sym::sym_m::panic_default(self, msg)
    }
}

/// `Sym.share1 e` (protected): `e`'s representative in the hash-consing table, added when new.
#[lean_obj::lean_export("Lean.Meta.Sym.Internal.Sym.share1", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn sym_share1(s: &mut SymM<'_>, e: Expr) -> Res<Expr> {
    let hit = s.with_state(|st| {
        if let Some(opt) = crate::sym::sym_store::alpha_find_obj(st.share().set(), &e) {
            return (true, opt);
        }
        (false, find(Set::cast_ref(st.share().set()), &e))
    });
    if let Some(prev) = hit.1 {
        return Ok(prev);
    }
    if hit.0 {
        let mut out = None;
        crate::sym::sym_m::modify_share_obj(s, |mut set_obj| {
            out = crate::sym::sym_store::alpha_save_inc_obj(&mut set_obj, e);
            set_obj
        });
        return Ok(out.expect("checked AlphaShareToken"));
    }
    crate::sym::sym_m::modify_share_set(s, |set| set.insert(key(&e)));
    Ok(e)
}

/// `Sym.assertShared e` (protected): `e` is its own representative. A violation panics, and
/// the result is then `SymM`'s `default`, an error.
#[lean_obj::lean_export("Lean.Meta.Sym.Internal.Sym.assertShared", boxed)]
pub fn sym_assert_shared(s: &mut SymM<'_>, e: &Expr) -> Res<()> {
    let ok = s.with_state(|st| {
        if let Some(ok) = crate::sym::sym_store::alpha_contains_exact_obj(st.share().set(), e) {
            return ok;
        }
        find(Set::cast_ref(st.share().set()), e).is_some_and(|prev| is_same_expr(&prev, e))
    });
    if ok {
        return Ok(());
    }
    crate::sym::sym_m::panic_default(
        s,
        "PANIC at Lean.Meta.Sym.Internal.Sym.assertShared Lean.Meta.Sym.AlphaShareBuilder:42:2: assertion violation: isSameExpr prev.expr e\n\n",
    )
}

/// `Builder.share1 e` (protected), on its `AlphaShareBuilderM` result.
#[lean_obj::lean_export("Lean.Meta.Sym.Internal.Builder.share1", boxed, red_arg(x0, x3))]
pub fn builder_share1(
    e: Expr,
    _debug: bool,
    _ctx: &ShareCtx,
    s: AlphaShareCommonState,
) -> EResult<Cache, AlphaShareCommonState, Expr> {
    if let Some(opt) = crate::sym::sym_store::alpha_find_obj(s.set(), &e) {
        if let Some(prev) = opt {
            return EResult::ok(prev, s);
        }
        let mut set_obj = s.set().clone();
        drop(s);
        let r = crate::sym::sym_store::alpha_save_inc_obj(&mut set_obj, e)
            .expect("checked AlphaShareToken");
        return EResult::ok(r, AlphaShareCommonState::mk(set_obj));
    }
    let mut set = Set::cast_ref(s.set()).clone();
    drop(s);
    let r = save_inc_set(&mut set, e);
    EResult::ok(r, AlphaShareCommonState::mk(set.into_obj()))
}

/// `Builder.assertShared e` (protected), on its `AlphaShareBuilderM` result: a violation
/// panics, and the result is then `EStateM`'s `default`, an error with the empty cache.
#[lean_obj::lean_export("Lean.Meta.Sym.Internal.Builder.assertShared", boxed)]
pub fn builder_assert_shared(
    e: &Expr,
    _debug: bool,
    _ctx: &ShareCtx,
    s: AlphaShareCommonState,
) -> EResult<Cache, AlphaShareCommonState, lean_obj::Obj> {
    use slean_rt::containers::HashMapExt;
    let ok = crate::sym::sym_store::alpha_find_obj(s.set(), e)
        .map(|opt| opt.is_some())
        .unwrap_or_else(|| Set::cast_ref(s.set()).contains(&key(e)));
    if ok {
        return EResult::ok(lean_obj::Obj::boxed(0), s);
    }
    crate::sym::sym_m::lean_panic(
        "PANIC at Lean.Meta.Sym.Internal.Builder.assertShared Lean.Meta.Sym.AlphaShareBuilder:74:2: assertion violation: (← get).set.contains ⟨e⟩\n\n",
    );
    EResult::error(Cache::empty(), s)
}

/// `mkLitS l`.
pub fn mk_lit_s<M: ShareCommon>(m: &mut M, l: Literal) -> Result<Expr, M::Error> {
    m.share1(Expr::lit(l))
}

/// `mkConstS declName us`.
pub fn mk_const_s<M: ShareCommon>(
    m: &mut M,
    decl_name: Name,
    us: lean_types::List<Level>,
) -> Result<Expr, M::Error> {
    m.share1(Expr::r#const(decl_name, us))
}

/// `mkBVarS idx`.
pub fn mk_bvar_s<M: ShareCommon>(m: &mut M, idx: Nat) -> Result<Expr, M::Error> {
    m.share1(Expr::bvar(idx))
}

/// `mkSortS u`.
pub fn mk_sort_s<M: ShareCommon>(m: &mut M, u: Level) -> Result<Expr, M::Error> {
    m.share1(Expr::sort(u))
}

/// `mkFVarS fvarId`.
pub fn mk_fvar_s<M: ShareCommon>(m: &mut M, fvar_id: FVarId) -> Result<Expr, M::Error> {
    m.share1(Expr::fvar(fvar_id))
}

/// `mkMVarS mvarId`.
pub fn mk_mvar_s<M: ShareCommon>(m: &mut M, mvar_id: MVarId) -> Result<Expr, M::Error> {
    m.share1(Expr::mvar(mvar_id))
}

/// `mkMDataS d e`.
pub fn mk_mdata_s<M: ShareCommon>(
    m: &mut M,
    d: lean_types::lean::data::kv_map::KVMap,
    e: Expr,
) -> Result<Expr, M::Error> {
    if m.is_debug_enabled()? {
        m.assert_shared(&e)?;
    }
    m.share1(Expr::mdata(d, e))
}

/// `mkProjS structName idx struct`.
pub fn mk_proj_s<M: ShareCommon>(
    m: &mut M,
    struct_name: Name,
    idx: Nat,
    s: Expr,
) -> Result<Expr, M::Error> {
    if m.is_debug_enabled()? {
        m.assert_shared(&s)?;
    }
    m.share1(Expr::proj(struct_name, idx, s))
}

/// `mkAppS f a`.
pub fn mk_app_s<M: ShareCommon>(m: &mut M, f: Expr, a: Expr) -> Result<Expr, M::Error> {
    if m.is_debug_enabled()? {
        m.assert_shared(&f)?;
        m.assert_shared(&a)?;
    }
    m.share1(Expr::app(f, a))
}

/// `mkLambdaS x bi t b`.
pub fn mk_lambda_s<M: ShareCommon>(
    m: &mut M,
    x: Name,
    bi: BinderInfo,
    t: Expr,
    b: Expr,
) -> Result<Expr, M::Error> {
    if m.is_debug_enabled()? {
        m.assert_shared(&t)?;
        m.assert_shared(&b)?;
    }
    m.share1(Expr::lam(x, t, b, bi))
}

/// `mkForallS x bi t b`.
pub fn mk_forall_s<M: ShareCommon>(
    m: &mut M,
    x: Name,
    bi: BinderInfo,
    t: Expr,
    b: Expr,
) -> Result<Expr, M::Error> {
    if m.is_debug_enabled()? {
        m.assert_shared(&t)?;
        m.assert_shared(&b)?;
    }
    m.share1(Expr::forall_e(x, t, b, bi))
}

/// `mkLetS x t v b nondep`.
pub fn mk_let_s<M: ShareCommon>(
    m: &mut M,
    x: Name,
    t: Expr,
    v: Expr,
    b: Expr,
    nondep: bool,
) -> Result<Expr, M::Error> {
    if m.is_debug_enabled()? {
        m.assert_shared(&t)?;
        m.assert_shared(&v)?;
        m.assert_shared(&b)?;
    }
    m.share1(Expr::let_e(x, t, v, b, nondep))
}

/// `mkHaveS x t v b`.
pub fn mk_have_s<M: ShareCommon>(
    m: &mut M,
    x: Name,
    t: Expr,
    v: Expr,
    b: Expr,
) -> Result<Expr, M::Error> {
    if m.is_debug_enabled()? {
        m.assert_shared(&t)?;
        m.assert_shared(&v)?;
        m.assert_shared(&b)?;
    }
    m.share1(Expr::let_e(x, t, v, b, true))
}

/// `e.updateAppS! newFn newArg`: `e` itself when both are its children.
pub fn update_app_s<M: ShareCommon>(
    m: &mut M,
    e: &Expr,
    new_fn: Expr,
    new_arg: Expr,
) -> Result<Expr, M::Error> {
    let ExprView::App { r#fn, arg } = e.view() else {
        return m.panic_default("PANIC at Lean.Expr.updateAppS! Lean.Meta.Sym.AlphaShareBuilder:148:25: application expected");
    };
    if is_same_expr(r#fn, &new_fn) && is_same_expr(arg, &new_arg) {
        Ok(e.clone())
    } else {
        mk_app_s(m, new_fn, new_arg)
    }
}

/// `e.updateMDataS! newExpr`.
pub fn update_mdata_s<M: ShareCommon>(
    m: &mut M,
    e: &Expr,
    new_expr: Expr,
) -> Result<Expr, M::Error> {
    let ExprView::Mdata { data_0: data, expr } = e.view() else {
        return m.panic_default("PANIC at Lean.Expr.updateMDataS! Lean.Meta.Sym.AlphaShareBuilder:152:24: mdata expected");
    };
    if is_same_expr(expr, &new_expr) {
        Ok(e.clone())
    } else {
        mk_mdata_s(m, data.clone(), new_expr)
    }
}

/// `e.updateProjS! newExpr`.
pub fn update_proj_s<M: ShareCommon>(
    m: &mut M,
    e: &Expr,
    new_expr: Expr,
) -> Result<Expr, M::Error> {
    let ExprView::Proj {
        type_name,
        idx,
        r#struct,
    } = e.view()
    else {
        return m.panic_default(
            "PANIC at Lean.Expr.updateProjS! Lean.Meta.Sym.AlphaShareBuilder:156:25: proj expected",
        );
    };
    if is_same_expr(r#struct, &new_expr) {
        Ok(e.clone())
    } else {
        mk_proj_s(m, type_name.clone(), idx.clone(), new_expr)
    }
}

/// `e.updateForallS! newDomain newBody`.
pub fn update_forall_s<M: ShareCommon>(
    m: &mut M,
    e: &Expr,
    new_domain: Expr,
    new_body: Expr,
) -> Result<Expr, M::Error> {
    let ExprView::ForallE {
        binder_name,
        binder_type,
        body,
        binder_info,
    } = e.view()
    else {
        return m.panic_default("PANIC at Lean.Expr.updateForallS! Lean.Meta.Sym.AlphaShareBuilder:160:31: forall expected");
    };
    if is_same_expr(binder_type, &new_domain) && is_same_expr(body, &new_body) {
        Ok(e.clone())
    } else {
        mk_forall_s(m, binder_name.clone(), binder_info, new_domain, new_body)
    }
}

/// `e.updateLambdaS! newDomain newBody`.
pub fn update_lambda_s<M: ShareCommon>(
    m: &mut M,
    e: &Expr,
    new_domain: Expr,
    new_body: Expr,
) -> Result<Expr, M::Error> {
    let ExprView::Lam {
        binder_name,
        binder_type,
        body,
        binder_info,
    } = e.view()
    else {
        return m.panic_default("PANIC at Lean.Expr.updateLambdaS! Lean.Meta.Sym.AlphaShareBuilder:167:27: lambda expected");
    };
    if is_same_expr(binder_type, &new_domain) && is_same_expr(body, &new_body) {
        Ok(e.clone())
    } else {
        mk_lambda_s(m, binder_name.clone(), binder_info, new_domain, new_body)
    }
}

/// `e.updateLetS! newType newVal newBody`.
pub fn update_let_s<M: ShareCommon>(
    m: &mut M,
    e: &Expr,
    new_type: Expr,
    new_val: Expr,
    new_body: Expr,
) -> Result<Expr, M::Error> {
    let ExprView::LetE {
        decl_name,
        r#type,
        value,
        body,
        nondep,
    } = e.view()
    else {
        return m.panic_default("PANIC at Lean.Expr.updateLetS! Lean.Meta.Sym.AlphaShareBuilder:174:34: let expression expected");
    };
    if is_same_expr(r#type, &new_type)
        && is_same_expr(value, &new_val)
        && is_same_expr(body, &new_body)
    {
        Ok(e.clone())
    } else {
        mk_let_s(m, decl_name.clone(), new_type, new_val, new_body, nondep)
    }
}

/// `mkAppS₂ f a₁ a₂` (and, by repetition, `mkAppS₃` to `mkAppS₁₁`): `f` applied to `args`.
pub fn mk_apps_s<M: ShareCommon>(m: &mut M, f: Expr, args: &[Expr]) -> Result<Expr, M::Error> {
    let mut e = f;
    for a in args {
        e = mk_app_s(m, e, a.clone())?;
    }
    Ok(e)
}

/// `mkAppRangeS f beginIdx endIdx args`: `f args[beginIdx] ... args[endIdx - 1]`.
pub fn mk_app_range_s<M: ShareCommon>(
    m: &mut M,
    f: Expr,
    begin_idx: usize,
    end_idx: usize,
    args: &LArray<Expr>,
) -> Result<Expr, M::Error> {
    let mut b = f;
    let mut i = begin_idx;
    while i < end_idx {
        b = mk_app_s(m, b, crate::sym::sym_m::array_get_expr(args, i))?;
        i += 1;
    }
    Ok(b)
}

/// `mkAppNS f args`.
pub fn mk_app_n_s<M: ShareCommon>(
    m: &mut M,
    f: Expr,
    args: &LArray<Expr>,
) -> Result<Expr, M::Error> {
    mk_app_range_s(m, f, 0, args.len(), args)
}

/// `mkAppRevRangeS f beginIdx endIdx revArgs`: `mkAppRev f (revArgs.extract beginIdx endIdx)`.
pub fn mk_app_rev_range_s<M: ShareCommon>(
    m: &mut M,
    f: Expr,
    begin_idx: usize,
    end_idx: usize,
    rev_args: &LArray<Expr>,
) -> Result<Expr, M::Error> {
    let mut b = f;
    let mut i = end_idx;
    while i > begin_idx {
        i -= 1;
        b = mk_app_s(m, b, crate::sym::sym_m::array_get_expr(rev_args, i))?;
    }
    Ok(b)
}

/// `mkAppRevS f revArgs`.
pub fn mk_app_rev_s<M: ShareCommon>(
    m: &mut M,
    f: Expr,
    rev_args: &LArray<Expr>,
) -> Result<Expr, M::Error> {
    mk_app_rev_range_s(m, f, 0, rev_args.len(), rev_args)
}

/// `AlphaShareBuilderM := ReaderT Bool AlphaShareCommonM`: the debug flag and the hash-consing
/// set (the builders run no checks, so the context's environment is not needed).
pub struct Builder {
    pub debug: bool,
    pub set: lean_obj::Obj,
}

impl ShareCommon for Builder {
    type Error = Cache;
    fn share1(&mut self, e: Expr) -> Result<Expr, Cache> {
        if let Some(r) = crate::sym::sym_store::alpha_save_inc_obj(&mut self.set, e.clone()) {
            return Ok(r);
        }
        let mut set = Set::from_obj(std::mem::replace(&mut self.set, lean_obj::Obj::boxed(0)));
        let r = save_inc_set(&mut set, e);
        self.set = set.into_obj();
        Ok(r)
    }
    fn assert_shared(&mut self, e: &Expr) -> Result<(), Cache> {
        let ok = crate::sym::sym_store::alpha_find_obj(&self.set, e)
            .map(|opt| opt.is_some())
            .unwrap_or_else(|| Set::cast_ref(&self.set).contains(&key(e)));
        if ok {
            return Ok(());
        }
        self.panic_default(
            "PANIC at Lean.Meta.Sym.Internal.Builder.assertShared Lean.Meta.Sym.AlphaShareBuilder:74:2: assertion violation: (← get).set.contains ⟨e⟩\n\n",
        )
    }
    fn is_debug_enabled(&mut self) -> Result<bool, Cache> {
        Ok(self.debug)
    }
    /// `EStateM`'s `default`: an error with the empty cache.
    fn panic_default<T>(&mut self, msg: &str) -> Result<T, Cache> {
        use slean_rt::containers::HashMapExt;
        crate::sym::sym_m::lean_panic(msg);
        Err(Cache::empty())
    }
}

impl Builder {
    /// Runs `k` on the builder state of an `AlphaShareBuilderM` call (`debug`, the state), and
    /// returns its result with the new state.
    pub fn run<T: Value>(
        debug: bool,
        s: AlphaShareCommonState,
        k: impl FnOnce(&mut Builder) -> Result<T, Cache>,
    ) -> EResult<Cache, AlphaShareCommonState, T> {
        let set = s.set().clone();
        drop(s);
        let mut b = Builder { debug, set };
        let r = k(&mut b);
        let st = AlphaShareCommonState::mk(b.set);
        match r {
            Ok(v) => EResult::ok(v, st),
            Err(c) => EResult::error(c, st),
        }
    }
}

/// `liftBuilderM k`: runs the builder action `k` on the `SymM` hash-consing state, with
/// `isDebugEnabled`'s flag; its errors cannot happen (`unreachable!`, as no check runs).
pub fn lift_builder<T>(
    s: &mut SymM<'_>,
    k: impl FnOnce(&mut Builder) -> Result<T, Cache>,
) -> Res<T> {
    let debug = crate::sym::sym_m::is_debug_enabled(s)?;
    let mut set = None;
    crate::sym::sym_m::modify_share_obj(s, |s| {
        set = Some(s);
        lean_obj::Obj::boxed(0)
    });
    let mut b = Builder {
        debug,
        set: set.expect("the set was taken"),
    };
    let r = k(&mut b);
    let set = b.set;
    crate::sym::sym_m::modify_share_obj(s, |_| set);
    match r {
        Ok(v) => Ok(v),
        Err(_) => crate::sym::sym_m::panic_default(
            s,
            "PANIC at Lean.Meta.Sym.Internal.liftBuilderM Lean.Meta.Sym.AlphaShareBuilder:62:16: unreachable code has been reached",
        ),
    }
}

// ----- `dummy` (private) and the `MonadShareCommon` instances of `SymM` and
// `AlphaShareBuilderM` (structures of closures of the exported functions).

/// `dummy` (private): the sentinel key `{ expr := mkConst `__dummy__ }` (`AlphaKey` is its one
/// field, unboxed).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.AlphaShareBuilder.0.Lean.Meta.Sym.Internal.dummy",
    module = "Lean.Meta.Sym.AlphaShareBuilder"
)]
pub fn dummy() -> Expr {
    crate::data::vocab::expr::mk_const(
        slean_init::core_data::init::prelude::name_mk_str1(lean_obj::LString::new("__dummy__")),
        lean_types::List::nil(),
    )
}

lean_obj::import! {
    pap fn sym_share1_pap() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Internal_Sym_share1___boxed" / 8;
    pap fn sym_assert_shared_pap() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Internal_Sym_assertShared___boxed" / 8;
    pap fn is_debug_enabled_pap() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_isDebugEnabled___boxed" / 7;
    pap fn builder_share1_pap() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Internal_Builder_share1___boxed" / 4;
    pap fn builder_assert_shared_pap() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Internal_Builder_assertShared___boxed" / 4;
    pap fn reader_read_pap(rho: lean_obj::Obj, m: lean_obj::Obj, inst: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_read___boxed" / 4;
}

/// `instMonadShareCommonSymM`: `⟨Sym.share1, Sym.assertShared, isDebugEnabled⟩`.
#[lean_obj::lean_export(
    "Lean.Meta.Sym.Internal.instMonadShareCommonSymM",
    module = "Lean.Meta.Sym.AlphaShareBuilder"
)]
pub fn inst_monad_share_common_sym_m() -> lean_obj::Obj {
    lean_obj::Obj::new_ctor(
        0,
        [
            sym_share1_pap().into_obj(),
            sym_assert_shared_pap().into_obj(),
            is_debug_enabled_pap().into_obj(),
        ],
        0,
    )
    .finish()
}

/// `instMonadShareCommonAlphaShareBuilderM`: `⟨Builder.share1, Builder.assertShared, read⟩`, the
/// debug flag read from the `ReaderT Bool` layer (over `AlphaShareCommonM`'s monad, as compiled).
#[lean_obj::lean_export(
    "Lean.Meta.Sym.Internal.instMonadShareCommonAlphaShareBuilderM",
    module = "Lean.Meta.Sym.AlphaShareBuilder"
)]
pub fn inst_monad_share_common_alpha_share_builder_m() -> lean_obj::Obj {
    let m = slean_init::core_data::init::prelude::reader_t_inst_monad(
        slean_init::core_data::init::prelude::e_state_m_inst_monad(),
    );
    let read = reader_read_pap(
        lean_obj::Obj::boxed(0),
        lean_obj::Obj::boxed(0),
        m.into_obj(),
    );
    lean_obj::Obj::new_ctor(
        0,
        [
            builder_share1_pap().into_obj(),
            builder_assert_shared_pap().into_obj(),
            read.into_obj(),
        ],
        0,
    )
    .finish()
}

// ----- `instMonadShareCommonOfMonadLift`: the operations of a monad lifted into another one.

lean_obj::import! {
    /// `instMonadShareCommonOfMonadLift._redArg._lam_0` over `share1` and the lift.
    pap fn lifted_share1_pap(share1: lean_obj::Obj, lift: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l_Lean_Meta_Sym_Internal_instMonadShareCommonOfMonadLift___redArg___lam__0" / 3;
    /// `instMonadShareCommonOfMonadLift._redArg._lam_1` over `assertShared` and the lift.
    pap fn lifted_assert_shared_pap(assert_shared: lean_obj::Obj, lift: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l_Lean_Meta_Sym_Internal_instMonadShareCommonOfMonadLift___redArg___lam__1" / 3;
}

/// `instMonadShareCommonOfMonadLift` (`[MonadLift m n] [MonadShareCommon m] : MonadShareCommon n`,
/// its erased monads dropped): each operation of `share` lifted by `lift`.
#[lean_obj::lean_export("Lean.Meta.Sym.Internal.instMonadShareCommonOfMonadLift._redArg")]
pub fn inst_monad_share_common_of_monad_lift_red_arg(
    lift: lean_obj::Obj,
    share: lean_obj::Obj,
) -> lean_obj::Obj {
    let c = share.ctor().expect("MonadShareCommon is a structure");
    let (share1, assert_shared, is_debug_enabled) =
        (c.field(0).clone(), c.field(1).clone(), c.field(2).clone());
    let lift_fn: lean_obj::closure::Closure = Value::from_obj(lift.clone());
    let is_debug_enabled = lift_fn.apply2(lean_obj::Obj::boxed(0), is_debug_enabled);
    lean_obj::Obj::new_ctor(
        0,
        [
            lifted_share1_pap(share1, lift.clone()).into_obj(),
            lifted_assert_shared_pap(assert_shared, lift).into_obj(),
            is_debug_enabled,
        ],
        0,
    )
    .finish()
}

/// `instMonadShareCommonOfMonadLift m n lift share` (the monads erased).
#[lean_obj::lean_export("Lean.Meta.Sym.Internal.instMonadShareCommonOfMonadLift", erased = [0, 1])]
pub fn inst_monad_share_common_of_monad_lift(
    lift: lean_types::init::prelude::MonadLift<lean_obj::Obj>,
    share: lean_types::lean::meta::sym::alpha_share_builder::MonadShareCommon<lean_obj::Obj>,
) -> lean_types::lean::meta::sym::alpha_share_builder::MonadShareCommon<lean_obj::Obj> {
    Value::from_obj(inst_monad_share_common_of_monad_lift_red_arg(
        lift.into_obj(),
        share.into_obj(),
    ))
}

/// `_lam_0 share1 lift e` / `_lam_1 assertShared lift e`: the operation on `e`, lifted.
fn lifted_op(op: lean_obj::Obj, lift: lean_obj::Obj, e: lean_obj::Obj) -> lean_obj::Obj {
    let op: lean_obj::closure::Closure = Value::from_obj(op);
    let lift: lean_obj::closure::Closure = Value::from_obj(lift);
    lift.apply2(lean_obj::Obj::boxed(0), op.apply1(e))
}

/// `instMonadShareCommonOfMonadLift._redArg._lam_0 share1 lift e`: `liftM (share1 e)`.
#[lean_obj::lean_export("Lean.Meta.Sym.Internal.instMonadShareCommonOfMonadLift._redArg._lam_0")]
pub fn inst_monad_share_common_of_monad_lift_lam_0(
    share1: lean_obj::Obj,
    lift: lean_obj::Obj,
    e: lean_obj::Obj,
) -> lean_obj::Obj {
    lifted_op(share1, lift, e)
}

/// `instMonadShareCommonOfMonadLift._redArg._lam_1 assertShared lift e`: `liftM (assertShared e)`.
#[lean_obj::lean_export("Lean.Meta.Sym.Internal.instMonadShareCommonOfMonadLift._redArg._lam_1")]
pub fn inst_monad_share_common_of_monad_lift_lam_1(
    assert_shared: lean_obj::Obj,
    lift: lean_obj::Obj,
    e: lean_obj::Obj,
) -> lean_obj::Obj {
    lifted_op(assert_shared, lift, e)
}

// ----- The monad-generic builders (`[MonadShareCommon m] [Monad m]`, their instance dictionaries
// passed): the unspecialized `mkBVarS`, `mkFVarS`, `mkMDataS`, `mkProjS`, `mkAppS`, `mkLambdaS`,
// `mkForallS` and `mkLetS` that other modules' compiled code calls. Each is the compiled
// closure structure: `isDebugEnabled >>= fun d => if d then assertShared .. >>= .. else k ()`,
// `k` sharing the new node.

/// The operations of a `MonadShareCommon` dictionary: `share1`, `assertShared`, `isDebugEnabled`.
fn share_ops(share: &lean_obj::Obj) -> (lean_obj::Obj, lean_obj::Obj, lean_obj::Obj) {
    let c = share.ctor().expect("MonadShareCommon is a structure");
    (c.field(0).clone(), c.field(1).clone(), c.field(2).clone())
}

/// `Monad.toBind` of a `Monad` dictionary (`Bind` has one field: its `bind`).
fn to_bind(monad: &lean_obj::Obj) -> lean_obj::Obj {
    monad.ctor().expect("Monad is a structure").field(1).clone()
}

/// `bind x k` through a `bind` closure (its two type arguments erased).
fn bind(to_bind: &lean_obj::Obj, x: lean_obj::Obj, k: lean_obj::Obj) -> lean_obj::Obj {
    let b: lean_obj::closure::Closure = Value::from_obj(to_bind.clone());
    b.apply4(lean_obj::Obj::boxed(0), lean_obj::Obj::boxed(0), x, k)
}

/// `f a` for a closure object.
fn call1(f: &lean_obj::Obj, a: lean_obj::Obj) -> lean_obj::Obj {
    let f: lean_obj::closure::Closure = Value::from_obj(f.clone());
    f.apply1(a)
}

lean_obj::import! {
    pap fn mdata_lam_0_pap(d: lean_obj::Obj, e: lean_obj::Obj, share1: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l_Lean_Meta_Sym_Internal_mkMDataS___redArg___lam__0" / 4;
    pap fn mdata_lam_1_pap(k: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l_Lean_Meta_Sym_Internal_mkMDataS___redArg___lam__1" / 2;
    pap fn mdata_lam_2_pap(k: lean_obj::Obj, assert_shared: lean_obj::Obj, e: lean_obj::Obj, to_bind: lean_obj::Obj, k1: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l_Lean_Meta_Sym_Internal_mkMDataS___redArg___lam__2___boxed" / 6;
    pap fn proj_lam_0_pap(struct_name: lean_obj::Obj, idx: lean_obj::Obj, s: lean_obj::Obj, share1: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l_Lean_Meta_Sym_Internal_mkProjS___redArg___lam__0" / 5;
    pap fn proj_lam_2_pap(k: lean_obj::Obj, assert_shared: lean_obj::Obj, s: lean_obj::Obj, to_bind: lean_obj::Obj, k1: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l_Lean_Meta_Sym_Internal_mkProjS___redArg___lam__2___boxed" / 6;
    pap fn app_lam_0_pap(f: lean_obj::Obj, a: lean_obj::Obj, share1: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l_Lean_Meta_Sym_Internal_mkAppS___redArg___lam__0" / 4;
    pap fn app_lam_2_pap(assert_shared: lean_obj::Obj, a: lean_obj::Obj, to_bind: lean_obj::Obj, k1: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l_Lean_Meta_Sym_Internal_mkAppS___redArg___lam__2" / 5;
    pap fn app_lam_1_pap(k: lean_obj::Obj, assert_shared: lean_obj::Obj, a: lean_obj::Obj, to_bind: lean_obj::Obj, k1: lean_obj::Obj, f: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l_Lean_Meta_Sym_Internal_mkAppS___redArg___lam__1___boxed" / 7;
    pap fn lambda_lam_0_pap(x: lean_obj::Obj, t: lean_obj::Obj, b: lean_obj::Obj, bi: lean_obj::Obj, share1: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l_Lean_Meta_Sym_Internal_mkLambdaS___redArg___lam__0___boxed" / 6;
    pap fn lambda_lam_2_pap(assert_shared: lean_obj::Obj, b: lean_obj::Obj, to_bind: lean_obj::Obj, k1: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l_Lean_Meta_Sym_Internal_mkLambdaS___redArg___lam__2" / 5;
    pap fn lambda_lam_1_pap(k: lean_obj::Obj, assert_shared: lean_obj::Obj, b: lean_obj::Obj, to_bind: lean_obj::Obj, k1: lean_obj::Obj, t: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l_Lean_Meta_Sym_Internal_mkLambdaS___redArg___lam__1___boxed" / 7;
    pap fn forall_lam_0_pap(x: lean_obj::Obj, t: lean_obj::Obj, b: lean_obj::Obj, bi: lean_obj::Obj, share1: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l_Lean_Meta_Sym_Internal_mkForallS___redArg___lam__0___boxed" / 6;
    pap fn let_lam_0_pap(x: lean_obj::Obj, t: lean_obj::Obj, v: lean_obj::Obj, b: lean_obj::Obj, nondep: lean_obj::Obj, share1: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l_Lean_Meta_Sym_Internal_mkLetS___redArg___lam__0___boxed" / 7;
    pap fn let_lam_3_pap(assert_shared: lean_obj::Obj, v: lean_obj::Obj, to_bind: lean_obj::Obj, k1: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l_Lean_Meta_Sym_Internal_mkLetS___redArg___lam__3" / 5;
    pap fn let_lam_1_pap(k: lean_obj::Obj, assert_shared: lean_obj::Obj, b: lean_obj::Obj, to_bind: lean_obj::Obj, k1: lean_obj::Obj, v: lean_obj::Obj, t: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l_Lean_Meta_Sym_Internal_mkLetS___redArg___lam__1___boxed" / 8;
}

/// Port entries of the monad-generic builders.
pub mod generic {
    use super::*;
    type O = lean_obj::Obj;
    type Share = lean_types::lean::meta::sym::alpha_share_builder::MonadShareCommon<O>;
    type Monad = lean_types::init::prelude::Monad<O>;

    /// `mkBVarS._redArg share idx`: `share1 (.bvar idx)`.
    #[lean_obj::lean_export("Lean.Meta.Sym.Internal.mkBVarS._redArg")]
    pub fn mk_bvar_s_red_arg(share: O, idx: O) -> O {
        let (share1, _, _) = share_ops(&share);
        call1(&share1, Expr::bvar(Nat::from_obj(idx)).into_obj())
    }
    /// `mkBVarS m share idx`.
    #[lean_obj::lean_export("Lean.Meta.Sym.Internal.mkBVarS", erased = [0])]
    pub fn mk_bvar_s(
        share: lean_types::lean::meta::sym::alpha_share_builder::MonadShareCommon<O>,
        idx: Nat,
    ) -> O {
        mk_bvar_s_red_arg(share.into_obj(), idx.into_obj())
    }
    /// `mkFVarS._redArg share fvarId`: `share1 (.fvar fvarId)`.
    #[lean_obj::lean_export("Lean.Meta.Sym.Internal.mkFVarS._redArg")]
    pub fn mk_fvar_s_red_arg(share: O, fvar_id: O) -> O {
        let (share1, _, _) = share_ops(&share);
        call1(&share1, Expr::fvar(FVarId::from_obj(fvar_id)).into_obj())
    }
    /// `mkFVarS m share fvarId`.
    #[lean_obj::lean_export("Lean.Meta.Sym.Internal.mkFVarS", erased = [0])]
    pub fn mk_fvar_s(
        share: lean_types::lean::meta::sym::alpha_share_builder::MonadShareCommon<O>,
        fvar_id: FVarId,
    ) -> O {
        mk_fvar_s_red_arg(share.into_obj(), fvar_id.into_obj())
    }

    /// `mkMDataS._redArg._lam_0 d e share1 _`: `share1 (.mdata d e)`.
    #[lean_obj::lean_export("Lean.Meta.Sym.Internal.mkMDataS._redArg._lam_0")]
    pub fn mk_mdata_s_lam_0(d: O, e: O, share1: O, _r: O) -> O {
        call1(
            &share1,
            Expr::mdata(Value::from_obj(d), Expr::from_obj(e)).into_obj(),
        )
    }
    /// `mkMDataS._redArg._lam_1 k r`: `k r` (the continuation after the checks).
    #[lean_obj::lean_export("Lean.Meta.Sym.Internal.mkMDataS._redArg._lam_1")]
    pub fn mk_mdata_s_lam_1(k: O, r: O) -> O {
        call1(&k, r)
    }
    /// `mkMDataS._redArg._lam_2 k assertShared e bind k1 debug`.
    #[lean_obj::lean_export("Lean.Meta.Sym.Internal.mkMDataS._redArg._lam_2", boxed)]
    pub fn mk_mdata_s_lam_2(k: O, assert_shared: O, e: O, to_bind: O, k1: O, debug: u8) -> O {
        if debug == 0 {
            call1(&k, O::boxed(0))
        } else {
            bind(&to_bind, call1(&assert_shared, e), k1)
        }
    }
    /// `mkMDataS._redArg share monad d e`.
    #[lean_obj::lean_export("Lean.Meta.Sym.Internal.mkMDataS._redArg")]
    pub fn mk_mdata_s_red_arg(share: O, monad: O, d: O, e: O) -> O {
        let tb = to_bind(&monad);
        let (share1, assert_shared, is_debug) = share_ops(&share);
        let k = mdata_lam_0_pap(d, e.clone(), share1).into_obj();
        let k1 = mdata_lam_1_pap(k.clone()).into_obj();
        let kd = mdata_lam_2_pap(k, assert_shared, e, tb.clone(), k1).into_obj();
        bind(&tb, is_debug, kd)
    }
    /// `mkMDataS m share monad d e`.
    #[lean_obj::lean_export("Lean.Meta.Sym.Internal.mkMDataS", erased = [0])]
    pub fn mk_mdata_s(
        share: Share,
        monad: Monad,
        d: lean_types::lean::data::kv_map::KVMap,
        e: Expr,
    ) -> O {
        mk_mdata_s_red_arg(
            share.into_obj(),
            monad.into_obj(),
            d.into_obj(),
            e.into_obj(),
        )
    }

    /// `mkProjS._redArg._lam_0 structName idx struct share1 _`: `share1 (.proj ..)`.
    #[lean_obj::lean_export("Lean.Meta.Sym.Internal.mkProjS._redArg._lam_0")]
    pub fn mk_proj_s_lam_0(struct_name: O, idx: O, s: O, share1: O, _r: O) -> O {
        call1(
            &share1,
            Expr::proj(
                Name::from_obj(struct_name),
                Nat::from_obj(idx),
                Expr::from_obj(s),
            )
            .into_obj(),
        )
    }
    /// `mkProjS._redArg._lam_2 k assertShared struct bind k1 debug`.
    #[lean_obj::lean_export("Lean.Meta.Sym.Internal.mkProjS._redArg._lam_2", boxed)]
    pub fn mk_proj_s_lam_2(k: O, assert_shared: O, s: O, to_bind: O, k1: O, debug: u8) -> O {
        if debug == 0 {
            call1(&k, O::boxed(0))
        } else {
            bind(&to_bind, call1(&assert_shared, s), k1)
        }
    }
    /// `mkProjS._redArg share monad structName idx struct`.
    #[lean_obj::lean_export("Lean.Meta.Sym.Internal.mkProjS._redArg")]
    pub fn mk_proj_s_red_arg(share: O, monad: O, struct_name: O, idx: O, s: O) -> O {
        let tb = to_bind(&monad);
        let (share1, assert_shared, is_debug) = share_ops(&share);
        let k = proj_lam_0_pap(struct_name, idx, s.clone(), share1).into_obj();
        let k1 = mdata_lam_1_pap(k.clone()).into_obj();
        let kd = proj_lam_2_pap(k, assert_shared, s, tb.clone(), k1).into_obj();
        bind(&tb, is_debug, kd)
    }
    /// `mkProjS m share monad structName idx struct`.
    #[lean_obj::lean_export("Lean.Meta.Sym.Internal.mkProjS", erased = [0])]
    pub fn mk_proj_s(share: Share, monad: Monad, struct_name: Name, idx: Nat, s: Expr) -> O {
        mk_proj_s_red_arg(
            share.into_obj(),
            monad.into_obj(),
            struct_name.into_obj(),
            idx.into_obj(),
            s.into_obj(),
        )
    }

    /// `mkAppS._redArg._lam_0 f a share1 _`: `share1 (.app f a)`.
    #[lean_obj::lean_export("Lean.Meta.Sym.Internal.mkAppS._redArg._lam_0")]
    pub fn mk_app_s_lam_0(f: O, a: O, share1: O, _r: O) -> O {
        call1(
            &share1,
            Expr::app(Expr::from_obj(f), Expr::from_obj(a)).into_obj(),
        )
    }
    /// `mkAppS._redArg._lam_2 assertShared a bind k1 _`: `assertShared a >>= k1`.
    #[lean_obj::lean_export("Lean.Meta.Sym.Internal.mkAppS._redArg._lam_2")]
    pub fn mk_app_s_lam_2(assert_shared: O, a: O, to_bind: O, k1: O, _r: O) -> O {
        bind(&to_bind, call1(&assert_shared, a), k1)
    }
    /// `mkAppS._redArg._lam_1 k assertShared a bind k1 f debug`.
    #[lean_obj::lean_export("Lean.Meta.Sym.Internal.mkAppS._redArg._lam_1", boxed)]
    pub fn mk_app_s_lam_1(k: O, assert_shared: O, a: O, to_bind: O, k1: O, f: O, debug: u8) -> O {
        if debug == 0 {
            return call1(&k, O::boxed(0));
        }
        let next = app_lam_2_pap(assert_shared.clone(), a, to_bind.clone(), k1).into_obj();
        bind(&to_bind, call1(&assert_shared, f), next)
    }
    /// `mkAppS._redArg share monad f a`.
    #[lean_obj::lean_export("Lean.Meta.Sym.Internal.mkAppS._redArg")]
    pub fn mk_app_s_red_arg(share: O, monad: O, f: O, a: O) -> O {
        let tb = to_bind(&monad);
        let (share1, assert_shared, is_debug) = share_ops(&share);
        let k = app_lam_0_pap(f.clone(), a.clone(), share1).into_obj();
        let k1 = mdata_lam_1_pap(k.clone()).into_obj();
        let kd = app_lam_1_pap(k, assert_shared, a, tb.clone(), k1, f).into_obj();
        bind(&tb, is_debug, kd)
    }
    /// `mkAppS m share monad f a`.
    #[lean_obj::lean_export("Lean.Meta.Sym.Internal.mkAppS", erased = [0])]
    pub fn mk_app_s(share: Share, monad: Monad, f: Expr, a: Expr) -> O {
        mk_app_s_red_arg(
            share.into_obj(),
            monad.into_obj(),
            f.into_obj(),
            a.into_obj(),
        )
    }

    /// `mkLambdaS._redArg._lam_0 x t b bi share1 _`: `share1 (.lam x t b bi)`.
    #[lean_obj::lean_export("Lean.Meta.Sym.Internal.mkLambdaS._redArg._lam_0", boxed)]
    pub fn mk_lambda_s_lam_0(x: O, t: O, b: O, bi: u8, share1: O, _r: O) -> O {
        call1(
            &share1,
            Expr::lam(
                Name::from_obj(x),
                Expr::from_obj(t),
                Expr::from_obj(b),
                BinderInfo::from_repr(bi),
            )
            .into_obj(),
        )
    }
    /// `mkLambdaS._redArg._lam_2 assertShared b bind k1 _`: `assertShared b >>= k1`.
    #[lean_obj::lean_export("Lean.Meta.Sym.Internal.mkLambdaS._redArg._lam_2")]
    pub fn mk_lambda_s_lam_2(assert_shared: O, b: O, to_bind: O, k1: O, _r: O) -> O {
        bind(&to_bind, call1(&assert_shared, b), k1)
    }
    /// `mkLambdaS._redArg._lam_1 k assertShared b bind k1 t debug` (also `mkForallS`'s).
    #[lean_obj::lean_export("Lean.Meta.Sym.Internal.mkLambdaS._redArg._lam_1", boxed)]
    pub fn mk_lambda_s_lam_1(
        k: O,
        assert_shared: O,
        b: O,
        to_bind: O,
        k1: O,
        t: O,
        debug: u8,
    ) -> O {
        if debug == 0 {
            return call1(&k, O::boxed(0));
        }
        let next = lambda_lam_2_pap(assert_shared.clone(), b, to_bind.clone(), k1).into_obj();
        bind(&to_bind, call1(&assert_shared, t), next)
    }
    /// `mkLambdaS._redArg share monad x bi t b`.
    #[lean_obj::lean_export("Lean.Meta.Sym.Internal.mkLambdaS._redArg", boxed)]
    pub fn mk_lambda_s_red_arg(share: O, monad: O, x: O, bi: u8, t: O, b: O) -> O {
        let tb = to_bind(&monad);
        let (share1, assert_shared, is_debug) = share_ops(&share);
        let k = lambda_lam_0_pap(x, t.clone(), b.clone(), O::boxed(bi as usize), share1).into_obj();
        let k1 = mdata_lam_1_pap(k.clone()).into_obj();
        let kd = lambda_lam_1_pap(k, assert_shared, b, tb.clone(), k1, t).into_obj();
        bind(&tb, is_debug, kd)
    }
    /// `mkLambdaS m share monad x bi t b`.
    #[lean_obj::lean_export("Lean.Meta.Sym.Internal.mkLambdaS", erased = [0], boxed, repr(x4 = u8))]
    pub fn mk_lambda_s(share: Share, monad: Monad, x: Name, bi: BinderInfo, t: Expr, b: Expr) -> O {
        mk_lambda_s_red_arg(
            share.into_obj(),
            monad.into_obj(),
            x.into_obj(),
            bi as u8,
            t.into_obj(),
            b.into_obj(),
        )
    }

    /// `mkForallS._redArg._lam_0 x t b bi share1 _`: `share1 (.forallE x t b bi)`.
    #[lean_obj::lean_export("Lean.Meta.Sym.Internal.mkForallS._redArg._lam_0", boxed)]
    pub fn mk_forall_s_lam_0(x: O, t: O, b: O, bi: u8, share1: O, _r: O) -> O {
        call1(
            &share1,
            Expr::forall_e(
                Name::from_obj(x),
                Expr::from_obj(t),
                Expr::from_obj(b),
                BinderInfo::from_repr(bi),
            )
            .into_obj(),
        )
    }
    /// `mkForallS._redArg share monad x bi t b`.
    #[lean_obj::lean_export("Lean.Meta.Sym.Internal.mkForallS._redArg", boxed)]
    pub fn mk_forall_s_red_arg(share: O, monad: O, x: O, bi: u8, t: O, b: O) -> O {
        let tb = to_bind(&monad);
        let (share1, assert_shared, is_debug) = share_ops(&share);
        let k = forall_lam_0_pap(x, t.clone(), b.clone(), O::boxed(bi as usize), share1).into_obj();
        let k1 = mdata_lam_1_pap(k.clone()).into_obj();
        let kd = lambda_lam_1_pap(k, assert_shared, b, tb.clone(), k1, t).into_obj();
        bind(&tb, is_debug, kd)
    }
    /// `mkForallS m share monad x bi t b`.
    #[lean_obj::lean_export("Lean.Meta.Sym.Internal.mkForallS", erased = [0], boxed, repr(x4 = u8))]
    pub fn mk_forall_s(share: Share, monad: Monad, x: Name, bi: BinderInfo, t: Expr, b: Expr) -> O {
        mk_forall_s_red_arg(
            share.into_obj(),
            monad.into_obj(),
            x.into_obj(),
            bi as u8,
            t.into_obj(),
            b.into_obj(),
        )
    }

    /// `mkLetS._redArg._lam_0 x t v b nondep share1 _`: `share1 (.letE x t v b nondep)`.
    #[lean_obj::lean_export("Lean.Meta.Sym.Internal.mkLetS._redArg._lam_0", boxed)]
    pub fn mk_let_s_lam_0(x: O, t: O, v: O, b: O, nondep: u8, share1: O, _r: O) -> O {
        call1(
            &share1,
            Expr::let_e(
                Name::from_obj(x),
                Expr::from_obj(t),
                Expr::from_obj(v),
                Expr::from_obj(b),
                nondep != 0,
            )
            .into_obj(),
        )
    }
    /// `mkLetS._redArg._lam_3 assertShared v bind k1 _`: `assertShared v >>= k1`.
    #[lean_obj::lean_export("Lean.Meta.Sym.Internal.mkLetS._redArg._lam_3")]
    pub fn mk_let_s_lam_3(assert_shared: O, v: O, to_bind: O, k1: O, _r: O) -> O {
        bind(&to_bind, call1(&assert_shared, v), k1)
    }
    /// `mkLetS._redArg._lam_1 k assertShared b bind k1 v t debug`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.Meta.Sym.Internal.mkLetS._redArg._lam_1", boxed)]
    pub fn mk_let_s_lam_1(
        k: O,
        assert_shared: O,
        b: O,
        to_bind: O,
        k1: O,
        v: O,
        t: O,
        debug: u8,
    ) -> O {
        if debug == 0 {
            return call1(&k, O::boxed(0));
        }
        let after_v = lambda_lam_2_pap(assert_shared.clone(), b, to_bind.clone(), k1).into_obj();
        let after_t = let_lam_3_pap(assert_shared.clone(), v, to_bind.clone(), after_v).into_obj();
        bind(&to_bind, call1(&assert_shared, t), after_t)
    }
    /// `mkLetS._redArg share monad x t v b nondep`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.Meta.Sym.Internal.mkLetS._redArg", boxed)]
    pub fn mk_let_s_red_arg(share: O, monad: O, x: O, t: O, v: O, b: O, nondep: u8) -> O {
        let tb = to_bind(&monad);
        let (share1, assert_shared, is_debug) = share_ops(&share);
        let k = let_lam_0_pap(
            x,
            t.clone(),
            v.clone(),
            b.clone(),
            O::boxed(nondep as usize),
            share1,
        )
        .into_obj();
        let k1 = mdata_lam_1_pap(k.clone()).into_obj();
        let kd = let_lam_1_pap(k, assert_shared, b, tb.clone(), k1, v, t).into_obj();
        bind(&tb, is_debug, kd)
    }
    /// `mkLetS m share monad x t v b nondep`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.Meta.Sym.Internal.mkLetS", erased = [0], boxed)]
    pub fn mk_let_s(
        share: Share,
        monad: Monad,
        x: Name,
        t: Expr,
        v: Expr,
        b: Expr,
        nondep: bool,
    ) -> O {
        mk_let_s_red_arg(
            share.into_obj(),
            monad.into_obj(),
            x.into_obj(),
            t.into_obj(),
            v.into_obj(),
            b.into_obj(),
            nondep as u8,
        )
    }
}
