//! Lean's type checker over Lean objects.
//!
//! Ported from `src/kernel/type_checker.cpp` and `type_checker.h` (Lean v4.36.0). The port
//! keeps the C++ control flow, caches, `check_system` points and object ownership: a C++
//! `expr` value is an owned [`Obj`] here, a C++ `expr const &` is a `&Obj`, so the same Lean
//! objects are allocated and the same reference counts are live at every allocation and
//! sharing test (`replace_rec_fn` caches only shared subterms; Lean functions update their
//! arguments in place when they are exclusive).

use crate::V4_37;
use crate::cpp_map::{CppKey, CppMap};
use crate::declaration::*;
use crate::environment::{Diagnostics, Environment};
use crate::exception::{KernelError, R, other};
use crate::expr::*;
use crate::inductive::{inductive_reduce_rec, is_non_rec_structure, string_lit_to_constructor};
use crate::instantiate::*;
use crate::interrupt::{RecDepthGuard, check_system};
use crate::level::*;
use crate::local_ctx::LocalCtx;
use crate::name::*;
use crate::nat::Nat;
use crate::obj::ObjExt as _;
use crate::obj::{Obj, list_head, list_is_nil, list_iter, list_length, list_tail};
use crate::quot::quot_reduce_rec;
use std::sync::OnceLock;

/// A cache key compared like C++ `expr` keys of `expr_map`: Lean's hash and `operator==`
/// (structural equality up to binder names).
#[derive(Clone)]
pub struct ExprKey(pub Obj);

impl CppKey for ExprKey {
    /// `expr_hash`.
    fn code(&self) -> u64 {
        u64::from(expr_hash(&self.0))
    }
    fn key_eq(&self, o: &Self) -> bool {
        is_equal(&self.0, &o.0)
    }
}

/// `expr_pair` keys of `m_success` / `m_failure`.
#[derive(Clone)]
pub struct PairKey(pub Obj, pub Obj);

/// `expr_pair_hash` of `(a, b)`: `hash(hash(first), hash(second))`, truncated to `unsigned`.
fn pair_code(a: &Obj, b: &Obj) -> u64 {
    u64::from(slean_leanobj::expr::hash(u64::from(expr_hash(a)), u64::from(expr_hash(b))) as u32)
}

impl CppKey for PairKey {
    /// `expr_pair_hash`.
    fn code(&self) -> u64 {
        pair_code(&self.0, &self.1)
    }
    /// `expr_pair_eq`.
    fn key_eq(&self, o: &Self) -> bool {
        is_equal(&self.0, &o.0) && is_equal(&self.1, &o.1)
    }
}

/// `m.find(e)`, probing with `e` itself: the same comparisons as with a key holding `e`, without
/// taking a reference to it.
fn map_find<'m>(m: &'m CppMap<ExprKey, Obj>, e: &Obj) -> Option<&'m Obj> {
    m.find_by(u64::from(expr_hash(e)), |k| is_equal(e, &k.0))
        .map(|(_, v)| v)
}

/// `m.find(expr_pair(a, b)) != m.end()`, probing with `a` and `b` themselves.
fn pair_contains(m: &CppMap<PairKey, ()>, a: &Obj, b: &Obj) -> bool {
    m.find_by(pair_code(a, b), |k| is_equal(a, &k.0) && is_equal(b, &k.1))
        .is_some()
}

/// C++ `std::unordered_map::insert`: keeps an existing entry.
fn map_insert(m: &mut CppMap<ExprKey, Obj>, k: &Obj, v: &Obj) {
    m.insert(ExprKey(k.clone()), v.clone());
}

/// `type_checker::state`.
pub struct State {
    pub env: Environment,
    pub ngen: NameGenerator,
    infer_type: [CppMap<ExprKey, Obj>; 2],
    whnf_core: CppMap<ExprKey, Obj>,
    whnf: CppMap<ExprKey, Obj>,
    success: CppMap<PairKey, ()>,
    failure: CppMap<PairKey, ()>,
    unfold: CppMap<ExprKey, Obj>,
    /// This check's constant lookups by name object (kept, so that its address names it): the
    /// answer and the allocations `Kernel.Environment.find?` made for it, which a repeated lookup
    /// charges again (spec 013 FR4). Not in the C++ kernel, which asks the environment each time.
    consts: std::cell::RefCell<rustc_hash::FxHashMap<usize, ConstLookup>>,
}

/// One cached constant lookup (see `State::consts`).
struct ConstLookup {
    _name: Obj,
    info: Option<ConstantInfo>,
    allocs: u64,
}

impl State {
    pub fn new(env: &Environment) -> State {
        State {
            env: env.clone(),
            ngen: NameGenerator::new(KERNEL_FRESH.get()),
            infer_type: [CppMap::default(), CppMap::default()],
            whnf_core: CppMap::default(),
            whnf: CppMap::default(),
            success: CppMap::default(),
            failure: CppMap::default(),
            unfold: CppMap::default(),
            consts: Default::default(),
        }
    }

    /// `m_env.find(n)`, answered from this check's earlier lookup of the same name object when
    /// there is one: the same answer, the same heartbeats, the same record for a speculation.
    pub fn find_const(&self, n: &Obj) -> Option<ConstantInfo> {
        let key = n.addr();
        if let Some(l) = self.consts.borrow().get(&key) {
            slean_leanobj::abi::add_heartbeats(l.allocs);
            if crate::spec::recording() {
                crate::spec::record_find(n, l.info.as_ref().map(|i| &i.0));
            }
            return l.info.clone();
        }
        let hb = slean_leanobj::abi::heartbeats();
        let info = self.env.find(n);
        let allocs = slean_leanobj::abi::heartbeats().wrapping_sub(hb);
        self.consts.borrow_mut().insert(
            key,
            ConstLookup {
                _name: n.clone(),
                info: info.clone(),
                allocs,
            },
        );
        info
    }

    /// `m_env.get(n)` through `find_const`.
    pub fn get_const(&self, n: &Obj) -> R<ConstantInfo> {
        self.find_const(n)
            .ok_or_else(|| KernelError::unknown_constant(&self.env, n))
    }
}

// The persistent constants `initialize_type_checker` creates (C++ builds them at initialization,
// outside any heartbeat budget; `LeanLazy` builds them on first use under a heartbeat
// save/restore, and marks them persistent).
macro_rules! persistent_consts {
    ($($id:ident = [$($part:literal),*];)*) => {$(
        pub static $id: lean_obj::LeanLazy<Obj> =
            lean_obj::LeanLazy::new(|| mk_const(&mk_name(&[$($part),*]), &Obj::nil()));
    )*};
}

pub static KERNEL_FRESH: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| mk_name(&["_kernel_fresh"]));
pub static BOOL_TRUE: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| mk_name(&["Bool", "true"]));
pub static EAGER_REDUCE: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| mk_name(&["eagerReduce"]));
persistent_consts! {
    DONT_CARE = ["dontcare"];
    NAT_ZERO = ["Nat", "zero"];
    NAT_SUCC = ["Nat", "succ"];
    NAT_ADD = ["Nat", "add"];
    NAT_SUB = ["Nat", "sub"];
    NAT_MUL = ["Nat", "mul"];
    NAT_POW = ["Nat", "pow"];
    NAT_GCD = ["Nat", "gcd"];
    NAT_DIV = ["Nat", "div"];
    NAT_MOD = ["Nat", "mod"];
    NAT_BEQ = ["Nat", "beq"];
    NAT_BLE = ["Nat", "ble"];
    NAT_LAND = ["Nat", "land"];
    NAT_LOR = ["Nat", "lor"];
    NAT_XOR = ["Nat", "xor"];
    NAT_SHIFT_LEFT = ["Nat", "shiftLeft"];
    NAT_SHIFT_RIGHT = ["Nat", "shiftRight"];
    STRING_MK = ["String", "ofList"];
    BOOL_FALSE_E = ["Bool", "false"];
    BOOL_TRUE_E = ["Bool", "true"];
}

const LEAN_NAT_MAX_SIZE_DEFAULT: usize = 128 * 1024 * 1024;

/// `LEAN_NAT_MAX_SIZE`, read once.
pub fn nat_max_size() -> usize {
    static N: OnceLock<usize> = OnceLock::new();
    *N.get_or_init(|| read_nat_size_env("LEAN_NAT_MAX_SIZE", LEAN_NAT_MAX_SIZE_DEFAULT))
}

/// `initialize_type_checker`: must run at initialization, before any heartbeat is measured,
/// as the C++ one does (its allocations happen once, not per call).
pub fn initialize_type_checker() {
    for c in [
        &KERNEL_FRESH,
        &BOOL_TRUE,
        &EAGER_REDUCE,
        &DONT_CARE,
        &NAT_ZERO,
        &NAT_SUCC,
        &NAT_ADD,
        &NAT_SUB,
        &NAT_MUL,
        &NAT_POW,
        &NAT_GCD,
        &NAT_DIV,
        &NAT_MOD,
        &NAT_BEQ,
        &NAT_BLE,
        &NAT_LAND,
        &NAT_LOR,
        &NAT_XOR,
        &NAT_SHIFT_LEFT,
        &NAT_SHIFT_RIGHT,
        &STRING_MK,
        &BOOL_FALSE_E,
        &BOOL_TRUE_E,
    ] {
        c.get();
    }
    nat_max_size();
}

fn read_nat_size_env(var: &str, default: usize) -> usize {
    match std::env::var(var) {
        Ok(s) => s.parse::<u64>().map_or(default, |v| v as usize),
        Err(_) => default,
    }
}

/// `lbool`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LBool {
    False,
    Undef,
    True,
}

fn to_lbool(b: bool) -> LBool {
    if b { LBool::True } else { LBool::False }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ReductionStatus {
    Continue,
    DefUnknown,
    DefEqual,
    DefDiff,
}

/// `type_checker`.
pub struct TypeChecker<'d> {
    st: Box<State>,
    diag: Option<&'d mut Diagnostics>,
    pub lctx: LocalCtx,
    definition_safety: DefinitionSafety,
    eager_reduce: bool,
    /// C++ `names const * m_lparams` (a reference here: the names list is never tested for
    /// sharing).
    lparams: Option<Obj>,
}

/// `to_proj_idx`: the projection index, if small; up to v4.36 also only if it fits in 32 bits
/// (projection indices were `unsigned` there, `size_t` from v4.37).
fn to_proj_idx(idx: &Obj) -> Option<usize> {
    let n = Nat::view(idx);
    if !n.is_small() {
        return None;
    }
    let v = n.get_small_value();
    if !V4_37 && u32::try_from(v).is_err() {
        return None;
    }
    usize::try_from(v).ok()
}

fn is_eager_reduce_app(e: &Obj) -> bool {
    is_const_named(get_app_fn(e), EAGER_REDUCE.get()) && get_app_num_args(e) == 2
}

fn nat_size_in_bytes(n: &Obj) -> usize {
    Nat::view(n).size_in_bytes()
}

fn check_nat_size(env: &Environment, num_bytes: usize) -> R<()> {
    if num_bytes > nat_max_size() {
        return Err(other(
            env,
            "the kernel refused a `Nat` numeral because its size exceeds the maximum; increase the LEAN_NAT_MAX_SIZE environment variable to allow it",
        ));
    }
    Ok(())
}

fn get_count_arg(env: &Environment, count: &Obj, op: &str) -> R<usize> {
    let n = Nat::view(count);
    if !n.le_u64(u64::from(u32::MAX)) {
        return Err(other(
            env,
            &format!(
                "the kernel refused to evaluate `{op}` because its second argument does not fit in a 32-bit unsigned integer"
            ),
        ));
    }
    Ok(n.get_small_value())
}

fn is_let_fvar(lctx: &LocalCtx, e: &Obj) -> bool {
    match lctx.find_local_decl(fvar_name(e)) {
        Some(decl) => decl.get_value().is_some(),
        None => false,
    }
}

fn is_nat_lit_ext(e: &Obj) -> bool {
    is_equal(e, NAT_ZERO.get()) || is_nat_lit(e)
}

/// `get_nat_val`: an owned Nat object.
fn get_nat_val(e: &Obj) -> Obj {
    if is_equal(e, NAT_ZERO.get()) {
        return Nat::from_u64(0);
    }
    lit_value_nat(lit_value(e)).clone()
}

fn is_nat_zero(t: &Obj) -> bool {
    is_equal(t, NAT_ZERO.get()) || (is_nat_lit(t) && literal_is_zero(lit_value(t)))
}

fn is_nat_succ(t: &Obj) -> Option<Obj> {
    if is_nat_lit(t) {
        let val = lit_value_nat(lit_value(t)).clone();
        if !Nat::view(&val).is_zero() {
            let one = Nat::from_u64(1);
            return Some(mk_lit(&mk_literal_nat(Nat::sub(&val, &one))));
        }
    }
    if is_equal(get_app_fn(t), NAT_SUCC.get()) && get_app_num_args(t) == 1 {
        return Some(app_arg(t).clone());
    }
    None
}

impl<'d> TypeChecker<'d> {
    /// `type_checker(env, lctx, diag, ds)`.
    pub fn new(
        env: &Environment,
        lctx: &LocalCtx,
        diag: Option<&'d mut Diagnostics>,
        ds: DefinitionSafety,
    ) -> Self {
        TypeChecker {
            st: Box::new(State::new(env)),
            diag,
            lctx: lctx.clone(),
            definition_safety: ds,
            eager_reduce: false,
            lparams: None,
        }
    }

    /// `type_checker(env, diag, ds)` with an empty local context.
    pub fn new_empty(
        env: &Environment,
        diag: Option<&'d mut Diagnostics>,
        ds: DefinitionSafety,
    ) -> Self {
        let lctx = LocalCtx::new();
        Self::new(env, &lctx, diag, ds)
    }

    pub fn env(&self) -> &Environment {
        &self.st.env
    }

    /// `env().find(n)`, through this check's lookup cache (`State::find_const`).
    pub fn find_const(&self, n: &Obj) -> Option<ConstantInfo> {
        self.st.find_const(n)
    }

    /// `env().get(n)`, through this check's lookup cache.
    pub fn get_const(&self, n: &Obj) -> R<ConstantInfo> {
        self.st.get_const(n)
    }

    /// Runs `f` with `m_lctx` saved and restored afterwards, like
    /// `flet<local_ctx> save_lctx(m_lctx, m_lctx)` (also on errors).
    fn with_saved_lctx<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let saved = self.lctx.clone();
        let r = f(self);
        self.lctx = saved;
        r
    }

    fn ensure_sort_core(&mut self, e: Obj, s: &Obj) -> R<Obj> {
        if is_sort(&e) {
            return Ok(e);
        }
        let new_e = self.whnf(&e)?;
        if is_sort(&new_e) {
            Ok(new_e)
        } else {
            Err(KernelError::type_expected(self.env(), &self.lctx, s))
        }
    }

    fn ensure_pi_core(&mut self, e: Obj, s: &Obj) -> R<Obj> {
        if is_pi(&e) {
            return Ok(e);
        }
        let new_e = self.whnf(&e)?;
        if is_pi(&new_e) {
            Ok(new_e)
        } else {
            Err(KernelError::function_expected(self.env(), &self.lctx, s))
        }
    }

    fn check_level(&self, l: &Obj) -> R<()> {
        if let Some(ps) = &self.lparams {
            if let Some(n2) = get_undef_param(l, ps) {
                return Err(other(
                    self.env(),
                    &format!(
                        "invalid reference to undefined universe level parameter '{}'",
                        name_to_string(&n2)
                    ),
                ));
            }
        }
        Ok(())
    }

    fn infer_fvar(&self, e: &Obj) -> R<Obj> {
        match self.lctx.find_local_decl(fvar_name(e)) {
            Some(decl) => Ok(decl.get_type().clone()),
            None => Err(other(self.env(), "unknown free variable")),
        }
    }

    fn infer_constant(&mut self, e: &Obj, infer_only: bool) -> R<Obj> {
        let info = self.get_const(const_name(e))?;
        let ps = info.get_lparams();
        let ls = const_levels(e);
        if list_length(ps) != list_length(ls) {
            return Err(other(
                self.env(),
                &format!(
                    "incorrect number of universe levels parameters for '{}', #{} expected, #{} provided",
                    name_to_string(const_name(e)),
                    list_length(ps),
                    list_length(ls)
                ),
            ));
        }
        if !infer_only {
            if info.is_unsafe() && self.definition_safety != DefinitionSafety::Unsafe {
                return Err(other(
                    self.env(),
                    &format!(
                        "invalid declaration, it uses unsafe declaration '{}'",
                        name_to_string(const_name(e))
                    ),
                ));
            }
            if info.is_definition()
                && info.to_definition_val().get_safety() == DefinitionSafety::Partial
                && self.definition_safety == DefinitionSafety::Safe
            {
                return Err(other(
                    self.env(),
                    &format!(
                        "invalid declaration, safe declaration must not contain partial declaration '{}'",
                        name_to_string(const_name(e))
                    ),
                ));
            }
            for l in list_iter(ls) {
                self.check_level(l)?;
            }
        }
        Ok(instantiate_type_lparams(&info, ls))
    }

    fn infer_lambda(&mut self, e0: &Obj, infer_only: bool) -> R<Obj> {
        self.with_saved_lctx(|tc| {
            let mut fvars: Args = Args::new();
            let mut e = e0.clone();
            while is_lambda(&e) {
                let d = instantiate_rev(binding_domain(&e), &fvars);
                if !infer_only {
                    let t = tc.infer_type_core(&d, infer_only)?;
                    tc.ensure_sort_core(t, &d)?;
                }
                let fvar =
                    tc.lctx
                        .mk_local_decl(&mut tc.st.ngen, binding_name(&e), &d, binding_info(&e));
                fvars.push(fvar);
                e = binding_body(&e).clone();
            }
            let body = instantiate_rev(&e, &fvars);
            let r = tc.infer_type_core(&body, infer_only)?;
            drop(body);
            let r = cheap_beta_reduce(&r);
            Ok(tc.lctx.mk_pi(&fvars, &r, false))
        })
    }

    fn infer_pi(&mut self, e0: &Obj, infer_only: bool) -> R<Obj> {
        self.with_saved_lctx(|tc| {
            let mut fvars: Args = Args::new();
            let mut us: Args = Args::new();
            let mut e = e0.clone();
            while is_pi(&e) {
                let d = instantiate_rev(binding_domain(&e), &fvars);
                let t = tc.infer_type_core(&d, infer_only)?;
                let t1 = tc.ensure_sort_core(t, &d)?;
                us.push(sort_level(&t1).clone());
                let fvar =
                    tc.lctx
                        .mk_local_decl(&mut tc.st.ngen, binding_name(&e), &d, binding_info(&e));
                fvars.push(fvar);
                e = binding_body(&e).clone();
            }
            e = instantiate_rev(&e, &fvars);
            let t = tc.infer_type_core(&e, infer_only)?;
            let s = tc.ensure_sort_core(t, &e)?;
            let mut r = sort_level(&s).clone();
            let mut i = fvars.len();
            while i > 0 {
                i -= 1;
                r = mk_imax(&us[i], &r);
            }
            Ok(mk_sort(&r))
        })
    }

    fn infer_app(&mut self, e: &Obj, infer_only: bool) -> R<Obj> {
        if !infer_only {
            let ft = self.infer_type_core(app_fn(e), infer_only)?;
            let f_type = self.ensure_pi_core(ft, e)?;
            let a_type = self.infer_type_core(app_arg(e), infer_only)?;
            let d_type = binding_domain(&f_type).clone();
            if is_eager_reduce_app(app_arg(e)) {
                let saved = std::mem::replace(&mut self.eager_reduce, true);
                let r = self.is_def_eq(&a_type, &d_type);
                self.eager_reduce = saved;
                if !r? {
                    return Err(KernelError::app_type_mismatch(
                        self.env(),
                        &self.lctx,
                        e,
                        &f_type,
                        &a_type,
                    ));
                }
            } else if !self.is_def_eq(&a_type, &d_type)? {
                return Err(KernelError::app_type_mismatch(
                    self.env(),
                    &self.lctx,
                    e,
                    &f_type,
                    &a_type,
                ));
            }
            Ok(instantiate1(binding_body(&f_type), app_arg(e)))
        } else {
            let mut args: Args = Args::new();
            let f = get_app_args(e, &mut args);
            let mut f_type = self.infer_type_core(f, true)?;
            let mut j = 0;
            let nargs = args.len();
            for i in 0..nargs {
                if is_pi(&f_type) {
                    f_type = binding_body(&f_type).clone();
                } else {
                    f_type = instantiate_rev(&f_type, &args[j..i]);
                    f_type = self.ensure_pi_core(f_type, e)?;
                    f_type = binding_body(&f_type).clone();
                    j = i;
                }
            }
            Ok(instantiate_rev(&f_type, &args[j..nargs]))
        }
    }

    fn infer_let(&mut self, e0: &Obj, infer_only: bool) -> R<Obj> {
        self.with_saved_lctx(|tc| {
            let mut fvars: Args = Args::new();
            let mut e = e0.clone();
            while is_let(&e) {
                let ty = instantiate_rev(let_type(&e), &fvars);
                let val = instantiate_rev(let_value(&e), &fvars);
                if !infer_only {
                    let tt = tc.infer_type_core(&ty, infer_only)?;
                    tc.ensure_sort_core(tt, &ty)?;
                    let val_type = tc.infer_type_core(&val, infer_only)?;
                    if !tc.is_def_eq(&val_type, &ty)? {
                        return Err(KernelError::def_type_mismatch(
                            tc.env(),
                            &tc.lctx,
                            let_name(&e),
                            &val_type,
                            &ty,
                        ));
                    }
                }
                let fvar = tc
                    .lctx
                    .mk_let_decl(&mut tc.st.ngen, let_name(&e), &ty, &val);
                fvars.push(fvar);
                e = let_body(&e).clone();
            }
            let body = instantiate_rev(&e, &fvars);
            let r = tc.infer_type_core(&body, infer_only)?;
            drop(body);
            let r = cheap_beta_reduce(&r);
            Ok(tc.lctx.mk_pi(&fvars, &r, true))
        })
    }

    fn infer_proj(&mut self, e: &Obj, infer_only: bool) -> R<Obj> {
        let t = self.infer_type_core(proj_expr(e), infer_only)?;
        let ty = self.whnf(&t)?;
        drop(t);
        let Some(idx) = to_proj_idx(proj_idx(e)) else {
            return Err(KernelError::invalid_proj(self.env(), &self.lctx, e));
        };
        let mut args: Args = Args::new();
        let i_fn = get_app_args(&ty, &mut args);
        if !is_const(i_fn) {
            return Err(KernelError::invalid_proj(self.env(), &self.lctx, e));
        }
        let i_name = const_name(i_fn);
        if !name_eq(i_name, proj_sname(e)) {
            return Err(KernelError::invalid_proj(self.env(), &self.lctx, e));
        }
        let i_info = self.get_const(i_name)?;
        if !i_info.is_inductive() {
            return Err(KernelError::invalid_proj(self.env(), &self.lctx, e));
        }
        let i_val = i_info.to_inductive_val();
        if list_length(i_val.ind_cnstrs()) != 1
            || args.len() != i_val.ind_nparams() + i_val.ind_nindices()
        {
            return Err(KernelError::invalid_proj(self.env(), &self.lctx, e));
        }
        let c_info = self.get_const(list_head(i_val.ind_cnstrs()))?;
        let mut r = instantiate_type_lparams(&c_info, const_levels(i_fn));
        for arg in args.iter().take(i_val.ind_nparams()) {
            r = self.whnf(&r)?;
            if !is_pi(&r) {
                return Err(KernelError::invalid_proj(self.env(), &self.lctx, e));
            }
            r = instantiate1(binding_body(&r), arg);
        }
        let is_prop_type = self.is_prop(&ty)?;
        for i in 0..idx {
            r = self.whnf(&r)?;
            if !is_pi(&r) {
                return Err(KernelError::invalid_proj(self.env(), &self.lctx, e));
            }
            if has_loose_bvars(binding_body(&r)) {
                if is_prop_type && !self.is_prop(binding_domain(&r))? {
                    return Err(KernelError::invalid_proj(self.env(), &self.lctx, e));
                }
                let p = mk_proj(i_name, &Nat::from_u64(i as u64), proj_expr(e));
                r = instantiate1(binding_body(&r), &p);
            } else {
                r = binding_body(&r).clone();
            }
        }
        r = self.whnf(&r)?;
        if !is_pi(&r) {
            return Err(KernelError::invalid_proj(self.env(), &self.lctx, e));
        }
        r = binding_domain(&r).clone();
        if is_prop_type && !self.is_prop(&r)? {
            return Err(KernelError::invalid_proj(self.env(), &self.lctx, e));
        }
        Ok(r)
    }

    fn infer_lit(&self, e: &Obj) -> R<Obj> {
        if is_nat_lit(e) {
            check_nat_size(self.env(), nat_size_in_bytes(lit_value_nat(lit_value(e))))?;
        }
        Ok(lit_type(lit_value(e)))
    }

    /// `infer_type_core`.
    pub fn infer_type_core(&mut self, e: &Obj, infer_only: bool) -> R<Obj> {
        if has_loose_bvars(e) {
            return Err(other(
                self.env(),
                "type checker does not support loose bound variables, replace them with free variables before invoking it",
            ));
        }
        let _guard = RecDepthGuard::new()?;
        check_system("type checker", true)?;
        if let Some(r) = map_find(&self.st.infer_type[usize::from(infer_only)], e) {
            return Ok(r.clone());
        }
        let r = match expr_kind(e) {
            ExprKind::Lit => self.infer_lit(e)?,
            ExprKind::MData => self.infer_type_core(mdata_expr(e), infer_only)?,
            ExprKind::Proj => self.infer_proj(e, infer_only)?,
            ExprKind::FVar => self.infer_fvar(e)?,
            ExprKind::MVar => {
                return Err(other(
                    self.env(),
                    "kernel type checker does not support meta variables",
                ));
            }
            ExprKind::BVar => unreachable!("infer_type_core: loose bound variable"),
            ExprKind::Sort => {
                if !infer_only {
                    self.check_level(sort_level(e))?;
                }
                mk_sort(&mk_succ(sort_level(e)))
            }
            ExprKind::Const => self.infer_constant(e, infer_only)?,
            ExprKind::Lambda => self.infer_lambda(e, infer_only)?,
            ExprKind::Pi => self.infer_pi(e, infer_only)?,
            ExprKind::App => self.infer_app(e, infer_only)?,
            ExprKind::Let => self.infer_let(e, infer_only)?,
        };
        map_insert(&mut self.st.infer_type[usize::from(infer_only)], e, &r);
        Ok(r)
    }

    /// `infer_type` / `infer`.
    pub fn infer(&mut self, e: &Obj) -> R<Obj> {
        self.infer_type_core(e, true)
    }

    /// `check(e, lps)`.
    pub fn check(&mut self, e: &Obj, lps: &Obj) -> R<Obj> {
        let saved = self.lparams.replace(lps.clone());
        let r = self.infer_type_core(e, false);
        self.lparams = saved;
        r
    }

    /// `check_ignore_undefined_universes` (`check(e)`).
    pub fn check_ignore_undefined_universes(&mut self, e: &Obj) -> R<Obj> {
        let saved = self.lparams.take();
        let r = self.infer_type_core(e, false);
        self.lparams = saved;
        r
    }

    /// `ensure_sort(e, s)`.
    pub fn ensure_sort(&mut self, e: &Obj, s: &Obj) -> R<Obj> {
        self.ensure_sort_core(e.clone(), s)
    }

    /// `ensure_pi`-free `ensure_type`.
    pub fn ensure_type(&mut self, e: &Obj) -> R<Obj> {
        let t = self.infer(e)?;
        self.ensure_sort(&t, e)
    }

    /// `is_prop`.
    pub fn is_prop(&mut self, e: &Obj) -> R<bool> {
        let t = self.infer(e)?;
        let s = self.ensure_sort(&t, &t)?;
        Ok(normalizes_to_zero(sort_level(&s)))
    }

    fn reduce_recursor(&mut self, e: &Obj, cheap_rec: bool, cheap_proj: bool) -> R<Option<Obj>> {
        if self.env().is_quot_initialized() {
            if let Some(r) = quot_reduce_rec(e, |e| self.whnf(e))? {
                return Ok(Some(r));
            }
        }
        if let Some(r) = inductive_reduce_rec(self, e, cheap_rec, cheap_proj)? {
            return Ok(Some(r));
        }
        Ok(None)
    }

    /// The `whnf` callback `inductive_reduce_rec` uses.
    pub(crate) fn whnf_major(&mut self, e: &Obj, cheap_rec: bool, cheap_proj: bool) -> R<Obj> {
        if cheap_rec {
            self.whnf_core(e, cheap_rec, cheap_proj)
        } else {
            self.whnf(e)
        }
    }

    fn whnf_fvar(&mut self, e: &Obj, cheap_rec: bool, cheap_proj: bool) -> R<Obj> {
        if let Some(decl) = self.lctx.find_local_decl(fvar_name(e))
            && let Some(v) = decl.get_value()
        {
            return self.whnf_core(&v, cheap_rec, cheap_proj);
        }
        Ok(e.clone())
    }

    fn reduce_proj_core(&mut self, mut c: Obj, sname: &Obj, idx: usize) -> R<Option<Obj>> {
        if is_string_lit(&c) {
            let k = string_lit_to_constructor(&c);
            c = self.whnf(&k)?;
        }
        let mut args: Args = Args::new();
        let mk = get_app_args(&c, &mut args);
        if !is_const(mk) {
            return Ok(None);
        }
        let mk_info = self.get_const(const_name(mk))?;
        if !mk_info.is_constructor() {
            return Ok(None);
        }
        let mk_val = mk_info.to_constructor_val();
        if !name_eq(mk_val.ctor_induct(), sname) {
            return Ok(None);
        }
        let nparams = mk_val.ctor_nparams();
        if nparams + idx < args.len() {
            Ok(Some(args[nparams + idx].clone()))
        } else {
            Ok(None)
        }
    }

    fn reduce_proj(&mut self, e: &Obj, cheap_rec: bool, cheap_proj: bool) -> R<Option<Obj>> {
        let Some(idx) = to_proj_idx(proj_idx(e)) else {
            return Ok(None);
        };
        let c = if cheap_proj {
            self.whnf_core(proj_expr(e), cheap_rec, cheap_proj)?
        } else {
            self.whnf(proj_expr(e))?
        };
        self.reduce_proj_core(c, proj_sname(e), idx)
    }

    /// `whnf_core`.
    pub fn whnf_core(&mut self, e: &Obj, cheap_rec: bool, cheap_proj: bool) -> R<Obj> {
        let _guard = RecDepthGuard::new()?;
        check_system("type checker: whnf", true)?;
        match expr_kind(e) {
            ExprKind::BVar
            | ExprKind::Sort
            | ExprKind::MVar
            | ExprKind::Pi
            | ExprKind::Const
            | ExprKind::Lambda
            | ExprKind::Lit => return Ok(e.clone()),
            ExprKind::MData => return self.whnf_core(mdata_expr(e), cheap_rec, cheap_proj),
            ExprKind::FVar => {
                if !is_let_fvar(&self.lctx, e) {
                    return Ok(e.clone());
                }
            }
            ExprKind::App | ExprKind::Let | ExprKind::Proj => {}
        }
        if let Some(r) = map_find(&self.st.whnf_core, e) {
            return Ok(r.clone());
        }
        let r = match expr_kind(e) {
            ExprKind::FVar => return self.whnf_fvar(e, cheap_rec, cheap_proj),
            ExprKind::Proj => match self.reduce_proj(e, cheap_rec, cheap_proj)? {
                Some(m) => self.whnf_core(&m, cheap_rec, cheap_proj)?,
                None => e.clone(),
            },
            ExprKind::App => {
                // C++ collects the arguments before reducing the head; they are read only for a
                // beta step or a head that reduced, so they are collected then (most applications
                // here have a constant head that whnf_core returns as is, and go to
                // `reduce_recursor`, which reads `e` itself). The arguments are subterms of `e`,
                // which the caller holds, and the head's reduction cannot reach them: the same
                // results, allocations and heartbeats.
                let f0 = get_app_fn(e).clone();
                let mut f = self.whnf_core(&f0, cheap_rec, cheap_proj)?;
                if is_lambda(&f) {
                    let mut args: Args = Args::new();
                    get_app_rev_args(e, &mut args);
                    let mut m = 1;
                    let num_args = args.len();
                    while is_lambda(binding_body(&f)) && m < num_args {
                        f = binding_body(&f).clone();
                        m += 1;
                    }
                    let inst = instantiate(binding_body(&f), &args[num_args - m..]);
                    let app = mk_rev_app(&inst, &args[..num_args - m]);
                    drop(inst);
                    self.whnf_core(&app, cheap_rec, cheap_proj)?
                } else if is_equal(&f, &f0) {
                    if let Some(r) = self.reduce_recursor(e, cheap_rec, cheap_proj)? {
                        if let Some(diag) = self.diag.as_deref_mut() {
                            let f = get_app_fn(e);
                            if is_const(f) {
                                diag.record_unfold(const_name(f));
                            }
                        }
                        return self.whnf_core(&r, cheap_rec, cheap_proj);
                    } else {
                        return Ok(e.clone());
                    }
                } else {
                    let mut args: Args = Args::new();
                    get_app_rev_args(e, &mut args);
                    let app = mk_rev_app(&f, &args);
                    self.whnf_core(&app, cheap_rec, cheap_proj)?
                }
            }
            ExprKind::Let => {
                let b = instantiate1(let_body(e), let_value(e));
                self.whnf_core(&b, cheap_rec, cheap_proj)?
            }
            _ => unreachable!("whnf_core"),
        };
        if !cheap_rec && !cheap_proj {
            map_insert(&mut self.st.whnf_core, e, &r);
        }
        Ok(r)
    }

    /// `is_delta`.
    fn is_delta(&self, e: &Obj) -> Option<ConstantInfo> {
        let f = get_app_fn(e);
        if is_const(f)
            && let Some(info) = self.find_const(const_name(f))
            && info.has_value()
            && list_length(const_levels(f)) == info.get_num_lparams()
        {
            return Some(info);
        }
        None
    }

    fn unfold_definition_core(&mut self, e: &Obj) -> R<Option<Obj>> {
        if is_const(e)
            && let Some(d) = self.is_delta(e)
        {
            let us = const_levels(e);
            let len = list_length(us);
            if let Some(diag) = self.diag.as_deref_mut() {
                diag.record_unfold(d.get_name());
            }
            if len > 0 {
                if let Some(r) = map_find(&self.st.unfold, e) {
                    return Ok(Some(r.clone()));
                }
                let result = instantiate_value_lparams(&d, us);
                map_insert(&mut self.st.unfold, e, &result);
                return Ok(Some(result));
            } else {
                return Ok(Some(instantiate_value_lparams(&d, us)));
            }
        }
        Ok(None)
    }

    /// `unfold_definition`.
    pub fn unfold_definition(&mut self, e: &Obj) -> R<Option<Obj>> {
        if is_app(e) {
            let f0 = get_app_fn(e).clone();
            if let Some(f) = self.unfold_definition_core(&f0)? {
                let mut args: Args = Args::new();
                get_app_rev_args(e, &mut args);
                Ok(Some(mk_rev_app(&f, &args)))
            } else {
                Ok(None)
            }
        } else {
            self.unfold_definition_core(e)
        }
    }

    fn whnf_nat_args(&mut self, e: &Obj) -> R<Option<(Obj, Obj)>> {
        let arg1 = self.whnf(app_arg(app_fn(e)))?;
        if !is_nat_lit_ext(&arg1) {
            return Ok(None);
        }
        let arg2 = self.whnf(app_arg(e))?;
        if !is_nat_lit_ext(&arg2) {
            return Ok(None);
        }
        Ok(Some((arg1, arg2)))
    }

    fn reduce_bin_nat_op(
        &mut self,
        f: fn(&Obj, &Obj) -> Obj,
        e: &Obj,
        check_size: bool,
    ) -> R<Option<Obj>> {
        let Some((arg1, arg2)) = self.whnf_nat_args(e)? else {
            return Ok(None);
        };
        let v1 = get_nat_val(&arg1);
        let v2 = get_nat_val(&arg2);
        let r = f(&v1, &v2);
        if check_size {
            check_nat_size(self.env(), nat_size_in_bytes(&r))?;
        }
        Ok(Some(mk_lit(&mk_literal_nat(r))))
    }

    fn reduce_pow(&mut self, e: &Obj) -> R<Option<Obj>> {
        let Some((arg1, arg2)) = self.whnf_nat_args(e)? else {
            return Ok(None);
        };
        let base = get_nat_val(&arg1);
        let exp = get_nat_val(&arg2);
        let k = get_count_arg(self.env(), &exp, "Nat.pow")?;
        let one = Nat::from_u64(1);
        if Nat::gt(&base, &one) && k != 0 && nat_size_in_bytes(&base) > nat_max_size() / k {
            return Err(other(
                self.env(),
                "the kernel refused to evaluate `Nat.pow` because the result would exceed the maximum numeral size; increase the LEAN_NAT_MAX_SIZE environment variable to allow it",
            ));
        }
        drop(one);
        Ok(Some(mk_lit(&mk_literal_nat(Nat::pow(&base, &exp)))))
    }

    fn reduce_shift_left(&mut self, e: &Obj) -> R<Option<Obj>> {
        let Some((arg1, arg2)) = self.whnf_nat_args(e)? else {
            return Ok(None);
        };
        let v = get_nat_val(&arg1);
        let shift = get_nat_val(&arg2);
        if !Nat::view(&v).is_zero() {
            let k = get_count_arg(self.env(), &shift, "Nat.shiftLeft")?;
            check_nat_size(self.env(), nat_size_in_bytes(&v) + k / 8 + 1)?;
        }
        Ok(Some(mk_lit(&mk_literal_nat(Nat::shiftl(&v, &shift)))))
    }

    fn reduce_bin_nat_pred(&mut self, f: fn(&Obj, &Obj) -> bool, e: &Obj) -> R<Option<Obj>> {
        let Some((arg1, arg2)) = self.whnf_nat_args(e)? else {
            return Ok(None);
        };
        let v1 = get_nat_val(&arg1);
        let v2 = get_nat_val(&arg2);
        Ok(Some(if f(&v1, &v2) {
            mk_bool_true()
        } else {
            mk_bool_false()
        }))
    }

    fn reduce_nat(&mut self, e: &Obj) -> R<Option<Obj>> {
        let nargs = get_app_num_args(e);
        if nargs == 1 {
            let f = app_fn(e);
            if is_equal(f, NAT_SUCC.get()) {
                let arg = self.whnf(app_arg(e))?;
                if !is_nat_lit_ext(&arg) {
                    return Ok(None);
                }
                let mut v = get_nat_val(&arg);
                let one = Nat::from_u64(1);
                v = Nat::add(&v, &one);
                drop(one);
                check_nat_size(self.env(), nat_size_in_bytes(&v))?;
                return Ok(Some(mk_lit(&mk_literal_nat(v))));
            }
        } else if nargs == 2 {
            let f = app_fn(app_fn(e));
            if !is_const(f) {
                return Ok(None);
            }
            if is_equal(f, &NAT_ADD.get()) {
                return self.reduce_bin_nat_op(Nat::add, e, true);
            }
            if is_equal(f, &NAT_SUB.get()) {
                return self.reduce_bin_nat_op(Nat::sub, e, true);
            }
            if is_equal(f, &NAT_MUL.get()) {
                return self.reduce_bin_nat_op(Nat::mul, e, true);
            }
            if is_equal(f, &NAT_POW.get()) {
                return self.reduce_pow(e);
            }
            if is_equal(f, &NAT_GCD.get()) {
                return self.reduce_bin_nat_op(Nat::gcd, e, false);
            }
            if is_equal(f, &NAT_MOD.get()) {
                return self.reduce_bin_nat_op(Nat::modulo, e, false);
            }
            if is_equal(f, &NAT_DIV.get()) {
                return self.reduce_bin_nat_op(Nat::div, e, false);
            }
            if is_equal(f, &NAT_BEQ.get()) {
                return self.reduce_bin_nat_pred(Nat::eq, e);
            }
            if is_equal(f, &NAT_BLE.get()) {
                return self.reduce_bin_nat_pred(Nat::le, e);
            }
            if is_equal(f, &NAT_LAND.get()) {
                return self.reduce_bin_nat_op(Nat::land, e, false);
            }
            if is_equal(f, &NAT_LOR.get()) {
                return self.reduce_bin_nat_op(Nat::lor, e, false);
            }
            if is_equal(f, &NAT_XOR.get()) {
                return self.reduce_bin_nat_op(Nat::lxor, e, false);
            }
            if is_equal(f, &NAT_SHIFT_LEFT.get()) {
                return self.reduce_shift_left(e);
            }
            if is_equal(f, &NAT_SHIFT_RIGHT.get()) {
                return self.reduce_bin_nat_op(Nat::shiftr, e, false);
            }
        }
        Ok(None)
    }

    /// `whnf`.
    pub fn whnf(&mut self, e: &Obj) -> R<Obj> {
        match expr_kind(e) {
            ExprKind::BVar | ExprKind::Sort | ExprKind::MVar | ExprKind::Pi | ExprKind::Lit => {
                return Ok(e.clone());
            }
            ExprKind::MData => return self.whnf(mdata_expr(e)),
            ExprKind::FVar => {
                if !is_let_fvar(&self.lctx, e) {
                    return Ok(e.clone());
                }
            }
            ExprKind::Lambda | ExprKind::App | ExprKind::Const | ExprKind::Let | ExprKind::Proj => {
            }
        }
        if let Some(r) = map_find(&self.st.whnf, e) {
            return Ok(r.clone());
        }
        let mut t = e.clone();
        loop {
            let t1 = self.whnf_core(&t, false, false)?;
            if let Some(v) = self.reduce_nat(&t1)? {
                map_insert(&mut self.st.whnf, e, &v);
                return Ok(v);
            } else if let Some(next_t) = self.unfold_definition(&t1)? {
                t = next_t;
            } else {
                let r = t1;
                map_insert(&mut self.st.whnf, e, &r);
                return Ok(r);
            }
        }
    }

    fn is_def_eq_binding(&mut self, t: Obj, s: Obj) -> R<bool> {
        self.with_saved_lctx(|tc| {
            let (mut t, mut s) = (t, s);
            let k = expr_kind(&t);
            let mut subst: Args = Args::new();
            loop {
                let mut var_s_type: Option<Obj> = None;
                if !is_equal(binding_domain(&t), binding_domain(&s)) {
                    let vs = instantiate_rev(binding_domain(&s), &subst);
                    let var_t_type = instantiate_rev(binding_domain(&t), &subst);
                    var_s_type = Some(vs);
                    if !tc.is_def_eq(&var_t_type, var_s_type.as_ref().expect("set"))? {
                        return Ok(false);
                    }
                }
                if has_loose_bvars(binding_body(&t)) || has_loose_bvars(binding_body(&s)) {
                    if var_s_type.is_none() {
                        var_s_type = Some(instantiate_rev(binding_domain(&s), &subst));
                    }
                    let fv = tc.lctx.mk_local_decl(
                        &mut tc.st.ngen,
                        binding_name(&s),
                        var_s_type.as_ref().expect("set"),
                        binding_info(&s),
                    );
                    subst.push(fv);
                } else {
                    subst.push(DONT_CARE.get().clone());
                }
                drop(var_s_type);
                t = binding_body(&t).clone();
                s = binding_body(&s).clone();
                if !(expr_kind(&t) == k && expr_kind(&s) == k) {
                    break;
                }
            }
            let t2 = instantiate_rev(&t, &subst);
            let s2 = instantiate_rev(&s, &subst);
            tc.is_def_eq(&t2, &s2)
        })
    }

    fn is_def_eq_level(&self, l1: &Obj, l2: &Obj) -> bool {
        is_equivalent(l1, l2)
    }

    fn is_def_eq_levels(&self, ls1: &Obj, ls2: &Obj) -> bool {
        let (mut a, mut b) = (ls1, ls2);
        loop {
            match (list_is_nil(a), list_is_nil(b)) {
                (true, true) => return true,
                (false, false) => {
                    if !self.is_def_eq_level(list_head(a), list_head(b)) {
                        return false;
                    }
                    a = list_tail(a);
                    b = list_tail(b);
                }
                _ => return false,
            }
        }
    }

    fn quick_is_def_eq(&mut self, t: &Obj, s: &Obj) -> R<LBool> {
        if is_equal(t, s) || self.succeeded_before(t, s) {
            return Ok(LBool::True);
        }
        if expr_kind(t) == expr_kind(s) {
            match expr_kind(t) {
                ExprKind::Lambda | ExprKind::Pi => {
                    return Ok(to_lbool(self.is_def_eq_binding(t.clone(), s.clone())?));
                }
                ExprKind::Sort => {
                    return Ok(to_lbool(self.is_def_eq_level(sort_level(t), sort_level(s))));
                }
                ExprKind::MData => {
                    return Ok(to_lbool(self.is_def_eq(mdata_expr(t), mdata_expr(s))?));
                }
                ExprKind::MVar => unreachable!("quick_is_def_eq: metavariable"),
                ExprKind::BVar
                | ExprKind::FVar
                | ExprKind::App
                | ExprKind::Const
                | ExprKind::Let
                | ExprKind::Proj => {}
                ExprKind::Lit => return Ok(to_lbool(literal_eq(lit_value(t), lit_value(s)))),
            }
        }
        Ok(LBool::Undef)
    }

    fn is_def_eq_args(&mut self, t: Obj, s: Obj) -> R<bool> {
        let (mut t, mut s) = (t, s);
        while is_app(&t) && is_app(&s) {
            if !self.is_def_eq(app_arg(&t), app_arg(&s))? {
                return Ok(false);
            }
            t = app_fn(&t).clone();
            s = app_fn(&s).clone();
        }
        Ok(!is_app(&t) && !is_app(&s))
    }

    fn try_eta_expansion_core(&mut self, t: &Obj, s: &Obj) -> R<bool> {
        if is_lambda(t) && !is_lambda(s) {
            let st = self.infer(s)?;
            let s_type = self.whnf(&st)?;
            drop(st);
            if !is_pi(&s_type) {
                return Ok(false);
            }
            let body = mk_app(s, &mk_bvar(&Nat::from_u64(0)));
            let new_s = mk_lambda(
                binding_name(&s_type),
                binding_domain(&s_type),
                &body,
                binding_info(&s_type),
            );
            drop(body);
            if !self.is_def_eq(t, &new_s)? {
                return Ok(false);
            }
            Ok(true)
        } else {
            Ok(false)
        }
    }

    fn try_eta_expansion(&mut self, t: &Obj, s: &Obj) -> R<bool> {
        Ok(self.try_eta_expansion_core(t, s)? || self.try_eta_expansion_core(s, t)?)
    }

    fn try_eta_struct_core(&mut self, t: &Obj, s: &Obj) -> R<bool> {
        if V4_37 {
            return self.try_eta_struct_core_v4_37(t, s);
        }
        let f = get_app_fn(s).clone();
        if !is_const(&f) {
            return Ok(false);
        }
        let f_info = self.get_const(const_name(&f))?;
        if !f_info.is_constructor() {
            return Ok(false);
        }
        let f_val = f_info.to_constructor_val();
        if get_app_num_args(s) != f_val.ctor_nparams() + f_val.ctor_nfields() {
            return Ok(false);
        }
        if !is_non_rec_structure(self.env(), f_val.ctor_induct()) {
            return Ok(false);
        }
        let tt = self.infer(t)?;
        let st = self.infer(s)?;
        if !self.is_def_eq(&tt, &st)? {
            return Ok(false);
        }
        drop((tt, st));
        let mut s_args: Args = Args::new();
        get_app_args(s, &mut s_args);
        for i in f_val.ctor_nparams()..s_args.len() {
            let proj = mk_proj(
                f_val.ctor_induct(),
                &Nat::from_u64((i - f_val.ctor_nparams()) as u64),
                t,
            );
            if !self.is_def_eq(&proj, &s_args[i])? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// v4.37's `try_eta_struct_core`: `s` may also be a constructor applied to fewer than all its
    /// parameters and fields. Once the types agree, both sides are applied to new free variables
    /// for the missing arguments (the binders of `s`'s type, a constructor's
    /// `As → fields → I As`, so no `whnf`), in a local context restored afterwards; then each
    /// field of `s` must be the corresponding projection of `t`.
    fn try_eta_struct_core_v4_37(&mut self, t: &Obj, s: &Obj) -> R<bool> {
        let sf = get_app_fn(s).clone();
        if !is_const(&sf) {
            return Ok(false);
        }
        let sf_info = self.get_const(const_name(&sf))?;
        if !sf_info.is_constructor() {
            return Ok(false);
        }
        let sf_val = sf_info.to_constructor_val();
        if !is_non_rec_structure(self.env(), sf_val.ctor_induct()) {
            return Ok(false);
        }
        let t_type = self.infer(t)?;
        let s_type = self.infer(s)?;
        if !self.is_def_eq(&t_type, &s_type)? {
            return Ok(false);
        }
        drop(t_type);
        self.with_saved_lctx(|tc| {
            let num_ctor_args = sf_val.ctor_nparams() + sf_val.ctor_nfields();
            let (mut t, mut s) = (t.clone(), s.clone());
            if get_app_num_args(&s) < num_ctor_args {
                let mut fvars: Args = Args::new();
                let mut s_type = s_type;
                while is_pi(&s_type) {
                    let x = tc.lctx.mk_local_decl(
                        &mut tc.st.ngen,
                        binding_name(&s_type),
                        binding_domain(&s_type),
                        binding_info(&s_type),
                    );
                    s_type = instantiate1(binding_body(&s_type), &x);
                    fvars.push(x);
                }
                t = mk_app_n(&t, &fvars);
                s = mk_app_n(&s, &fvars);
            }
            let mut s_args: Args = Args::new();
            get_app_args(&s, &mut s_args);
            for i in sf_val.ctor_nparams()..s_args.len() {
                let proj = mk_proj(
                    sf_val.ctor_induct(),
                    &Nat::from_u64((i - sf_val.ctor_nparams()) as u64),
                    &t,
                );
                if !tc.is_def_eq(&proj, &s_args[i])? {
                    return Ok(false);
                }
            }
            Ok(true)
        })
    }

    fn try_eta_struct(&mut self, t: &Obj, s: &Obj) -> R<bool> {
        Ok(self.try_eta_struct_core(t, s)? || self.try_eta_struct_core(s, t)?)
    }

    fn is_def_eq_app(&mut self, t: &Obj, s: &Obj) -> R<bool> {
        if is_app(t) && is_app(s) {
            let mut t_args: Args = Args::new();
            let mut s_args: Args = Args::new();
            let t_fn = get_app_args(t, &mut t_args).clone();
            let s_fn = get_app_args(s, &mut s_args).clone();
            if self.is_def_eq(&t_fn, &s_fn)? && t_args.len() == s_args.len() {
                let mut i = 0;
                while i < t_args.len() {
                    if !self.is_def_eq(&t_args[i], &s_args[i])? {
                        break;
                    }
                    i += 1;
                }
                if i == t_args.len() {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    fn is_def_eq_proof_irrel(&mut self, t: &Obj, s: &Obj) -> R<LBool> {
        let t_type = self.infer(t)?;
        if !self.is_prop(&t_type)? {
            return Ok(LBool::Undef);
        }
        let s_type = self.infer(s)?;
        Ok(to_lbool(self.is_def_eq(&t_type, &s_type)?))
    }

    fn failed_before(&self, t: &Obj, s: &Obj) -> bool {
        let (ht, hs) = (expr_hash(t), expr_hash(s));
        let f = &self.st.failure;
        if ht < hs {
            pair_contains(f, t, s)
        } else if ht > hs {
            pair_contains(f, s, t)
        } else {
            pair_contains(f, t, s) || pair_contains(f, s, t)
        }
    }

    fn cache_failure(&mut self, t: &Obj, s: &Obj) {
        let k = if expr_hash(t) <= expr_hash(s) {
            PairKey(t.clone(), s.clone())
        } else {
            PairKey(s.clone(), t.clone())
        };
        self.st.failure.insert(k, ());
    }

    fn succeeded_before(&self, t: &Obj, s: &Obj) -> bool {
        let (ht, hs) = (expr_hash(t), expr_hash(s));
        let f = &self.st.success;
        if ht < hs {
            pair_contains(f, t, s)
        } else if ht > hs {
            pair_contains(f, s, t)
        } else {
            pair_contains(f, t, s) || pair_contains(f, s, t)
        }
    }

    fn cache_success(&mut self, t: &Obj, s: &Obj) {
        let k = if expr_hash(t) <= expr_hash(s) {
            PairKey(t.clone(), s.clone())
        } else {
            PairKey(s.clone(), t.clone())
        };
        self.st.success.insert(k, ());
    }

    fn try_unfold_proj_app(&mut self, e: &Obj) -> R<Option<Obj>> {
        let f = get_app_fn(e);
        if is_proj(f) {
            let e_new = self.whnf_core(e, false, false)?;
            return Ok(if !is_equal(&e_new, e) {
                Some(e_new)
            } else {
                None
            });
        }
        Ok(None)
    }

    fn unfold_whnf_core(&mut self, e: &Obj) -> R<Obj> {
        let u = self.unfold_definition(e)?.expect("is_delta succeeded");
        self.whnf_core(&u, false, true)
    }

    fn lazy_delta_reduction_step(&mut self, t_n: &mut Obj, s_n: &mut Obj) -> R<ReductionStatus> {
        let d_t = self.is_delta(t_n);
        let d_s = self.is_delta(s_n);
        match (&d_t, &d_s) {
            (None, None) => return Ok(ReductionStatus::DefUnknown),
            (Some(_), None) => {
                if let Some(s_new) = self.try_unfold_proj_app(s_n)? {
                    *s_n = s_new;
                } else {
                    *t_n = self.unfold_whnf_core(t_n)?;
                }
            }
            (None, Some(_)) => {
                if let Some(t_new) = self.try_unfold_proj_app(t_n)? {
                    *t_n = t_new;
                } else {
                    *s_n = self.unfold_whnf_core(s_n)?;
                }
            }
            (Some(dt), Some(ds)) => {
                let c = compare_hints(dt.get_hints(), ds.get_hints());
                if c < 0 {
                    *t_n = self.unfold_whnf_core(t_n)?;
                } else if c > 0 {
                    *s_n = self.unfold_whnf_core(s_n)?;
                } else {
                    if is_app(t_n)
                        && is_app(s_n)
                        && dt.is_eqp(ds)
                        && hints_is_regular(dt.get_hints())
                        && !self.failed_before(t_n, s_n)
                    {
                        if self.is_def_eq_levels(
                            const_levels(get_app_fn(t_n)),
                            const_levels(get_app_fn(s_n)),
                        ) && self.is_def_eq_args(t_n.clone(), s_n.clone())?
                        {
                            return Ok(ReductionStatus::DefEqual);
                        } else {
                            let (t, s) = (t_n.clone(), s_n.clone());
                            self.cache_failure(&t, &s);
                        }
                    }
                    *t_n = self.unfold_whnf_core(t_n)?;
                    *s_n = self.unfold_whnf_core(s_n)?;
                }
            }
        }
        drop((d_t, d_s));
        Ok(match self.quick_is_def_eq(t_n, s_n)? {
            LBool::True => ReductionStatus::DefEqual,
            LBool::False => ReductionStatus::DefDiff,
            LBool::Undef => ReductionStatus::Continue,
        })
    }

    fn is_def_eq_offset(&mut self, t: &Obj, s: &Obj) -> R<LBool> {
        if is_nat_zero(t) && is_nat_zero(s) {
            return Ok(LBool::True);
        }
        let pred_t = is_nat_succ(t);
        let pred_s = is_nat_succ(s);
        if let (Some(pt), Some(ps)) = (&pred_t, &pred_s) {
            return Ok(to_lbool(self.is_def_eq_core(pt, ps)?));
        }
        Ok(LBool::Undef)
    }

    fn lazy_delta_reduction(&mut self, t_n: &mut Obj, s_n: &mut Obj) -> R<LBool> {
        loop {
            let r = self.is_def_eq_offset(t_n, s_n)?;
            if r != LBool::Undef {
                return Ok(r);
            }
            if (!has_fvar(t_n) && !has_fvar(s_n)) || self.eager_reduce {
                if let Some(t_v) = self.reduce_nat(t_n)? {
                    return Ok(to_lbool(self.is_def_eq_core(&t_v, s_n)?));
                } else if let Some(s_v) = self.reduce_nat(s_n)? {
                    return Ok(to_lbool(self.is_def_eq_core(t_n, &s_v)?));
                }
            }
            match self.lazy_delta_reduction_step(t_n, s_n)? {
                ReductionStatus::Continue => {}
                ReductionStatus::DefUnknown => return Ok(LBool::Undef),
                ReductionStatus::DefEqual => return Ok(LBool::True),
                ReductionStatus::DefDiff => return Ok(LBool::False),
            }
        }
    }

    fn lazy_delta_proj_reduction(
        &mut self,
        t_n: &mut Obj,
        s_n: &mut Obj,
        sname: &Obj,
        idx: &Obj,
    ) -> R<bool> {
        loop {
            match self.lazy_delta_reduction_step(t_n, s_n)? {
                ReductionStatus::Continue => {}
                ReductionStatus::DefEqual => return Ok(true),
                ReductionStatus::DefUnknown | ReductionStatus::DefDiff => {
                    if let Some(i) = to_proj_idx(idx)
                        && let Some(t) = self.reduce_proj_core(t_n.clone(), sname, i)?
                        && let Some(s) = self.reduce_proj_core(s_n.clone(), sname, i)?
                    {
                        return self.is_def_eq_core(&t, &s);
                    }
                    return self.is_def_eq_core(t_n, s_n);
                }
            }
        }
    }

    fn try_string_lit_expansion_core(&mut self, t: &Obj, s: &Obj) -> R<LBool> {
        if is_string_lit(t) && is_app(s) && is_equal(app_fn(s), STRING_MK.get()) {
            let k = string_lit_to_constructor(t);
            let w = self.whnf(&k)?;
            drop(k);
            return Ok(to_lbool(self.is_def_eq_core(&w, s)?));
        }
        Ok(LBool::Undef)
    }

    fn try_string_lit_expansion(&mut self, t: &Obj, s: &Obj) -> R<LBool> {
        let r = self.try_string_lit_expansion_core(t, s)?;
        if r != LBool::Undef {
            return Ok(r);
        }
        self.try_string_lit_expansion_core(s, t)
    }

    fn is_def_eq_unit_like(&mut self, t: &Obj, s: &Obj) -> R<bool> {
        let tt = self.infer(t)?;
        let t_type = self.whnf(&tt)?;
        drop(tt);
        let i = get_app_fn(&t_type).clone();
        if !is_const(&i) || !is_non_rec_structure(self.env(), const_name(&i)) {
            return Ok(false);
        }
        let ctor_name = list_head(
            self.env()
                .get(const_name(&i))?
                .to_inductive_val()
                .ind_cnstrs(),
        )
        .clone();
        let ctor_info = self.get_const(&ctor_name)?;
        let ctor_val = ctor_info.to_constructor_val();
        if ctor_val.ctor_nfields() != 0 {
            return Ok(false);
        }
        let st = self.infer(s)?;
        self.is_def_eq_core(&t_type, &st)
    }

    /// `is_def_eq_core`.
    fn is_def_eq_core(&mut self, t: &Obj, s: &Obj) -> R<bool> {
        let _guard = RecDepthGuard::new()?;
        check_system("is_definitionally_equal", true)?;
        let r = self.quick_is_def_eq(t, s)?;
        if r != LBool::Undef {
            return Ok(r == LBool::True);
        }
        // `Bool.true` with no universe levels, as `Bool.true` is: a constant of that name with
        // levels is another (a `Bool.true.{u}` declared in a file without `Init`: Lean's
        // `type_checker.cpp` compares the names alone, which takes `Bool.true.{0}` for
        // `Bool.true.{1}` and proves `False`; the kernel soundness audit, Dec 14).
        let is_true = |e: &Obj| is_const_named(e, BOOL_TRUE.get()) && list_is_nil(const_levels(e));
        if (!has_fvar(t) || self.eager_reduce) && is_true(s) {
            let w = self.whnf(t)?;
            if is_true(&w) {
                return Ok(true);
            }
        }
        // v4.37 tries proof irrelevance before `whnf_core`, on the terms themselves.
        if V4_37 {
            let r = self.is_def_eq_proof_irrel(t, s)?;
            if r != LBool::Undef {
                return Ok(r == LBool::True);
            }
        }
        let mut t_n = self.whnf_core(t, false, true)?;
        let mut s_n = self.whnf_core(s, false, true)?;
        if !is_eqp(&t_n, t) || !is_eqp(&s_n, s) {
            let r = self.quick_is_def_eq(&t_n, &s_n)?;
            if r != LBool::Undef {
                return Ok(r == LBool::True);
            }
        }
        if !V4_37 {
            let r = self.is_def_eq_proof_irrel(&t_n, &s_n)?;
            if r != LBool::Undef {
                return Ok(r == LBool::True);
            }
        }
        let r = self.lazy_delta_reduction(&mut t_n, &mut s_n)?;
        if r != LBool::Undef {
            return Ok(r == LBool::True);
        }
        if is_const(&t_n)
            && is_const(&s_n)
            && name_eq(const_name(&t_n), const_name(&s_n))
            && self.is_def_eq_levels(const_levels(&t_n), const_levels(&s_n))
        {
            return Ok(true);
        }
        if is_fvar(&t_n) && is_fvar(&s_n) && name_eq(fvar_name(&t_n), fvar_name(&s_n)) {
            return Ok(true);
        }
        if is_proj(&t_n)
            && is_proj(&s_n)
            && name_eq(proj_sname(&t_n), proj_sname(&s_n))
            && Nat::eq(proj_idx(&t_n), proj_idx(&s_n))
        {
            let mut t_c = proj_expr(&t_n).clone();
            let mut s_c = proj_expr(&s_n).clone();
            if self.lazy_delta_proj_reduction(
                &mut t_c,
                &mut s_c,
                proj_sname(&t_n),
                proj_idx(&t_n),
            )? {
                return Ok(true);
            }
        }
        let t_n_n = self.whnf_core(&t_n, false, false)?;
        let s_n_n = self.whnf_core(&s_n, false, false)?;
        if !is_eqp(&t_n_n, &t_n) || !is_eqp(&s_n_n, &s_n) {
            return self.is_def_eq_core(&t_n_n, &s_n_n);
        }
        drop((t_n_n, s_n_n));
        if self.is_def_eq_app(&t_n, &s_n)? {
            return Ok(true);
        }
        if self.try_eta_expansion(&t_n, &s_n)? {
            return Ok(true);
        }
        if self.try_eta_struct(&t_n, &s_n)? {
            return Ok(true);
        }
        let r = self.try_string_lit_expansion(&t_n, &s_n)?;
        if r != LBool::Undef {
            return Ok(r == LBool::True);
        }
        if self.is_def_eq_unit_like(&t_n, &s_n)? {
            return Ok(true);
        }
        Ok(false)
    }

    /// `is_def_eq`.
    pub fn is_def_eq(&mut self, t: &Obj, s: &Obj) -> R<bool> {
        let r = self.is_def_eq_core(t, s)?;
        if r {
            self.cache_success(t, s);
        }
        Ok(r)
    }
}

/// `mk_bool_true` (`library/util.cpp`): a copy of the persistent `Bool.true` constant.
fn mk_bool_true() -> Obj {
    BOOL_TRUE_E.get().clone()
}

/// `mk_bool_false`.
fn mk_bool_false() -> Obj {
    BOOL_FALSE_E.get().clone()
}
