//! Port of Lean v4.36.0's `src/Lean/Meta/ExprDefEq.lean` (Copyright Microsoft Corporation, Apache
//! 2.0) on SAFETY.md's safe API: `isExprDefEqAux` (`@[export lean_is_expr_def_eq]`), the
//! assignment checks (`checkAssignment`, `@[export lean_checked_assign]`), lazy delta reduction,
//! the quick cases, projections, eta and the definitional equality caches.

use crate::meta::basic::{LocalDeclExt, MetaM, MetaOps, expr_array};
use crate::meta::imports::{self as lean, MetaResult};
use crate::meta::infer_type::LBool;

// Used up to v4.36 only (the ports below are held on v4.37).

use crate::core::rt::message::MessageData;
use crate::core::rt::trace::{add_trace, is_tracing_enabled_for};
use crate::core::rt::views::*;
use crate::m;
use lean_types::lean::exception::Exception;
use slean_leanobj::fx::FxHashSet;
use std::collections::{HashMap, HashSet};

crate::static_name! {
    C_IS_DEF_EQ = "Meta.isDefEq";
    C_ETA_STRUCT = "Meta.isDefEq.eta.struct";
    C_TRANSPARENCY = "Meta.isDefEq.transparency";
    C_CHECK_TYPES = "Meta.isDefEq.assign.checkTypes";
    C_DIAGNOSTICS = "diagnostics";
    C_OUT_OF_SCOPE = "Meta.isDefEq.assign.outOfScopeFVar";
    C_OCCURS = "Meta.isDefEq.assign.occursCheck";
    C_READ_ONLY = "Meta.isDefEq.assign.readOnlyMVarWithBiggerLCtx";
    C_FO_APPROX = "Meta.isDefEq.foApprox";
    C_CONST_APPROX = "Meta.isDefEq.constApprox";
    C_ASSIGN = "Meta.isDefEq.assign";
    C_BEFORE_MK_LAMBDA = "Meta.isDefEq.assign.beforeMkLambda";
    C_TYPE_ERROR = "Meta.isDefEq.assign.typeError";
    C_UNFOLD_LEFT = "Meta.isDefEq.delta.unfoldLeft";
    C_UNFOLD_RIGHT = "Meta.isDefEq.delta.unfoldRight";
    C_UNFOLD_LEFT_RIGHT = "Meta.isDefEq.delta.unfoldLeftRight";
    C_DELTA = "Meta.isDefEq.delta";
    C_STUCK = "Meta.isDefEq.stuck";
    C_STUCK_MVAR = "Meta.isDefEq.stuckMVar";
    C_ON_FAILURE = "Meta.isDefEq.onFailure";
    C_CACHE = "Meta.isDefEq.cache";
    N_STRING_OF_LIST = "String.ofList";
    N_PRINT_TRANSPARENCY = "trace.Meta.isDefEq.printTransparency";
}

// ---------------------------------------------------------------------------------------------
// Helpers.

fn lb(b: bool) -> LBool {
    if b { LBool::True } else { LBool::False }
}

fn to_lbool(r: MetaResult<bool>) -> MetaResult<LBool> {
    r.map(lb)
}

fn trace(
    m: &mut MetaM<'_>,
    cls: &Name,
    msg: impl FnOnce(&mut MetaM<'_>) -> MetaResult<MessageData>,
) -> MetaResult<()> {
    if is_tracing_enabled_for(m.inner(), cls) {
        let msg = msg(m)?;
        add_trace(m, cls, msg)?;
    }
    Ok(())
}

/// `toMessageData (es : Array Expr)`: `MessageData.ofList`, as `[a, b]`.
fn msg_exprs(es: &[Expr]) -> MessageData {
    let mut l = List::nil();
    for e in es.iter().rev() {
        l = List::cons(crate::core::rt::message::of_expr(e), l);
    }
    crate::core::rt::message::of_list(l)
}

/// `Meta.isExprDefEqAux t s`.
fn def_eq(m: &mut MetaM<'_>, t: Expr, s: Expr) -> MetaResult<bool> {
    is_expr_def_eq_aux_impl(m, t, s)
}

fn mvar_id(e: &Expr) -> Option<&MVarId> {
    match e.view() {
        ExprView::Mvar { mvar_id } => Some(mvar_id),
        _ => None,
    }
}

fn nat_usize(n: &Nat) -> usize {
    n.to_small().unwrap_or(usize::MAX)
}

fn mk_app_n(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, a.clone()))
}

fn mvar_is_assigned(m: &MetaM<'_>, id: &MVarId) -> bool {
    m.with_mctx_ref(|mctx| crate::meta::meta_basic::mctx_expr_assignment(mctx, id).is_some())
}

fn is_instance_typed(m: &MetaM<'_>, id: &MVarId) -> bool {
    {
        use slean_rt::containers::PersistentHashMapExt;
        m.with_mctx_ref(|mctx| mctx.instance_typed_m_vars().contains(id))
    }
}

fn get_delayed(
    m: &MetaM<'_>,
    id: &MVarId,
) -> Option<lean_types::lean::metavar_context::DelayedMetavarAssignment> {
    m.with_mctx_ref(|mctx| crate::meta::meta_basic::mctx_delayed_assignment(mctx, id).cloned())
}

fn read_only_or_synthetic_opaque(m: &mut MetaM<'_>, id: &MVarId) -> MetaResult<bool> {
    crate::meta::meta_basic::mvar_id_is_read_only_or_synthetic_opaque(m, id)
}

// ---------------------------------------------------------------------------------------------
// Configurations.

// ---------------------------------------------------------------------------------------------
// Eta, literals and arguments.

/// `isAbstractedUnassignedMVar e`.
pub fn is_abstracted_unassigned_mvar(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<bool> {
    match e.view() {
        ExprView::Lam { body, .. } => is_abstracted_unassigned_mvar(m, body),
        ExprView::App { r#fn, .. } => is_abstracted_unassigned_mvar(m, r#fn),
        ExprView::Mvar { mvar_id } => {
            if read_only_or_synthetic_opaque(m, mvar_id)? {
                Ok(false)
            } else {
                Ok(!mvar_is_assigned(m, mvar_id))
            }
        }
        _ => Ok(false),
    }
}

/// `isDefEqNat s t`.
fn is_def_eq_nat(m: &mut MetaM<'_>, s: &Expr, t: &Expr) -> MetaResult<LBool> {
    if s.has_fvar() || s.has_mvar() || t.has_fvar() || t.has_mvar() {
        return Ok(LBool::Undef);
    }
    let s2 = crate::meta::whnf::reduce_nat_q(m, s)?;
    let t2 = crate::meta::whnf::reduce_nat_q(m, t)?;
    match (s2, t2) {
        (Some(s), Some(t)) => to_lbool(def_eq(m, s, t)),
        (Some(s), None) => to_lbool(def_eq(m, s, t.clone())),
        (None, Some(t)) => to_lbool(def_eq(m, s.clone(), t)),
        (None, None) => Ok(LBool::Undef),
    }
}

/// `isDefEqStringLit s t`.
fn is_def_eq_string_lit(m: &mut MetaM<'_>, s: &Expr, t: &Expr) -> MetaResult<LBool> {
    use crate::meta::app_builder::{is_app_of, is_string_lit};
    if is_string_lit(s) && is_app_of(t, N_STRING_OF_LIST.get()) {
        let s2 = crate::meta::whnf::to_ctor_if_lit(m, s.clone())?;
        to_lbool(def_eq(m, s2, t.clone()))
    } else if is_app_of(s, N_STRING_OF_LIST.get()) && is_string_lit(t) {
        let t2 = crate::meta::whnf::to_ctor_if_lit(m, t.clone())?;
        to_lbool(def_eq(m, s.clone(), t2))
    } else {
        Ok(LBool::Undef)
    }
}

/// `isEtaUnassignedMVar e`.
fn is_eta_unassigned_mvar(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<bool> {
    match crate::data::vocab::expr2::eta_expanded_q(e.clone()).get() {
        Some(x) => match x.view() {
            ExprView::Mvar { mvar_id } => {
                if read_only_or_synthetic_opaque(m, mvar_id)? {
                    Ok(false)
                } else {
                    Ok(!mvar_is_assigned(m, mvar_id))
                }
            }
            _ => Ok(false),
        },
        None => Ok(false),
    }
}

/// `spineMVarsAdmissible e`.
fn spine_mvars_admissible(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<bool> {
    if !e.has_expr_mvar() {
        return Ok(true);
    }
    match e.view() {
        ExprView::Mvar { mvar_id } => {
            if let Some(d) = get_delayed(m, mvar_id) {
                spine_mvars_admissible(m, &Expr::mvar(d.mvar_id_pending().clone()))
            } else {
                Ok(is_instance_typed(m, mvar_id) || read_only_or_synthetic_opaque(m, mvar_id)?)
            }
        }
        ExprView::App { r#fn, .. } => spine_mvars_admissible(m, r#fn),
        ExprView::Lam { body, .. } => spine_mvars_admissible(m, body),
        ExprView::LetE { value, body, .. } => {
            Ok(spine_mvars_admissible(m, value)? && spine_mvars_admissible(m, body)?)
        }
        ExprView::Proj { r#struct, .. } => spine_mvars_admissible(m, r#struct),
        ExprView::Mdata { expr, .. } => spine_mvars_admissible(m, expr),
        _ => Ok(true),
    }
}

/// `mkAuxMVar lctx localInsts type numScopeArgs`.
fn mk_aux_mvar(
    m: &mut MetaM<'_>,
    lctx: LocalContext,
    local_insts: LArray<LocalInstance>,
    ty: Expr,
    num_scope_args: Nat,
) -> Expr {
    crate::meta::meta_basic::mk_fresh_expr_mvar_at(
        m,
        lctx,
        local_insts,
        ty,
        0,
        Name::anonymous(),
        num_scope_args,
    )
}

// ---------------------------------------------------------------------------------------------
// `CheckAssignment`.

/// Why a `CheckAssignment` check gave up (its two internal exceptions).
enum CheckFail {
    /// `checkAssignmentExceptionId`.
    Check,
    /// `outOfScopeExceptionId`.
    OutOfScope,
    /// Any other exception.
    Ex(Exception),
}

impl From<Exception> for CheckFail {
    fn from(e: Exception) -> Self {
        CheckFail::Ex(e)
    }
}

type CheckResult<T> = Result<T, CheckFail>;

/// An expression up to `Expr.equal` (`ExprStructMap`'s key).
struct StructEq(Expr);

impl PartialEq for StructEq {
    fn eq(&self, o: &Self) -> bool {
        self.0.as_obj().addr() == o.0.as_obj().addr()
            || slean_leanobj::expr_eq::expr_equal(&self.0, &o.0)
    }
}
impl Eq for StructEq {}
impl std::hash::Hash for StructEq {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        h.write_u64(lean_types::expr_data::ExprDataApi::hash(&self.0));
    }
}

struct CheckCtx {
    mvar_id: MVarId,
    mvar_decl: MetavarDecl,
    fvars: Vec<Expr>,
    has_ctx_locals: bool,
    rhs: Expr,
}

struct Checker<'c> {
    ctx: &'c CheckCtx,
    cache: HashMap<StructEq, Expr>,
}

impl Checker<'_> {
    fn add_assignment_info(&self, msg: MessageData) -> MessageData {
        m!(
            msg,
            " @ ",
            Expr::mvar(self.ctx.mvar_id.clone()),
            " ",
            msg_exprs(&self.ctx.fvars),
            " := ",
            self.ctx.rhs.clone()
        )
    }

    fn check_fvar(&mut self, m: &mut MetaM<'_>, fvar: &Expr) -> CheckResult<Expr> {
        if crate::meta::meta_basic::lctx_contains_fvar(self.ctx.mvar_decl.lctx(), fvar) {
            return Ok(fvar.clone());
        }
        let found = crate::data::vocab::local_context::find_fvar_q(m.lctx().clone(), fvar)
            .get()
            .cloned();
        if let Some(d) = found {
            if let lean_types::lean::local_context::LocalDeclView::Ldecl {
                value,
                nondep: false,
                ..
            } = d.view()
            {
                let v = value.clone();
                return self.check(m, &v);
            }
        }
        if self.ctx.fvars.iter().any(|x| x == fvar) {
            return Ok(fvar.clone());
        }
        let info = self.add_assignment_info(m!(fvar.clone()));
        trace(m, C_OUT_OF_SCOPE.get(), |_| Ok(info))?;
        Err(CheckFail::OutOfScope)
    }

    fn check_mvar(&mut self, m: &mut MetaM<'_>, mvar: &Expr) -> CheckResult<Expr> {
        let id = mvar_id(mvar).expect("a metavariable").clone();
        if id == self.ctx.mvar_id {
            let info = self.add_assignment_info(m!("occurs check failed"));
            trace(m, C_OCCURS.get(), |_| Ok(info))?;
            return Err(CheckFail::Check);
        }
        if let Some(v) = m.get_expr_mvar_assignment(&id) {
            return self.check(m, &v);
        }
        let Some(mvar_decl) = crate::meta::meta_basic::mvar_id_find_decl_q(m, &id) else {
            return Err(CheckFail::Ex(throw_unknown_mvar::<()>(m, &id).unwrap_err()));
        };
        if self.ctx.has_ctx_locals {
            return Err(CheckFail::Check);
        }
        if let Some(d) = get_delayed(m, &id) {
            if !occurs_check(
                m,
                &self.ctx.mvar_id,
                &Expr::mvar(d.mvar_id_pending().clone()),
            ) {
                let info = self.add_assignment_info(m!("occurs check failed"));
                trace(m, C_OCCURS.get(), |_| Ok(info))?;
                return Err(CheckFail::Check);
            }
        }
        let fvars = expr_array(&self.ctx.fvars);
        if crate::data::vocab::local_context::odb_entries::is_sub_prefix_of(
            mvar_decl.lctx(),
            self.ctx.mvar_decl.lctx(),
            &fvars,
        ) {
            return Ok(mvar.clone());
        }
        let depth_differs = m.with_mctx_ref(|mctx| mvar_decl.depth() != mctx.depth());
        if depth_differs
            || crate::data::vocab::metavar_context::metavar_kind_is_synthetic_opaque(
                lean_types::lean::metavar_context::MetavarKind::from_repr(mvar_decl.kind() as u8),
            )
        {
            let info = self.add_assignment_info(m!(Expr::mvar(id.clone())));
            trace(m, C_READ_ONLY.get(), |_| Ok(info))?;
            return Err(CheckFail::Check);
        }
        let cfg = m.config_ref();
        if !(cfg.ctx_approx()
            && crate::data::vocab::local_context::odb_entries::is_sub_prefix_of(
                self.ctx.mvar_decl.lctx(),
                mvar_decl.lctx(),
                &LArray::new(),
            ))
        {
            let info = self.add_assignment_info(m!(Expr::mvar(id.clone())));
            trace(m, C_READ_ONLY.get(), |_| Ok(info))?;
            return Err(CheckFail::Check);
        }
        let mut to_erase: Vec<FVarId> = Vec::new();
        let decls = local_decls(mvar_decl.lctx());
        for d in decls {
            let fid = d.fvar_id().clone();
            if crate::meta::meta_basic::lctx_contains(self.ctx.mvar_decl.lctx(), &fid) {
                continue;
            }
            if self.ctx.fvars.iter().any(|x| x.fvar_id() == &fid) {
                if find_local_decl_depends_on(m, &d, &to_erase)? {
                    to_erase.push(fid);
                }
            } else {
                to_erase.push(fid);
            }
        }
        let mut lctx = mvar_decl.lctx().clone();
        for f in &to_erase {
            lctx = crate::data::vocab::local_context::erase(lctx, f);
        }
        let local_insts: Vec<LocalInstance> = mvar_decl
            .local_instances()
            .iter()
            .filter(|li| !to_erase.contains(li.fvar().fvar_id()))
            .cloned()
            .collect();
        let mvar_type = self.check(m, mvar_decl.r#type())?;
        let new_mvar = mk_aux_mvar(
            m,
            lctx,
            LArray::from_vec(local_insts),
            mvar_type,
            mvar_decl.num_scope_args().clone(),
        );
        lean::mvar_id_assign(m, id, new_mvar.clone())?;
        Ok(new_mvar)
    }

    fn check_app(&mut self, m: &mut MetaM<'_>, e: &Expr) -> CheckResult<Expr> {
        let f = e.get_app_fn().clone();
        let args = e.get_app_args();
        let cfg = m.config_ref();
        if f.is_mvar()
            && cfg.ctx_approx()
            && args
                .iter()
                .all(|a| matches!(a.view(), ExprView::Fvar { .. }))
        {
            let f = self.check(m, &f)?;
            let mut out = Vec::with_capacity(args.len());
            let mut failed = None;
            for a in &args {
                match self.check(m, a) {
                    Ok(a) => out.push(a),
                    Err(CheckFail::OutOfScope) => {
                        failed = Some(CheckFail::OutOfScope);
                        break;
                    }
                    Err(e) => return Err(e),
                }
            }
            let Some(ex) = failed else {
                return Ok(mk_app_n(f, &out));
            };
            let Some(fid) = mvar_id(&f).cloned() else {
                return Err(ex);
            };
            if get_delayed(m, &fid).is_some() {
                return Err(ex);
            }
            let e_type = m.infer_type(e.clone())?;
            let mvar_type = self.check(m, &e_type)?;
            let new_mvar = mk_aux_mvar(
                m,
                self.ctx.mvar_decl.lctx().clone(),
                self.ctx.mvar_decl.local_instances().clone(),
                mvar_type,
                Nat::small(0),
            );
            if assign_to_const_fun(m, &f, args.len(), &new_mvar)? {
                Ok(new_mvar)
            } else {
                Err(ex)
            }
        } else {
            let f = self.check(m, &f)?;
            let mut out = Vec::with_capacity(args.len());
            for a in &args {
                out.push(self.check(m, a)?);
            }
            Ok(mk_app_n(f, &out))
        }
    }

    fn check(&mut self, m: &mut MetaM<'_>, e: &Expr) -> CheckResult<Expr> {
        if !e.has_expr_mvar() && !e.has_fvar() {
            return Ok(e.clone());
        }
        let key = StructEq(e.clone());
        if let Some(r) = self.cache.get(&key) {
            return Ok(r.clone());
        }
        let r = match e.view() {
            ExprView::Mdata { expr, .. } => {
                let b = self.check(m, expr)?;
                e.update_mdata(b)
            }
            ExprView::Proj { r#struct, .. } => {
                let s = self.check(m, r#struct)?;
                e.update_proj(s)
            }
            ExprView::Lam {
                binder_type, body, ..
            } => {
                let d = self.check(m, binder_type)?;
                let b = self.check(m, body)?;
                e.update_lambda(d, b)
            }
            ExprView::ForallE {
                binder_type, body, ..
            } => {
                let d = self.check(m, binder_type)?;
                let b = self.check(m, body)?;
                e.update_forall(d, b)
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                let t = self.check(m, r#type)?;
                let v = self.check(m, value)?;
                let b = self.check(m, body)?;
                e.update_let(t, v, b)
            }
            ExprView::Bvar { .. }
            | ExprView::Sort { .. }
            | ExprView::Const { .. }
            | ExprView::Lit { .. } => e.clone(),
            ExprView::Fvar { .. } => self.check_fvar(m, e)?,
            ExprView::Mvar { .. } => self.check_mvar(m, e)?,
            ExprView::App { .. } => match self.check_app(m, e) {
                Ok(r) => r,
                Err(CheckFail::Check | CheckFail::OutOfScope)
                    if crate::data::vocab::expr2::is_head_beta_target(e, false) =>
                {
                    self.check_app(m, &crate::data::vocab::expr2::head_beta(e.clone()))?
                }
                Err(err) => return Err(err),
            },
            _ => unreachable!("Expr: a constructor"),
        };
        self.cache.insert(key, r.clone());
        Ok(r)
    }
}

fn throw_unknown_mvar<T>(m: &mut MetaM<'_>, id: &MVarId) -> MetaResult<T> {
    lean::throw_error_meta(m, m!("unknown metavariable '?", id.name().clone(), "'"))
}

/// The declarations of `lctx`, in order.
pub(crate) fn local_decls(lctx: &LocalContext) -> Vec<LocalDecl> {
    let n = nat_usize(&crate::data::vocab::local_context::num_indices(
        lctx.clone(),
    ));
    let mut out = Vec::new();
    for i in 0..n {
        if let Some(d) = crate::data::vocab::local_context::get_at_q(lctx, &Nat::small(i)).get() {
            out.push(d.clone());
        }
    }
    out
}

/// `DependsOn.State.visited`: the expressions the walk met, by address, each kept alive until the
/// walk ends. The walk instantiates metavariable-headed applications (fresh terms, freed when their
/// visit returns) and reads assignments that `instantiateMVars` may replace in the metavariable
/// context; an address in a bare set could then be reused by a later, different term, which the
/// walk would skip as visited and miss its free variables (Lean's `ExprSet` compares
/// structurally). `subst` decided a goal did not depend on its equation that way and built a
/// non-dependent motive the kernel rejected (spec 001 FR1, tests/lean/tactic/subst_dep_elim.lean).
#[derive(Default)]
struct Visited {
    addrs: FxHashSet<usize>,
    keep: Vec<Expr>,
}

impl Visited {
    /// Whether `e` is new (and, if so, records it).
    fn insert(&mut self, e: &Expr) -> bool {
        if self.addrs.insert(e.as_obj().addr()) {
            self.keep.push(e.clone());
            true
        } else {
            false
        }
    }
}

/// `findLocalDeclDependsOn localDecl (toErase.contains ·)` (with `generalizeNondepLet := true`:
/// the value of a nondependent `let` is not visited).
pub(crate) fn find_local_decl_depends_on(
    m: &mut MetaM<'_>,
    d: &LocalDecl,
    to_erase: &[FVarId],
) -> MetaResult<bool> {
    let mut visited = Visited::default();
    if depends_on_main(m, d.type_(), to_erase, &mut visited)? {
        return Ok(true);
    }
    match crate::data::vocab::local_context::value_q(d, false).get() {
        Some(v) => depends_on_main(m, v, to_erase, &mut visited),
        None => Ok(false),
    }
}

/// `dependsOn e fvarId` (`exprDependsOn`: `findExprDependsOn e (fvarId == ·)`).
pub fn expr_depends_on(m: &mut MetaM<'_>, e: &Expr, fvar_id: &FVarId) -> MetaResult<bool> {
    depends_on_main(m, e, std::slice::from_ref(fvar_id), &mut Visited::default())
}

/// `DependsOn.main pf (fun _ => false) e` with `pf := (toErase.contains ·)`; instantiating
/// metavariable-headed applications updates the metavariable context, as `findExprDependsOn`'s
/// `setMCtx` does.
fn depends_on_main(
    m: &mut MetaM<'_>,
    e: &Expr,
    to_erase: &[FVarId],
    visited: &mut Visited,
) -> MetaResult<bool> {
    if !e.has_fvar() && !e.has_mvar() {
        return Ok(false);
    }
    depends_on_visit(m, e, to_erase, visited)
}

fn depends_on_visit(
    m: &mut MetaM<'_>,
    e: &Expr,
    to_erase: &[FVarId],
    visited: &mut Visited,
) -> MetaResult<bool> {
    if !e.has_mvar() && !e.has_fvar() {
        return Ok(false);
    }
    if !visited.insert(e) {
        return Ok(false);
    }
    depends_on_visit_main(m, e, to_erase, visited)
}

fn depends_on_visit_app(
    m: &mut MetaM<'_>,
    e: &Expr,
    to_erase: &[FVarId],
    visited: &mut Visited,
) -> MetaResult<bool> {
    match e.view() {
        ExprView::App { r#fn, arg } => Ok(depends_on_visit_app(m, r#fn, to_erase, visited)?
            || depends_on_visit(m, arg, to_erase, visited)?),
        _ => depends_on_visit(m, e, to_erase, visited),
    }
}

fn depends_on_visit_main(
    m: &mut MetaM<'_>,
    e: &Expr,
    to_erase: &[FVarId],
    visited: &mut Visited,
) -> MetaResult<bool> {
    match e.view() {
        ExprView::Proj { r#struct, .. } => depends_on_visit(m, r#struct, to_erase, visited),
        ExprView::ForallE {
            binder_type, body, ..
        }
        | ExprView::Lam {
            binder_type, body, ..
        } => Ok(depends_on_visit(m, binder_type, to_erase, visited)?
            || depends_on_visit(m, body, to_erase, visited)?),
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => Ok(depends_on_visit(m, r#type, to_erase, visited)?
            || depends_on_visit(m, value, to_erase, visited)?
            || depends_on_visit(m, body, to_erase, visited)?),
        ExprView::Mdata { expr, .. } => depends_on_visit(m, expr, to_erase, visited),
        ExprView::App { .. } => {
            let f = e.get_app_fn().clone();
            if f.is_mvar() {
                let e2 = m.instantiate_mvars(e.clone());
                if e2.get_app_fn() != &f {
                    depends_on_visit_main(m, &e2, to_erase, visited)
                } else {
                    depends_on_visit_app(m, e, to_erase, visited)
                }
            } else {
                depends_on_visit_app(m, e, to_erase, visited)
            }
        }
        ExprView::Mvar { mvar_id } => match m.get_expr_mvar_assignment(mvar_id) {
            Some(a) => depends_on_visit(m, &a, to_erase, visited),
            None => {
                // `(← getMCtx).getDecl mvarId |>.lctx`: an unknown metavariable has Lean's
                // `panic!` default, an empty local context.
                Ok(
                    match crate::meta::meta_basic::mvar_id_find_decl_q(m, mvar_id) {
                        Some(decl) => local_decls(decl.lctx())
                            .iter()
                            .any(|d| to_erase.contains(d.fvar_id())),
                        None => false,
                    },
                )
            }
        },
        ExprView::Fvar { fvar_id } => Ok(to_erase.contains(fvar_id)),
        _ => Ok(false),
    }
}

/// `CheckAssignment.run (check v) mvarId fvars hasCtxLocals v` (`checkAssignmentAux`).
fn check_assignment_aux(
    m: &mut MetaM<'_>,
    id: &MVarId,
    fvars: &[Expr],
    has_ctx_locals: bool,
    v: &Expr,
) -> MetaResult<Option<Expr>> {
    let mvar_decl = crate::meta::meta_basic::mvar_id_get_decl(m, id)?;
    let ctx = CheckCtx {
        mvar_id: id.clone(),
        mvar_decl,
        fvars: fvars.to_vec(),
        has_ctx_locals,
        rhs: v.clone(),
    };
    let mut ch = Checker {
        ctx: &ctx,
        cache: HashMap::new(),
    };
    let r = ch.check(m, v);
    charge_visited(ch.cache.len());
    match r {
        Ok(e) => Ok(Some(e)),
        Err(CheckFail::Check | CheckFail::OutOfScope) => Ok(None),
        Err(CheckFail::Ex(e)) => Err(e),
    }
}

/// `assignToConstFun mvar numArgs newMVar`: assigns `mvar := fun _ … _ => newMVar` via native
/// `isDefEq` (used by `CheckAssignment.checkApp` for `constApprox`).
fn assign_to_const_fun(
    m: &mut MetaM<'_>,
    mvar: &Expr,
    num_args: usize,
    new_mvar: &Expr,
) -> MetaResult<bool> {
    let Some(id) = mvar_id(mvar).cloned() else {
        return Ok(false);
    };
    let mvar_decl = m.get_mvar_decl(&id)?;
    let ty = mvar_decl.r#type().clone();
    m.forall_telescope_reducing_aux(ty, Some(num_args), false, false, |m, xs, _| {
        if xs.len() != num_args {
            return Ok(false);
        }
        let v = crate::meta::binding::exports::mk_lambda_fvars(
            m,
            &expr_array(xs),
            new_mvar.clone(),
            false,
            true,
            true,
            true,
            BinderInfo::Implicit,
        )?;
        let Some(v) = check_assignment(m, &id, &[], &v)? else {
            return Ok(false);
        };
        crate::meta::whnf_shadow::is_def_eq_native(m, mvar.clone(), v)
    })
}

/// `CheckAssignmentQuick.check hasCtxLocals mctx lctx mvarDecl mvarId fvars e`.
fn check_assignment_quick(
    has_ctx_locals: bool,
    mctx: &MetavarContext,
    lctx: &LocalContext,
    mvar_decl: &MetavarDecl,
    id: &MVarId,
    fvars: &[Expr],
    e: &Expr,
) -> bool {
    if !e.has_expr_mvar() && !e.has_fvar() {
        return true;
    }
    let mut visited: FxHashSet<usize> = FxHashSet::default();
    let fvars_arr = expr_array(fvars);
    let r = quick_visit(
        has_ctx_locals,
        mctx,
        lctx,
        mvar_decl,
        id,
        fvars,
        &fvars_arr,
        e,
        &mut visited,
    );
    charge_visited(visited.len());
    r
}

/// spec 001 FR5: the heartbeats of a walk Lean runs in `StateM` over a hash set or map of the
/// nodes it has seen (`PtrSet Expr` in `CheckAssignmentQuick` and `typeOccursCheck`, `ExprSet` in
/// `occursCheck`, `CheckAssignment`'s `ExprStructMap` cache), which the Rust walk keeps in a Rust
/// set and does not allocate for: each node Lean records costs it at least two small objects (the
/// bucket's `AssocList.cons` and the visit's `(result, state)` pair), so `n` recorded nodes charge
/// `2 n`. Without it, a search whose terms grow (a doomed `synthInstance` building ever deeper
/// coercion types) ran several times more steps than Lean before `synthInstance.maxHeartbeats`
/// stopped it, each step costlier than the last.
fn charge_visited(n: usize) {
    slean_leanobj::abi::add_heartbeats(2 * n as u64);
}

#[allow(clippy::too_many_arguments)]
fn quick_visit(
    has_ctx_locals: bool,
    mctx: &MetavarContext,
    lctx: &LocalContext,
    mvar_decl: &MetavarDecl,
    id: &MVarId,
    fvars: &[Expr],
    fvars_arr: &LArray<Expr>,
    e: &Expr,
    visited: &mut FxHashSet<usize>,
) -> bool {
    if !e.has_expr_mvar() && !e.has_fvar() {
        return true;
    }
    if !visited.insert(e.as_obj().addr()) {
        return true;
    }
    let v = |x: &Expr, visited: &mut FxHashSet<usize>| {
        quick_visit(
            has_ctx_locals,
            mctx,
            lctx,
            mvar_decl,
            id,
            fvars,
            fvars_arr,
            x,
            visited,
        )
    };
    match e.view() {
        ExprView::Mdata { expr, .. } => v(expr, visited),
        ExprView::Proj { r#struct, .. } => v(r#struct, visited),
        ExprView::App { r#fn, arg } => v(r#fn, visited) && v(arg, visited),
        ExprView::Lam {
            binder_type, body, ..
        }
        | ExprView::ForallE {
            binder_type, body, ..
        } => v(binder_type, visited) && v(body, visited),
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => v(r#type, visited) && v(value, visited) && v(body, visited),
        ExprView::Bvar { .. }
        | ExprView::Sort { .. }
        | ExprView::Const { .. }
        | ExprView::Lit { .. } => true,
        ExprView::Fvar { fvar_id } => {
            if crate::meta::meta_basic::lctx_contains(mvar_decl.lctx(), fvar_id) {
                return true;
            }
            if let Some(d) = crate::meta::meta_basic::lctx_find(&lctx, fvar_id) {
                if matches!(
                    d.view(),
                    lean_types::lean::local_context::LocalDeclView::Ldecl { nondep: false, .. }
                ) {
                    return false;
                }
            }
            fvars.iter().any(|x| x.fvar_id() == fvar_id)
        }
        ExprView::Mvar { mvar_id: id2 } => {
            if crate::meta::meta_basic::mctx_expr_assignment(mctx, id2).is_some() {
                return false;
            }
            if id2 == id {
                return false;
            }
            let Some(d2) = lean::metavar_context_find_decl_q(mctx, id2) else {
                return false;
            };
            if has_ctx_locals {
                return false;
            }
            if !crate::data::vocab::local_context::odb_entries::is_sub_prefix_of(
                d2.lctx(),
                mvar_decl.lctx(),
                fvars_arr,
            ) {
                return false;
            }
            crate::meta::meta_basic::mctx_delayed_assignment(mctx, id2).is_none()
        }
        _ => unreachable!("Expr: a constructor"),
    }
}

/// `occursCheck mvarId e` (Lean.Util.OccursCheck): whether `e` does not mention `mvarId`,
/// through assignments and delayed assignments.
pub fn occurs_check(m: &MetaM<'_>, id: &MVarId, e: &Expr) -> bool {
    if !e.has_expr_mvar() {
        return true;
    }
    m.with_mctx_ref(|mctx| occurs_check_in(mctx, id, e))
}

fn occurs_check_in(mctx: &MetavarContext, id: &MVarId, e: &Expr) -> bool {
    let mut visited: HashSet<StructEq> = HashSet::new();
    let r = occurs_check_walk(mctx, id, e, &mut visited);
    charge_visited(visited.len());
    r
}

/// `occursCheck`'s walk, recording the nodes it meets in `visited`.
fn occurs_check_walk(
    mctx: &MetavarContext,
    id: &MVarId,
    e: &Expr,
    visited: &mut HashSet<StructEq>,
) -> bool {
    let mut stack = vec![e.clone()];
    while let Some(e) = stack.pop() {
        if !e.has_expr_mvar() {
            continue;
        }
        if !visited.insert(StructEq(e.clone())) {
            continue;
        }
        match e.view() {
            ExprView::Proj { r#struct, .. } => stack.push(r#struct.clone()),
            ExprView::ForallE {
                binder_type, body, ..
            }
            | ExprView::Lam {
                binder_type, body, ..
            } => {
                stack.push(body.clone());
                stack.push(binder_type.clone());
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                stack.push(body.clone());
                stack.push(value.clone());
                stack.push(r#type.clone());
            }
            ExprView::Mdata { expr, .. } => stack.push(expr.clone()),
            ExprView::App { r#fn, arg } => {
                stack.push(arg.clone());
                stack.push(r#fn.clone());
            }
            ExprView::Mvar { mvar_id } => {
                let mut cur = mvar_id.clone();
                loop {
                    if &cur == id {
                        return false;
                    }
                    if let Some(v) = crate::meta::meta_basic::mctx_expr_assignment(mctx, &cur) {
                        stack.push(v.clone());
                        break;
                    }
                    match crate::meta::meta_basic::mctx_delayed_assignment(mctx, &cur) {
                        Some(d) => cur = d.mvar_id_pending().clone(),
                        None => break,
                    }
                }
            }
            _ => {}
        }
    }
    true
}

/// `typeOccursCheck mctx mvarId v`.
fn type_occurs_check(mctx: &MetavarContext, id: &MVarId, v: &Expr) -> bool {
    if !v.has_expr_mvar() {
        return true;
    }
    let mut visited: FxHashSet<usize> = FxHashSet::default();
    let r = type_occurs_check_walk(mctx, id, v, &mut visited);
    charge_visited(visited.len());
    r
}

/// `typeOccursCheckImp.visit`'s walk, recording the nodes it meets in `visited`.
fn type_occurs_check_walk(
    mctx: &MetavarContext,
    id: &MVarId,
    v: &Expr,
    visited: &mut FxHashSet<usize>,
) -> bool {
    let mut stack = vec![v.clone()];
    while let Some(e) = stack.pop() {
        if !e.has_expr_mvar() {
            continue;
        }
        if !visited.insert(e.as_obj().addr()) {
            continue;
        }
        match e.view() {
            ExprView::Mdata { expr, .. } => stack.push(expr.clone()),
            ExprView::Proj { r#struct, .. } => stack.push(r#struct.clone()),
            ExprView::App { r#fn, arg } => {
                stack.push(arg.clone());
                stack.push(r#fn.clone());
            }
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => {
                stack.push(body.clone());
                stack.push(binder_type.clone());
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                stack.push(body.clone());
                stack.push(value.clone());
                stack.push(r#type.clone());
            }
            ExprView::Mvar { mvar_id: id2 } => match lean::metavar_context_find_decl_q(mctx, id2) {
                Some(d) => {
                    if !occurs_check_in(mctx, id, d.r#type()) {
                        return false;
                    }
                }
                None => return false,
            },
            _ => {}
        }
    }
    true
}

/// `checkAssignment mvarId fvars v`.
pub fn check_assignment(
    m: &mut MetaM<'_>,
    id: &MVarId,
    fvars: &[Expr],
    v: &Expr,
) -> MetaResult<Option<Expr>> {
    for fvar in fvars {
        let t = m.infer_type(fvar.clone())?;
        if !occurs_check(m, id, &t) {
            return Ok(None);
        }
    }
    if !v.has_expr_mvar() && !v.has_fvar() {
        return Ok(Some(v.clone()));
    }
    let mvar_decl = crate::meta::meta_basic::mvar_id_get_decl(m, id)?;
    let has_ctx_locals = fvars
        .iter()
        .any(|f| crate::meta::meta_basic::lctx_contains_fvar(mvar_decl.lctx(), f));
    let lctx = m.lctx().clone();
    let quick = m.with_mctx_ref(|mctx| {
        check_assignment_quick(has_ctx_locals, mctx, &lctx, &mvar_decl, id, fvars, v)
    });
    let v = if quick {
        v.clone()
    } else {
        let vi = m.instantiate_mvars(v.clone());
        match check_assignment_aux(m, id, fvars, has_ctx_locals, &vi)? {
            Some(v) => v,
            None => return Ok(None),
        }
    };
    if !m.with_mctx_ref(|mctx| type_occurs_check(mctx, id, &v)) {
        return Ok(None);
    }
    Ok(Some(v))
}

/// `checkedAssignImpl mvarId val` (`@[export lean_checked_assign]`).
pub fn checked_assign_impl(m: &mut MetaM<'_>, id: MVarId, val: Expr) -> MetaResult<bool> {
    match check_assignment(m, &id, &[], &val)? {
        Some(v) => {
            lean::mvar_id_assign(m, id, v)?;
            Ok(true)
        }
        None => Ok(false),
    }
}

// ---------------------------------------------------------------------------------------------
// Assignments.

/// `isExprDefEqAuxImpl t s` (`@[export lean_is_expr_def_eq]`): routed directly through native
/// `slean-meta-arena::defeq` (spec 027 FR20, spec 006 FR11; old Obj `ExprDefEq` engine deleted).
pub fn is_expr_def_eq_aux_impl(m: &mut MetaM<'_>, t: Expr, s: Expr) -> MetaResult<bool> {
    crate::meta::whnf_shadow::is_def_eq_native(m, t, s)
}

pub mod exports {

    use super::*;

    fn lbool_u8(b: LBool) -> u8 {
        match b {
            LBool::False => 0,
            LBool::True => 1,
            LBool::Undef => 2,
        }
    }

    /// `isExprDefEqAuxImpl t s` (`@[export lean_is_expr_def_eq]`).
    #[lean_obj::lean_export("Lean.Meta.isExprDefEqAuxImpl", symbol = "lean_is_expr_def_eq", owned_slots = [0, 1, 2, 3], boxed)]
    pub fn is_expr_def_eq_aux_impl(m: &mut MetaM<'_>, t: Expr, s: Expr) -> MetaResult<bool> {
        super::is_expr_def_eq_aux_impl(m, t, s)
    }

    /// `checkedAssignImpl mvarId val` (`@[export lean_checked_assign]`).
    #[lean_obj::lean_export("Lean.Meta.checkedAssignImpl", symbol = "lean_checked_assign", owned_slots = [0, 1, 2, 3], boxed)]
    pub fn checked_assign_impl(m: &mut MetaM<'_>, id: MVarId, val: Expr) -> MetaResult<bool> {
        super::checked_assign_impl(m, id, val)
    }

    /// `checkAssignment mvarId fvars v`.
    pub fn check_assignment(
        m: &mut MetaM<'_>,
        id: MVarId,
        fvars: LArray<Expr>,
        v: Expr,
    ) -> MetaResult<lean_types::Option<Expr>> {
        let fvars: Vec<Expr> = fvars.iter().cloned().collect();
        super::check_assignment(m, &id, &fvars, &v).map(lean_types::Option::from_option)
    }

    /// `isDefEqNat s t`.
    pub fn is_def_eq_nat(m: &mut MetaM<'_>, s: Expr, t: Expr) -> MetaResult<u8> {
        super::is_def_eq_nat(m, &s, &t).map(lbool_u8)
    }

    /// `isDefEqStringLit s t`.
    pub fn is_def_eq_string_lit(m: &mut MetaM<'_>, s: Expr, t: Expr) -> MetaResult<u8> {
        super::is_def_eq_string_lit(m, &s, &t).map(lbool_u8)
    }

    /// `isAbstractedUnassignedMVar e`.
    pub fn is_abstracted_unassigned_mvar(m: &mut MetaM<'_>, e: Expr) -> MetaResult<bool> {
        super::is_abstracted_unassigned_mvar(m, &e)
    }

    /// `isEtaUnassignedMVar e`.
    pub fn is_eta_unassigned_mvar(m: &mut MetaM<'_>, e: Expr) -> MetaResult<bool> {
        super::is_eta_unassigned_mvar(m, &e)
    }

    /// `spineMVarsAdmissible e`.
    pub fn spine_mvars_admissible(m: &mut MetaM<'_>, e: Expr) -> MetaResult<bool> {
        super::spine_mvars_admissible(m, &e)
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, obj};
    lean_obj::import! {
        pap fn p_l_lean_meta_checkassignment_instmonadcacheexprcheckassignmentm_private_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_CheckAssignment_instMonadCacheExprCheckAssignmentM___private__1___boxed" / 8;
        pap fn p_l_lean_meta_checkassignment_instmonadcacheexprcheckassignmentm_private_3_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_CheckAssignment_instMonadCacheExprCheckAssignmentM___private__3___boxed" / 9;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.CheckAssignment.instMonadCacheExprCheckAssignmentM", module = "Lean.Meta.ExprDefEq")] pub c_l_lean_meta_checkassignment_instmonadcacheexprcheckassignmentm "Lean.Meta.CheckAssignment.instMonadCacheExprCheckAssignmentM" = {
        let v936_x_1 = obj(p_l_lean_meta_checkassignment_instmonadcacheexprcheckassignmentm_private_3_boxed_0());
        let v936_x_2 = obj(p_l_lean_meta_checkassignment_instmonadcacheexprcheckassignmentm_private_1_boxed_0());
        ctor(0, [v936_x_2.clone(), v936_x_1.clone()], 0).finish()
    } }
}
