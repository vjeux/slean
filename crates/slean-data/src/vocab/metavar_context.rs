//! Lean/MetavarContext.lean, the declaration side: adding expression and level metavariable
//! declarations, the user-name table, the declaration updates (`setMVar*`, `modifyExprMVar*`,
//! `setFVar*`), level depths and indices, `incDepth`, the assignment domain and
//! `LocalInstances.erase`. Updates take the context's maps out of an exclusive context and put
//! them back, in place as Lean's `{ mctx with … }`. The lookups and assignments (`getDecl`,
//! `getExprAssignmentCore?`, `assign`, …) stay compiled: they are a field read or one map
//! operation called from every unifier step, where the export wrapper would cost more than the
//! body. `MkBinding`, `DependsOn`, `instantiateMVars` and `levelMVarToParam` stay Lean's.

use super::local_context::{lctx_set_binder_info, lctx_set_kind, lctx_set_type};
use lean_containers::PersistentHashMapExt;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView, FVarId, MVarId};
use lean_types::lean::level::LevelMVarId;
use lean_types::lean::local_context::{LocalContext, LocalDeclKind};
use lean_types::lean::metavar_context::{
    LevelMetavarDecl, LevelMetavarDeclApi, LocalInstance, LocalInstanceApi, MetavarContext,
    MetavarContextApi, MetavarDecl, MetavarDeclApi, MetavarKind,
};
use lean_types::prelude::*;

type LOption<T> = lean_types::Option<T>;
type Decls = PersistentHashMap<MVarId, MetavarDecl>;
type LDecls = PersistentHashMap<LevelMVarId, LevelMetavarDecl>;
type UserNames = PersistentHashMap<Name, MVarId>;

macro_rules! orig {
    ($f:ident($($a:expr),*)) => {
        crate::exports::lean_metavarcontext::originals::$f($($a),*)
    };
}

// Field indices of `MetavarContext` (its declaration order).
const DECLS: usize = 5;
const L_DECLS: usize = 4;
const USER_NAMES: usize = 6;

/// Field `i` of an owned value, moved out (the value keeps `box(0)` there), so that updating it
/// and putting it back is in place when the value was exclusive.
fn take_field<F: Value>(x: MetavarContext, i: usize) -> (MetavarContext, F) {
    let mut o = x.into_obj();
    let f = o.make_mut().expect("a constructor").take(i);
    (MetavarContext::from_obj(o), F::from_obj(f))
}
fn is_anonymous(n: &Name) -> bool {
    matches!(n.view(), NameView::Anonymous)
}
fn find_decl(mctx: &MetavarContext, m: &MVarId) -> Option<MetavarDecl> {
    mctx.decls().find(m).cloned()
}
fn insert_decl(mctx: MetavarContext, m: MVarId, d: MetavarDecl) -> MetavarContext {
    let (mctx, decls): (_, Decls) = take_field(mctx, DECLS);
    mctx.with_decls(decls.insert(m, d))
}

/// `MetavarContext.addExprMVarDecl mctx mvarId userName lctx localInstances type kind numScopeArgs`.
#[allow(clippy::too_many_arguments)]
pub fn add_expr_mvar_decl(
    mctx: MetavarContext,
    m: MVarId,
    user_name: Name,
    lctx: LocalContext,
    local_instances: LArray<LocalInstance>,
    ty: Expr,
    kind: MetavarKind,
    num_scope_args: Nat,
) -> MetavarContext {
    let depth = mctx.depth().clone();
    let index = mctx.mvar_counter().clone();
    let anonymous = is_anonymous(&user_name);
    let decl = MetavarDecl::mk(
        user_name.clone(),
        lctx,
        ty,
        depth,
        local_instances,
        kind,
        num_scope_args,
        index.clone(),
    );
    let mctx = mctx.with_mvar_counter(index.add(&Nat::small(1)));
    let mctx = insert_decl(mctx, m.clone(), decl);
    if anonymous {
        mctx
    } else {
        let (mctx, names): (_, UserNames) = take_field(mctx, USER_NAMES);
        mctx.with_user_names(names.insert(user_name, m))
    }
}
/// `MetavarContext.addExprMVarDeclExp` (`@[export lean_mk_metavar_decl]` callers): the
/// declaration with no scope arguments.
pub fn add_expr_mvar_decl_exp(
    mctx: MetavarContext,
    m: MVarId,
    user_name: Name,
    lctx: LocalContext,
    local_instances: LArray<LocalInstance>,
    ty: Expr,
    kind: MetavarKind,
) -> MetavarContext {
    add_expr_mvar_decl(
        mctx,
        m,
        user_name,
        lctx,
        local_instances,
        ty,
        kind,
        Nat::small(0),
    )
}
/// `MetavarContext.addLevelMVarDecl mctx mvarId`.
pub fn add_level_mvar_decl(mctx: MetavarContext, m: LevelMVarId) -> MetavarContext {
    let depth = mctx.depth().clone();
    let index = mctx.lmvar_counter().clone();
    let mctx = mctx.with_lmvar_counter(index.add(&Nat::small(1)));
    let (mctx, l_decls): (_, LDecls) = take_field(mctx, L_DECLS);
    mctx.with_l_decls(l_decls.insert(m, LevelMetavarDecl::mk(depth, index)))
}
/// `MetavarContext.findUserName? mctx userName`.
pub fn find_user_name_q(mctx: &MetavarContext, user_name: &Name) -> LOption<MVarId> {
    LOption::from_option(mctx.user_names().find(user_name).cloned())
}
/// `MetavarContext.modifyExprMVarDecl mctx mvarId f`: unchanged when `mvarId` is undeclared.
pub fn modify_expr_mvar_decl(mctx: MetavarContext, m: MVarId, f: Obj) -> MetavarContext {
    match find_decl(&mctx, &m) {
        Some(d) => {
            let d = MetavarDecl::from_obj(Closure::cast_ref(&f).apply1(d.into_obj()));
            insert_decl(mctx, m, d)
        }
        None => mctx,
    }
}
/// The declaration of `m`; `None` where `getDecl` panics.
fn with_decl(
    mctx: MetavarContext,
    m: MVarId,
    f: impl FnOnce(MetavarDecl) -> MetavarDecl,
) -> Result<MetavarContext, (MetavarContext, MVarId)> {
    match find_decl(&mctx, &m) {
        Some(d) => Ok(insert_decl(mctx, m, f(d))),
        None => Err((mctx, m)),
    }
}
/// `MetavarContext.setMVarKind mctx mvarId kind`.
pub fn set_mvar_kind(mctx: MetavarContext, m: MVarId, kind: MetavarKind) -> MetavarContext {
    with_decl(mctx, m, |d| d.with_kind(kind))
        .unwrap_or_else(|(mctx, m)| orig!(set_mvar_kind(mctx, m, kind as u8)))
}
/// `MetavarContext.setMVarUserName mctx mvarId userName`: the user-name table follows.
pub fn set_mvar_user_name(mctx: MetavarContext, m: MVarId, user_name: Name) -> MetavarContext {
    let Some(d) = find_decl(&mctx, &m) else {
        return orig!(set_mvar_user_name(mctx, m, user_name));
    };
    let old = d.user_name().clone();
    let mctx = insert_decl(mctx, m.clone(), d.with_user_name(user_name.clone()));
    let (mctx, names): (_, UserNames) = take_field(mctx, USER_NAMES);
    let names = names.erase(&old);
    let names = if is_anonymous(&user_name) {
        names
    } else {
        names.insert(user_name, m)
    };
    mctx.with_user_names(names)
}
/// `MetavarContext.setMVarUserNameTemporarily mctx mvarId userName`: the table is left alone.
pub fn set_mvar_user_name_temporarily(
    mctx: MetavarContext,
    m: MVarId,
    user_name: Name,
) -> MetavarContext {
    let n = user_name.clone();
    with_decl(mctx, m, |d| d.with_user_name(n))
        .unwrap_or_else(|(mctx, m)| orig!(set_mvar_user_name_temporarily(mctx, m, user_name)))
}
/// `MetavarContext.setMVarType mctx mvarId type`.
pub fn set_mvar_type(mctx: MetavarContext, m: MVarId, ty: Expr) -> MetavarContext {
    let t = ty.clone();
    with_decl(mctx, m, |d| d.with_type(t))
        .unwrap_or_else(|(mctx, m)| orig!(set_mvar_type(mctx, m, ty)))
}
fn modify_lctx(
    mctx: MetavarContext,
    m: MVarId,
    f: impl FnOnce(LocalContext) -> LocalContext,
) -> MetavarContext {
    match find_decl(&mctx, &m) {
        Some(d) => {
            let lctx = f(d.lctx().clone());
            insert_decl(mctx, m, d.with_lctx(lctx))
        }
        None => mctx,
    }
}
/// `MetavarContext.modifyExprMVarLCtx mctx mvarId f`.
pub fn modify_expr_mvar_lctx(mctx: MetavarContext, m: MVarId, f: Obj) -> MetavarContext {
    modify_lctx(mctx, m, |l| {
        LocalContext::from_obj(Closure::cast_ref(&f).apply1(l.into_obj()))
    })
}
/// `MetavarContext.setFVarKind mctx mvarId fvarId kind`.
pub fn set_fvar_kind(
    mctx: MetavarContext,
    m: MVarId,
    fvar_id: FVarId,
    kind: LocalDeclKind,
) -> MetavarContext {
    modify_lctx(mctx, m, |l| lctx_set_kind(l, fvar_id, kind))
}
/// `MetavarContext.setFVarBinderInfo mctx mvarId fvarId bi`.
pub fn set_fvar_binder_info(
    mctx: MetavarContext,
    m: MVarId,
    fvar_id: FVarId,
    bi: BinderInfo,
) -> MetavarContext {
    modify_lctx(mctx, m, |l| lctx_set_binder_info(l, fvar_id, bi))
}
/// `MetavarContext.setFVarType mctx mvarId fvarId type`.
pub fn set_fvar_type(mctx: MetavarContext, m: MVarId, fvar_id: FVarId, ty: Expr) -> MetavarContext {
    modify_lctx(mctx, m, |l| lctx_set_type(l, fvar_id, ty))
}
/// `MetavarContext.findLevelDepth? mctx mvarId`.
pub fn find_level_depth_q(mctx: &MetavarContext, m: &LevelMVarId) -> LOption<Nat> {
    LOption::from_option(mctx.l_decls().find(m).map(|d| d.depth().clone()))
}
/// `MetavarContext.getLevelDepth mctx mvarId`; an unknown metavariable panics as the original does.
pub fn get_level_depth(mctx: &MetavarContext, m: LevelMVarId) -> Nat {
    match mctx.l_decls().find(&m) {
        Some(d) => d.depth().clone(),
        None => orig!(get_level_depth(mctx, m)),
    }
}
/// `MetavarContext.findLevelIndex? mctx mvarId`.
pub fn find_level_index_q(mctx: &MetavarContext, m: &LevelMVarId) -> LOption<Nat> {
    LOption::from_option(mctx.l_decls().find(m).map(|d| d.index().clone()))
}
/// `MetavarContext.isAnonymousMVar mctx mvarId`.
pub fn is_anonymous_mvar(mctx: &MetavarContext, m: &MVarId) -> bool {
    mctx.decls()
        .find(m)
        .is_some_and(|d| is_anonymous(d.user_name()))
}
/// `MetavarContext.incDepth mctx allowLevelAssignments`.
pub fn inc_depth(mctx: MetavarContext, allow_level_assignments: bool) -> MetavarContext {
    let depth = mctx.depth().add(&Nat::small(1));
    let level_assign_depth = if allow_level_assignments {
        mctx.level_assign_depth().clone()
    } else {
        depth.clone()
    };
    mctx.with_depth(depth)
        .with_level_assign_depth(level_assign_depth)
}
/// `MetavarContext.getExprAssignmentDomain mctx`: the assigned metavariables, in the map's order.
pub fn get_expr_assignment_domain(mctx: &MetavarContext) -> LArray<MVarId> {
    let v = mctx.e_assignment().foldl(Vec::new(), |mut v, k, _| {
        v.push(k.clone());
        v
    });
    LArray::from_vec(v)
}
/// `LocalInstances.erase localInsts fvarId`: the first instance whose fvar is `fvarId` dropped.
pub fn local_instances_erase(
    insts: LArray<LocalInstance>,
    fvar_id: FVarId,
) -> LArray<LocalInstance> {
    let mut pos = None;
    let mut non_fvar = false;
    for (i, inst) in insts.iter().enumerate() {
        match inst.fvar().view() {
            ExprView::Fvar { fvar_id: f } if *f == fvar_id => {
                pos = Some(i);
                break;
            }
            ExprView::Fvar { .. } => {}
            _ => {
                non_fvar = true;
                break;
            }
        }
    }
    if non_fvar {
        // `fvarId!` panics on a non-fvar: the original, with its message.
        return orig!(local_instances_erase(insts, fvar_id));
    }
    match pos {
        Some(i) => {
            let mut v: Vec<LocalInstance> = insts.iter().cloned().collect();
            v.remove(i);
            LArray::from_vec(v)
        }
        None => insts,
    }
}

// ----- Level assignments, delayed assignments and level declarations -----

const L_ASSIGNMENT: usize = 7;
type LAssignment = PersistentHashMap<LevelMVarId, lean_types::lean::level::Level>;

/// `assignLevelMVarExp mctx mvarId val` (`lean_assign_lmvar`).
pub fn assign_level_mvar_exp(
    mctx: MetavarContext,
    m: LevelMVarId,
    val: lean_types::lean::level::Level,
) -> MetavarContext {
    let (mctx, a): (_, LAssignment) = take_field(mctx, L_ASSIGNMENT);
    mctx.with_l_assignment(a.insert(m, val))
}

/// `DelayedMetavarAssignment.fvarsExp d` (`lean_delayed_mvar_assignment_fvars`).
pub fn delayed_mvar_assignment_fvars_exp(
    d: lean_types::lean::metavar_context::DelayedMetavarAssignment,
) -> LArray<Expr> {
    use lean_types::lean::metavar_context::DelayedMetavarAssignmentApi;
    d.fvars().clone()
}

/// `DelayedMetavarAssignment.mvarIdPendingExp d` (`lean_delayed_mvar_assignment_mvar_id_pending`).
pub fn delayed_mvar_assignment_mvar_id_pending_exp(
    d: lean_types::lean::metavar_context::DelayedMetavarAssignment,
) -> MVarId {
    use lean_types::lean::metavar_context::DelayedMetavarAssignmentApi;
    d.mvar_id_pending().clone()
}

/// `MetavarKind.isSyntheticOpaque k`.
pub fn metavar_kind_is_synthetic_opaque(k: MetavarKind) -> bool {
    matches!(k, MetavarKind::SyntheticOpaque)
}

/// `MetavarContext.getLevelDecl mctx mvarId` (an unknown one panics through the original).
pub fn get_level_decl(mctx: &MetavarContext, m: LevelMVarId) -> LevelMetavarDecl {
    match mctx.l_decls().find(&m) {
        Some(d) => d.clone(),
        None => orig!(get_level_decl(mctx, m)),
    }
}

// ----- Assignment lookups and `assignExp` -----

const E_ASSIGNMENT: usize = 8;
type EAssignment = PersistentHashMap<MVarId, Expr>;

/// `getLevelMVarAssignmentExp mctx mvarId` (`lean_get_lmvar_assignment`).
pub fn get_level_mvar_assignment_exp(
    mctx: MetavarContext,
    m: LevelMVarId,
) -> LOption<lean_types::lean::level::Level> {
    LOption::from_option(mctx.l_assignment().find(&m).cloned())
}

/// `MetavarContext.getExprAssignmentCore? mctx mvarId`.
pub fn get_expr_assignment_core_q(mctx: &MetavarContext, m: &MVarId) -> LOption<Expr> {
    LOption::from_option(mctx.e_assignment().find(m).cloned())
}

/// `MetavarContext.getExprAssignmentExp mctx mvarId` (`lean_get_mvar_assignment`).
pub fn get_expr_assignment_exp(mctx: MetavarContext, m: MVarId) -> LOption<Expr> {
    get_expr_assignment_core_q(&mctx, &m)
}

/// `MetavarContext.getDelayedMVarAssignmentCore? mctx mvarId`.
pub fn get_delayed_mvar_assignment_core_q(
    mctx: &MetavarContext,
    m: &MVarId,
) -> LOption<lean_types::lean::metavar_context::DelayedMetavarAssignment> {
    LOption::from_option(mctx.d_assignment().find(m).cloned())
}

/// `MetavarContext.getDelayedMVarAssignmentExp mctx mvarId` (`lean_get_delayed_mvar_assignment`).
pub fn get_delayed_mvar_assignment_exp(
    mctx: MetavarContext,
    m: MVarId,
) -> LOption<lean_types::lean::metavar_context::DelayedMetavarAssignment> {
    get_delayed_mvar_assignment_core_q(&mctx, &m)
}

/// `MetavarContext.findDecl? mctx mvarId`.
pub fn find_decl_q(mctx: &MetavarContext, m: &MVarId) -> LOption<MetavarDecl> {
    LOption::from_option(find_decl(mctx, m))
}

/// `assignExp mctx mvarId val` (`lean_assign_mvar`).
pub fn assign_exp(mctx: MetavarContext, m: MVarId, val: Expr) -> MetavarContext {
    let (mctx, a): (_, EAssignment) = take_field(mctx, E_ASSIGNMENT);
    mctx.with_e_assignment(a.insert(m, val))
}

// ----- `DependsOn.dep.visit` -----

/// The `StateM DependsOn.State` of `dep`: the visited expressions and the metavariable context.
struct DepState {
    visited: lean_types::lean_std::data::hash_set::basic::HashSet<Expr>,
    mctx: MetavarContext,
}

struct Dep<'a> {
    pf: &'a dyn Fn(&FVarId) -> bool,
    pm: &'a dyn Fn(&MVarId) -> bool,
}

impl Dep<'_> {
    fn pf(&self, id: &FVarId) -> bool {
        (self.pf)(id)
    }
    fn pm(&self, id: &MVarId) -> bool {
        (self.pm)(id)
    }
    /// `shouldVisit e`.
    fn should_visit(&self, st: &mut DepState, e: &Expr) -> bool {
        use lean_containers::HashSetExt;
        use lean_types::expr_data::ExprDataApi;
        if !(e.has_expr_mvar() || e.has_level_mvar()) && !e.has_fvar() {
            return false;
        }
        if st.visited.contains(e) {
            return false;
        }
        let v = std::mem::replace(
            &mut st.visited,
            lean_types::lean_std::data::hash_set::basic::HashSet::empty(),
        );
        st.visited = v.insert(e.clone());
        true
    }
    /// `visit e`.
    fn visit(&self, st: &mut DepState, e: &Expr) -> bool {
        if !self.should_visit(st, e) {
            return false;
        }
        self.visit_main(st, e)
    }
    /// `visitApp e`.
    fn visit_app(&self, st: &mut DepState, e: &Expr) -> bool {
        match e.view() {
            ExprView::App { r#fn, arg } => self.visit_app(st, r#fn) || self.visit(st, arg),
            _ => self.visit(st, e),
        }
    }
    /// `visitMain e`.
    fn visit_main(&self, st: &mut DepState, e: &Expr) -> bool {
        match e.view() {
            ExprView::Proj { r#struct, .. } => self.visit(st, r#struct),
            ExprView::ForallE {
                binder_type, body, ..
            } => self.visit(st, binder_type) || self.visit(st, body),
            ExprView::Lam {
                binder_type, body, ..
            } => self.visit(st, binder_type) || self.visit(st, body),
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => self.visit(st, r#type) || self.visit(st, value) || self.visit(st, body),
            ExprView::Mdata { expr, .. } => self.visit(st, expr),
            ExprView::App { .. } => {
                let f = crate::vocab::expr::get_app_fn(e);
                if let ExprView::Mvar { mvar_id } = f.view() {
                    let e2 = self.instantiate_mvars(st, e.clone());
                    let f2 = crate::vocab::expr::get_app_fn(&e2);
                    if !lean_calls::lean::expr::eqv(&f2, &f) {
                        self.visit_main(st, &e2)
                    } else if self.pm(mvar_id) {
                        true
                    } else {
                        self.visit_app(st, e)
                    }
                } else {
                    self.visit_app(st, e)
                }
            }
            ExprView::Mvar { mvar_id } => match st.mctx.e_assignment().find(mvar_id).cloned() {
                Some(a) => self.visit(st, &a),
                None => {
                    if self.pm(mvar_id) {
                        return true;
                    }
                    let decl = get_decl(&st.mctx, mvar_id);
                    let lctx = decl.lctx().clone();
                    super::local_context::any_decl(&lctx, |d| {
                        self.pf(&super::local_context::fvar_id(d))
                    })
                }
            },
            ExprView::Fvar { fvar_id } => self.pf(fvar_id),
            _ => false,
        }
    }
    /// `instantiateMVars e` in `DependsOn.M`.
    fn instantiate_mvars(&self, st: &mut DepState, e: Expr) -> Expr {
        use lean_types::ProdApi;
        use lean_types::expr_data::ExprDataApi;
        if !(e.has_expr_mvar() || e.has_level_mvar()) {
            return e;
        }
        let mctx = std::mem::replace(&mut st.mctx, MetavarContext::from_obj(Obj::boxed(0)));
        let r = lean_calls::lean::metavar_context::instantiate_m_vars_core(mctx, e);
        st.mctx = r.snd().clone();
        r.fst().clone()
    }
}

/// `MetavarContext.getDecl mctx mvarId` (an unknown one panics through the original).
fn get_decl(mctx: &MetavarContext, m: &MVarId) -> MetavarDecl {
    match find_decl(mctx, m) {
        Some(d) => d,
        None => crate::exports::lean_metavarcontext::originals::mctx_get_decl(mctx, m.clone()),
    }
}

/// `MetavarContext.getDecl mctx mvarId`: the declaration (an unknown metavariable panics through
/// the original, with its message).
pub fn mctx_get_decl(mctx: &MetavarContext, m: MVarId) -> MetavarDecl {
    get_decl(mctx, &m)
}

/// `DependsOn.dep.visit pf pm e` (private): whether `e` depends on a free variable satisfying
/// `pf` or an unassigned metavariable satisfying `pm`, in `StateM DependsOn.State`.
pub fn depends_on_dep_visit(
    pf: Obj,
    pm: Obj,
    e: Expr,
    st: lean_types::lean::metavar_context::DependsOnState,
) -> lean_types::Prod<lean_types::Boxed<bool>, lean_types::lean::metavar_context::DependsOnState> {
    use lean_types::lean::metavar_context::{DependsOnState, DependsOnStateApi};
    use lean_types::{BoxedApi, ProdApi};
    let mut s = DepState {
        visited: st.visited().clone(),
        mctx: st.mctx().clone(),
    };
    drop(st);
    let (pf, pm) = (lean_closure_pred(pf), lean_closure_pred(pm));
    let d = Dep { pf: &*pf, pm: &*pm };
    let r = d.visit(&mut s, &e);
    let st = DependsOnState::mk(s.visited, s.mctx);
    lean_types::Prod::new(lean_types::Boxed::new(r), st)
}

/// A Lean `α → Bool` closure as a Rust predicate.
fn lean_closure_pred<T: Value + Clone + 'static>(f: Obj) -> std::rc::Rc<dyn Fn(&T) -> bool> {
    std::rc::Rc::new(move |x: &T| {
        Closure::cast_ref(&f).apply1(x.clone().into_obj()).unbox() == Some(1)
    })
}

// ----- The `MonadMCtx`-generic dependency tests and assignment reads -----

type Pred<T> = std::rc::Rc<dyn Fn(&T) -> bool>;

/// `DependsOn.main pf pm e` on `st`.
fn depends_on_main(st: &mut DepState, pf: &Pred<FVarId>, pm: &Pred<MVarId>, e: &Expr) -> bool {
    use lean_types::expr_data::ExprDataApi;
    if !e.has_fvar() && !(e.has_expr_mvar() || e.has_level_mvar()) {
        return false;
    }
    let d = Dep {
        pf: &**pf,
        pm: &**pm,
    };
    d.visit(st, e)
}

/// How a dependency test's predicate is built in its continuation: its Lean value (a free
/// variable id or a Lean closure) is a capture, the kind plain data (spec 003 FR13).
#[derive(Clone, Copy)]
enum PredKind {
    Never,
    FVarEq,
    Lean,
}

fn fvar_pred(kind: PredKind, v: &Obj) -> Pred<FVarId> {
    match kind {
        PredKind::Never => never(),
        PredKind::FVarEq => fvar_eq(FVarId::from_obj(v.clone())),
        PredKind::Lean => lean_closure_pred(v.clone()),
    }
}

fn mvar_pred(kind: PredKind, v: &Obj) -> Pred<MVarId> {
    match kind {
        PredKind::Lean => lean_closure_pred(v.clone()),
        _ => never(),
    }
}

/// A predicate spec: its kind and Lean value (unit when it has none).
type Spec = (PredKind, Obj);

fn spec_never() -> Spec {
    (PredKind::Never, Obj::boxed(0))
}

/// `do let (result, { mctx, .. }) := k |>.run { mctx := (← getMCtx) }; setMCtx mctx; return result`
/// for a `DependsOn.M Bool` computation `k` over `caps`, in the monad of `inst`/`mctx_inst`.
fn run_depends_on(
    inst: &lean_types::init::prelude::Monad<Obj>,
    mctx_inst: &lean_types::lean::metavar_context::MonadMCtx<Obj>,
    caps: Vec<Obj>,
    k: impl Fn(&mut DepState, &[Obj]) -> bool + Send + Sync + 'static,
) -> Obj {
    use lean_types::lean::metavar_context::MonadMCtxApi;
    let d = crate::monad::Dict::new(inst);
    let mut all = vec![d.inst(), mctx_inst.modify_m_ctx().clone()];
    all.extend(caps);
    d.bind_with(mctx_inst.get_m_ctx().clone(), all, move |c, mctx| {
        use lean_containers::HashSetExt;
        let mut st = DepState {
            visited: lean_types::lean_std::data::hash_set::basic::HashSet::empty(),
            mctx: MetavarContext::from_obj(mctx),
        };
        let r = k(&mut st, &c[2..]);
        let f = Closure::from_fn_with(vec![st.mctx.into_obj()], 1, |c, _| c[0].clone());
        let set = Closure::cast_ref(&c[1]).apply1(f.into_obj());
        crate::monad::Dict::of(&c[0]).bind_with(set, vec![c[0].clone()], move |c, _| {
            crate::monad::Dict::of(&c[0]).pure(Obj::boxed(r as usize))
        })
    })
}

fn find_expr_depends_on(
    inst: &lean_types::init::prelude::Monad<Obj>,
    mctx_inst: &lean_types::lean::metavar_context::MonadMCtx<Obj>,
    e: Expr,
    pf: Spec,
    pm: Spec,
) -> Obj {
    let (fk, mk) = (pf.0, pm.0);
    run_depends_on(
        inst,
        mctx_inst,
        vec![e.into_obj(), pf.1, pm.1],
        move |st, c| {
            let (pf, pm) = (fvar_pred(fk, &c[1]), mvar_pred(mk, &c[2]));
            depends_on_main(st, &pf, &pm, Expr::cast_ref(&c[0]))
        },
    )
}

fn never<T>() -> Pred<T> {
    std::rc::Rc::new(|_: &T| false)
}

fn fvar_eq(id: FVarId) -> Pred<FVarId> {
    std::rc::Rc::new(move |x: &FVarId| {
        lean_calls::init::prelude::name_beq(fvar_name(&id), fvar_name(x))
    })
}

fn fvar_name(id: &FVarId) -> &lean_types::init::prelude::Name {
    use lean_types::lean::expr::FVarIdApi;
    id.name()
}

/// `exprDependsOn e fvarId`.
pub fn expr_depends_on(
    inst: lean_types::init::prelude::Monad<Obj>,
    mctx_inst: lean_types::lean::metavar_context::MonadMCtx<Obj>,
    e: Expr,
    fvar_id: FVarId,
) -> Obj {
    let pf = (PredKind::FVarEq, fvar_id.into_obj());
    find_expr_depends_on(&inst, &mctx_inst, e, pf, spec_never())
}

/// `dependsOn e fvarId`: `exprDependsOn`.
pub fn depends_on(
    inst: lean_types::init::prelude::Monad<Obj>,
    mctx_inst: lean_types::lean::metavar_context::MonadMCtx<Obj>,
    e: Expr,
    fvar_id: FVarId,
) -> Obj {
    expr_depends_on(inst, mctx_inst, e, fvar_id)
}

/// `dependsOnPred e pf pm`.
pub fn depends_on_pred(
    inst: lean_types::init::prelude::Monad<Obj>,
    mctx_inst: lean_types::lean::metavar_context::MonadMCtx<Obj>,
    e: Expr,
    pf: Obj,
    pm: Obj,
) -> Obj {
    find_expr_depends_on(
        &inst,
        &mctx_inst,
        e,
        (PredKind::Lean, pf),
        (PredKind::Lean, pm),
    )
}

fn find_local_decl_depends_on_core(
    inst: &lean_types::init::prelude::Monad<Obj>,
    mctx_inst: &lean_types::lean::metavar_context::MonadMCtx<Obj>,
    decl: lean_types::lean::local_context::LocalDecl,
    pf: Spec,
    pm: Spec,
    generalize_nondep_let: bool,
) -> Obj {
    use lean_types::lean::local_context::LocalDeclView;
    match decl.view() {
        LocalDeclView::Cdecl { r#type, .. } => {
            find_expr_depends_on(inst, mctx_inst, r#type.clone(), pf, pm)
        }
        LocalDeclView::Ldecl {
            r#type,
            value,
            nondep,
            ..
        } => {
            if generalize_nondep_let && nondep {
                find_expr_depends_on(inst, mctx_inst, r#type.clone(), pf, pm)
            } else {
                let (fk, mk) = (pf.0, pm.0);
                let caps = vec![
                    r#type.clone().into_obj(),
                    value.clone().into_obj(),
                    pf.1,
                    pm.1,
                ];
                run_depends_on(inst, mctx_inst, caps, move |st, c| {
                    let (pf, pm) = (fvar_pred(fk, &c[2]), mvar_pred(mk, &c[3]));
                    depends_on_main(st, &pf, &pm, Expr::cast_ref(&c[0]))
                        || depends_on_main(st, &pf, &pm, Expr::cast_ref(&c[1]))
                })
            }
        }
        _ => unreachable!(),
    }
}

/// `findLocalDeclDependsOn localDecl pf pm generalizeNondepLet`.
pub fn find_local_decl_depends_on(
    inst: lean_types::init::prelude::Monad<Obj>,
    mctx_inst: lean_types::lean::metavar_context::MonadMCtx<Obj>,
    decl: lean_types::lean::local_context::LocalDecl,
    pf: Obj,
    pm: Obj,
    generalize_nondep_let: bool,
) -> Obj {
    find_local_decl_depends_on_core(
        &inst,
        &mctx_inst,
        decl,
        (PredKind::Lean, pf),
        (PredKind::Lean, pm),
        generalize_nondep_let,
    )
}

/// `localDeclDependsOn localDecl fvarId generalizeNondepLet`.
pub fn local_decl_depends_on(
    inst: lean_types::init::prelude::Monad<Obj>,
    mctx_inst: lean_types::lean::metavar_context::MonadMCtx<Obj>,
    decl: lean_types::lean::local_context::LocalDecl,
    fvar_id: FVarId,
    generalize_nondep_let: bool,
) -> Obj {
    find_local_decl_depends_on_core(
        &inst,
        &mctx_inst,
        decl,
        (PredKind::FVarEq, fvar_id.into_obj()),
        spec_never(),
        generalize_nondep_let,
    )
}

/// `return f (← getMCtx) caps` in the monad of `inst`/`mctx_inst`.
fn with_mctx(
    inst: &lean_types::init::prelude::Monad<Obj>,
    mctx_inst: &lean_types::lean::metavar_context::MonadMCtx<Obj>,
    caps: Vec<Obj>,
    f: impl Fn(&MetavarContext, &[Obj]) -> Obj + Send + Sync + 'static,
) -> Obj {
    use lean_types::lean::metavar_context::MonadMCtxApi;
    let d = crate::monad::Dict::new(inst);
    let mut all = vec![d.inst()];
    all.extend(caps);
    d.bind_with(mctx_inst.get_m_ctx().clone(), all, move |c, m| {
        crate::monad::Dict::of(&c[0]).pure(f(MetavarContext::cast_ref(&m), &c[1..]))
    })
}

/// `getExprMVarAssignment? mvarId`.
pub fn get_expr_mvar_assignment_q(
    inst: lean_types::init::prelude::Monad<Obj>,
    mctx_inst: lean_types::lean::metavar_context::MonadMCtx<Obj>,
    m: MVarId,
) -> Obj {
    with_mctx(&inst, &mctx_inst, vec![m.into_obj()], |mctx, c| {
        let m = MVarId::cast_ref(&c[0]);
        lean_types::Option::from_option(mctx.e_assignment().find(m).cloned()).into_obj()
    })
}

/// `getDelayedMVarAssignment? mvarId`.
pub fn get_delayed_mvar_assignment_q(
    inst: lean_types::init::prelude::Monad<Obj>,
    mctx_inst: lean_types::lean::metavar_context::MonadMCtx<Obj>,
    m: MVarId,
) -> Obj {
    with_mctx(&inst, &mctx_inst, vec![m.into_obj()], |mctx, c| {
        let m = MVarId::cast_ref(&c[0]);
        lean_types::Option::from_option(mctx.d_assignment().find(m).cloned()).into_obj()
    })
}

/// `MVarId.isAssigned mvarId`: `(← getMCtx).eAssignment.contains mvarId`.
pub fn mvar_id_is_assigned(
    inst: lean_types::init::prelude::Monad<Obj>,
    mctx_inst: lean_types::lean::metavar_context::MonadMCtx<Obj>,
    m: MVarId,
) -> Obj {
    with_mctx(&inst, &mctx_inst, vec![m.into_obj()], |mctx, c| {
        Obj::boxed(mctx.e_assignment().contains(MVarId::cast_ref(&c[0])) as usize)
    })
}

/// `instantiateMVarsCore`, `MetavarKind.isNatural` and `MkBinding.reduceLocalContext`
/// (Lean/MetavarContext.lean).
pub mod instantiate {
    use super::*;
    use lean_calls::init::system::st;
    use lean_obj::LeanLazy;

    lean_obj::import! {
        /// `instantiateMVarsCore`'s `runST` body, over the context and the expression.
        pap fn core_lam_0_pap(mctx: Obj, e: Obj) -> Closure = "l_Lean_instantiateMVarsCore___lam__0___boxed" / 4;
    }

    /// `MonadCacheT`'s empty cache (`∅ : Std.HashMap ExprStructEq Expr`), a closed term.
    static EMPTY_CACHE: LeanLazy<Obj> = LeanLazy::new(|| lean_containers::hash_map::raw::empty(8));

    /// `instantiateMVarsCore mctx e`: `runST fun _ => instantiateExprMVars e |>.run |>.run mctx`
    /// (`instantiateExprMVars` being `lean_instantiate_expr_mvars`), its references and closure
    /// the compiled code's, so its allocations (heartbeats) stay Lean's.
    pub fn instantiate_mvars_core(
        mctx: MetavarContext,
        e: Expr,
    ) -> lean_types::Prod<Expr, MetavarContext> {
        st::run_st(core_lam_0_pap(mctx.into_obj(), e.into_obj()).into_obj())
    }

    /// `instantiateMVarsCore`'s `_lam_0`: the state and cache references, then
    /// `instantiateExprMVars e` at `StateRefT MetavarContext (ST ω)`.
    pub fn core_lam_0(mctx: Obj, e: Obj) -> Obj {
        let mref = st::prim_mk_ref::<Obj, Obj>(mctx);
        let cache = st::prim_mk_ref::<Obj, Obj>(EMPTY_CACHE.get().clone());
        let m = st::r_ref_get_::<Obj, Obj>(&mref);
        let r = lean_calls::lean::metavar_context::instantiate_expr_m_vars_imp(
            MetavarContext::from_obj(m),
            Expr::from_obj(e),
        );
        let (m2, e2) = (r.fst().clone(), r.snd().clone());
        let _ = st::r_ref_take::<Obj, Obj>(&mref);
        st::r_ref_put_::<Obj, Obj>(&mref, m2.into_obj());
        let _ = st::r_ref_get_::<Obj, Obj>(&cache);
        let m3 = st::r_ref_get_::<Obj, Obj>(&mref);
        lean_types::Prod::<Expr, Obj>::new(e2, m3).into_obj()
    }

    /// `k.isNatural`.
    pub fn metavar_kind_is_natural(k: MetavarKind) -> bool {
        matches!(k, MetavarKind::Natural)
    }

    /// `MkBinding.reduceLocalContext lctx toRevert`: the free variables of `toRevert` erased from
    /// `lctx`, last first.
    pub fn reduce_local_context(lctx: LocalContext, to_revert: &LArray<Expr>) -> LocalContext {
        let mut lctx = lctx;
        let xs: Vec<&Expr> = to_revert.iter().collect();
        for x in xs.into_iter().rev() {
            if let ExprView::Fvar { fvar_id } = x.view() {
                lctx = lean_calls::lean::local_context::erase(lctx, fvar_id);
            }
        }
        lctx
    }
}
