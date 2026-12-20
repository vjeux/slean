//! Lean/MetavarContext.lean, the declaration side: adding expression and level metavariable
//! declarations, the user-name table, the declaration updates (`setMVar*`, `modifyExprMVar*`,
//! `setFVar*`), level depths and indices, `incDepth`, the assignment domain and
//! `LocalInstances.erase`. Updates take the context's maps out of an exclusive context and put
//! them back, in place as Lean's `{ mctx with … }`. The lookups and assignments (`getDecl`,
//! `getExprAssignmentCore?`, `assign`, …) stay compiled: they are a field read or one map
//! operation called from every unifier step, where the export wrapper would cost more than the
//! body. `MkBinding`, `DependsOn`, `instantiateMVars` and `levelMVarToParam` stay Lean's.

use super::local_context::{lctx_set_binder_info, lctx_set_kind, lctx_set_type};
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
use slean_rt::containers::PersistentHashMapExt;

type LOption<T> = lean_types::Option<T>;
type Decls = PersistentHashMap<MVarId, MetavarDecl>;
type LDecls = PersistentHashMap<LevelMVarId, LevelMetavarDecl>;
type UserNames = PersistentHashMap<Name, MVarId>;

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
/// `MetavarContext.getDecl mctx mvarId`: an unknown metavariable is the source's `panic!`
/// (Lean/MetavarContext.lean:521), returning `default`, with which the callers go on.
fn get_decl_or_default(mctx: &MetavarContext, m: &MVarId) -> MetavarDecl {
    match find_decl(mctx, m) {
        Some(d) => d,
        None => crate::data::panic::panic_with_pos(
            ::lean_types::lean::metavar_context::lean_inst_inhabited_metavar_decl_default::<
                crate::data::derive_rt::Rt,
            >(),
            "Lean.MetavarContext",
            "Lean.MetavarContext.getDecl",
            520,
            17,
            &format!(
                "unknown metavariable {}",
                crate::data::panic::name_str(m.name())
            ),
        ),
    }
}
/// `MetavarContext.getLevelDecl mctx mvarId`: an unknown metavariable is the source's `panic!`
/// (Lean/MetavarContext.lean:508), returning `default`.
fn get_level_decl_or_default(mctx: &MetavarContext, m: &LevelMVarId) -> LevelMetavarDecl {
    match mctx.l_decls().find(m) {
        Some(d) => d.clone(),
        None => crate::data::panic::panic_with_pos(
            ::lean_types::lean::metavar_context::lean_inst_inhabited_level_metavar_decl_default::<
                crate::data::derive_rt::Rt,
            >(),
            "Lean.MetavarContext",
            "Lean.MetavarContext.getLevelDecl",
            507,
            17,
            &format!(
                "unknown universe metavariable {}",
                crate::data::panic::name_str(m.name())
            ),
        ),
    }
}
/// `{ mctx with decls := mctx.decls.insert m d }`.
pub fn insert_decl(mctx: MetavarContext, m: MVarId, d: MetavarDecl) -> MetavarContext {
    let (mctx, decls): (_, Decls) = take_field(mctx, DECLS);
    mctx.with_decls(decls.insert(m, d))
}

/// `MetavarContext.addExprMVarDecl mctx mvarId userName lctx localInstances type kind numScopeArgs`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.MetavarContext.addExprMVarDecl", boxed, repr(x6 = u8))]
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
#[lean_obj::lean_export("Lean.MetavarContext.addExprMVarDeclExp", boxed, repr(x6 = u8))]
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
#[lean_obj::lean_export("Lean.MetavarContext.addLevelMVarDecl")]
pub fn add_level_mvar_decl(mctx: MetavarContext, m: LevelMVarId) -> MetavarContext {
    let depth = mctx.depth().clone();
    let index = mctx.lmvar_counter().clone();
    let mctx = mctx.with_lmvar_counter(index.add(&Nat::small(1)));
    let (mctx, l_decls): (_, LDecls) = take_field(mctx, L_DECLS);
    mctx.with_l_decls(l_decls.insert(m, LevelMetavarDecl::mk(depth, index)))
}
/// `MetavarContext.findUserName? mctx userName`.
#[lean_obj::lean_export("Lean.MetavarContext.findUserName?", boxed)]
pub fn find_user_name_q(mctx: &MetavarContext, user_name: &Name) -> LOption<MVarId> {
    LOption::from_option(mctx.user_names().find(user_name).cloned())
}
/// `MetavarContext.modifyExprMVarDecl mctx mvarId f`: unchanged when `mvarId` is undeclared.
#[lean_obj::lean_export("Lean.MetavarContext.modifyExprMVarDecl")]
pub fn modify_expr_mvar_decl(mctx: MetavarContext, m: MVarId, f: Obj) -> MetavarContext {
    match find_decl(&mctx, &m) {
        Some(d) => {
            let d = MetavarDecl::from_obj(Closure::cast_ref(&f).apply1(d.into_obj()));
            insert_decl(mctx, m, d)
        }
        None => mctx,
    }
}
/// `MetavarContext.setMVarKind mctx mvarId kind`.
#[lean_obj::lean_export("Lean.MetavarContext.setMVarKind", boxed, repr(x2 = u8))]
pub fn set_mvar_kind(mctx: MetavarContext, m: MVarId, kind: MetavarKind) -> MetavarContext {
    let d = get_decl_or_default(&mctx, &m);
    insert_decl(mctx, m, d.with_kind(kind))
}
/// `MetavarContext.setMVarUserName mctx mvarId userName`: the user-name table follows.
#[lean_obj::lean_export("Lean.MetavarContext.setMVarUserName")]
pub fn set_mvar_user_name(mctx: MetavarContext, m: MVarId, user_name: Name) -> MetavarContext {
    let d = get_decl_or_default(&mctx, &m);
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
#[lean_obj::lean_export("Lean.MetavarContext.setMVarUserNameTemporarily")]
pub fn set_mvar_user_name_temporarily(
    mctx: MetavarContext,
    m: MVarId,
    user_name: Name,
) -> MetavarContext {
    let d = get_decl_or_default(&mctx, &m);
    insert_decl(mctx, m, d.with_user_name(user_name))
}
/// `MetavarContext.setMVarType mctx mvarId type`.
#[lean_obj::lean_export("Lean.MetavarContext.setMVarType")]
pub fn set_mvar_type(mctx: MetavarContext, m: MVarId, ty: Expr) -> MetavarContext {
    let d = get_decl_or_default(&mctx, &m);
    insert_decl(mctx, m, d.with_type(ty))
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
#[lean_obj::lean_export("Lean.MetavarContext.modifyExprMVarLCtx")]
pub fn modify_expr_mvar_lctx(mctx: MetavarContext, m: MVarId, f: Obj) -> MetavarContext {
    modify_lctx(mctx, m, |l| {
        LocalContext::from_obj(Closure::cast_ref(&f).apply1(l.into_obj()))
    })
}
/// `MetavarContext.setFVarKind mctx mvarId fvarId kind`.
#[lean_obj::lean_export("Lean.MetavarContext.setFVarKind", boxed, repr(x3 = u8))]
pub fn set_fvar_kind(
    mctx: MetavarContext,
    m: MVarId,
    fvar_id: FVarId,
    kind: LocalDeclKind,
) -> MetavarContext {
    modify_lctx(mctx, m, |l| lctx_set_kind(l, fvar_id, kind))
}
/// `MetavarContext.setFVarBinderInfo mctx mvarId fvarId bi`.
#[lean_obj::lean_export("Lean.MetavarContext.setFVarBinderInfo", boxed, repr(x3 = u8))]
pub fn set_fvar_binder_info(
    mctx: MetavarContext,
    m: MVarId,
    fvar_id: FVarId,
    bi: BinderInfo,
) -> MetavarContext {
    modify_lctx(mctx, m, |l| lctx_set_binder_info(l, fvar_id, bi))
}
/// `MetavarContext.setFVarType mctx mvarId fvarId type`.
#[lean_obj::lean_export("Lean.MetavarContext.setFVarType")]
pub fn set_fvar_type(mctx: MetavarContext, m: MVarId, fvar_id: FVarId, ty: Expr) -> MetavarContext {
    modify_lctx(mctx, m, |l| lctx_set_type(l, fvar_id, ty))
}
/// `MetavarContext.findLevelDepth? mctx mvarId`.
#[lean_obj::lean_export("Lean.MetavarContext.findLevelDepth?", boxed)]
pub fn find_level_depth_q(mctx: &MetavarContext, m: &LevelMVarId) -> LOption<Nat> {
    LOption::from_option(mctx.l_decls().find(m).map(|d| d.depth().clone()))
}
/// `MetavarContext.getLevelDepth mctx mvarId`: `(getLevelDecl mctx mvarId).depth`.
#[lean_obj::lean_export("Lean.MetavarContext.getLevelDepth", boxed)]
pub fn get_level_depth(mctx: &MetavarContext, m: LevelMVarId) -> Nat {
    get_level_decl_or_default(mctx, &m).depth().clone()
}
/// `MetavarContext.findLevelIndex? mctx mvarId`.
#[lean_obj::lean_export("Lean.MetavarContext.findLevelIndex?", boxed)]
pub fn find_level_index_q(mctx: &MetavarContext, m: &LevelMVarId) -> LOption<Nat> {
    LOption::from_option(mctx.l_decls().find(m).map(|d| d.index().clone()))
}
/// `MetavarContext.isAnonymousMVar mctx mvarId`.
#[lean_obj::lean_export("Lean.MetavarContext.isAnonymousMVar", boxed)]
pub fn is_anonymous_mvar(mctx: &MetavarContext, m: &MVarId) -> bool {
    mctx.decls()
        .find(m)
        .is_some_and(|d| is_anonymous(d.user_name()))
}
/// `MetavarContext.incDepth mctx allowLevelAssignments`.
#[lean_obj::lean_export("Lean.MetavarContext.incDepth", boxed)]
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
#[lean_obj::lean_export("Lean.MetavarContext.getExprAssignmentDomain", boxed)]
pub fn get_expr_assignment_domain(mctx: &MetavarContext) -> LArray<MVarId> {
    let v = mctx.e_assignment().foldl(Vec::new(), |mut v, k, _| {
        v.push(k.clone());
        v
    });
    LArray::from_vec(v)
}
/// `LocalInstances.erase localInsts fvarId`: `localInsts.eraseP (·.fvar.isFVarOf fvarId)`, the
/// first match dropped (a local instance that is not a free variable never matches).
#[lean_obj::lean_export("Lean.LocalInstances.erase")]
pub fn local_instances_erase(
    insts: LArray<LocalInstance>,
    fvar_id: FVarId,
) -> LArray<LocalInstance> {
    let pos = insts
        .iter()
        .position(|inst| super::expr::is_fvar_of(inst.fvar(), &fvar_id));
    match pos {
        Some(i) => {
            let mut v: Vec<LocalInstance> = insts.iter().cloned().collect();
            v.remove(i);
            LArray::from_vec(v)
        }
        None => insts,
    }
}

/// `LocalInstances.eraseAll localInsts p`: the local instances whose free variable `p` rejects (a
/// local instance that is not a free variable is kept).
pub fn local_instances_erase_all(
    insts: &LArray<LocalInstance>,
    p: impl Fn(&FVarId) -> bool,
) -> LArray<LocalInstance> {
    use lean_types::lean::expr::ExprView;
    LArray::from_vec(
        insts
            .iter()
            .filter(|inst| match inst.fvar().view() {
                ExprView::Fvar { fvar_id } => !p(fvar_id),
                _ => true,
            })
            .cloned()
            .collect(),
    )
}

/// The compiled `LocalInstances.eraseAll` (`p` a closure).
#[lean_obj::lean_export("Lean.LocalInstances.eraseAll")]
pub fn local_instances_erase_all_export(
    insts: LArray<LocalInstance>,
    p: lean_obj::closure::Closure,
) -> LArray<LocalInstance> {
    local_instances_erase_all(&insts, |f| {
        p.apply1(f.clone().into_obj()).unbox() == Some(1)
    })
}

// ----- Level assignments, delayed assignments and level declarations -----

const L_ASSIGNMENT: usize = 7;
const INSTANCE_TYPED_MVARS: usize = 10;
const D_ASSIGNMENT: usize = 9;
type LAssignment = PersistentHashMap<LevelMVarId, lean_types::lean::level::Level>;

/// `assignLevelMVarExp mctx mvarId val` (`lean_assign_lmvar`).
#[lean_obj::lean_export("Lean.assignLevelMVarExp", symbol = "lean_assign_lmvar")]
pub fn assign_level_mvar_exp(
    mctx: MetavarContext,
    m: LevelMVarId,
    val: lean_types::lean::level::Level,
) -> MetavarContext {
    let (mctx, a): (_, LAssignment) = take_field(mctx, L_ASSIGNMENT);
    mctx.with_l_assignment(a.insert(m, val))
}

/// `DelayedMetavarAssignment.fvarsExp d` (`lean_delayed_mvar_assignment_fvars`).
#[lean_obj::lean_export(
    "Lean.DelayedMetavarAssignment.fvarsExp",
    symbol = "lean_delayed_mvar_assignment_fvars",
    boxed
)]
pub fn delayed_mvar_assignment_fvars_exp(
    d: &lean_types::lean::metavar_context::DelayedMetavarAssignment,
) -> LArray<Expr> {
    let d = d.clone();
    use lean_types::lean::metavar_context::DelayedMetavarAssignmentApi;
    d.fvars().clone()
}

/// `DelayedMetavarAssignment.mvarIdPendingExp d` (`lean_delayed_mvar_assignment_mvar_id_pending`).
#[lean_obj::lean_export(
    "Lean.DelayedMetavarAssignment.mvarIdPendingExp",
    symbol = "lean_delayed_mvar_assignment_mvar_id_pending",
    boxed
)]
pub fn delayed_mvar_assignment_mvar_id_pending_exp(
    d: &lean_types::lean::metavar_context::DelayedMetavarAssignment,
) -> MVarId {
    let d = d.clone();
    use lean_types::lean::metavar_context::DelayedMetavarAssignmentApi;
    d.mvar_id_pending().clone()
}

/// `MetavarKind.isSyntheticOpaque k`.
#[lean_obj::lean_export("Lean.MetavarKind.isSyntheticOpaque", boxed, repr(x0 = u8))]
pub fn metavar_kind_is_synthetic_opaque(k: MetavarKind) -> bool {
    matches!(k, MetavarKind::SyntheticOpaque)
}

/// `MetavarContext.getLevelDecl mctx mvarId`.
#[lean_obj::lean_export("Lean.MetavarContext.getLevelDecl", boxed)]
pub fn get_level_decl(mctx: &MetavarContext, m: LevelMVarId) -> LevelMetavarDecl {
    get_level_decl_or_default(mctx, &m)
}

// ----- Assignment lookups and `assignExp` -----

const E_ASSIGNMENT: usize = 8;
type EAssignment = PersistentHashMap<MVarId, Expr>;

/// `getLevelMVarAssignmentExp mctx mvarId` (`lean_get_lmvar_assignment`).
#[lean_obj::lean_export(
    "Lean.getLevelMVarAssignmentExp",
    symbol = "lean_get_lmvar_assignment",
    boxed
)]
pub fn get_level_mvar_assignment_exp(
    mctx: &MetavarContext,
    m: &LevelMVarId,
) -> LOption<lean_types::lean::level::Level> {
    let mctx = mctx.clone();
    let m = m.clone();
    LOption::from_option(mctx.l_assignment().find(&m).cloned())
}

/// `MetavarContext.getExprAssignmentCore? mctx mvarId`.
#[lean_obj::lean_export("Lean.MetavarContext.getExprAssignmentCore?", boxed)]
pub fn get_expr_assignment_core_q(mctx: &MetavarContext, m: &MVarId) -> LOption<Expr> {
    LOption::from_option(mctx.e_assignment().find(m).cloned())
}

/// `MetavarContext.getExprAssignmentExp mctx mvarId` (`lean_get_mvar_assignment`).
#[lean_obj::lean_export(
    "Lean.MetavarContext.getExprAssignmentExp",
    symbol = "lean_get_mvar_assignment",
    boxed
)]
pub fn get_expr_assignment_exp(mctx: &MetavarContext, m: &MVarId) -> LOption<Expr> {
    let mctx = mctx.clone();
    let m = m.clone();
    get_expr_assignment_core_q(&mctx, &m)
}

/// `MetavarContext.getDelayedMVarAssignmentCore? mctx mvarId`.
#[lean_obj::lean_export("Lean.MetavarContext.getDelayedMVarAssignmentCore?", boxed)]
pub fn get_delayed_mvar_assignment_core_q(
    mctx: &MetavarContext,
    m: &MVarId,
) -> LOption<lean_types::lean::metavar_context::DelayedMetavarAssignment> {
    LOption::from_option(mctx.d_assignment().find(m).cloned())
}

/// `MetavarContext.getDelayedMVarAssignmentExp mctx mvarId` (`lean_get_delayed_mvar_assignment`).
#[lean_obj::lean_export(
    "Lean.MetavarContext.getDelayedMVarAssignmentExp",
    symbol = "lean_get_delayed_mvar_assignment",
    boxed
)]
pub fn get_delayed_mvar_assignment_exp(
    mctx: &MetavarContext,
    m: &MVarId,
) -> LOption<lean_types::lean::metavar_context::DelayedMetavarAssignment> {
    let mctx = mctx.clone();
    let m = m.clone();
    get_delayed_mvar_assignment_core_q(&mctx, &m)
}

/// `MetavarContext.findDecl? mctx mvarId`.
#[lean_obj::lean_export("Lean.MetavarContext.findDecl?", boxed)]
pub fn find_decl_q(mctx: &MetavarContext, m: &MVarId) -> LOption<MetavarDecl> {
    LOption::from_option(find_decl(mctx, m))
}

/// `assignExp mctx mvarId val` (`lean_assign_mvar`).
#[lean_obj::lean_export("Lean.assignExp", symbol = "lean_assign_mvar")]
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
        use lean_types::expr_data::ExprDataApi;
        use slean_rt::containers::HashSetExt;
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
                let f = crate::data::vocab::expr::get_app_fn(e);
                if let ExprView::Mvar { mvar_id } = f.view() {
                    let e2 = self.instantiate_mvars(st, e.clone());
                    let f2 = crate::data::vocab::expr::get_app_fn(&e2);
                    if !slean_leanobj::expr_eq::expr_eqv(&f2, &f) {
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
        let r = crate::data::vocab::metavar_context::instantiate::instantiate_mvars_core(mctx, e);
        st.mctx = r.snd().clone();
        r.fst().clone()
    }
}

/// `MetavarContext.getDecl mctx mvarId` (an unknown one is the source's panic, returning
/// `default`).
fn get_decl(mctx: &MetavarContext, m: &MVarId) -> MetavarDecl {
    get_decl_or_default(mctx, m)
}

/// `MetavarContext.getDecl mctx mvarId`: the declaration (an unknown metavariable is the source's
/// panic, with its message, returning `default`).
#[lean_obj::lean_export("Lean.MetavarContext.getDecl", boxed)]
pub fn mctx_get_decl(mctx: &MetavarContext, m: MVarId) -> MetavarDecl {
    get_decl(mctx, &m)
}

/// `DependsOn.dep.visit pf pm e` (private): whether `e` depends on a free variable satisfying
/// `pf` or an unassigned metavariable satisfying `pm`, in `StateM DependsOn.State`.
#[lean_obj::lean_export("_private.Lean.MetavarContext.0.Lean.DependsOn.dep.visit")]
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
    /// `(mvarId == ·)` (`exprDependsOn'`'s and `localDeclDependsOn'`'s metavariable case).
    MVarEq,
    Lean,
}

fn fvar_pred(kind: PredKind, v: &Obj) -> Pred<FVarId> {
    match kind {
        PredKind::Never => never(),
        PredKind::FVarEq => fvar_eq(FVarId::from_obj(v.clone())),
        PredKind::Lean => lean_closure_pred(v.clone()),
        PredKind::MVarEq => never(),
    }
}

fn mvar_pred(kind: PredKind, v: &Obj) -> Pred<MVarId> {
    match kind {
        PredKind::Lean => lean_closure_pred(v.clone()),
        PredKind::MVarEq => {
            let id = MVarId::from_obj(v.clone());
            std::rc::Rc::new(move |x: &MVarId| {
                use lean_types::lean::expr::MVarIdApi;
                lean_types::externs::init::prelude::name_beq(id.name(), x.name())
            })
        }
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
    let d = crate::data::monad::Dict::new(inst);
    let mut all = vec![d.inst(), mctx_inst.modify_m_ctx().clone()];
    all.extend(caps);
    d.bind_with(mctx_inst.get_m_ctx().clone(), all, move |c, mctx| {
        use slean_rt::containers::HashSetExt;
        let mut st = DepState {
            visited: lean_types::lean_std::data::hash_set::basic::HashSet::empty(),
            mctx: MetavarContext::from_obj(mctx),
        };
        let r = k(&mut st, &c[2..]);
        let f = Closure::from_fn_with(vec![st.mctx.into_obj()], 1, |c, _| c[0].clone());
        let set = Closure::cast_ref(&c[1]).apply1(f.into_obj());
        crate::data::monad::Dict::of(&c[0]).bind_with(set, vec![c[0].clone()], move |c, _| {
            crate::data::monad::Dict::of(&c[0]).pure(Obj::boxed(r as usize))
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
        lean_types::externs::init::prelude::name_beq(fvar_name(&id), fvar_name(x))
    })
}

fn fvar_name(id: &FVarId) -> &lean_types::init::prelude::Name {
    use lean_types::lean::expr::FVarIdApi;
    id.name()
}

/// `exprDependsOn e fvarId`.
#[lean_obj::lean_export("Lean.exprDependsOn", erased = [0], red_arg(x1, x2, x3, x4))]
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
#[lean_obj::lean_export("Lean.dependsOn", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn depends_on(
    inst: lean_types::init::prelude::Monad<Obj>,
    mctx_inst: lean_types::lean::metavar_context::MonadMCtx<Obj>,
    e: Expr,
    fvar_id: FVarId,
) -> Obj {
    expr_depends_on(inst, mctx_inst, e, fvar_id)
}

/// `dependsOnPred e pf pm`.
#[lean_obj::lean_export("Lean.dependsOnPred", erased = [0], red_arg(x1, x2, x3, x4, x5))]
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

/// `findExprDependsOn e pf pm`.
#[lean_obj::lean_export("Lean.findExprDependsOn", erased = [0], red_arg(x1, x2, x3, x4, x5))]
pub fn find_expr_depends_on_e(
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

/// The predicates of `exprDependsOn'`/`localDeclDependsOn'` for `x`: `(x.fvarId! == ·)` for a
/// free variable, `pm := (x.mvarId! == ·)` for a metavariable, none (`return false`) otherwise.
fn specs_of_var(x: &Expr) -> Option<(Spec, Spec)> {
    use lean_types::lean::expr::ExprView;
    match x.view() {
        ExprView::Fvar { fvar_id } => {
            Some(((PredKind::FVarEq, fvar_id.clone().into_obj()), spec_never()))
        }
        ExprView::Mvar { mvar_id } => {
            Some((spec_never(), (PredKind::MVarEq, mvar_id.clone().into_obj())))
        }
        _ => None,
    }
}

/// `exprDependsOn' e x`: as `exprDependsOn`, `x` a free variable or a metavariable.
#[lean_obj::lean_export("Lean.exprDependsOn'", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn expr_depends_on_prime(
    inst: lean_types::init::prelude::Monad<Obj>,
    mctx_inst: lean_types::lean::metavar_context::MonadMCtx<Obj>,
    e: Expr,
    x: Expr,
) -> Obj {
    match specs_of_var(&x) {
        Some((pf, pm)) => find_expr_depends_on(&inst, &mctx_inst, e, pf, pm),
        None => crate::data::monad::Dict::new(&inst).pure(Obj::boxed(0)),
    }
}

/// `localDeclDependsOn' localDecl x generalizeNondepLet`.
#[lean_obj::lean_export("Lean.localDeclDependsOn'", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5), red_arg_boxed)]
pub fn local_decl_depends_on_prime(
    inst: lean_types::init::prelude::Monad<Obj>,
    mctx_inst: lean_types::lean::metavar_context::MonadMCtx<Obj>,
    decl: lean_types::lean::local_context::LocalDecl,
    x: Expr,
    generalize_nondep_let: bool,
) -> Obj {
    match specs_of_var(&x) {
        Some((pf, pm)) => {
            find_local_decl_depends_on_core(&inst, &mctx_inst, decl, pf, pm, generalize_nondep_let)
        }
        None => crate::data::monad::Dict::new(&inst).pure(Obj::boxed(0)),
    }
}

/// `localDeclDependsOnPred localDecl pf pm generalizeNondepLet`.
#[lean_obj::lean_export("Lean.localDeclDependsOnPred", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6), red_arg_boxed)]
pub fn local_decl_depends_on_pred(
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
#[lean_obj::lean_export("Lean.findLocalDeclDependsOn", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6), red_arg_boxed)]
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
#[lean_obj::lean_export("Lean.localDeclDependsOn", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5), red_arg_boxed)]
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
pub(crate) fn with_mctx(
    inst: &lean_types::init::prelude::Monad<Obj>,
    mctx_inst: &lean_types::lean::metavar_context::MonadMCtx<Obj>,
    caps: Vec<Obj>,
    f: impl Fn(&MetavarContext, &[Obj]) -> Obj + Send + Sync + 'static,
) -> Obj {
    use lean_types::lean::metavar_context::MonadMCtxApi;
    let d = crate::data::monad::Dict::new(inst);
    let mut all = vec![d.inst()];
    all.extend(caps);
    d.bind_with(mctx_inst.get_m_ctx().clone(), all, move |c, m| {
        crate::data::monad::Dict::of(&c[0]).pure(f(MetavarContext::cast_ref(&m), &c[1..]))
    })
}

/// `getExprMVarAssignment? mvarId`.
#[lean_obj::lean_export("Lean.getExprMVarAssignment?", erased = [0], red_arg(x1, x2, x3))]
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
#[lean_obj::lean_export("Lean.getDelayedMVarAssignment?", erased = [0], red_arg(x1, x2, x3))]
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
#[lean_obj::lean_export("Lean.MVarId.isAssigned", erased = [0], red_arg(x1, x2, x3))]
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
/// `instBEqLocalInstance` and `instHashableLocalInstance`'s functions (`i₁.fvar == i₂.fvar`,
/// `hash i.fvar`), for the compiled instances' closed closures and their callers.
pub mod local_instance_insts {
    use lean_obj::{Obj, Value};
    use lean_types::lean::metavar_context::{LocalInstance, LocalInstanceApi};

    /// `instBEqLocalInstance._lam_0 i₁ i₂` (the export: untyped, a `Bool` scalar).
    #[lean_obj::lean_export("Lean.instBEqLocalInstance._lam_0", boxed)]
    pub fn beq_lam_0(a: &Obj, b: &Obj) -> u8 {
        let (a, b) = (LocalInstance::cast_ref(a), LocalInstance::cast_ref(b));
        slean_leanobj::expr_eq::expr_eqv(a.fvar(), b.fvar()) as u8
    }
    /// `instHashableLocalInstance._lam_0 i` (the export: untyped).
    #[lean_obj::lean_export("Lean.instHashableLocalInstance._lam_0", boxed)]
    pub fn hash_lam_0(i: &Obj) -> u64 {
        super::super::expr::hash(LocalInstance::cast_ref(i).fvar())
    }
}

pub mod instantiate {
    use super::*;
    use lean_obj::LeanLazy;

    lean_obj::import! {
        /// `instantiateMVarsCore`'s `runST` body, over the context and the expression.
        pap fn core_lam_0_pap(mctx: Obj, e: Obj) -> Closure = "l_Lean_instantiateMVarsCore___lam__0___boxed" / 4;
    }

    /// `MonadCacheT`'s empty cache (`∅ : Std.HashMap ExprStructEq Expr`), a closed term.
    static EMPTY_CACHE: LeanLazy<Obj> =
        LeanLazy::new(|| slean_rt::containers::hash_map::raw::empty(8));

    /// `instantiateMVarsCore mctx e`: `runST fun _ => instantiateExprMVars e |>.run |>.run mctx`
    /// (`instantiateExprMVars` being `lean_instantiate_expr_mvars`), its references and closure
    /// the compiled code's, so its allocations (heartbeats) stay Lean's.
    #[lean_obj::lean_export("Lean.instantiateMVarsCore")]
    pub fn instantiate_mvars_core(
        mctx: MetavarContext,
        e: Expr,
    ) -> lean_types::Prod<Expr, MetavarContext> {
        ::lean_obj::retype(slean_init::system::init::system::st::run_st(
            core_lam_0_pap(mctx.into_obj(), e.into_obj()).into_obj(),
        ))
    }

    /// `instantiateMVarsCore`'s `_lam_0`: the state and cache references, then
    /// `instantiateExprMVars e` at `StateRefT MetavarContext (ST ω)`.
    #[lean_obj::lean_export("Lean.instantiateMVarsCore._lam_0", erased = [2], world, boxed)]
    pub fn core_lam_0(mctx: Obj, e: Obj) -> Obj {
        let mref = lean_types::externs::init::system::st::prim_mk_ref::<Obj, Obj>(mctx);
        let cache = lean_types::externs::init::system::st::prim_mk_ref::<Obj, Obj>(
            EMPTY_CACHE.get().clone(),
        );
        let m = lean_types::externs::init::system::st::r_ref_get_::<Obj, Obj>(&mref);
        let r = lean_types::externs::lean::metavar_context::instantiate_expr_m_vars_imp(
            MetavarContext::from_obj(m),
            Expr::from_obj(e),
        );
        let (m2, e2) = (r.fst().clone(), r.snd().clone());
        let _ = lean_types::externs::init::system::st::r_ref_take::<Obj, Obj>(&mref);
        lean_types::externs::init::system::st::r_ref_put_::<Obj, Obj>(&mref, m2.into_obj());
        let _ = lean_types::externs::init::system::st::r_ref_get_::<Obj, Obj>(&cache);
        let m3 = lean_types::externs::init::system::st::r_ref_get_::<Obj, Obj>(&mref);
        lean_types::Prod::<Expr, Obj>::new(e2, m3).into_obj()
    }

    /// `k.isNatural`.
    #[lean_obj::lean_export("Lean.MetavarKind.isNatural", boxed, repr(x0 = u8))]
    pub fn metavar_kind_is_natural(k: MetavarKind) -> bool {
        matches!(k, MetavarKind::Natural)
    }

    /// `MkBinding.reduceLocalContext lctx toRevert`: the free variables of `toRevert` erased from
    /// `lctx`, last first.
    #[lean_obj::lean_export("Lean.MetavarContext.MkBinding.reduceLocalContext", boxed)]
    pub fn reduce_local_context(lctx: LocalContext, to_revert: &LArray<Expr>) -> LocalContext {
        let mut lctx = lctx;
        let xs: Vec<&Expr> = to_revert.iter().collect();
        for x in xs.into_iter().rev() {
            if let ExprView::Fvar { fvar_id } = x.view() {
                lctx = crate::data::vocab::local_context::erase(lctx, fvar_id);
            }
        }
        lctx
    }
}

/// The monad-generic accessors and updates of Lean/MetavarContext.lean, as the compiled code
/// builds them: `getMCtx >>= fun mctx => pure …` and `modifyMCtx fun mctx => …` with the
/// continuations closures of their own lambdas (exported from here) over the arguments and the
/// key instances' closures.
pub mod generic {
    use super::*;
    use lean_obj::LeanLazy;
    use lean_types::init::prelude::{ApplicativeApi, BindApi, Monad, MonadApi, PureApi};
    use lean_types::lean::metavar_context::{MonadMCtx, MonadMCtxApi};

    lean_obj::import! {
        pap fn lmvar_beq_pap() -> Closure = "l_Lean_instBEqLevelMVarId_beq___boxed" / 2;
        pap fn lmvar_hash_pap() -> Closure = "l_Lean_instHashableLevelMVarId_hash___boxed" / 1;
        pap fn mvar_beq_pap() -> Closure = "l_Lean_instBEqMVarId_beq___boxed" / 2;
        pap fn mvar_hash_pap() -> Closure = "l_Lean_instHashableMVarId_hash___boxed" / 1;
        pap fn set_mctx_lam_0_pap(mctx: Obj) -> Closure = "l_Lean_setMCtx___redArg___lam__0___boxed" / 2;
        pap fn get_lassign_lam_0_pap(beq: Obj, hash: Obj, m: Obj, pure: Obj) -> Closure = "l_Lean_getLevelMVarAssignment_x3f___redArg___lam__0___boxed" / 5;
        pap fn is_lassigned_lam_0_pap(beq: Obj, hash: Obj, m: Obj, pure: Obj) -> Closure = "l_Lean_isLevelMVarAssigned___redArg___lam__0" / 5;
        pap fn is_delayed_lam_0_pap(beq: Obj, hash: Obj, m: Obj, pure: Obj) -> Closure = "l_Lean_MVarId_isDelayedAssigned___redArg___lam__0" / 5;
        pap fn is_assigned_or_delayed_lam_0_pap(beq: Obj, hash: Obj, m: Obj, pure: Obj) -> Closure = "l_Lean_MVarId_isAssignedOrDelayedAssigned___redArg___lam__0" / 5;
        pap fn assign_level_lam_0_pap(beq: Obj, hash: Obj, m: Obj, val: Obj) -> Closure = "l_Lean_assignLevelMVar___redArg___lam__0" / 5;
        pap fn assign_lam_0_pap(beq: Obj, hash: Obj, m: Obj, val: Obj) -> Closure = "l_Lean_MVarId_assign___redArg___lam__0" / 5;
    }
    // spec 036 FR4: `MVarId.{is,mark}InstanceTyped` were added in v4.35.

    lean_obj::import! {
        pap fn is_instance_typed_lam_0_pap(beq: Obj, hash: Obj, m: Obj, pure: Obj) -> Closure = "l_Lean_MVarId_isInstanceTyped___redArg___lam__0" / 5;
        pap fn mark_instance_typed_lam_0_pap(beq: Obj, hash: Obj, m: Obj) -> Closure = "l_Lean_MVarId_markInstanceTyped___redArg___lam__0" / 4;
    }

    /// `getLevelMVarAssignment?._redArg._closed_0/_1`: `LMVarId`'s `BEq` and `Hashable` closures.
    static LMVAR_BEQ: LeanLazy<Obj> = LeanLazy::new(|| lmvar_beq_pap().into_obj());
    static LMVAR_HASH: LeanLazy<Obj> = LeanLazy::new(|| lmvar_hash_pap().into_obj());
    /// `MVarId.isAssigned._redArg._closed_0/_1`: `MVarId`'s.
    static MVAR_BEQ: LeanLazy<Obj> = LeanLazy::new(|| mvar_beq_pap().into_obj());
    static MVAR_HASH: LeanLazy<Obj> = LeanLazy::new(|| mvar_hash_pap().into_obj());

    fn bind_of(inst: &Monad<Obj>) -> &Closure {
        Closure::cast_ref(inst.to_bind().bind())
    }
    fn pure_of(inst: &Monad<Obj>) -> Obj {
        inst.to_applicative().to_pure().pure().clone()
    }
    /// `getMCtx >>= f`.
    fn with_mctx(inst_monad: &Monad<Obj>, inst_mctx: &MonadMCtx<Obj>, f: Closure) -> Obj {
        bind_of(inst_monad).apply4(
            Obj::boxed(0),
            Obj::boxed(0),
            inst_mctx.get_m_ctx().clone(),
            f.into_obj(),
        )
    }
    /// `modifyMCtx f`.
    fn modify_mctx(inst_mctx: &MonadMCtx<Obj>, f: Closure) -> Obj {
        Closure::cast_ref(inst_mctx.modify_m_ctx()).apply1(f.into_obj())
    }
    fn l_keys() -> (Obj, Obj) {
        (LMVAR_BEQ.get().clone(), LMVAR_HASH.get().clone())
    }
    fn e_keys() -> (Obj, Obj) {
        (MVAR_BEQ.get().clone(), MVAR_HASH.get().clone())
    }

    /// `setMCtx mctx`: `modifyMCtx fun _ => mctx`.
    #[lean_obj::lean_export("Lean.setMCtx", erased = [0], red_arg(x1, x2))]
    pub fn set_mctx(inst_mctx: MonadMCtx<Obj>, mctx: MetavarContext) -> Obj {
        modify_mctx(&inst_mctx, set_mctx_lam_0_pap(mctx.into_obj()))
    }
    /// `getLevelMVarAssignment? mvarId`.
    #[lean_obj::lean_export("Lean.getLevelMVarAssignment?", erased = [0], red_arg(x1, x2, x3))]
    pub fn get_level_mvar_assignment_q(
        inst_monad: Monad<Obj>,
        inst_mctx: MonadMCtx<Obj>,
        m: LevelMVarId,
    ) -> Obj {
        let (b, h) = l_keys();
        let f = get_lassign_lam_0_pap(b, h, m.into_obj(), pure_of(&inst_monad));
        with_mctx(&inst_monad, &inst_mctx, f)
    }
    /// `isLevelMVarAssigned mvarId`.
    #[lean_obj::lean_export("Lean.isLevelMVarAssigned", erased = [0], red_arg(x1, x2, x3))]
    pub fn is_level_mvar_assigned(
        inst_monad: Monad<Obj>,
        inst_mctx: MonadMCtx<Obj>,
        m: LevelMVarId,
    ) -> Obj {
        let (b, h) = l_keys();
        let f = is_lassigned_lam_0_pap(b, h, m.into_obj(), pure_of(&inst_monad));
        with_mctx(&inst_monad, &inst_mctx, f)
    }
    /// `mvarId.isDelayedAssigned`.
    #[lean_obj::lean_export("Lean.MVarId.isDelayedAssigned", erased = [0], red_arg(x1, x2, x3))]
    pub fn mvar_id_is_delayed_assigned(
        inst_monad: Monad<Obj>,
        inst_mctx: MonadMCtx<Obj>,
        m: MVarId,
    ) -> Obj {
        let (b, h) = e_keys();
        let f = is_delayed_lam_0_pap(b, h, m.into_obj(), pure_of(&inst_monad));
        with_mctx(&inst_monad, &inst_mctx, f)
    }
    /// `mvarId.isAssignedOrDelayedAssigned`.
    #[lean_obj::lean_export("Lean.MVarId.isAssignedOrDelayedAssigned", erased = [0], red_arg(x1, x2, x3))]
    pub fn mvar_id_is_assigned_or_delayed_assigned(
        inst_monad: Monad<Obj>,
        inst_mctx: MonadMCtx<Obj>,
        m: MVarId,
    ) -> Obj {
        let (b, h) = e_keys();
        let f = is_assigned_or_delayed_lam_0_pap(b, h, m.into_obj(), pure_of(&inst_monad));
        with_mctx(&inst_monad, &inst_mctx, f)
    }

    /// `mvarId.isInstanceTyped`.
    #[lean_obj::lean_export("Lean.MVarId.isInstanceTyped", erased = [0], red_arg(x1, x2, x3))]
    pub fn mvar_id_is_instance_typed(
        inst_monad: Monad<Obj>,
        inst_mctx: MonadMCtx<Obj>,
        m: MVarId,
    ) -> Obj {
        let (b, h) = e_keys();
        let f = is_instance_typed_lam_0_pap(b, h, m.into_obj(), pure_of(&inst_monad));
        with_mctx(&inst_monad, &inst_mctx, f)
    }
    /// `mvarId.markInstanceTyped`.
    #[lean_obj::lean_export("Lean.MVarId.markInstanceTyped", erased = [0], red_arg(x1, x2))]
    pub fn mvar_id_mark_instance_typed(inst_mctx: MonadMCtx<Obj>, m: MVarId) -> Obj {
        let (b, h) = e_keys();
        modify_mctx(
            &inst_mctx,
            mark_instance_typed_lam_0_pap(b, h, m.into_obj()),
        )
    }

    /// `assignLevelMVar mvarId val`.
    #[lean_obj::lean_export("Lean.assignLevelMVar", erased = [0], red_arg(x1, x2, x3))]
    pub fn assign_level_mvar(
        inst_mctx: MonadMCtx<Obj>,
        m: LevelMVarId,
        val: lean_types::lean::level::Level,
    ) -> Obj {
        let (b, h) = l_keys();
        modify_mctx(
            &inst_mctx,
            assign_level_lam_0_pap(b, h, m.into_obj(), val.into_obj()),
        )
    }
    /// `mvarId.assign val`.
    #[lean_obj::lean_export("Lean.MVarId.assign", erased = [0], red_arg(x1, x2, x3))]
    pub fn mvar_id_assign(inst_mctx: MonadMCtx<Obj>, m: MVarId, val: Expr) -> Obj {
        let (b, h) = e_keys();
        modify_mctx(
            &inst_mctx,
            assign_lam_0_pap(b, h, m.into_obj(), val.into_obj()),
        )
    }
    /// `mctx.findLevelDecl? mvarId`.
    #[lean_obj::lean_export("Lean.MetavarContext.findLevelDecl?", boxed)]
    pub fn find_level_decl_q(mctx: &MetavarContext, m: &LevelMVarId) -> LOption<LevelMetavarDecl> {
        LOption::from_option(mctx.l_decls().find(m).cloned())
    }

    /// The exported lambdas (their key closures unused: the maps' own Rust operations agree
    /// with them).
    pub mod lambdas {
        use super::*;

        fn pure_box(pure: &Obj, b: bool) -> Obj {
            Closure::cast_ref(pure).apply2(Obj::boxed(0), Obj::boxed(b as usize))
        }

        /// `setMCtx`'s `fun _ => mctx`.
        #[lean_obj::lean_export("Lean.setMCtx._redArg._lam_0", boxed)]
        pub fn set_mctx_lam_0(mctx: &Obj, _old: &Obj) -> Obj {
            mctx.clone()
        }
        /// `pure (mctx.lAssignment.find? mvarId)`.
        #[lean_obj::lean_export("Lean.getLevelMVarAssignment?._redArg._lam_0", boxed)]
        pub fn get_lassign_lam_0(_b: Obj, _h: Obj, m: Obj, pure: Obj, mctx: &Obj) -> Obj {
            let mctx = MetavarContext::cast_ref(mctx);
            let r =
                LOption::from_option(mctx.l_assignment().find(LevelMVarId::cast_ref(&m)).cloned());
            Closure::cast_ref(&pure).apply2(Obj::boxed(0), r.into_obj())
        }
        /// `pure (mctx.lAssignment.contains mvarId)`.
        #[lean_obj::lean_export("Lean.isLevelMVarAssigned._redArg._lam_0")]
        pub fn is_lassigned_lam_0(_b: Obj, _h: Obj, m: Obj, pure: Obj, mctx: Obj) -> Obj {
            let mctx = MetavarContext::from_obj(mctx);
            pure_box(
                &pure,
                mctx.l_assignment().contains(LevelMVarId::cast_ref(&m)),
            )
        }
        /// `pure (mctx.dAssignment.contains mvarId)`.
        #[lean_obj::lean_export("Lean.MVarId.isDelayedAssigned._redArg._lam_0")]
        pub fn is_delayed_lam_0(_b: Obj, _h: Obj, m: Obj, pure: Obj, mctx: Obj) -> Obj {
            let mctx = MetavarContext::from_obj(mctx);
            pure_box(&pure, mctx.d_assignment().contains(MVarId::cast_ref(&m)))
        }
        /// `pure (mctx.eAssignment.contains mvarId || mctx.dAssignment.contains mvarId)`.
        #[lean_obj::lean_export("Lean.MVarId.isAssignedOrDelayedAssigned._redArg._lam_0")]
        pub fn is_assigned_or_delayed_lam_0(_b: Obj, _h: Obj, m: Obj, pure: Obj, mctx: Obj) -> Obj {
            let mctx = MetavarContext::from_obj(mctx);
            let m = MVarId::cast_ref(&m);
            pure_box(
                &pure,
                mctx.e_assignment().contains(m) || mctx.d_assignment().contains(m),
            )
        }
        /// `pure (mctx.instanceTypedMVars.contains mvarId)`.
        #[lean_obj::lean_export("Lean.MVarId.isInstanceTyped._redArg._lam_0")]
        pub fn is_instance_typed_lam_0(_b: Obj, _h: Obj, m: Obj, pure: Obj, mctx: Obj) -> Obj {
            let mctx = MetavarContext::from_obj(mctx);
            let hit = mctx.instance_typed_m_vars().contains(MVarId::cast_ref(&m));
            pure_box(&pure, hit)
        }
        /// `{ mctx with instanceTypedMVars := mctx.instanceTypedMVars.insert mvarId () }`.
        #[lean_obj::lean_export("Lean.MVarId.markInstanceTyped._redArg._lam_0")]
        pub fn mark_instance_typed_lam_0(_b: Obj, _h: Obj, m: Obj, mctx: Obj) -> Obj {
            {
                let (mctx, s): (_, PersistentHashMap<MVarId, Obj>) =
                    take_field(MetavarContext::from_obj(mctx), INSTANCE_TYPED_MVARS);
                mctx.with_instance_typed_m_vars(Value::from_obj(
                    s.insert(MVarId::from_obj(m), Obj::boxed(0)).into_obj(),
                ))
                .into_obj()
            }
        }
        /// `{ mctx with lAssignment := mctx.lAssignment.insert mvarId val }`.
        #[lean_obj::lean_export("Lean.assignLevelMVar._redArg._lam_0")]
        pub fn assign_level_lam_0(_b: Obj, _h: Obj, m: Obj, val: Obj, mctx: Obj) -> Obj {
            assign_level_mvar_exp(
                MetavarContext::from_obj(mctx),
                LevelMVarId::from_obj(m),
                Value::from_obj(val),
            )
            .into_obj()
        }
        /// `{ mctx with eAssignment := mctx.eAssignment.insert mvarId val }`.
        #[lean_obj::lean_export("Lean.MVarId.assign._redArg._lam_0")]
        pub fn assign_lam_0(_b: Obj, _h: Obj, m: Obj, val: Obj, mctx: Obj) -> Obj {
            assign_exp(
                MetavarContext::from_obj(mctx),
                MVarId::from_obj(m),
                Expr::from_obj(val),
            )
            .into_obj()
        }
    }
}

/// More monad-generic definitions of Lean/MetavarContext.lean, as the compiled code builds them.
pub mod generic2 {
    use super::*;
    use lean_types::init::prelude::{ApplicativeApi, BindApi, Monad, MonadApi, PureApi};
    use lean_types::lean::metavar_context::{MonadMCtx, MonadMCtxApi};

    lean_obj::import! {
        pap fn inst_lam_0_pap(mctx: Obj) -> Closure = "l_Lean_instantiateMVars___redArg___lam__0___boxed" / 2;
        pap fn inst_lam_1_pap(pure: Obj, e: Obj) -> Closure = "l_Lean_instantiateMVars___redArg___lam__1" / 3;
        pap fn inst_lam_2_pap(e: Obj, pure: Obj, modify: Obj, bind: Obj) -> Closure = "l_Lean_instantiateMVars___redArg___lam__2" / 5;
        pap fn delayed_lam_0_pap(fvars: Obj, pending: Obj, beq: Obj, hash: Obj, m: Obj) -> Closure = "l_Lean_assignDelayedMVar___redArg___lam__0" / 6;
        pap fn lassignable_lam_0_pap(m: Obj, pure: Obj) -> Closure = "l_Lean_isLevelMVarAssignable___redArg___lam__0___boxed" / 3;
        pap fn assignable_lam_0_pap(m: Obj, pure: Obj) -> Closure = "l_Lean_MVarId_isAssignable___redArg___lam__0___boxed" / 3;
        pap fn modify_decl_lam_0_pap(m: Obj, f: Obj) -> Closure = "l_Lean_MVarId_modifyDecl___redArg___lam__0" / 3;
        pap fn modify_lctx_lam_0_pap(m: Obj, f: Obj) -> Closure = "l_Lean_MVarId_modifyLCtx___redArg___lam__0" / 3;
        pap fn set_kind_lam_0_pap(m: Obj, fvar_id: Obj, kind: Obj) -> Closure = "l_Lean_MVarId_setFVarKind___redArg___lam__0___boxed" / 4;
        pap fn set_bi_lam_0_pap(m: Obj, fvar_id: Obj, bi: Obj) -> Closure = "l_Lean_MVarId_setFVarBinderInfo___redArg___lam__0___boxed" / 4;
        pap fn set_type_lam_0_pap(m: Obj, fvar_id: Obj, ty: Obj) -> Closure = "l_Lean_MVarId_setFVarType___redArg___lam__0" / 4;
        pap fn mvar_beq_pap() -> Closure = "l_Lean_instBEqMVarId_beq___boxed" / 2;
        pap fn mvar_hash_pap() -> Closure = "l_Lean_instHashableMVarId_hash___boxed" / 1;
    }

    fn bind_of(inst: &Monad<Obj>) -> Obj {
        inst.to_bind().bind().clone()
    }
    fn pure_of(inst: &Monad<Obj>) -> Obj {
        inst.to_applicative().to_pure().pure().clone()
    }
    fn with_mctx(inst_monad: &Monad<Obj>, inst_mctx: &MonadMCtx<Obj>, f: Closure) -> Obj {
        Closure::cast_ref(inst_monad.to_bind().bind()).apply4(
            Obj::boxed(0),
            Obj::boxed(0),
            inst_mctx.get_m_ctx().clone(),
            f.into_obj(),
        )
    }
    fn modify_mctx(inst_mctx: &MonadMCtx<Obj>, f: Closure) -> Obj {
        Closure::cast_ref(inst_mctx.modify_m_ctx()).apply1(f.into_obj())
    }

    /// `instantiateMVars e`: `e` itself without metavariables, else `instantiateMVarsCore` on the
    /// current context, which it then sets.
    #[lean_obj::lean_export("Lean.instantiateMVars", erased = [0], red_arg(x1, x2, x3))]
    pub fn instantiate_mvars(inst_monad: Monad<Obj>, inst_mctx: MonadMCtx<Obj>, e: Expr) -> Obj {
        if !super::super::expr::has_mvar(&e) {
            return Closure::cast_ref(&pure_of(&inst_monad)).apply2(Obj::boxed(0), e.into_obj());
        }
        let f = inst_lam_2_pap(
            e.into_obj(),
            pure_of(&inst_monad),
            inst_mctx.modify_m_ctx().clone(),
            bind_of(&inst_monad),
        );
        with_mctx(&inst_monad, &inst_mctx, f)
    }
    /// `assignDelayedMVar mvarId fvars mvarIdPending`.
    #[lean_obj::lean_export("Lean.assignDelayedMVar", erased = [0], red_arg(x1, x2, x3, x4))]
    pub fn assign_delayed_mvar(
        inst_mctx: MonadMCtx<Obj>,
        m: MVarId,
        fvars: LArray<Expr>,
        pending: MVarId,
    ) -> Obj {
        let f = delayed_lam_0_pap(
            fvars.into_obj(),
            pending.into_obj(),
            mvar_beq_pap().into_obj(),
            mvar_hash_pap().into_obj(),
            m.into_obj(),
        );
        modify_mctx(&inst_mctx, f)
    }
    /// `isLevelMVarAssignable mvarId`.
    #[lean_obj::lean_export("Lean.isLevelMVarAssignable", erased = [0], red_arg(x1, x2, x3))]
    pub fn is_level_mvar_assignable(
        inst_monad: Monad<Obj>,
        inst_mctx: MonadMCtx<Obj>,
        m: LevelMVarId,
    ) -> Obj {
        let f = lassignable_lam_0_pap(m.into_obj(), pure_of(&inst_monad));
        with_mctx(&inst_monad, &inst_mctx, f)
    }
    /// `mvarId.isAssignable`.
    #[lean_obj::lean_export("Lean.MVarId.isAssignable", erased = [0], red_arg(x1, x2, x3))]
    pub fn mvar_id_is_assignable(
        inst_monad: Monad<Obj>,
        inst_mctx: MonadMCtx<Obj>,
        m: MVarId,
    ) -> Obj {
        let f = assignable_lam_0_pap(m.into_obj(), pure_of(&inst_monad));
        with_mctx(&inst_monad, &inst_mctx, f)
    }
    /// `mvarId.modifyDecl f`.
    #[lean_obj::lean_export("Lean.MVarId.modifyDecl", erased = [0], red_arg(x1, x2, x3))]
    pub fn mvar_id_modify_decl(inst_mctx: MonadMCtx<Obj>, m: MVarId, f: Obj) -> Obj {
        modify_mctx(&inst_mctx, modify_decl_lam_0_pap(m.into_obj(), f))
    }
    /// `mvarId.modifyLCtx f`.
    #[lean_obj::lean_export("Lean.MVarId.modifyLCtx", erased = [0], red_arg(x1, x2, x3))]
    pub fn mvar_id_modify_lctx(inst_mctx: MonadMCtx<Obj>, m: MVarId, f: Obj) -> Obj {
        modify_mctx(&inst_mctx, modify_lctx_lam_0_pap(m.into_obj(), f))
    }
    /// `mvarId.setFVarKind fvarId kind`.
    #[lean_obj::lean_export("Lean.MVarId.setFVarKind", erased = [0], boxed, red_arg(x1, x2, x3, x4), red_arg_boxed, repr(x4 = u8))]
    pub fn mvar_id_set_fvar_kind(
        inst_mctx: MonadMCtx<Obj>,
        m: MVarId,
        fvar_id: FVarId,
        kind: LocalDeclKind,
    ) -> Obj {
        let k = Obj::boxed(kind as usize);
        modify_mctx(
            &inst_mctx,
            set_kind_lam_0_pap(m.into_obj(), fvar_id.into_obj(), k),
        )
    }
    /// `mvarId.setFVarBinderInfo fvarId bi`.
    #[lean_obj::lean_export("Lean.MVarId.setFVarBinderInfo", erased = [0], boxed, red_arg(x1, x2, x3, x4), red_arg_boxed, repr(x4 = u8))]
    pub fn mvar_id_set_fvar_binder_info(
        inst_mctx: MonadMCtx<Obj>,
        m: MVarId,
        fvar_id: FVarId,
        bi: BinderInfo,
    ) -> Obj {
        let b = Obj::boxed(bi as usize);
        modify_mctx(
            &inst_mctx,
            set_bi_lam_0_pap(m.into_obj(), fvar_id.into_obj(), b),
        )
    }
    /// `mvarId.setFVarType fvarId type`.
    #[lean_obj::lean_export("Lean.MVarId.setFVarType", erased = [0], red_arg(x1, x2, x3, x4))]
    pub fn mvar_id_set_fvar_type(
        inst_mctx: MonadMCtx<Obj>,
        m: MVarId,
        fvar_id: FVarId,
        ty: Expr,
    ) -> Obj {
        modify_mctx(
            &inst_mctx,
            set_type_lam_0_pap(m.into_obj(), fvar_id.into_obj(), ty.into_obj()),
        )
    }

    /// The exported lambdas.
    pub mod lambdas {
        use super::*;

        /// `instantiateMVars`' `fun _ => mctx'`.
        #[lean_obj::lean_export("Lean.instantiateMVars._redArg._lam_0", boxed)]
        pub fn inst_lam_0(mctx: &Obj, _old: &Obj) -> Obj {
            mctx.clone()
        }
        /// `instantiateMVars`' `fun _ => pure e'`.
        #[lean_obj::lean_export("Lean.instantiateMVars._redArg._lam_1")]
        pub fn inst_lam_1(pure: Obj, e: Obj, _unit: Obj) -> Obj {
            Closure::cast_ref(&pure).apply2(Obj::boxed(0), e)
        }
        /// `instantiateMVars`' body: `let (e', mctx') := instantiateMVarsCore mctx e;
        /// modifyMCtx (fun _ => mctx') *> pure e'`.
        #[lean_obj::lean_export("Lean.instantiateMVars._redArg._lam_2")]
        pub fn inst_lam_2(e: Obj, pure: Obj, modify: Obj, bind: Obj, mctx: Obj) -> Obj {
            use lean_types::ProdApi;
            let r = super::super::instantiate::instantiate_mvars_core(
                MetavarContext::from_obj(mctx),
                Expr::from_obj(e),
            );
            let (e2, m2) = (r.fst().clone(), r.snd().clone());
            let f = inst_lam_0_pap(m2.into_obj());
            let k = inst_lam_1_pap(pure, e2.into_obj());
            let set = Closure::cast_ref(&modify).apply1(f.into_obj());
            Closure::cast_ref(&bind).apply4(Obj::boxed(0), Obj::boxed(0), set, k.into_obj())
        }
        /// `{ mctx with dAssignment := mctx.dAssignment.insert mvarId { fvars, mvarIdPending } }`.
        #[lean_obj::lean_export("Lean.assignDelayedMVar._redArg._lam_0")]
        pub fn delayed_lam_0(fvars: Obj, pending: Obj, _b: Obj, _h: Obj, m: Obj, mctx: Obj) -> Obj {
            use lean_types::lean::metavar_context::{
                DelayedMetavarAssignment, DelayedMetavarAssignmentApi,
            };
            let d = DelayedMetavarAssignment::mk(Value::from_obj(fvars), MVarId::from_obj(pending));
            let (mctx, a): (_, PersistentHashMap<MVarId, DelayedMetavarAssignment>) =
                take_field(MetavarContext::from_obj(mctx), D_ASSIGNMENT);
            mctx.with_d_assignment(a.insert(MVarId::from_obj(m), d))
                .into_obj()
        }
        /// `pure (mctx.levelAssignDepth ≤ (mctx.getLevelDecl mvarId).depth)`.
        #[lean_obj::lean_export("Lean.isLevelMVarAssignable._redArg._lam_0", boxed)]
        pub fn lassignable_lam_0(m: Obj, pure: Obj, mctx: &Obj) -> Obj {
            let mctx = MetavarContext::cast_ref(mctx);
            let d = get_level_decl(mctx, LevelMVarId::from_obj(m));
            let b = mctx.level_assign_depth() <= d.depth();
            Closure::cast_ref(&pure).apply2(Obj::boxed(0), Obj::boxed(b as usize))
        }
        /// `pure ((mctx.getDecl mvarId).depth == mctx.depth)`.
        #[lean_obj::lean_export("Lean.MVarId.isAssignable._redArg._lam_0", boxed)]
        pub fn assignable_lam_0(m: Obj, pure: Obj, mctx: &Obj) -> Obj {
            let mctx = MetavarContext::cast_ref(mctx);
            let d = mctx_get_decl(mctx, MVarId::from_obj(m));
            let b = d.depth() == mctx.depth();
            Closure::cast_ref(&pure).apply2(Obj::boxed(0), Obj::boxed(b as usize))
        }
        /// `mctx.modifyExprMVarDecl mvarId f`.
        #[lean_obj::lean_export("Lean.MVarId.modifyDecl._redArg._lam_0")]
        pub fn modify_decl_lam_0(m: Obj, f: Obj, mctx: Obj) -> Obj {
            modify_expr_mvar_decl(MetavarContext::from_obj(mctx), MVarId::from_obj(m), f).into_obj()
        }
        /// `mctx.modifyExprMVarLCtx mvarId f`.
        #[lean_obj::lean_export("Lean.MVarId.modifyLCtx._redArg._lam_0")]
        pub fn modify_lctx_lam_0(m: Obj, f: Obj, mctx: Obj) -> Obj {
            modify_expr_mvar_lctx(MetavarContext::from_obj(mctx), MVarId::from_obj(m), f).into_obj()
        }
        /// `mctx.setFVarKind mvarId fvarId kind`.
        #[lean_obj::lean_export("Lean.MVarId.setFVarKind._redArg._lam_0", boxed)]
        pub fn set_kind_lam_0(m: Obj, fvar_id: Obj, kind: u8, mctx: Obj) -> Obj {
            set_fvar_kind(
                MetavarContext::from_obj(mctx),
                MVarId::from_obj(m),
                FVarId::from_obj(fvar_id),
                LocalDeclKind::from_repr(kind),
            )
            .into_obj()
        }
        /// `mctx.setFVarBinderInfo mvarId fvarId bi`.
        #[lean_obj::lean_export("Lean.MVarId.setFVarBinderInfo._redArg._lam_0", boxed)]
        pub fn set_bi_lam_0(m: Obj, fvar_id: Obj, bi: u8, mctx: Obj) -> Obj {
            set_fvar_binder_info(
                MetavarContext::from_obj(mctx),
                MVarId::from_obj(m),
                FVarId::from_obj(fvar_id),
                BinderInfo::from_repr(bi),
            )
            .into_obj()
        }
        /// `mctx.setFVarType mvarId fvarId type`.
        #[lean_obj::lean_export("Lean.MVarId.setFVarType._redArg._lam_0")]
        pub fn set_type_lam_0(m: Obj, fvar_id: Obj, ty: Obj, mctx: Obj) -> Obj {
            set_fvar_type(
                MetavarContext::from_obj(mctx),
                MVarId::from_obj(m),
                FVarId::from_obj(fvar_id),
                Expr::from_obj(ty),
            )
            .into_obj()
        }
    }
}

/// `getDelayedMVarRoot` and `instantiateLevelMVars`, as the compiled code builds them.
pub mod generic3 {
    use super::*;
    use lean_types::init::prelude::{ApplicativeApi, BindApi, Monad, MonadApi, PureApi};
    use lean_types::lean::metavar_context::{MonadMCtx, MonadMCtxApi};

    lean_obj::import! {
        pap fn root_lam_0_pap(pure: Obj, m: Obj, inst_monad: Obj, inst_mctx: Obj) -> Closure = "l_Lean_getDelayedMVarRoot___redArg___lam__0" / 5;
        pap fn level_lam_0_pap(pure: Obj, l: Obj) -> Closure = "l_Lean_instantiateLevelMVars___redArg___lam__0" / 3;
        pap fn level_lam_1_pap(mctx: Obj) -> Closure = "l_Lean_instantiateLevelMVars___redArg___lam__1___boxed" / 2;
        pap fn level_lam_2_pap(l: Obj, pure: Obj, modify: Obj, bind: Obj) -> Closure = "l_Lean_instantiateLevelMVars___redArg___lam__2" / 5;
    }

    fn pure_of(inst: &Monad<Obj>) -> Obj {
        inst.to_applicative().to_pure().pure().clone()
    }

    /// `getDelayedMVarRoot mvarId`: follows the delayed assignments' pending metavariables.
    #[lean_obj::lean_export("Lean.getDelayedMVarRoot", erased = [0], red_arg(x1, x2, x3))]
    pub fn get_delayed_mvar_root(
        inst_monad: Monad<Obj>,
        inst_mctx: MonadMCtx<Obj>,
        m: MVarId,
    ) -> Obj {
        let q = crate::data::vocab::metavar_context::get_delayed_mvar_assignment_q(
            inst_monad.clone(),
            inst_mctx.clone(),
            m.clone(),
        );
        let k = root_lam_0_pap(
            pure_of(&inst_monad),
            m.into_obj(),
            inst_monad.clone().into_obj(),
            inst_mctx.into_obj(),
        );
        Closure::cast_ref(inst_monad.to_bind().bind()).apply4(
            Obj::boxed(0),
            Obj::boxed(0),
            q,
            k.into_obj(),
        )
    }

    /// `instantiateLevelMVars l`: `instantiateLevelMVarsImp` on the current context, which it
    /// then sets.
    #[lean_obj::lean_export("Lean.instantiateLevelMVars", erased = [0], red_arg(x1, x2, x3))]
    pub fn instantiate_level_mvars(
        inst_monad: Monad<Obj>,
        inst_mctx: MonadMCtx<Obj>,
        l: lean_types::lean::level::Level,
    ) -> Obj {
        let bind = inst_monad.to_bind().bind().clone();
        let f = level_lam_2_pap(
            l.into_obj(),
            pure_of(&inst_monad),
            inst_mctx.modify_m_ctx().clone(),
            bind.clone(),
        );
        Closure::cast_ref(&bind).apply4(
            Obj::boxed(0),
            Obj::boxed(0),
            inst_mctx.get_m_ctx().clone(),
            f.into_obj(),
        )
    }

    /// The exported lambdas.
    pub mod lambdas {
        use super::*;

        /// `getDelayedMVarRoot`'s continuation: `mvarId` without a delayed assignment, else the
        /// root of its pending metavariable.
        #[lean_obj::lean_export("Lean.getDelayedMVarRoot._redArg._lam_0")]
        pub fn root_lam_0(pure: Obj, m: Obj, inst_monad: Obj, inst_mctx: Obj, o: Obj) -> Obj {
            use lean_types::lean::metavar_context::{
                DelayedMetavarAssignment, DelayedMetavarAssignmentApi,
            };
            match LOption::<DelayedMetavarAssignment>::cast_ref(&o).get() {
                None => Closure::cast_ref(&pure).apply2(Obj::boxed(0), m),
                Some(d) => get_delayed_mvar_root(
                    Value::from_obj(inst_monad),
                    Value::from_obj(inst_mctx),
                    d.mvar_id_pending().clone(),
                ),
            }
        }
        /// `instantiateLevelMVars`' `fun _ => pure l'`.
        #[lean_obj::lean_export("Lean.instantiateLevelMVars._redArg._lam_0")]
        pub fn level_lam_0(pure: Obj, l: Obj, _unit: Obj) -> Obj {
            Closure::cast_ref(&pure).apply2(Obj::boxed(0), l)
        }
        /// `instantiateLevelMVars`' `fun _ => mctx'`.
        #[lean_obj::lean_export("Lean.instantiateLevelMVars._redArg._lam_1", boxed)]
        pub fn level_lam_1(mctx: &Obj, _old: &Obj) -> Obj {
            mctx.clone()
        }
        /// `instantiateLevelMVars`' body.
        #[lean_obj::lean_export("Lean.instantiateLevelMVars._redArg._lam_2")]
        pub fn level_lam_2(l: Obj, pure: Obj, modify: Obj, bind: Obj, mctx: Obj) -> Obj {
            use lean_types::ProdApi;
            let r = lean_types::externs::lean::metavar_context::instantiate_level_m_vars_imp(
                MetavarContext::from_obj(mctx),
                Value::from_obj(l),
            );
            let (m2, l2) = (r.fst().clone(), r.snd().clone());
            let k = level_lam_0_pap(pure, l2.into_obj());
            let f = level_lam_1_pap(m2.into_obj());
            let set = Closure::cast_ref(&modify).apply1(f.into_obj());
            Closure::cast_ref(&bind).apply4(Obj::boxed(0), Obj::boxed(0), set, k.into_obj())
        }
    }
}

/// `instMonadMCtxOfMonadLift` (Lean/MetavarContext.lean): the instance object updated in place
/// when unshared, as the compiled code does.
pub mod lift_inst {
    use super::*;
    use lean_types::lean::metavar_context::{MonadMCtx, MonadMCtxApi};

    lean_obj::import! {
        pap fn lam_0_pap(modify: Obj, lift: Obj) -> Closure = "l_Lean_instMonadMCtxOfMonadLift___redArg___lam__0" / 3;
    }

    /// `instMonadMCtxOfMonadLift`: `getMCtx := liftM getMCtx`, `modifyMCtx f := liftM (modifyMCtx f)`.
    #[lean_obj::lean_export("Lean.instMonadMCtxOfMonadLift", erased = [0, 1], red_arg(x2, x3))]
    pub fn inst_monad_mctx_of_monad_lift(
        lift: lean_types::init::prelude::MonadLift<Obj>,
        inst: MonadMCtx<Obj>,
    ) -> MonadMCtx<Obj> {
        let lift = lift.into_obj();
        let get = inst.get_m_ctx().clone();
        let modify = inst.modify_m_ctx().clone();
        let modify2 = lam_0_pap(modify, lift.clone());
        let get2 = Closure::cast_ref(&lift).apply2(Obj::boxed(0), get);
        let mut o = inst.into_obj();
        {
            let mut c = o.make_mut().expect("MonadMCtx.mk");
            c.set(1, modify2.into_obj());
            c.set(0, get2);
        }
        MonadMCtx::from_obj(o)
    }
    /// `fun f => liftM (modifyMCtx f)`.
    #[lean_obj::lean_export("Lean.instMonadMCtxOfMonadLift._redArg._lam_0")]
    pub fn lam_0(modify: Obj, lift: Obj, f: Obj) -> Obj {
        let m = Closure::cast_ref(&modify).apply1(f);
        Closure::cast_ref(&lift).apply2(Obj::boxed(0), m)
    }
}

/// `instantiateLCtxMVars lctx` (Lean/MetavarContext.lean, over the caller's `Monad`/`MonadMCtx`),
/// as the compiled code builds it: `LocalContext.foldlM` from the empty context, each declaration
/// re-added with its types and values instantiated, the continuations closures of the compiled
/// lambdas (exported from here).
pub mod lctx_inst {
    use super::*;
    use lean_obj::LeanLazy;
    use lean_types::init::prelude::{ApplicativeApi, BindApi, Monad, MonadApi, PureApi};
    use lean_types::lean::local_context::{LocalDecl, LocalDeclView};
    use lean_types::lean::metavar_context::MonadMCtx;

    lean_obj::import! {
        fn local_context_fold_l_m(inst_monad: Obj, lctx: Obj, f: Obj, init: Obj, start: &Obj) -> Obj = "l_Lean_LocalContext_foldlM___redArg";
        fn inst_inhabited_of_monad(inst_monad: Obj, x: Obj) -> Obj = "l_instInhabitedOfMonad___redArg";
        pap fn quick_cmp_pap() -> Closure = "l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl___boxed" / 2;
        pap fn lam_0_pap(cmp: Obj, aux: Obj, fvar_id: Obj, acc: Obj, user_name: Obj, pure: Obj, inh: Obj) -> Closure = "l_Lean_instantiateLCtxMVars___redArg___lam__0___boxed" / 8;
        pap fn lam_1_pap(acc: Obj, fvar_id: Obj, user_name: Obj, bi: Obj, kind: Obj, pure: Obj) -> Closure = "l_Lean_instantiateLCtxMVars___redArg___lam__1___boxed" / 7;
        pap fn lam_2_pap(acc: Obj, fvar_id: Obj, user_name: Obj, ty: Obj, nondep: Obj, kind: Obj, pure: Obj) -> Closure = "l_Lean_instantiateLCtxMVars___redArg___lam__2___boxed" / 8;
        pap fn lam_3_pap(acc: Obj, fvar_id: Obj, user_name: Obj, nondep: Obj, kind: Obj, pure: Obj, inst_monad: Obj, inst_mctx: Obj, value: Obj, bind: Obj) -> Closure = "l_Lean_instantiateLCtxMVars___redArg___lam__3___boxed" / 11;
        pap fn lam_4_pap(cmp: Obj, aux: Obj, pure: Obj, inh: Obj, inst_monad: Obj, inst_mctx: Obj, bind: Obj) -> Closure = "l_Lean_instantiateLCtxMVars___redArg___lam__4" / 9;
    }

    /// `instantiateLCtxMVars._closed_0`: `Name.quickCmp`'s closure.
    static QUICK_CMP: LeanLazy<Obj> = LeanLazy::new(|| quick_cmp_pap().into_obj());
    /// `instantiateLCtxMVars._closed_4`: the empty local context.
    static EMPTY_LCTX: LeanLazy<LocalContext> =
        LeanLazy::new(|| super::super::local_context::mk_empty(Obj::boxed(0)));

    fn bind(b: &Obj, x: Obj, k: Closure) -> Obj {
        Closure::cast_ref(b).apply4(Obj::boxed(0), Obj::boxed(0), x, k.into_obj())
    }
    fn pure(p: &Obj, x: Obj) -> Obj {
        Closure::cast_ref(p).apply2(Obj::boxed(0), x)
    }
    fn inst_mvars(inst_monad: &Obj, inst_mctx: &Obj, e: Obj) -> Obj {
        super::generic2::instantiate_mvars(
            Value::from_obj(inst_monad.clone()),
            Value::from_obj(inst_mctx.clone()),
            Expr::from_obj(e),
        )
    }

    /// `instantiateLCtxMVars lctx`.
    #[lean_obj::lean_export("Lean.instantiateLCtxMVars", erased = [0], red_arg(x1, x2, x3))]
    pub fn instantiate_lctx_mvars(
        inst_monad: Monad<Obj>,
        inst_mctx: MonadMCtx<Obj>,
        lctx: LocalContext,
    ) -> Obj {
        use lean_types::lean::local_context::LocalContextApi;
        let aux = lctx.aux_decl_to_full_name().clone();
        let b = inst_monad.to_bind().bind().clone();
        let p = inst_monad.to_applicative().to_pure().pure().clone();
        let inh = inst_inhabited_of_monad(
            inst_monad.clone().into_obj(),
            crate::lean_globals::lean::local_context::INST_INHABITED_LOCAL_CONTEXT_DEFAULT
                .get()
                .clone()
                .into_obj(),
        );
        let f = lam_4_pap(
            QUICK_CMP.get().clone(),
            aux.into_obj(),
            p,
            inh,
            inst_monad.clone().into_obj(),
            inst_mctx.into_obj(),
            b,
        );
        local_context_fold_l_m(
            inst_monad.into_obj(),
            lctx.into_obj(),
            f.into_obj(),
            EMPTY_LCTX.get().clone().into_obj(),
            &Nat::small(0).into_obj(),
        )
    }

    /// The exported lambdas.
    pub mod lambdas {
        use super::*;

        /// The auxiliary declaration re-added with its full name (a missing one is the original's
        /// panic).
        #[allow(clippy::too_many_arguments)]
        #[lean_obj::lean_export("Lean.instantiateLCtxMVars._redArg._lam_0", boxed)]
        pub fn ilctx_lam_0(
            _cmp: Obj,
            aux: Obj,
            fvar_id: Obj,
            acc: Obj,
            user_name: Obj,
            p: Obj,
            inh: &Obj,
            ty: Obj,
        ) -> Obj {
            use slean_rt::containers::TreeMapExt;
            let map =
                lean_types::lean_std::data::tree_map::basic::TreeMap::<Name, Name>::cast_ref(&aux);
            match map.get(
                slean_rt::containers::name::quick_cmp,
                Name::cast_ref(&fvar_id),
            ) {
                Some(full) => {
                    let full = full.clone();
                    let l = super::super::super::local_context::mk_aux_decl(
                        LocalContext::from_obj(acc),
                        FVarId::from_obj(fvar_id),
                        Name::from_obj(user_name),
                        Expr::from_obj(ty),
                        full,
                    );
                    pure(&p, l.into_obj())
                }
                None => {
                    // The source's `panic!` (Lean/MetavarContext.lean:674) through `panic` with
                    // `inh`, the `Inhabited (m LocalContext)` instance.
                    let msg = slean_init::system::init::util::mk_panic_message_with_decl(
                        &lean_obj::LString::new("Lean.MetavarContext"),
                        &lean_obj::LString::new("Lean.instantiateLCtxMVars"),
                        Nat::small(673),
                        Nat::small(12),
                        &lean_obj::LString::new(&format!(
                            "Invalid auxiliary declaration found in local context: {} does not \
                             have an associated full name.",
                            crate::data::panic::name_str(Name::cast_ref(&user_name))
                        )),
                    );
                    slean_init::core_data::init::prelude::panic(
                        lean_types::init::prelude::Inhabited::<Obj>::cast_ref(inh),
                        msg,
                    )
                }
            }
        }
        /// `pure (acc.mkLocalDecl fvarId userName type bi kind)`.
        #[lean_obj::lean_export("Lean.instantiateLCtxMVars._redArg._lam_1", boxed)]
        pub fn ilctx_lam_1(
            acc: Obj,
            fvar_id: Obj,
            user_name: Obj,
            bi: u8,
            kind: u8,
            p: Obj,
            ty: Obj,
        ) -> Obj {
            let l = super::super::super::local_context::mk_local_decl(
                LocalContext::from_obj(acc),
                FVarId::from_obj(fvar_id),
                Name::from_obj(user_name),
                Expr::from_obj(ty),
                BinderInfo::from_repr(bi),
                LocalDeclKind::from_repr(kind),
            );
            pure(&p, l.into_obj())
        }
        /// `pure (acc.mkLetDecl fvarId userName type value nonDep kind)`.
        #[allow(clippy::too_many_arguments)]
        #[lean_obj::lean_export("Lean.instantiateLCtxMVars._redArg._lam_2", boxed)]
        pub fn ilctx_lam_2(
            acc: Obj,
            fvar_id: Obj,
            user_name: Obj,
            ty: Obj,
            nondep: u8,
            kind: u8,
            p: Obj,
            value: Obj,
        ) -> Obj {
            let l = super::super::super::local_context::mk_let_decl(
                LocalContext::from_obj(acc),
                FVarId::from_obj(fvar_id),
                Name::from_obj(user_name),
                Expr::from_obj(ty),
                Expr::from_obj(value),
                nondep != 0,
                LocalDeclKind::from_repr(kind),
            );
            pure(&p, l.into_obj())
        }
        /// A let declaration's value, after its type.
        #[allow(clippy::too_many_arguments)]
        #[lean_obj::lean_export("Lean.instantiateLCtxMVars._redArg._lam_3", boxed)]
        pub fn ilctx_lam_3(
            acc: Obj,
            fvar_id: Obj,
            user_name: Obj,
            nondep: u8,
            kind: u8,
            p: Obj,
            inst_monad: Obj,
            inst_mctx: Obj,
            value: Obj,
            b: Obj,
            ty: Obj,
        ) -> Obj {
            let k = lam_2_pap(
                acc,
                fvar_id,
                user_name,
                ty,
                Obj::boxed(nondep as usize),
                Obj::boxed(kind as usize),
                p,
            );
            let v = inst_mvars(&inst_monad, &inst_mctx, value);
            bind(&b, v, k)
        }
        /// The fold's step: the declaration's type (and value) instantiated, then re-added.
        #[allow(clippy::too_many_arguments)]
        #[lean_obj::lean_export("Lean.instantiateLCtxMVars._redArg._lam_4")]
        pub fn ilctx_lam_4(
            cmp: Obj,
            aux: Obj,
            p: Obj,
            inh: Obj,
            inst_monad: Obj,
            inst_mctx: Obj,
            b: Obj,
            acc: Obj,
            decl: Obj,
        ) -> Obj {
            let d = LocalDecl::from_obj(decl);
            match d.view() {
                LocalDeclView::Cdecl {
                    fvar_id,
                    user_name,
                    r#type: ty,
                    bi,
                    kind,
                    ..
                } => {
                    if matches!(kind, LocalDeclKind::AuxDecl) {
                        let k = lam_0_pap(
                            cmp,
                            aux,
                            fvar_id.clone().into_obj(),
                            acc,
                            user_name.clone().into_obj(),
                            p,
                            inh,
                        );
                        let t = inst_mvars(&inst_monad, &inst_mctx, ty.clone().into_obj());
                        bind(&b, t, k)
                    } else {
                        let k = lam_1_pap(
                            acc,
                            fvar_id.clone().into_obj(),
                            user_name.clone().into_obj(),
                            Obj::boxed(bi as usize),
                            Obj::boxed(kind as usize),
                            p,
                        );
                        let t = inst_mvars(&inst_monad, &inst_mctx, ty.clone().into_obj());
                        bind(&b, t, k)
                    }
                }
                LocalDeclView::Ldecl {
                    fvar_id,
                    user_name,
                    r#type: ty,
                    value,
                    nondep,
                    kind,
                    ..
                } => {
                    let k = lam_3_pap(
                        acc,
                        fvar_id.clone().into_obj(),
                        user_name.clone().into_obj(),
                        Obj::boxed(nondep as usize),
                        Obj::boxed(kind as usize),
                        p,
                        inst_monad.clone(),
                        inst_mctx.clone(),
                        value.clone().into_obj(),
                        b.clone(),
                    );
                    let t = inst_mvars(&inst_monad, &inst_mctx, ty.clone().into_obj());
                    bind(&b, t, k)
                }
                _ => unreachable!("LocalDecl has two constructors"),
            }
        }
    }
}

/// `instantiateMVarDeclMVars mvarId` (Lean/MetavarContext.lean, over the caller's
/// `Monad`/`MonadMCtx`), as the compiled code builds it: the declaration's local context and type
/// instantiated, shared (`ShareCommon.shareCommon'`), and written back.
pub mod decl_inst {
    use super::*;
    use lean_types::init::prelude::{BindApi, Monad, MonadApi};
    use lean_types::lean::metavar_context::{MonadMCtx, MonadMCtxApi};

    lean_obj::import! {
        pap fn mvar_beq_pap() -> Closure = "l_Lean_instBEqMVarId_beq___boxed" / 2;
        pap fn mvar_hash_pap() -> Closure = "l_Lean_instHashableMVarId_hash___boxed" / 1;
        pap fn lam_0_pap(user_name: Obj, lctx: Obj, ty: Obj, depth: Obj, insts: Obj, kind: Obj, num_scope_args: Obj, index: Obj, beq: Obj, hash: Obj, m: Obj) -> Closure = "l_Lean_instantiateMVarDeclMVars___redArg___lam__0___boxed" / 12;
        pap fn lam_1_pap(lctx: Obj, user_name: Obj, depth: Obj, insts: Obj, kind: Obj, num_scope_args: Obj, index: Obj, beq: Obj, hash: Obj, m: Obj, modify: Obj) -> Closure = "l_Lean_instantiateMVarDeclMVars___redArg___lam__1___boxed" / 12;
        pap fn lam_2_pap(user_name: Obj, depth: Obj, insts: Obj, kind: Obj, num_scope_args: Obj, index: Obj, beq: Obj, hash: Obj, m: Obj, modify: Obj, inst_monad: Obj, inst_mctx: Obj, ty: Obj, bind: Obj) -> Closure = "l_Lean_instantiateMVarDeclMVars___redArg___lam__2___boxed" / 15;
        pap fn lam_3_pap(m: Obj, beq: Obj, hash: Obj, modify: Obj, inst_monad: Obj, inst_mctx: Obj, bind: Obj) -> Closure = "l_Lean_instantiateMVarDeclMVars___redArg___lam__3___boxed" / 8;
    }

    fn bind(b: &Obj, x: Obj, k: Closure) -> Obj {
        Closure::cast_ref(b).apply4(Obj::boxed(0), Obj::boxed(0), x, k.into_obj())
    }

    /// `instantiateMVarDeclMVars mvarId`.
    #[lean_obj::lean_export("Lean.instantiateMVarDeclMVars", erased = [0], red_arg(x1, x2, x3))]
    pub fn instantiate_mvar_decl_mvars(
        inst_monad: Monad<Obj>,
        inst_mctx: MonadMCtx<Obj>,
        m: MVarId,
    ) -> Obj {
        let b = inst_monad.to_bind().bind().clone();
        let k = lam_3_pap(
            m.into_obj(),
            mvar_beq_pap().into_obj(),
            mvar_hash_pap().into_obj(),
            inst_mctx.modify_m_ctx().clone(),
            inst_monad.into_obj(),
            inst_mctx.clone().into_obj(),
            b.clone(),
        );
        bind(&b, inst_mctx.get_m_ctx().clone(), k)
    }

    /// The exported lambdas.
    pub mod lambdas {
        use super::*;

        /// `modifyMCtx`'s update: the instantiated declaration written back.
        #[allow(clippy::too_many_arguments)]
        #[lean_obj::lean_export("Lean.instantiateMVarDeclMVars._redArg._lam_0", boxed)]
        pub fn imdm_lam_0(
            user_name: Obj,
            lctx: Obj,
            ty: Obj,
            depth: Obj,
            insts: Obj,
            kind: u8,
            num_scope_args: Obj,
            index: Obj,
            _beq: Obj,
            _hash: Obj,
            m: Obj,
            mctx: Obj,
        ) -> Obj {
            let d = MetavarDecl::mk(
                Name::from_obj(user_name),
                LocalContext::from_obj(lctx),
                Expr::from_obj(ty),
                Nat::from_obj(depth),
                LArray::from_obj(insts),
                MetavarKind::from_repr(kind),
                Nat::from_obj(num_scope_args),
                Nat::from_obj(index),
            );
            insert_decl(MetavarContext::from_obj(mctx), MVarId::from_obj(m), d).into_obj()
        }
        /// The type instantiated: `shareCommon' (lctx, type)`, then `modifyMCtx`.
        #[allow(clippy::too_many_arguments)]
        #[lean_obj::lean_export("Lean.instantiateMVarDeclMVars._redArg._lam_1", boxed)]
        pub fn imdm_lam_1(
            lctx: Obj,
            user_name: Obj,
            depth: Obj,
            insts: Obj,
            kind: u8,
            num_scope_args: Obj,
            index: Obj,
            beq: Obj,
            hash: Obj,
            m: Obj,
            modify: Obj,
            ty: Obj,
        ) -> Obj {
            use lean_types::ProdApi;
            let p = lean_types::Prod::<Obj, Obj>::new(lctx, ty);
            let p = lean_types::externs::init::share_common::share_common_prime(&p);
            let (lctx2, ty2) = (p.fst().clone(), p.snd().clone());
            let f = lam_0_pap(
                user_name,
                lctx2,
                ty2,
                depth,
                insts,
                Obj::boxed(kind as usize),
                num_scope_args,
                index,
                beq,
                hash,
                m,
            );
            Closure::cast_ref(&modify).apply1(f.into_obj())
        }
        /// The local context instantiated: then the type.
        #[allow(clippy::too_many_arguments)]
        #[lean_obj::lean_export("Lean.instantiateMVarDeclMVars._redArg._lam_2", boxed)]
        pub fn imdm_lam_2(
            user_name: Obj,
            depth: Obj,
            insts: Obj,
            kind: u8,
            num_scope_args: Obj,
            index: Obj,
            beq: Obj,
            hash: Obj,
            m: Obj,
            modify: Obj,
            inst_monad: Obj,
            inst_mctx: Obj,
            ty: Obj,
            b: Obj,
            lctx: Obj,
        ) -> Obj {
            let k = lam_1_pap(
                lctx,
                user_name,
                depth,
                insts,
                Obj::boxed(kind as usize),
                num_scope_args,
                index,
                beq,
                hash,
                m,
                modify,
            );
            let t = super::super::generic2::instantiate_mvars(
                Value::from_obj(inst_monad),
                Value::from_obj(inst_mctx),
                Expr::from_obj(ty),
            );
            bind(&b, t, k)
        }
        /// The declaration read: its local context instantiated first.
        #[allow(clippy::too_many_arguments)]
        #[lean_obj::lean_export("Lean.instantiateMVarDeclMVars._redArg._lam_3", boxed)]
        pub fn imdm_lam_3(
            m: Obj,
            beq: Obj,
            hash: Obj,
            modify: Obj,
            inst_monad: Obj,
            inst_mctx: Obj,
            b: Obj,
            mctx: &Obj,
        ) -> Obj {
            use lean_types::lean::metavar_context::MetavarDeclApi;
            let d = mctx_get_decl(MetavarContext::cast_ref(mctx), MVarId::cast_ref(&m).clone());
            let k = lam_2_pap(
                d.user_name().clone().into_obj(),
                d.depth().clone().into_obj(),
                d.local_instances().clone().into_obj(),
                Obj::boxed(d.kind() as usize),
                d.num_scope_args().clone().into_obj(),
                d.index().clone().into_obj(),
                beq,
                hash,
                m,
                modify,
                inst_monad.clone(),
                inst_mctx.clone(),
                d.r#type().clone().into_obj(),
                b.clone(),
            );
            let l = super::super::lctx_inst::instantiate_lctx_mvars(
                Value::from_obj(inst_monad),
                Value::from_obj(inst_mctx),
                d.lctx().clone(),
            );
            bind(&b, l, k)
        }
    }
}

/// `instantiateLocalDeclMVars localDecl` (Lean/MetavarContext.lean, over the caller's
/// `Monad`/`MonadMCtx`), as the compiled code builds it.
pub mod local_decl_inst {
    use super::*;
    use lean_types::init::prelude::{ApplicativeApi, BindApi, Monad, MonadApi, PureApi};
    use lean_types::lean::local_context::{LocalDecl, LocalDeclView};
    use lean_types::lean::metavar_context::MonadMCtx;

    lean_obj::import! {
        pap fn lam_0_pap(index: Obj, fvar_id: Obj, user_name: Obj, bi: Obj, kind: Obj, pure: Obj) -> Closure = "l_Lean_instantiateLocalDeclMVars___redArg___lam__0___boxed" / 7;
        pap fn lam_1_pap(index: Obj, fvar_id: Obj, user_name: Obj, ty: Obj, nondep: Obj, kind: Obj, pure: Obj) -> Closure = "l_Lean_instantiateLocalDeclMVars___redArg___lam__1___boxed" / 8;
        pap fn lam_2_pap(index: Obj, fvar_id: Obj, user_name: Obj, nondep: Obj, kind: Obj, pure: Obj, inst_monad: Obj, inst_mctx: Obj, value: Obj, bind: Obj) -> Closure = "l_Lean_instantiateLocalDeclMVars___redArg___lam__2___boxed" / 11;
    }

    fn bind(b: &Obj, x: Obj, k: Closure) -> Obj {
        Closure::cast_ref(b).apply4(Obj::boxed(0), Obj::boxed(0), x, k.into_obj())
    }
    fn pure(p: &Obj, x: Obj) -> Obj {
        Closure::cast_ref(p).apply2(Obj::boxed(0), x)
    }
    fn inst_mvars(inst_monad: &Obj, inst_mctx: &Obj, e: Obj) -> Obj {
        super::generic2::instantiate_mvars(
            Value::from_obj(inst_monad.clone()),
            Value::from_obj(inst_mctx.clone()),
            Expr::from_obj(e),
        )
    }

    /// `instantiateLocalDeclMVars localDecl`: its type (and value) instantiated.
    #[lean_obj::lean_export("Lean.instantiateLocalDeclMVars", erased = [0], red_arg(x1, x2, x3))]
    pub fn instantiate_local_decl_mvars(
        inst_monad: Monad<Obj>,
        inst_mctx: MonadMCtx<Obj>,
        decl: LocalDecl,
    ) -> Obj {
        let p = inst_monad.to_applicative().to_pure().pure().clone();
        let b = inst_monad.to_bind().bind().clone();
        let im = inst_monad.into_obj();
        let ic = inst_mctx.into_obj();
        match decl.view() {
            LocalDeclView::Cdecl {
                index,
                fvar_id,
                user_name,
                r#type: ty,
                bi,
                kind,
            } => {
                let k = lam_0_pap(
                    index.clone().into_obj(),
                    fvar_id.clone().into_obj(),
                    user_name.clone().into_obj(),
                    Obj::boxed(bi as usize),
                    Obj::boxed(kind as usize),
                    p,
                );
                bind(&b, inst_mvars(&im, &ic, ty.clone().into_obj()), k)
            }
            LocalDeclView::Ldecl {
                index,
                fvar_id,
                user_name,
                r#type: ty,
                value,
                nondep,
                kind,
            } => {
                let k = lam_2_pap(
                    index.clone().into_obj(),
                    fvar_id.clone().into_obj(),
                    user_name.clone().into_obj(),
                    Obj::boxed(nondep as usize),
                    Obj::boxed(kind as usize),
                    p,
                    im.clone(),
                    ic.clone(),
                    value.clone().into_obj(),
                    b.clone(),
                );
                bind(&b, inst_mvars(&im, &ic, ty.clone().into_obj()), k)
            }
            _ => unreachable!("LocalDecl has two constructors"),
        }
    }

    /// The exported lambdas.
    pub mod lambdas {
        use super::*;

        /// `pure (.cdecl index fvarId userName type bi kind)`.
        #[lean_obj::lean_export("Lean.instantiateLocalDeclMVars._redArg._lam_0", boxed)]
        pub fn ildm_lam_0(
            index: Obj,
            fvar_id: Obj,
            user_name: Obj,
            bi: u8,
            kind: u8,
            p: Obj,
            ty: Obj,
        ) -> Obj {
            use lean_types::lean::local_context::LocalDeclApi;
            let d = LocalDecl::cdecl(
                Nat::from_obj(index),
                FVarId::from_obj(fvar_id),
                Name::from_obj(user_name),
                Expr::from_obj(ty),
                BinderInfo::from_repr(bi),
                LocalDeclKind::from_repr(kind),
            );
            pure(&p, d.into_obj())
        }
        /// `pure (.ldecl index fvarId userName type value nonDep kind)`.
        #[allow(clippy::too_many_arguments)]
        #[lean_obj::lean_export("Lean.instantiateLocalDeclMVars._redArg._lam_1", boxed)]
        pub fn ildm_lam_1(
            index: Obj,
            fvar_id: Obj,
            user_name: Obj,
            ty: Obj,
            nondep: u8,
            kind: u8,
            p: Obj,
            value: Obj,
        ) -> Obj {
            use lean_types::lean::local_context::LocalDeclApi;
            let d = LocalDecl::ldecl(
                Nat::from_obj(index),
                FVarId::from_obj(fvar_id),
                Name::from_obj(user_name),
                Expr::from_obj(ty),
                Expr::from_obj(value),
                nondep != 0,
                LocalDeclKind::from_repr(kind),
            );
            pure(&p, d.into_obj())
        }
        /// A let declaration's value, after its type.
        #[allow(clippy::too_many_arguments)]
        #[lean_obj::lean_export("Lean.instantiateLocalDeclMVars._redArg._lam_2", boxed)]
        pub fn ildm_lam_2(
            index: Obj,
            fvar_id: Obj,
            user_name: Obj,
            nondep: u8,
            kind: u8,
            p: Obj,
            inst_monad: Obj,
            inst_mctx: Obj,
            value: Obj,
            b: Obj,
            ty: Obj,
        ) -> Obj {
            let k = lam_1_pap(
                index,
                fvar_id,
                user_name,
                ty,
                Obj::boxed(nondep as usize),
                Obj::boxed(kind as usize),
                p,
            );
            bind(&b, inst_mvars(&inst_monad, &inst_mctx, value), k)
        }
    }
}

/// `hasAssignedLevelMVar l` (Lean/MetavarContext.lean, over the caller's `Monad`/`MonadMCtx`), as
/// the compiled code builds it: `(a.hasMVar <&&> hasAssignedLevelMVar a) <||> …` with the
/// continuations closures of the compiled lambdas (exported from here).
pub mod has_assigned_level {
    use super::*;
    use lean_types::init::prelude::{ApplicativeApi, BindApi, Monad, MonadApi, PureApi};
    use lean_types::lean::level::{Level, LevelView};
    use lean_types::lean::metavar_context::MonadMCtx;

    lean_obj::import! {
        pap fn lam_0_pap(pure: Obj, inst_monad: Obj, inst_mctx: Obj, l: Obj) -> Closure = "l_Lean_hasAssignedLevelMVar___redArg___lam__0___boxed" / 5;
        pap fn lam_1_pap(l: Obj, pure: Obj, bind: Obj, k: Obj) -> Closure = "l_Lean_hasAssignedLevelMVar___redArg___lam__1___boxed" / 5;
        pap fn lam_2_pap(pure: Obj, inst_monad: Obj, inst_mctx: Obj, l: Obj) -> Closure = "l_Lean_hasAssignedLevelMVar___redArg___lam__2___boxed" / 5;
        pap fn lam_3_pap(pure: Obj, inst_monad: Obj, inst_mctx: Obj, l: Obj) -> Closure = "l_Lean_hasAssignedLevelMVar___redArg___lam__3___boxed" / 5;
    }

    fn bind(b: &Obj, x: Obj, k: Closure) -> Obj {
        Closure::cast_ref(b).apply4(Obj::boxed(0), Obj::boxed(0), x, k.into_obj())
    }
    fn pure_bool(p: &Obj, b: bool) -> Obj {
        Closure::cast_ref(p).apply2(Obj::boxed(0), Obj::boxed(b as usize))
    }
    fn has_mvar(l: &Level) -> bool {
        super::super::level::has_mvar(l)
    }

    /// `hasAssignedLevelMVar l`.
    #[lean_obj::lean_export("Lean.hasAssignedLevelMVar", erased = [0], red_arg(x1, x2, x3))]
    pub fn has_assigned_level_mvar(
        inst_monad: Monad<Obj>,
        inst_mctx: MonadMCtx<Obj>,
        l: Level,
    ) -> Obj {
        let p = inst_monad.to_applicative().to_pure().pure().clone();
        let b = inst_monad.to_bind().bind().clone();
        match l.view() {
            LevelView::Succ { a0: a } => {
                let k = lam_3_pap(
                    p.clone(),
                    inst_monad.into_obj(),
                    inst_mctx.into_obj(),
                    a.clone().into_obj(),
                );
                bind(&b, pure_bool(&p, has_mvar(a)), k)
            }
            LevelView::Max { a0: a, a1: c } | LevelView::Imax { a0: a, a1: c } => {
                let im = inst_monad.into_obj();
                let ic = inst_mctx.into_obj();
                let k0 = lam_0_pap(p.clone(), im.clone(), ic.clone(), c.clone().into_obj());
                let k1 = lam_1_pap(c.clone().into_obj(), p.clone(), b.clone(), k0.into_obj());
                let k2 = lam_2_pap(p.clone(), im, ic, a.clone().into_obj());
                let r = bind(&b, pure_bool(&p, has_mvar(a)), k2);
                bind(&b, r, k1)
            }
            LevelView::Mvar { a0: a } => {
                super::generic::is_level_mvar_assigned(inst_monad, inst_mctx, a.clone())
            }
            _ => pure_bool(&p, false),
        }
    }

    /// The exported lambdas.
    pub mod lambdas {
        use super::*;

        /// `fun r => if r then hasAssignedLevelMVar l else pure false` (`<&&>`).
        fn and_then(p: Obj, inst_monad: Obj, inst_mctx: Obj, l: Obj, r: u8) -> Obj {
            if r == 0 {
                pure_bool(&p, false)
            } else {
                has_assigned_level_mvar(
                    Value::from_obj(inst_monad),
                    Value::from_obj(inst_mctx),
                    Level::from_obj(l),
                )
            }
        }
        #[lean_obj::lean_export("Lean.hasAssignedLevelMVar._redArg._lam_0", boxed)]
        pub fn hal_lam_0(p: Obj, inst_monad: Obj, inst_mctx: Obj, l: Obj, r: u8) -> Obj {
            and_then(p, inst_monad, inst_mctx, l, r)
        }
        /// `fun r => if r then pure true else (pure l.hasMVar >>= k)` (`<||>`).
        #[lean_obj::lean_export("Lean.hasAssignedLevelMVar._redArg._lam_1", boxed)]
        pub fn hal_lam_1(l: &Obj, p: Obj, b: Obj, k: Obj, r: u8) -> Obj {
            if r != 0 {
                return pure_bool(&p, true);
            }
            let x = pure_bool(&p, has_mvar(Level::cast_ref(l)));
            Closure::cast_ref(&b).apply4(Obj::boxed(0), Obj::boxed(0), x, k)
        }
        #[lean_obj::lean_export("Lean.hasAssignedLevelMVar._redArg._lam_2", boxed)]
        pub fn hal_lam_2(p: Obj, inst_monad: Obj, inst_mctx: Obj, l: Obj, r: u8) -> Obj {
            and_then(p, inst_monad, inst_mctx, l, r)
        }
        #[lean_obj::lean_export("Lean.hasAssignedLevelMVar._redArg._lam_3", boxed)]
        pub fn hal_lam_3(p: Obj, inst_monad: Obj, inst_mctx: Obj, l: Obj, r: u8) -> Obj {
            and_then(p, inst_monad, inst_mctx, l, r)
        }
    }
}

/// `hasAssignedMVar e` (Lean/MetavarContext.lean, over the caller's `Monad`/`MonadMCtx`), as the
/// compiled code builds it: `(pure x.hasMVar <&&> hasAssignedMVar x) <||> …` over the children,
/// with the continuations closures of the compiled lambdas (exported from here).
pub mod has_assigned {
    use super::*;
    use lean_types::init::prelude::{ApplicativeApi, BindApi, Monad, MonadApi, PureApi};
    use lean_types::lean::expr::ExprView;
    use lean_types::lean::metavar_context::MonadMCtx;

    lean_obj::import! {
        fn list_any_m(inst_monad: Obj, f: Obj, xs: Obj) -> Obj = "l_List_anyM___redArg";
        pap fn has_assigned_level_pap(ty: Obj, inst_monad: Obj, inst_mctx: Obj) -> Closure = "l_Lean_hasAssignedLevelMVar" / 4;
        pap fn and_0_pap(pure: Obj, im: Obj, ic: Obj, e: Obj) -> Closure = "l_Lean_hasAssignedMVar___redArg___lam__0___boxed" / 5;
        pap fn or_1_pap(e: Obj, pure: Obj, bind: Obj, k: Obj) -> Closure = "l_Lean_hasAssignedMVar___redArg___lam__1___boxed" / 5;
        pap fn and_2_pap(pure: Obj, im: Obj, ic: Obj, e: Obj) -> Closure = "l_Lean_hasAssignedMVar___redArg___lam__2___boxed" / 5;
        pap fn mvar_3_pap(im: Obj, ic: Obj, m: Obj, pure: Obj) -> Closure = "l_Lean_hasAssignedMVar___redArg___lam__3___boxed" / 5;
        pap fn and_4_pap(pure: Obj, im: Obj, ic: Obj, e: Obj) -> Closure = "l_Lean_hasAssignedMVar___redArg___lam__4___boxed" / 5;
        pap fn or_5_pap(e: Obj, pure: Obj, bind: Obj, k: Obj) -> Closure = "l_Lean_hasAssignedMVar___redArg___lam__5___boxed" / 5;
        pap fn and_6_pap(pure: Obj, im: Obj, ic: Obj, e: Obj) -> Closure = "l_Lean_hasAssignedMVar___redArg___lam__6___boxed" / 5;
        pap fn and_7_pap(pure: Obj, im: Obj, ic: Obj, e: Obj) -> Closure = "l_Lean_hasAssignedMVar___redArg___lam__7___boxed" / 5;
        pap fn or_8_pap(e: Obj, pure: Obj, bind: Obj, k: Obj) -> Closure = "l_Lean_hasAssignedMVar___redArg___lam__8___boxed" / 5;
        pap fn and_9_pap(pure: Obj, im: Obj, ic: Obj, e: Obj) -> Closure = "l_Lean_hasAssignedMVar___redArg___lam__9___boxed" / 5;
        pap fn or_10_pap(e: Obj, pure: Obj, bind: Obj, k1: Obj, k2: Obj) -> Closure = "l_Lean_hasAssignedMVar___redArg___lam__10___boxed" / 6;
        pap fn and_11_pap(pure: Obj, im: Obj, ic: Obj, e: Obj) -> Closure = "l_Lean_hasAssignedMVar___redArg___lam__11___boxed" / 5;
        pap fn and_12_pap(pure: Obj, im: Obj, ic: Obj, e: Obj) -> Closure = "l_Lean_hasAssignedMVar___redArg___lam__12___boxed" / 5;
        pap fn and_13_pap(pure: Obj, im: Obj, ic: Obj, e: Obj) -> Closure = "l_Lean_hasAssignedMVar___redArg___lam__13___boxed" / 5;
    }

    fn bind(b: &Obj, x: Obj, k: Closure) -> Obj {
        Closure::cast_ref(b).apply4(Obj::boxed(0), Obj::boxed(0), x, k.into_obj())
    }
    fn pure_bool(p: &Obj, b: bool) -> Obj {
        Closure::cast_ref(p).apply2(Obj::boxed(0), Obj::boxed(b as usize))
    }
    fn hm(e: &Expr) -> bool {
        super::super::expr::has_mvar(e)
    }
    fn o(e: &Expr) -> Obj {
        e.clone().into_obj()
    }

    /// `hasAssignedMVar e`.
    #[lean_obj::lean_export("Lean.hasAssignedMVar", erased = [0], red_arg(x1, x2, x3))]
    pub fn has_assigned_mvar(inst_monad: Monad<Obj>, inst_mctx: MonadMCtx<Obj>, e: Expr) -> Obj {
        let p = inst_monad.to_applicative().to_pure().pure().clone();
        let b = inst_monad.to_bind().bind().clone();
        let im = inst_monad.clone().into_obj();
        let ic = inst_mctx.clone().into_obj();
        match e.view() {
            ExprView::Mvar { mvar_id } => {
                let k = mvar_3_pap(im, ic, mvar_id.clone().into_obj(), p);
                let r = super::mvar_id_is_assigned(inst_monad, inst_mctx, mvar_id.clone());
                bind(&b, r, k)
            }
            ExprView::Sort { u } => {
                super::has_assigned_level::has_assigned_level_mvar(inst_monad, inst_mctx, u.clone())
            }
            ExprView::Const { us, .. } => {
                let f = has_assigned_level_pap(Obj::boxed(0), im.clone(), ic);
                list_any_m(im, f.into_obj(), us.clone().into_obj())
            }
            ExprView::App { r#fn: f, arg: a } => {
                let k0 = and_4_pap(p.clone(), im.clone(), ic.clone(), o(a));
                let k1 = or_5_pap(o(a), p.clone(), b.clone(), k0.into_obj());
                let k2 = and_6_pap(p.clone(), im, ic, o(f));
                let r = bind(&b, pure_bool(&p, hm(f)), k2);
                bind(&b, r, k1)
            }
            ExprView::Lam {
                binder_type: d,
                body,
                ..
            }
            | ExprView::ForallE {
                binder_type: d,
                body,
                ..
            } => {
                let k0 = and_0_pap(p.clone(), im.clone(), ic.clone(), o(body));
                let k1 = or_1_pap(o(body), p.clone(), b.clone(), k0.into_obj());
                let k2 = and_2_pap(p.clone(), im, ic, o(d));
                let r = bind(&b, pure_bool(&p, hm(d)), k2);
                bind(&b, r, k1)
            }
            ExprView::LetE {
                r#type: t,
                value: v,
                body,
                ..
            } => {
                let k0 = and_7_pap(p.clone(), im.clone(), ic.clone(), o(body));
                let k1 = or_8_pap(o(body), p.clone(), b.clone(), k0.into_obj());
                let k2 = and_9_pap(p.clone(), im.clone(), ic.clone(), o(v));
                let k3 = or_10_pap(o(v), p.clone(), b.clone(), k2.into_obj(), k1.into_obj());
                let k4 = and_11_pap(p.clone(), im, ic, o(t));
                let r = bind(&b, pure_bool(&p, hm(t)), k4);
                bind(&b, r, k3)
            }
            ExprView::Mdata { expr: x, .. } => {
                let k = and_12_pap(p.clone(), im, ic, o(x));
                bind(&b, pure_bool(&p, hm(x)), k)
            }
            ExprView::Proj { r#struct: x, .. } => {
                let k = and_13_pap(p.clone(), im, ic, o(x));
                bind(&b, pure_bool(&p, hm(x)), k)
            }
            _ => pure_bool(&p, false),
        }
    }

    /// The exported lambdas.
    pub mod lambdas {
        use super::*;

        /// `fun r => if r then hasAssignedMVar e else pure false` (`<&&>`).
        fn and_then(p: Obj, im: Obj, ic: Obj, e: Obj, r: u8) -> Obj {
            if r == 0 {
                pure_bool(&p, false)
            } else {
                has_assigned_mvar(Value::from_obj(im), Value::from_obj(ic), Expr::from_obj(e))
            }
        }
        /// `fun r => if r then pure true else (pure e.hasMVar >>= k)` (`<||>`).
        fn or_else(e: &Obj, p: Obj, b: Obj, k: Obj, r: u8) -> Obj {
            if r != 0 {
                return pure_bool(&p, true);
            }
            let x = pure_bool(&p, hm(Expr::cast_ref(e)));
            Closure::cast_ref(&b).apply4(Obj::boxed(0), Obj::boxed(0), x, k)
        }
        #[lean_obj::lean_export("Lean.hasAssignedMVar._redArg._lam_0", boxed)]
        pub fn ham_lam_0(p: Obj, im: Obj, ic: Obj, e: Obj, r: u8) -> Obj {
            and_then(p, im, ic, e, r)
        }
        #[lean_obj::lean_export("Lean.hasAssignedMVar._redArg._lam_1", boxed)]
        pub fn ham_lam_1(e: &Obj, p: Obj, b: Obj, k: Obj, r: u8) -> Obj {
            or_else(e, p, b, k, r)
        }
        #[lean_obj::lean_export("Lean.hasAssignedMVar._redArg._lam_2", boxed)]
        pub fn ham_lam_2(p: Obj, im: Obj, ic: Obj, e: Obj, r: u8) -> Obj {
            and_then(p, im, ic, e, r)
        }
        /// `mvarId.isAssigned <||> mvarId.isDelayedAssigned`.
        #[lean_obj::lean_export("Lean.hasAssignedMVar._redArg._lam_3", boxed)]
        pub fn ham_lam_3(im: Obj, ic: Obj, m: Obj, p: Obj, r: u8) -> Obj {
            if r != 0 {
                return pure_bool(&p, true);
            }
            super::super::generic::mvar_id_is_delayed_assigned(
                Value::from_obj(im),
                Value::from_obj(ic),
                MVarId::from_obj(m),
            )
        }
        #[lean_obj::lean_export("Lean.hasAssignedMVar._redArg._lam_4", boxed)]
        pub fn ham_lam_4(p: Obj, im: Obj, ic: Obj, e: Obj, r: u8) -> Obj {
            and_then(p, im, ic, e, r)
        }
        #[lean_obj::lean_export("Lean.hasAssignedMVar._redArg._lam_5", boxed)]
        pub fn ham_lam_5(e: &Obj, p: Obj, b: Obj, k: Obj, r: u8) -> Obj {
            or_else(e, p, b, k, r)
        }
        #[lean_obj::lean_export("Lean.hasAssignedMVar._redArg._lam_6", boxed)]
        pub fn ham_lam_6(p: Obj, im: Obj, ic: Obj, e: Obj, r: u8) -> Obj {
            and_then(p, im, ic, e, r)
        }
        #[lean_obj::lean_export("Lean.hasAssignedMVar._redArg._lam_7", boxed)]
        pub fn ham_lam_7(p: Obj, im: Obj, ic: Obj, e: Obj, r: u8) -> Obj {
            and_then(p, im, ic, e, r)
        }
        #[lean_obj::lean_export("Lean.hasAssignedMVar._redArg._lam_8", boxed)]
        pub fn ham_lam_8(e: &Obj, p: Obj, b: Obj, k: Obj, r: u8) -> Obj {
            or_else(e, p, b, k, r)
        }
        #[lean_obj::lean_export("Lean.hasAssignedMVar._redArg._lam_9", boxed)]
        pub fn ham_lam_9(p: Obj, im: Obj, ic: Obj, e: Obj, r: u8) -> Obj {
            and_then(p, im, ic, e, r)
        }
        /// `fun r => if r then pure true else ((pure e.hasMVar >>= k1) >>= k2)`.
        #[lean_obj::lean_export("Lean.hasAssignedMVar._redArg._lam_10", boxed)]
        pub fn ham_lam_10(e: &Obj, p: Obj, b: Obj, k1: Obj, k2: Obj, r: u8) -> Obj {
            if r != 0 {
                return pure_bool(&p, true);
            }
            let x = pure_bool(&p, hm(Expr::cast_ref(e)));
            let y = Closure::cast_ref(&b).apply4(Obj::boxed(0), Obj::boxed(0), x, k1);
            Closure::cast_ref(&b).apply4(Obj::boxed(0), Obj::boxed(0), y, k2)
        }
        #[lean_obj::lean_export("Lean.hasAssignedMVar._redArg._lam_11", boxed)]
        pub fn ham_lam_11(p: Obj, im: Obj, ic: Obj, e: Obj, r: u8) -> Obj {
            and_then(p, im, ic, e, r)
        }
        #[lean_obj::lean_export("Lean.hasAssignedMVar._redArg._lam_12", boxed)]
        pub fn ham_lam_12(p: Obj, im: Obj, ic: Obj, e: Obj, r: u8) -> Obj {
            and_then(p, im, ic, e, r)
        }
        #[lean_obj::lean_export("Lean.hasAssignedMVar._redArg._lam_13", boxed)]
        pub fn ham_lam_13(p: Obj, im: Obj, ic: Obj, e: Obj, r: u8) -> Obj {
            and_then(p, im, ic, e, r)
        }
    }
}

/// `instantiateExprMVars e` (Lean/MetavarContext.lean, over the caller's `Monad`/`MonadMCtx`), as
/// the compiled code builds it: `instantiateExprMVarsImp` on the current context, which it then
/// sets.
pub mod expr_inst {
    use super::*;
    use lean_types::init::prelude::{ApplicativeApi, BindApi, Monad, MonadApi, PureApi};
    use lean_types::lean::metavar_context::{MonadMCtx, MonadMCtxApi};

    lean_obj::import! {
        pap fn lam_0_pap(pure: Obj, e: Obj) -> Closure = "l_Lean_instantiateExprMVars___redArg___lam__0" / 3;
        pap fn lam_2_pap(e: Obj, pure: Obj, modify: Obj, bind: Obj) -> Closure = "l_Lean_instantiateExprMVars___redArg___lam__2" / 5;
        pap fn set_lam_pap(mctx: Obj) -> Closure = "l_Lean_instantiateLevelMVars___redArg___lam__1___boxed" / 2;
    }

    /// `instantiateExprMVars e`.
    #[lean_obj::lean_export("Lean.instantiateExprMVars", erased = [0], red_arg(x1, x2, x3))]
    pub fn instantiate_expr_mvars(
        inst_monad: Monad<Obj>,
        inst_mctx: MonadMCtx<Obj>,
        e: Expr,
    ) -> Obj {
        let b = inst_monad.to_bind().bind().clone();
        let p = inst_monad.to_applicative().to_pure().pure().clone();
        let k = lam_2_pap(e.into_obj(), p, inst_mctx.modify_m_ctx().clone(), b.clone());
        Closure::cast_ref(&b).apply4(
            Obj::boxed(0),
            Obj::boxed(0),
            inst_mctx.get_m_ctx().clone(),
            k.into_obj(),
        )
    }

    /// The exported lambdas.
    pub mod lambdas {
        use super::*;

        /// `fun _ => pure e'`.
        #[lean_obj::lean_export("Lean.instantiateExprMVars._redArg._lam_0")]
        pub fn iem_lam_0(p: Obj, e: Obj, _unit: Obj) -> Obj {
            Closure::cast_ref(&p).apply2(Obj::boxed(0), e)
        }
        /// `let (mctx', e') := instantiateExprMVarsImp mctx e; modifyMCtx (fun _ => mctx') *> pure e'`.
        #[lean_obj::lean_export("Lean.instantiateExprMVars._redArg._lam_2")]
        pub fn iem_lam_2(e: Obj, p: Obj, modify: Obj, b: Obj, mctx: Obj) -> Obj {
            use lean_types::ProdApi;
            let r = lean_types::externs::lean::metavar_context::instantiate_expr_m_vars_imp(
                MetavarContext::from_obj(mctx),
                Expr::from_obj(e),
            );
            let (m2, e2) = (r.fst().clone(), r.snd().clone());
            let k = lam_0_pap(p, e2.into_obj());
            let f = set_lam_pap(m2.into_obj());
            let set = Closure::cast_ref(&modify).apply1(f.into_obj());
            Closure::cast_ref(&b).apply4(Obj::boxed(0), Obj::boxed(0), set, k.into_obj())
        }
    }
}

/// `instMonadMCtxStateMMetavarContext` and `instMonadMCtxStateRefT'MetavarContextST`
/// (Lean/MetavarContext.lean): closed terms (spec 002 FR16) built as the compiled code builds them,
/// over the compiled `Id.instMonad` lambdas, `StateT.get`, `StateRefT'.get` and `modify`.
pub mod state_insts {
    use super::*;
    use lean_obj::LeanLazy;
    use lean_types::init::prelude::{
        Applicative, ApplicativeApi, Functor, FunctorApi, Monad, MonadApi,
    };
    use lean_types::lean::metavar_context::{MonadMCtx, MonadMCtxApi};

    lean_obj::import! {
        pap fn id_lam_0() -> Closure = "l_Id_instMonad___lam__0" / 4;
        pap fn id_lam_1() -> Closure = "l_Id_instMonad___lam__1___boxed" / 4;
        pap fn id_lam_2() -> Closure = "l_Id_instMonad___lam__2___boxed" / 2;
        pap fn id_lam_3() -> Closure = "l_Id_instMonad___lam__3" / 4;
        pap fn id_lam_4() -> Closure = "l_Id_instMonad___lam__4___boxed" / 4;
        pap fn id_lam_5() -> Closure = "l_Id_instMonad___lam__5___boxed" / 4;
        pap fn id_lam_6() -> Closure = "l_Id_instMonad___lam__6" / 4;
        pap fn state_t_get(a: Obj, b: Obj, inst: Obj) -> Closure = "l_StateT_get" / 4;
        pap fn modify_pap(a: Obj, b: Obj, inst: Obj) -> Closure = "l_modify" / 4;
        pap fn state_ref_get(a: Obj, b: Obj, c: Obj, inst: Obj) -> Closure = "l_StateRefT_x27_get___boxed" / 5;
        fn inst_monad_state_of_state_t(inst: Obj) -> Obj = "l_instMonadStateOfStateTOfMonad___redArg";
        fn inst_monad_state_of_monad_state_of(inst: Obj) -> Obj = "l_instMonadStateOfMonadStateOf___redArg";
        fn state_ref_inst_monad_state_of(inst: Obj) -> Obj = "l_StateRefT_x27_instMonadStateOfOfMonadLiftTST___redArg";
    }

    lean_obj::import! {
        pap fn lift_t_lam_0() -> Closure = "l_instMonadLiftT___redArg___lam__0___boxed" / 2;
    }

    /// `instMonadMCtxStateMMetavarContext._closed_9`: `Id`'s monad, rebuilt from its lambdas once
    /// (the closed term the `StateM` instances below share).
    pub static ID_MONAD: LeanLazy<Monad<Obj>> = LeanLazy::new(build_id_monad);
    fn id_monad() -> Monad<Obj> {
        ID_MONAD.get().clone()
    }
    fn build_id_monad() -> Monad<Obj> {
        let functor = Functor::<Obj>::mk(id_lam_0().into_obj(), id_lam_1().into_obj());
        let app = Applicative::<Obj>::mk(
            functor,
            Value::from_obj(id_lam_2().into_obj()),
            Value::from_obj(id_lam_3().into_obj()),
            Value::from_obj(id_lam_4().into_obj()),
            Value::from_obj(id_lam_5().into_obj()),
        );
        Monad::<Obj>::mk(app, Value::from_obj(id_lam_6().into_obj()))
    }

    static STATE_M: LeanLazy<MonadMCtx<Obj>> = LeanLazy::new(|| {
        let m = id_monad().into_obj();
        let st = inst_monad_state_of_state_t(m.clone());
        let ms = inst_monad_state_of_monad_state_of(st);
        let get = state_t_get(Obj::boxed(0), Obj::boxed(0), m);
        let modify = modify_pap(Obj::boxed(0), Obj::boxed(0), ms);
        MonadMCtx::<Obj>::mk(get.into_obj(), modify.into_obj())
    });
    static STATE_REF_ST: LeanLazy<MonadMCtx<Obj>> = LeanLazy::new(|| {
        let lift = lift_t_lam_0().into_obj();
        let st = state_ref_inst_monad_state_of(lift.clone());
        let ms = inst_monad_state_of_monad_state_of(st);
        let get = state_ref_get(Obj::boxed(0), Obj::boxed(0), Obj::boxed(0), lift);
        let modify = modify_pap(Obj::boxed(0), Obj::boxed(0), ms);
        MonadMCtx::<Obj>::mk(get.into_obj(), modify.into_obj())
    });

    /// `instMonadMCtxStateMMetavarContext`.
    #[lean_obj::lean_export(
        "Lean.instMonadMCtxStateMMetavarContext",
        module = "Lean.MetavarContext"
    )]
    pub fn inst_monad_mctx_state_m() -> MonadMCtx<Obj> {
        STATE_M.get().clone()
    }
    /// `instMonadMCtxStateRefT'MetavarContextST` (its `ω` erased).
    #[lean_obj::lean_export("Lean.instMonadMCtxStateRefT'MetavarContextST", erased = [0], red_arg(void), red_arg_boxed)]
    pub fn inst_monad_mctx_state_ref_st() -> MonadMCtx<Obj> {
        STATE_REF_ST.get().clone()
    }
}

/// `LevelMVarToParam.instMonadMCtxM` and `LevelMVarToParam.instMonadCacheExprStructEqExprM`
/// (Lean/MetavarContext.lean, `M := ReaderT Context (StateM State)`): closed terms built as the
/// compiled code builds them, over `StateT`'s monad at `Id` (spec 002 FR16).
pub mod level_mvar_to_param_insts {
    use super::*;
    use lean_obj::LeanLazy;
    use lean_types::init::prelude::{
        Applicative, ApplicativeApi, Functor, FunctorApi, Monad, MonadApi,
    };
    use lean_types::lean::metavar_context::{MonadMCtx, MonadMCtxApi};

    lean_obj::import! {
        pap fn state_t_map(a: Obj, b: Obj, inst: Obj) -> Closure = "l_StateT_map" / 8;
        pap fn state_t_lam_1(inst: Obj) -> Closure = "l_StateT_instMonad___redArg___lam__1" / 6;
        pap fn state_t_pure(a: Obj, b: Obj, inst: Obj) -> Closure = "l_StateT_pure" / 6;
        pap fn state_t_lam_4(inst: Obj) -> Closure = "l_StateT_instMonad___redArg___lam__4" / 6;
        pap fn state_t_lam_7(inst: Obj) -> Closure = "l_StateT_instMonad___redArg___lam__7" / 6;
        pap fn state_t_lam_9(inst: Obj) -> Closure = "l_StateT_instMonad___redArg___lam__9" / 6;
        pap fn state_t_bind(a: Obj, b: Obj, inst: Obj) -> Closure = "l_StateT_bind" / 8;
        pap fn reader_t_bind(a: Obj, b: Obj, inst: Obj, c: Obj, d: Obj, x: Obj, f: Obj) -> Closure = "l_ReaderT_bind___boxed" / 8;
        pap fn lam_0_pap() -> Closure = "l_Lean_MetavarContext_LevelMVarToParam_instMonadMCtxM___lam__0___boxed" / 2;
        pap fn lam_1_pap() -> Closure = "l_Lean_MetavarContext_LevelMVarToParam_instMonadMCtxM___lam__1___boxed" / 3;
        pap fn lam_2_pap() -> Closure = "l_Lean_MetavarContext_LevelMVarToParam_instMonadMCtxM___lam__2___boxed" / 3;
        pap fn beq_pap() -> Closure = "l_Lean_ExprStructEq_beq___boxed" / 2;
        pap fn hash_pap() -> Closure = "l_Lean_ExprStructEq_hash___boxed" / 1;
        pap fn cache_lam_0_pap(beq: Obj, hash: Obj) -> Closure = "l_Lean_MetavarContext_LevelMVarToParam_instMonadCacheExprStructEqExprM___lam__0___boxed" / 5;
        pap fn cache_lam_1_pap(beq: Obj, hash: Obj) -> Closure = "l_Lean_MetavarContext_LevelMVarToParam_instMonadCacheExprStructEqExprM___lam__1___boxed" / 6;
        fn hash_map_get_q(beq: Obj, hash: Obj, m: &Obj, k: Obj) -> Obj = "l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg";
        fn hash_map_insert(beq: Obj, hash: Obj, m: Obj, k: Obj, v: Obj) -> Obj = "l_Std_DHashMap_Internal_Raw_u2080_insert___redArg";
    }

    /// `_closed_12`: `StateT σ Id`'s monad (`StateT.instMonad` at `Id`, its fields as paps).
    static STATE_MONAD: LeanLazy<Monad<Obj>> = LeanLazy::new(|| {
        let id = super::state_insts::ID_MONAD.get().clone().into_obj();
        let e = || Obj::boxed(0);
        let functor = Functor::<Obj>::mk(
            state_t_map(e(), e(), id.clone()).into_obj(),
            state_t_lam_1(id.clone()).into_obj(),
        );
        let app = Applicative::<Obj>::mk(
            functor,
            Value::from_obj(state_t_pure(e(), e(), id.clone()).into_obj()),
            Value::from_obj(state_t_lam_4(id.clone()).into_obj()),
            Value::from_obj(state_t_lam_7(id.clone()).into_obj()),
            Value::from_obj(state_t_lam_9(id.clone()).into_obj()),
        );
        Monad::<Obj>::mk(app, Value::from_obj(state_t_bind(e(), e(), id).into_obj()))
    });
    static INST_MONAD_MCTX: LeanLazy<MonadMCtx<Obj>> = LeanLazy::new(|| {
        let e = || Obj::boxed(0);
        let get = reader_t_bind(
            e(),
            e(),
            STATE_MONAD.get().clone().into_obj(),
            e(),
            e(),
            lam_0_pap().into_obj(),
            lam_1_pap().into_obj(),
        );
        MonadMCtx::<Obj>::mk(get.into_obj(), lam_2_pap().into_obj())
    });
    static INST_MONAD_CACHE: LeanLazy<Obj> = LeanLazy::new(|| {
        let (beq, hash) = (beq_pap().into_obj(), hash_pap().into_obj());
        let find = cache_lam_0_pap(beq.clone(), hash.clone());
        let cache = cache_lam_1_pap(beq, hash);
        use lean_types::lean::util::monad_cache::{MonadCache, MonadCacheApi};
        MonadCache::<Obj, Obj, Obj>::mk(find.into_obj(), cache.into_obj()).into_obj()
    });

    /// `LevelMVarToParam.instMonadMCtxM`.
    #[lean_obj::lean_export(
        "Lean.MetavarContext.LevelMVarToParam.instMonadMCtxM",
        module = "Lean.MetavarContext"
    )]
    pub fn inst_monad_mctx_m() -> MonadMCtx<Obj> {
        INST_MONAD_MCTX.get().clone()
    }
    /// `LevelMVarToParam.instMonadCacheExprStructEqExprM`.
    #[lean_obj::lean_export(
        "Lean.MetavarContext.LevelMVarToParam.instMonadCacheExprStructEqExprM",
        module = "Lean.MetavarContext"
    )]
    pub fn inst_monad_cache_m() -> Obj {
        INST_MONAD_CACHE.get().clone()
    }

    /// `{ s with mctx/cache := v }` on `LevelMVarToParam.State`, in place when unshared.
    fn set_field(st: Obj, i: usize, f: impl FnOnce(Obj) -> Obj) -> Obj {
        let mut st = st;
        {
            let mut c = st.make_mut().expect("LevelMVarToParam.State");
            let v = c.take(i);
            c.set(i, f(v));
        }
        st
    }
    fn pair(a: Obj, b: Obj) -> Obj {
        lean_types::Prod::<Obj, Obj>::new(a, b).into_obj()
    }

    /// The exported lambdas.
    pub mod lambdas {
        use super::*;

        /// `get`: `fun _ s => (s, s)`.
        #[lean_obj::lean_export(
            "Lean.MetavarContext.LevelMVarToParam.instMonadMCtxM._lam_0",
            boxed
        )]
        pub fn lmp_lam_0(_ctx: &Obj, s: Obj) -> Obj {
            pair(s.clone(), s)
        }
        /// `fun s _ st => (s.mctx, st)`.
        #[lean_obj::lean_export(
            "Lean.MetavarContext.LevelMVarToParam.instMonadMCtxM._lam_1",
            boxed
        )]
        pub fn lmp_lam_1(s: &Obj, _ctx: &Obj, st: Obj) -> Obj {
            let mctx = s.ctor().expect("LevelMVarToParam.State").field(0).clone();
            pair(mctx, st)
        }
        /// `modifyMCtx f`: `((), { st with mctx := f st.mctx })`.
        #[lean_obj::lean_export(
            "Lean.MetavarContext.LevelMVarToParam.instMonadMCtxM._lam_2",
            boxed
        )]
        pub fn lmp_lam_2(f: Obj, _ctx: &Obj, st: Obj) -> Obj {
            let st = set_field(st, 0, |m| Closure::cast_ref(&f).apply1(m));
            pair(Obj::boxed(0), st)
        }
        /// `findCached? key`: `(st.cache.get? key, st)`.
        #[lean_obj::lean_export(
            "Lean.MetavarContext.LevelMVarToParam.instMonadCacheExprStructEqExprM._lam_0",
            boxed
        )]
        pub fn lmp_cache_lam_0(beq: Obj, hash: Obj, key: Obj, _ctx: &Obj, st: Obj) -> Obj {
            let cache = st.ctor().expect("LevelMVarToParam.State").field(3).clone();
            pair(hash_map_get_q(beq, hash, &cache, key), st)
        }
        /// `cache key val`: `((), { st with cache := st.cache.insert key val })`.
        #[lean_obj::lean_export(
            "Lean.MetavarContext.LevelMVarToParam.instMonadCacheExprStructEqExprM._lam_1",
            boxed
        )]
        pub fn lmp_cache_lam_1(
            beq: Obj,
            hash: Obj,
            key: Obj,
            val: Obj,
            _ctx: &Obj,
            st: Obj,
        ) -> Obj {
            let st = set_field(st, 3, |c| hash_map_insert(beq, hash, c, key, val));
            pair(Obj::boxed(0), st)
        }
    }
}

/// `MkBinding.instMonadMCtxM` and `MkBinding.instMonadHashMapCacheAdapterExprStructEqExprM`
/// (Lean/MetavarContext.lean, `M := ReaderT Context (EStateM Exception State)`): closed terms built
/// as the compiled code builds them, over `EStateM`'s monad (spec 002 FR16).
pub mod mk_binding_insts {
    use super::*;
    use lean_obj::LeanLazy;
    use lean_types::init::prelude::{
        Applicative, ApplicativeApi, Functor, FunctorApi, Monad, MonadApi,
    };
    use lean_types::lean::metavar_context::{MonadMCtx, MonadMCtxApi};

    lean_obj::import! {
        pap fn estate_map(a: Obj, b: Obj) -> Closure = "l_EStateM_map" / 7;
        pap fn estate_pure(a: Obj, b: Obj) -> Closure = "l_EStateM_pure" / 5;
        pap fn estate_seq_right(a: Obj, b: Obj) -> Closure = "l_EStateM_seqRight" / 7;
    }

    lean_obj::import! {
        pap fn estate_lam_0() -> Closure = "l_EStateM_instMonad___redArg___lam__0" / 5;
        pap fn estate_lam_1() -> Closure = "l_EStateM_instMonad___redArg___lam__1" / 5;
        pap fn estate_lam_2() -> Closure = "l_EStateM_instMonad___redArg___lam__2" / 5;
    }

    lean_obj::import! {
        pap fn estate_bind(a: Obj, b: Obj) -> Closure = "l_EStateM_bind" / 7;
        pap fn reader_t_bind(a: Obj, b: Obj, inst: Obj, c: Obj, d: Obj, x: Obj, f: Obj) -> Closure = "l_ReaderT_bind___boxed" / 8;
        pap fn lam_0_pap() -> Closure = "l_Lean_MetavarContext_MkBinding_instMonadMCtxM___lam__0___boxed" / 2;
        pap fn lam_1_pap() -> Closure = "l_Lean_MetavarContext_MkBinding_instMonadMCtxM___lam__1___boxed" / 3;
        pap fn lam_2_pap() -> Closure = "l_Lean_MetavarContext_MkBinding_instMonadMCtxM___lam__2___boxed" / 3;
        pap fn cache_lam_0_pap() -> Closure = "l_Lean_MetavarContext_MkBinding_instMonadHashMapCacheAdapterExprStructEqExprM___lam__0___boxed" / 3;
        pap fn cache_lam_1_pap() -> Closure = "l_Lean_MetavarContext_MkBinding_instMonadHashMapCacheAdapterExprStructEqExprM___lam__1___boxed" / 3;
    }

    /// `_closed_12`: `EStateM ε σ`'s monad (`EStateM.instMonad`, its fields as paps).
    static ESTATE_MONAD: LeanLazy<Monad<Obj>> = LeanLazy::new(|| {
        let e = || Obj::boxed(0);
        let functor =
            Functor::<Obj>::mk(estate_map(e(), e()).into_obj(), estate_lam_0().into_obj());
        let app = Applicative::<Obj>::mk(
            functor,
            Value::from_obj(estate_pure(e(), e()).into_obj()),
            Value::from_obj(estate_lam_1().into_obj()),
            Value::from_obj(estate_lam_2().into_obj()),
            Value::from_obj(estate_seq_right(e(), e()).into_obj()),
        );
        Monad::<Obj>::mk(app, Value::from_obj(estate_bind(e(), e()).into_obj()))
    });
    /// `_closed_0`: `get` (`fun _ s => .ok s s`).
    static GET: LeanLazy<Obj> = LeanLazy::new(|| lam_0_pap().into_obj());
    static INST_MONAD_MCTX: LeanLazy<MonadMCtx<Obj>> = LeanLazy::new(|| {
        let e = || Obj::boxed(0);
        let get = reader_t_bind(
            e(),
            e(),
            ESTATE_MONAD.get().clone().into_obj(),
            e(),
            e(),
            GET.get().clone(),
            lam_1_pap().into_obj(),
        );
        MonadMCtx::<Obj>::mk(get.into_obj(), lam_2_pap().into_obj())
    });
    static INST_CACHE_ADAPTER: LeanLazy<Obj> = LeanLazy::new(|| {
        use lean_obj::Obj as O;
        let e = || O::boxed(0);
        let get_cache = reader_t_bind(
            e(),
            e(),
            ESTATE_MONAD.get().clone().into_obj(),
            e(),
            e(),
            GET.get().clone(),
            cache_lam_1_pap().into_obj(),
        );
        let modify_cache = cache_lam_0_pap();
        lean_types::Prod::<Obj, Obj>::new(get_cache.into_obj(), modify_cache.into_obj()).into_obj()
    });

    /// `MkBinding.instMonadMCtxM`.
    #[lean_obj::lean_export(
        "Lean.MetavarContext.MkBinding.instMonadMCtxM",
        module = "Lean.MetavarContext"
    )]
    pub fn inst_monad_mctx_m() -> MonadMCtx<Obj> {
        INST_MONAD_MCTX.get().clone()
    }
    /// `MkBinding.instMonadHashMapCacheAdapterExprStructEqExprM` (`MonadHashMapCacheAdapter.mk
    /// getCache modifyCache`, a two-field constructor like `Prod.mk`).
    #[lean_obj::lean_export(
        "Lean.MetavarContext.MkBinding.instMonadHashMapCacheAdapterExprStructEqExprM",
        module = "Lean.MetavarContext"
    )]
    pub fn inst_cache_adapter_m() -> Obj {
        INST_CACHE_ADAPTER.get().clone()
    }

    /// `{ s with field i := f s.field_i }` on `MkBinding.State`, in place when unshared.
    fn set_field(st: Obj, i: usize, f: impl FnOnce(Obj) -> Obj) -> Obj {
        let mut st = st;
        {
            let mut c = st.make_mut().expect("MkBinding.State");
            let v = c.take(i);
            c.set(i, f(v));
        }
        st
    }
    /// `EStateM.Result.ok a s`.
    fn ok(a: Obj, s: Obj) -> Obj {
        lean_types::Prod::<Obj, Obj>::new(a, s).into_obj()
    }

    /// The exported lambdas.
    pub mod lambdas {
        use super::*;

        /// `get`: `fun _ s => .ok s s`.
        #[lean_obj::lean_export("Lean.MetavarContext.MkBinding.instMonadMCtxM._lam_0", boxed)]
        pub fn mkb_lam_0(_ctx: &Obj, s: Obj) -> Obj {
            ok(s.clone(), s)
        }
        /// `fun s _ st => .ok s.mctx st`.
        #[lean_obj::lean_export("Lean.MetavarContext.MkBinding.instMonadMCtxM._lam_1", boxed)]
        pub fn mkb_lam_1(s: &Obj, _ctx: &Obj, st: Obj) -> Obj {
            ok(s.ctor().expect("MkBinding.State").field(0).clone(), st)
        }
        /// `modifyMCtx f`: `.ok () { st with mctx := f st.mctx }`.
        #[lean_obj::lean_export("Lean.MetavarContext.MkBinding.instMonadMCtxM._lam_2", boxed)]
        pub fn mkb_lam_2(f: Obj, _ctx: &Obj, st: Obj) -> Obj {
            let st = set_field(st, 0, |m| Closure::cast_ref(&f).apply1(m));
            ok(Obj::boxed(0), st)
        }
        /// `modifyCache f`: `.ok () { st with cache := f st.cache }`.
        #[lean_obj::lean_export(
            "Lean.MetavarContext.MkBinding.instMonadHashMapCacheAdapterExprStructEqExprM._lam_0",
            boxed
        )]
        pub fn mkb_cache_lam_0(f: Obj, _ctx: &Obj, st: Obj) -> Obj {
            let st = set_field(st, 3, |c| Closure::cast_ref(&f).apply1(c));
            ok(Obj::boxed(0), st)
        }
        /// `getCache`: `fun s _ st => .ok s.cache st`.
        #[lean_obj::lean_export(
            "Lean.MetavarContext.MkBinding.instMonadHashMapCacheAdapterExprStructEqExprM._lam_1",
            boxed
        )]
        pub fn mkb_cache_lam_1(s: &Obj, _ctx: &Obj, st: Obj) -> Obj {
            ok(s.ctor().expect("MkBinding.State").field(3).clone(), st)
        }
    }
}

/// `MkBinding.instToStringException` (Lean/MetavarContext.lean): `⟨fun (.revertFailure _ lctx
/// toRevert decl) => "failed to revert …"⟩`, a closure of the compiled lambda over `ToString
/// String`, as the compiled code builds it (spec 002 FR16).
pub mod mk_binding_exception {
    use super::*;
    use lean_obj::{LString, LeanLazy};
    use lean_types::lean::local_context::LocalContext;

    lean_obj::import! {
        pap fn lam_1_pap(inst: Obj) -> Closure = "l_Lean_MetavarContext_MkBinding_instToStringException___lam__1" / 2;
        pap fn to_string_string_pap() -> Closure = "l_instToStringString___lam__0___boxed" / 1;
    }

    static INST: LeanLazy<Obj> =
        LeanLazy::new(|| lam_1_pap(to_string_string_pap().into_obj()).into_obj());

    /// `MkBinding.instToStringException`.
    #[lean_obj::lean_export(
        "Lean.MetavarContext.MkBinding.instToStringException",
        module = "Lean.MetavarContext"
    )]
    pub fn inst_to_string_exception() -> Obj {
        INST.get().clone()
    }

    fn quoted_user_name(lctx: &LocalContext, x: &Expr) -> String {
        let d = crate::data::vocab::local_context::get_fvar_bang(lctx.clone(), x);
        let n = slean_init::core_data::init::data::to_string::name::name_to_string(
            crate::data::vocab::local_context::user_name(&d),
            true,
        );
        format!("'{}'", n.as_str())
    }

    /// The exported lambdas.
    pub mod lambdas {
        use super::*;

        /// `fun x => "'" ++ toString (lctx.getFVar! x).userName ++ "'"`.
        #[lean_obj::lean_export(
            "Lean.MetavarContext.MkBinding.instToStringException._lam_0",
            boxed
        )]
        pub fn mkb_ex_lam_0(lctx: &Obj, x: &Obj) -> Obj {
            let lctx = lctx.clone();
            LString::new(&quoted_user_name(
                &LocalContext::from_obj(lctx),
                Expr::cast_ref(x),
            ))
            .into_obj()
        }
        /// The message: the reverted variables (`toString` of the array), then the declaration.
        #[lean_obj::lean_export("Lean.MetavarContext.MkBinding.instToStringException._lam_1")]
        pub fn mkb_ex_lam_1(_inst: Obj, ex: Obj) -> Obj {
            let c = ex.ctor().expect("MkBinding.Exception");
            let lctx = LocalContext::cast_ref(c.field(1));
            let to_revert = lean_obj::LArray::<Expr>::cast_ref(c.field(2));
            let decl = LString::cast_ref(c.field(3)).as_str().to_string();
            let names: Vec<String> = to_revert
                .iter()
                .map(|x| quoted_user_name(lctx, x))
                .collect();
            LString::new(&format!(
                "failed to revert #[{}], '{decl}' depends on them, and it is an auxiliary declaration created by the elaborator (possible solution: use tactic 'clear' to remove '{decl}' from local context)",
                names.join(", ")
            ))
            .into_obj()
        }
    }
}

/// `MetavarContext.isWellFormed lctx e` (over the caller's `Monad`/`MonadMCtx`), as the compiled
/// code builds it: the `<||>`/`<&&>` chains closures of its lambdas (exported from here).
pub mod is_well_formed {
    use super::*;
    use lean_obj::LeanLazy;
    use lean_types::init::prelude::{ApplicativeApi, BindApi, Monad, MonadApi, PureApi};
    use lean_types::lean::local_context::LocalContext;
    use lean_types::lean::metavar_context::{MonadMCtx, MonadMCtxApi};

    lean_obj::import! {
        pap fn lam_0_pap(pure: Obj, f: Obj, monad: Obj, mctx: Obj, lctx: Obj) -> Closure = "l_Lean_MetavarContext_isWellFormed___redArg___lam__0___boxed" / 6;
        pap fn lam_1_pap(mvar_id: Obj, lctx: Obj, pure: Obj, monad: Obj, mctx: Obj, bind: Obj) -> Closure = "l_Lean_MetavarContext_isWellFormed___redArg___lam__1___boxed" / 7;
        pap fn lam_2_pap(pure: Obj, monad: Obj, mctx: Obj, lctx: Obj, a: Obj) -> Closure = "l_Lean_MetavarContext_isWellFormed___redArg___lam__2___boxed" / 6;
        pap fn lam_3_pap(monad: Obj, mctx: Obj, lctx: Obj, f: Obj, bind: Obj, k: Obj, pure: Obj) -> Closure = "l_Lean_MetavarContext_isWellFormed___redArg___lam__3___boxed" / 8;
        pap fn lam_4_pap(pure: Obj, monad: Obj, mctx: Obj, lctx: Obj, b: Obj) -> Closure = "l_Lean_MetavarContext_isWellFormed___redArg___lam__4___boxed" / 6;
        pap fn lam_5_pap(monad: Obj, mctx: Obj, lctx: Obj, d: Obj, bind: Obj, k: Obj, pure: Obj) -> Closure = "l_Lean_MetavarContext_isWellFormed___redArg___lam__5___boxed" / 8;
        pap fn lam_6_pap(monad: Obj, mctx: Obj, lctx: Obj, t: Obj, bind: Obj, k: Obj, pure: Obj) -> Closure = "l_Lean_MetavarContext_isWellFormed___redArg___lam__6___boxed" / 8;
        pap fn lam_9_pap(pure: Obj, monad: Obj, mctx: Obj, lctx: Obj, v: Obj, bind: Obj, k: Obj) -> Closure = "l_Lean_MetavarContext_isWellFormed___redArg___lam__9___boxed" / 8;
    }

    /// `MkBinding.getInScope._closed_0`: `isSubPrefixOf`'s default `exceptFVars := #[]`.
    static NO_EXCEPT: LeanLazy<LArray<Expr>> = LeanLazy::new(LArray::new);

    fn pure_bool(pure: &Obj, b: bool) -> Obj {
        Closure::cast_ref(pure).apply2(Obj::boxed(0), Obj::boxed(b as usize))
    }
    fn bind(b: &Obj, x: Obj, k: Obj) -> Obj {
        Closure::cast_ref(b).apply4(Obj::boxed(0), Obj::boxed(0), x, k)
    }
    fn trivially(e: &Expr) -> bool {
        !crate::data::vocab::expr::has_expr_mvar(e) && !crate::data::vocab::expr::has_fvar(e)
    }

    /// `isWellFormed lctx e` on the metavariable context itself (its `getMCtx` and
    /// `getExprMVarAssignment?` only read it): every free variable of `e` declared in `lctx`, every
    /// metavariable's local context a subprefix of `lctx` or the metavariable assigned to a
    /// well-formed value. A subterm without metavariables and free variables is well-formed.
    pub fn is_well_formed_in(mctx: &MetavarContext, lctx: &LocalContext, e: &Expr) -> bool {
        let go = |e: &Expr| is_well_formed_in(mctx, lctx, e);
        match e.view() {
            ExprView::Mdata { expr, .. } => go(expr),
            ExprView::Proj { r#struct, .. } => go(r#struct),
            ExprView::App { r#fn, arg } => trivially(e) || (go(r#fn) && go(arg)),
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => trivially(e) || (go(binder_type) && go(body)),
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => trivially(e) || (go(r#type) && go(value) && go(body)),
            ExprView::Mvar { mvar_id } => {
                let decl =
                    crate::data::vocab::metavar_context::mctx_get_decl(mctx, mvar_id.clone());
                crate::data::vocab::local_context::odb_entries::is_sub_prefix_of(
                    decl.lctx(),
                    lctx,
                    NO_EXCEPT.get(),
                ) || crate::data::vocab::metavar_context::get_expr_assignment_core_q(mctx, mvar_id)
                    .get()
                    .is_some_and(go)
            }
            ExprView::Fvar { fvar_id } => {
                crate::data::vocab::local_context::contains(lctx, fvar_id)
            }
            _ => true,
        }
    }

    /// `isWellFormed lctx e` (`_redArg`).
    fn go(monad: &Obj, mctx: &Obj, lctx: &Obj, e: Expr) -> Obj {
        let m = Monad::<Obj>::cast_ref(monad);
        let pure = m.to_applicative().to_pure().pure().clone();
        let b = m.to_bind().bind().clone();
        let (mo, mc, lc) = (monad.clone(), mctx.clone(), lctx.clone());
        match e.view() {
            ExprView::Fvar { fvar_id } => pure_bool(
                &pure,
                crate::data::vocab::local_context::contains(LocalContext::cast_ref(lctx), fvar_id),
            ),
            ExprView::Mvar { mvar_id } => {
                let get = MonadMCtx::<Obj>::cast_ref(mctx).get_m_ctx().clone();
                let k = lam_1_pap(mvar_id.clone().into_obj(), lc, pure, mo, mc, b.clone());
                bind(&b, get, k.into_obj())
            }
            ExprView::App { r#fn, arg } => {
                let ka = lam_2_pap(
                    pure.clone(),
                    mo.clone(),
                    mc.clone(),
                    lc.clone(),
                    arg.clone().into_obj(),
                );
                let k = lam_3_pap(
                    mo,
                    mc,
                    lc,
                    r#fn.clone().into_obj(),
                    b.clone(),
                    ka.into_obj(),
                    pure.clone(),
                );
                bind(&b, pure_bool(&pure, trivially(&e)), k.into_obj())
            }
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => {
                let kb = lam_4_pap(
                    pure.clone(),
                    mo.clone(),
                    mc.clone(),
                    lc.clone(),
                    body.clone().into_obj(),
                );
                let k = lam_5_pap(
                    mo,
                    mc,
                    lc,
                    binder_type.clone().into_obj(),
                    b.clone(),
                    kb.into_obj(),
                    pure.clone(),
                );
                bind(&b, pure_bool(&pure, trivially(&e)), k.into_obj())
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                let kb = lam_4_pap(
                    pure.clone(),
                    mo.clone(),
                    mc.clone(),
                    lc.clone(),
                    body.clone().into_obj(),
                );
                let kv = lam_9_pap(
                    pure.clone(),
                    mo.clone(),
                    mc.clone(),
                    lc.clone(),
                    value.clone().into_obj(),
                    b.clone(),
                    kb.into_obj(),
                );
                let k = lam_6_pap(
                    mo,
                    mc,
                    lc,
                    r#type.clone().into_obj(),
                    b.clone(),
                    kv.into_obj(),
                    pure.clone(),
                );
                bind(&b, pure_bool(&pure, trivially(&e)), k.into_obj())
            }
            ExprView::Mdata { expr, .. } => go(monad, mctx, lctx, expr.clone()),
            ExprView::Proj { r#struct, .. } => go(monad, mctx, lctx, r#struct.clone()),
            _ => pure_bool(&pure, true),
        }
    }

    /// `isWellFormed lctx e`.
    #[lean_obj::lean_export("Lean.MetavarContext.isWellFormed", erased = [0], red_arg(x1, x2, x3, x4))]
    pub fn is_well_formed(
        inst_monad: Monad<Obj>,
        inst_mctx: MonadMCtx<Obj>,
        lctx: LocalContext,
        e: Expr,
    ) -> Obj {
        go(inst_monad.as_obj(), inst_mctx.as_obj(), lctx.as_obj(), e)
    }

    /// The exported lambdas.
    pub mod lambdas {
        use super::*;

        /// The assignment's well-formedness, or `false` for an unassigned metavariable.
        #[lean_obj::lean_export("Lean.MetavarContext.isWellFormed._redArg._lam_0", boxed)]
        pub fn iwf_lam_0(pure: Obj, f: u8, monad: Obj, mctx: Obj, lctx: Obj, v: Obj) -> Obj {
            match lean_types::Option::<Expr>::cast_ref(&v).get() {
                None => pure_bool(&pure, f != 0),
                Some(v) => go(&monad, &mctx, &lctx, v.clone()),
            }
        }
        /// After `getMCtx`: a local context in scope, else the assignment.
        #[lean_obj::lean_export("Lean.MetavarContext.isWellFormed._redArg._lam_1", boxed)]
        pub fn iwf_lam_1(
            mvar_id: Obj,
            lctx: Obj,
            pure: Obj,
            monad: Obj,
            mctx: Obj,
            bind_: Obj,
            mc: &Obj,
        ) -> Obj {
            let decl = crate::data::vocab::metavar_context::mctx_get_decl(
                lean_types::lean::metavar_context::MetavarContext::cast_ref(mc),
                MVarId::from_obj(mvar_id.clone()),
            );
            let in_scope = crate::data::vocab::local_context::odb_entries::is_sub_prefix_of(
                decl.lctx(),
                LocalContext::cast_ref(&lctx),
                NO_EXCEPT.get(),
            );
            if in_scope {
                return pure_bool(&pure, true);
            }
            let k = lam_0_pap(pure, Obj::boxed(0), monad.clone(), mctx.clone(), lctx);
            let x = crate::data::vocab::metavar_context::get_expr_mvar_assignment_q(
                Monad::from_obj(monad),
                MonadMCtx::from_obj(mctx),
                MVarId::from_obj(mvar_id),
            );
            bind(&bind_, x, k.into_obj())
        }
        /// `<&&>`'s second operand: `false`, or the next part.
        #[lean_obj::lean_export("Lean.MetavarContext.isWellFormed._redArg._lam_2", boxed)]
        pub fn iwf_lam_2(pure: Obj, monad: Obj, mctx: Obj, lctx: Obj, a: Obj, b: u8) -> Obj {
            if b == 0 {
                pure_bool(&pure, false)
            } else {
                go(&monad, &mctx, &lctx, Expr::from_obj(a))
            }
        }
        /// `<||>`'s second operand: the first part, then `k`.
        #[allow(clippy::too_many_arguments)]
        #[lean_obj::lean_export("Lean.MetavarContext.isWellFormed._redArg._lam_3", boxed)]
        pub fn iwf_lam_3(
            monad: Obj,
            mctx: Obj,
            lctx: Obj,
            f: Obj,
            bind_: Obj,
            k: Obj,
            pure: Obj,
            b: u8,
        ) -> Obj {
            if b == 0 {
                let x = go(&monad, &mctx, &lctx, Expr::from_obj(f));
                bind(&bind_, x, k)
            } else {
                pure_bool(&pure, true)
            }
        }
        #[lean_obj::lean_export("Lean.MetavarContext.isWellFormed._redArg._lam_4", boxed)]
        pub fn iwf_lam_4(pure: Obj, monad: Obj, mctx: Obj, lctx: Obj, b_: Obj, b: u8) -> Obj {
            iwf_lam_2(pure, monad, mctx, lctx, b_, b)
        }
        #[allow(clippy::too_many_arguments)]
        #[lean_obj::lean_export("Lean.MetavarContext.isWellFormed._redArg._lam_5", boxed)]
        pub fn iwf_lam_5(
            monad: Obj,
            mctx: Obj,
            lctx: Obj,
            d: Obj,
            bind_: Obj,
            k: Obj,
            pure: Obj,
            b: u8,
        ) -> Obj {
            iwf_lam_3(monad, mctx, lctx, d, bind_, k, pure, b)
        }
        #[allow(clippy::too_many_arguments)]
        #[lean_obj::lean_export("Lean.MetavarContext.isWellFormed._redArg._lam_6", boxed)]
        pub fn iwf_lam_6(
            monad: Obj,
            mctx: Obj,
            lctx: Obj,
            t: Obj,
            bind_: Obj,
            k: Obj,
            pure: Obj,
            b: u8,
        ) -> Obj {
            iwf_lam_3(monad, mctx, lctx, t, bind_, k, pure, b)
        }
        /// `<&&>` in the middle of `letE`'s chain: `false`, or the value then `k`.
        #[allow(clippy::too_many_arguments)]
        #[lean_obj::lean_export("Lean.MetavarContext.isWellFormed._redArg._lam_9", boxed)]
        pub fn iwf_lam_9(
            pure: Obj,
            monad: Obj,
            mctx: Obj,
            lctx: Obj,
            v: Obj,
            bind_: Obj,
            k: Obj,
            b: u8,
        ) -> Obj {
            if b == 0 {
                pure_bool(&pure, false)
            } else {
                let x = go(&monad, &mctx, &lctx, Expr::from_obj(v));
                bind(&bind_, x, k)
            }
        }
    }
}

/// The `PersistentHashMap` specializations of `Lean.MetavarContext` that compiled code outside
/// Lean core calls by symbol (the oracle's no-Rust-code list, Dec 12). Each is its generic
/// operation on the map it specializes: `userNames` (`Name` keys, `Name.hash`, 1723 for the
/// anonymous name) or `eAssignment` (a fold, no hashing). Ported by elaborator core.
pub mod specs {
    use super::*;

    /// `PersistentHashMap.find?._at_.Lean.MetavarContext.findUserName?.spec_0._redArg m n` (both
    /// borrowed).
    #[lean_obj::lean_export(
        "Lean.PersistentHashMap.find?._at_.Lean.MetavarContext.findUserName?.spec_0._redArg",
        boxed
    )]
    pub fn find_q_user_name_red_arg(m: &Obj, n: &Obj) -> Obj {
        LOption::from_option(UserNames::cast_ref(m).find(Name::cast_ref(n)).cloned()).into_obj()
    }

    /// `PersistentHashMap.insert._at_.Lean.MetavarContext.addExprMVarDecl.spec_0._redArg m n mvarId`:
    /// the `userNames` insert (`Name ↦ MVarId`, keyed by `Name.hash`; the declarations' insert is
    /// `assignExp`'s specialization, keyed by `MVarId`'s derived hash, `mixHash 0 (hash name)`).
    #[lean_obj::lean_export(
        "Lean.PersistentHashMap.insert._at_.Lean.MetavarContext.addExprMVarDecl.spec_0._redArg"
    )]
    pub fn insert_add_expr_mvar_decl_red_arg(m: Obj, k: Obj, v: Obj) -> Obj {
        UserNames::from_obj(m)
            .insert(Name::from_obj(k), MVarId::from_obj(v))
            .into_obj()
    }

    /// `PersistentHashMap.foldlMAux._at_.…getExprAssignmentDomain.spec_0.spec_0.spec_1._redArg f
    /// n acc` (`Id`; the node borrowed): `f acc k v` over the entries in slot order, children
    /// recursively, collision pairs in order (`foldlMAux`'s and `foldlMAux.traverse`'s order).
    #[lean_obj::lean_export(
        "Lean.PersistentHashMap.foldlMAux._at_.Lean.PersistentHashMap.foldlM._at_.Lean.PersistentHashMap.foldl._at_.Lean.MetavarContext.getExprAssignmentDomain.spec_0.spec_0.spec_1._redArg",
        boxed
    )]
    pub fn fold_aux_expr_assignment_red_arg(f: Obj, n: &Obj, acc: Obj) -> Obj {
        let f = Closure::cast_ref(&f);
        slean_rt::containers::phash_map::raw::foldl(n, acc, |a, k, v| {
            f.apply(vec![a, k.clone(), v.clone()])
        })
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, nat, obj};
    lean_obj::import! {
        fn f_l_lean_persistenthashmap_mkemptyentriesarray_redarg() -> lean_obj::Obj = "l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg";
        pap fn p_l_lean_instbeqlocalinstance_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instBEqLocalInstance___lam__0___boxed" / 2;
        pap fn p_l_lean_insthashablelocalinstance_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instHashableLocalInstance___lam__0___boxed" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instBEqLocalInstance", module = "Lean.MetavarContext")] pub c_l_lean_instbeqlocalinstance "Lean.instBEqLocalInstance" = { obj(p_l_lean_instbeqlocalinstance_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instHashableLocalInstance", module = "Lean.MetavarContext")] pub c_l_lean_insthashablelocalinstance "Lean.instHashableLocalInstance" = { obj(p_l_lean_insthashablelocalinstance_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instInhabitedMetavarContext", module = "Lean.MetavarContext")] pub c_l_lean_instinhabitedmetavarcontext "Lean.instInhabitedMetavarContext" = {
        let v743_x_1 = f_l_lean_persistenthashmap_mkemptyentriesarray_redarg();
        let v744_x_2 = ctor(0, [v743_x_1.clone()], 0).finish();
        let v744_x_3 = nat(0);
        ctor(0, [v744_x_3.clone(), v744_x_3.clone(), v744_x_3.clone(), v744_x_3.clone(), v744_x_2.clone(), v744_x_2.clone(), v744_x_2.clone(), v744_x_2.clone(), v744_x_2.clone(), v744_x_2.clone(), v744_x_2.clone()], 0).finish()
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "metavar_context/derived.rs"]
pub mod derived;
