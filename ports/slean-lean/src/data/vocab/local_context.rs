//! Lean/LocalContext.lean: local declarations and the local context (a persistent hash map
//! from free variables to declarations, the declarations in order in a persistent array, and
//! the auxiliary declarations' full names), the accessors and updates that need no monad.

use crate::data::data::persistent_array as parr;
use crate::data::monad::Dict;
use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};
use lean_types::expr_data::ExprDataApi;
use lean_types::init::prelude::Name;
use lean_types::init::prelude::{Inhabited, InhabitedApi};
use lean_types::lean::data::persistent_array::{PersistentArray, PersistentArrayApi};
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::{BinderInfo, Expr, FVarId};
use lean_types::lean::local_context::{
    LocalContext, LocalContextApi, LocalDecl, LocalDeclApi, LocalDeclKind, LocalDeclView,
};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::prelude::*;
use slean_base::hash::table::FxHashSet;
use slean_rt::containers::name::quick_cmp;
use slean_rt::containers::{PersistentHashMapExt, TreeMapExt};

type LOption<T> = lean_types::Option<T>;
type Map = PersistentHashMap<FVarId, LocalDecl>;
type Decls = PersistentArray<LOption<LocalDecl>>;
type PArr = PersistentArray<Obj>;
type AuxNames = TreeMap<Name, Name>;

fn nat(n: u64) -> Nat {
    Nat::from_u64(n)
}

/// `LocalDeclKind.ofBinderName n`: names starting with `__` are implementation details.
#[lean_obj::lean_export("Lean.LocalDeclKind.ofBinderName", boxed, ret_repr = u8)]
pub fn kind_of_binder_name(n: &Name) -> LocalDeclKind {
    if crate::data::data::name::is_implementation_detail(n) {
        LocalDeclKind::ImplDetail
    } else {
        LocalDeclKind::Default
    }
}
/// `mkLocalDeclEx` (`lean_mk_local_decl`).
#[lean_obj::lean_export("Lean.mkLocalDeclEx", symbol = "lean_mk_local_decl", boxed, repr(x4 = u8))]
pub fn mk_local_decl_ex(
    index: Nat,
    fvar_id: FVarId,
    user_name: Name,
    ty: Expr,
    bi: BinderInfo,
) -> LocalDecl {
    LocalDecl::cdecl(index, fvar_id, user_name, ty, bi, LocalDeclKind::Default)
}
/// `mkLetDeclEx` (`lean_mk_let_decl`).
#[lean_obj::lean_export("Lean.mkLetDeclEx", symbol = "lean_mk_let_decl")]
pub fn mk_let_decl_ex(
    index: Nat,
    fvar_id: FVarId,
    user_name: Name,
    ty: Expr,
    val: Expr,
) -> LocalDecl {
    LocalDecl::ldecl(
        index,
        fvar_id,
        user_name,
        ty,
        val,
        false,
        LocalDeclKind::Default,
    )
}
/// `LocalDecl.binderInfoEx d` (`lean_local_decl_binder_info`).
#[lean_obj::lean_export("Lean.LocalDecl.binderInfoEx", symbol = "lean_local_decl_binder_info", boxed, ret_repr = u8)]
pub fn binder_info_ex(d: LocalDecl) -> BinderInfo {
    binder_info(&d)
}
/// `LocalDecl.isLet d allowNondep`.
#[lean_obj::lean_export("Lean.LocalDecl.isLet", boxed)]
pub fn is_let(d: &LocalDecl, allow_nondep: bool) -> bool {
    match d.view() {
        LocalDeclView::Ldecl { nondep, .. } => !nondep || allow_nondep,
        _ => false,
    }
}
/// `LocalDecl.index d`.
#[lean_obj::lean_export("Lean.LocalDecl.index", boxed)]
pub fn index(d: &LocalDecl) -> Nat {
    match d.view() {
        LocalDeclView::Cdecl { index, .. } | LocalDeclView::Ldecl { index, .. } => index.clone(),
        _ => unreachable!(),
    }
}
/// The parts of a declaration, rebuilt with changes.
struct Parts {
    index: Nat,
    fvar_id: FVarId,
    user_name: Name,
    ty: Expr,
    /// `None`: a `cdecl` with its binder info; `Some`: an `ldecl`'s value and `nondep`.
    bi: BinderInfo,
    value: Option<(Expr, bool)>,
    kind: LocalDeclKind,
}
fn parts(d: &LocalDecl) -> Parts {
    match d.view() {
        LocalDeclView::Cdecl {
            index,
            fvar_id,
            user_name,
            r#type,
            bi,
            kind,
        } => Parts {
            index: index.clone(),
            fvar_id: fvar_id.clone(),
            user_name: user_name.clone(),
            ty: r#type.clone(),
            bi,
            value: None,
            kind,
        },
        LocalDeclView::Ldecl {
            index,
            fvar_id,
            user_name,
            r#type,
            value,
            nondep,
            kind,
        } => Parts {
            index: index.clone(),
            fvar_id: fvar_id.clone(),
            user_name: user_name.clone(),
            ty: r#type.clone(),
            bi: BinderInfo::Default,
            value: Some((value.clone(), nondep)),
            kind,
        },
        _ => unreachable!(),
    }
}
fn build(p: Parts) -> LocalDecl {
    match p.value {
        None => LocalDecl::cdecl(p.index, p.fvar_id, p.user_name, p.ty, p.bi, p.kind),
        Some((v, nd)) => LocalDecl::ldecl(p.index, p.fvar_id, p.user_name, p.ty, v, nd, p.kind),
    }
}
/// `LocalDecl.setIndex d idx`.
#[lean_obj::lean_export("Lean.LocalDecl.setIndex")]
pub fn set_index(d: LocalDecl, idx: Nat) -> LocalDecl {
    build(Parts {
        index: idx,
        ..parts(&d)
    })
}
/// `LocalDecl.fvarId d`.
#[lean_obj::lean_export("Lean.LocalDecl.fvarId", boxed)]
pub fn fvar_id(d: &LocalDecl) -> FVarId {
    fvar_id_ref(d).clone()
}
fn fvar_id_ref(d: &LocalDecl) -> &FVarId {
    match d.view() {
        LocalDeclView::Cdecl { fvar_id, .. } | LocalDeclView::Ldecl { fvar_id, .. } => fvar_id,
        _ => unreachable!(),
    }
}
fn user_name_ref(d: &LocalDecl) -> &Name {
    match d.view() {
        LocalDeclView::Cdecl { user_name, .. } | LocalDeclView::Ldecl { user_name, .. } => {
            user_name
        }
        _ => unreachable!(),
    }
}
/// `LocalDecl.userName d`.
#[lean_obj::lean_export("Lean.LocalDecl.userName", boxed)]
pub fn user_name(d: &LocalDecl) -> Name {
    user_name_ref(d).clone()
}
/// `LocalDecl.type d`.
#[lean_obj::lean_export("Lean.LocalDecl.type", boxed)]
pub fn ty(d: &LocalDecl) -> Expr {
    match d.view() {
        LocalDeclView::Cdecl { r#type, .. } | LocalDeclView::Ldecl { r#type, .. } => r#type.clone(),
        _ => unreachable!(),
    }
}
/// `LocalDecl.setType d t`.
#[lean_obj::lean_export("Lean.LocalDecl.setType")]
pub fn set_type(d: LocalDecl, t: Expr) -> LocalDecl {
    build(Parts { ty: t, ..parts(&d) })
}
/// `LocalDecl.binderInfo d`: a `cdecl`'s, else `default`.
#[lean_obj::lean_export("Lean.LocalDecl.binderInfo", boxed, ret_repr = u8)]
pub fn binder_info(d: &LocalDecl) -> BinderInfo {
    match d.view() {
        LocalDeclView::Cdecl { bi, .. } => bi,
        _ => BinderInfo::Default,
    }
}
/// `LocalDecl.kind d`.
#[lean_obj::lean_export("Lean.LocalDecl.kind", boxed, ret_repr = u8)]
pub fn kind(d: &LocalDecl) -> LocalDeclKind {
    match d.view() {
        LocalDeclView::Cdecl { kind, .. } | LocalDeclView::Ldecl { kind, .. } => kind,
        _ => unreachable!(),
    }
}
/// `LocalDecl.isAuxDecl d`.
#[lean_obj::lean_export("Lean.LocalDecl.isAuxDecl", boxed)]
pub fn is_aux_decl(d: &LocalDecl) -> bool {
    kind(d) == LocalDeclKind::AuxDecl
}
/// `LocalDecl.isImplementationDetail d`.
#[lean_obj::lean_export("Lean.LocalDecl.isImplementationDetail", boxed)]
pub fn is_implementation_detail(d: &LocalDecl) -> bool {
    kind(d) != LocalDeclKind::Default
}
/// `LocalDecl.value? d allowNondep`.
#[lean_obj::lean_export("Lean.LocalDecl.value?", boxed)]
pub fn value_q(d: &LocalDecl, allow_nondep: bool) -> LOption<Expr> {
    LOption::from_option(match d.view() {
        LocalDeclView::Ldecl { value, nondep, .. } if !nondep || allow_nondep => {
            Some(value.clone())
        }
        _ => None,
    })
}
/// `LocalDecl.value d allowNondep`; no visible value is one of the source's `panic!`s
/// (Lean/LocalContext.lean:172, 175), returning `default`. The entry is held compiled: the
/// fallback must not call the compiled `value`, which is this function once held entries are on.
#[lean_obj::lean_export("Lean.LocalDecl.value", boxed)]
pub fn value(d: &LocalDecl, allow_nondep: bool) -> Expr {
    let no_value = |line: u64, msg: &str| {
        crate::data::panic::panic_with_pos(
            super::expr_consts::inst_inhabited_expr(),
            "Lean.LocalContext",
            "Lean.LocalDecl.value",
            line,
            54,
            msg,
        )
    };
    match d.view() {
        LocalDeclView::Ldecl { value, nondep, .. } if !nondep || allow_nondep => value.clone(),
        LocalDeclView::Ldecl { .. } => no_value(175, "dependent let declaration expected"),
        _ => no_value(172, "let declaration expected"),
    }
}
/// `LocalDecl.hasValue d allowNondep`.
#[lean_obj::lean_export("Lean.LocalDecl.hasValue", boxed)]
pub fn has_value(d: &LocalDecl, allow_nondep: bool) -> bool {
    is_let(d, allow_nondep)
}
/// `LocalDecl.setValue d v`: an `ldecl`'s value, a `cdecl` unchanged.
#[lean_obj::lean_export("Lean.LocalDecl.setValue")]
pub fn set_value(d: LocalDecl, v: Expr) -> LocalDecl {
    let p = parts(&d);
    match p.value {
        Some((_, nd)) => build(Parts {
            value: Some((v, nd)),
            ..p
        }),
        None => d,
    }
}
/// `LocalDecl.setNondep d nd`: an `ldecl`'s flag, a `cdecl` unchanged.
#[lean_obj::lean_export("Lean.LocalDecl.setNondep", boxed)]
pub fn set_nondep(d: LocalDecl, nd: bool) -> LocalDecl {
    let p = parts(&d);
    match p.value {
        Some((v, _)) => build(Parts {
            value: Some((v, nd)),
            ..p
        }),
        None => d,
    }
}
/// `LocalDecl.isNondep d`.
#[lean_obj::lean_export("Lean.LocalDecl.isNondep", boxed)]
pub fn is_nondep(d: &LocalDecl) -> bool {
    matches!(d.view(), LocalDeclView::Ldecl { nondep: true, .. })
}
/// `LocalDecl.setUserName d n`.
#[lean_obj::lean_export("Lean.LocalDecl.setUserName")]
pub fn set_user_name(d: LocalDecl, n: Name) -> LocalDecl {
    build(Parts {
        user_name: n,
        ..parts(&d)
    })
}
/// `LocalDecl.setBinderInfo d bi`; an `ldecl` is the source's `panic!`
/// (Lean/LocalContext.lean:237), returning `default` (held compiled: see `value`).
#[lean_obj::lean_export("Lean.LocalDecl.setBinderInfo", boxed, repr(x1 = u8))]
pub fn set_binder_info(d: LocalDecl, bi: BinderInfo) -> LocalDecl {
    match d.view() {
        LocalDeclView::Cdecl { .. } => build(Parts { bi, ..parts(&d) }),
        _ => crate::data::panic::panic_with_pos(
            ::lean_types::lean::local_context::lean_inst_inhabited_local_decl_default::<
                crate::data::derive_rt::Rt,
            >(),
            "Lean.LocalContext",
            "Lean.LocalDecl.setBinderInfo",
            237,
            38,
            "unexpected let declaration",
        ),
    }
}
/// `LocalDecl.toExpr d`: its free variable.
#[lean_obj::lean_export("Lean.LocalDecl.toExpr")]
pub fn to_expr(d: LocalDecl) -> Expr {
    crate::data::vocab::expr::mk_fvar(fvar_id(&d))
}
/// `LocalDecl.hasExprMVar d`.
#[lean_obj::lean_export("Lean.LocalDecl.hasExprMVar", boxed)]
pub fn has_expr_mvar(d: &LocalDecl) -> bool {
    match d.view() {
        LocalDeclView::Cdecl { r#type, .. } => r#type.has_expr_mvar(),
        LocalDeclView::Ldecl { r#type, value, .. } => {
            r#type.has_expr_mvar() || value.has_expr_mvar()
        }
        _ => unreachable!(),
    }
}
/// `LocalDecl.setKind d k`.
#[lean_obj::lean_export("Lean.LocalDecl.setKind", boxed, repr(x1 = u8))]
pub fn set_kind(d: LocalDecl, k: LocalDeclKind) -> LocalDecl {
    build(Parts {
        kind: k,
        ..parts(&d)
    })
}

// ----- LocalContext -----

fn map(l: &LocalContext) -> &Map {
    l.fvar_id_to_decl()
}
fn decls(l: &LocalContext) -> &Decls {
    l.decls()
}
fn as_parr(d: &Decls) -> &PArr {
    PArr::cast_ref(d.as_obj())
}
fn size(d: &Decls) -> &Nat {
    d.size()
}
fn none_default() -> Inhabited<Obj> {
    Inhabited::mk(Obj::boxed(0))
}
/// `decls[i]` for an index in range.
fn at(d: &Decls, i: &Nat) -> LOption<LocalDecl> {
    LOption::from_obj(parr::get_bang(&none_default(), as_parr(d), i))
}
/// The last declaration's index (`decls.size - 1`), none for an empty array.
fn last_index(d: &Decls) -> Option<Nat> {
    (!size(d).is_zero()).then(|| size(d).sub(&nat(1)))
}
fn push(d: Decls, decl: LocalDecl) -> Decls {
    Decls::from_obj(
        parr::push(
            PArr::from_obj(d.into_obj()),
            LOption::from_option(Some(decl)).into_obj(),
        )
        .into_obj(),
    )
}
fn set(d: Decls, i: &Nat, v: LOption<LocalDecl>) -> Decls {
    Decls::from_obj(parr::set(PArr::from_obj(d.into_obj()), i, v.into_obj()).into_obj())
}
fn pop_parr(d: Decls) -> Decls {
    Decls::from_obj(parr::pop(PArr::from_obj(d.into_obj())).into_obj())
}
fn mk(m: Map, d: Decls, aux: Obj) -> LocalContext {
    LocalContext::mk(m, d, aux)
}
fn aux_erase(aux: Obj, k: &FVarId) -> Obj {
    AuxNames::from_obj(aux)
        .erase(quick_cmp, Name::cast_ref(k.as_obj()))
        .into_obj()
}
/// The context's fields taken out (in place when it is exclusive), updated, and put back, so that
/// the map and array updates happen in place too, as compiled Lean's `{ l with … }` does.
fn update_fields(
    l: LocalContext,
    f: impl FnOnce(Map, Decls, Obj) -> (Map, Decls, Obj),
) -> LocalContext {
    let mut o = l.into_obj();
    {
        let mut c = o.make_mut().expect("LocalContext: a constructor");
        let (m, d, a) = f(
            Map::from_obj(c.take(0)),
            Decls::from_obj(c.take(1)),
            c.take(2),
        );
        c.set(0, m.into_obj());
        c.set(1, d.into_obj());
        c.set(2, a);
    }
    LocalContext::from_obj(o)
}

/// `LocalContext.mkEmpty ()` (`lean_mk_empty_local_ctx`).
#[lean_obj::lean_export(
    "Lean.LocalContext.mkEmpty",
    symbol = "lean_mk_empty_local_ctx",
    red_arg(void),
    red_arg_boxed
)]
pub fn mk_empty(_u: Obj) -> LocalContext {
    mk(
        Map::empty(),
        Decls::from_obj(parr::empty().into_obj()),
        AuxNames::empty().into_obj(),
    )
}
/// `LocalContext.isEmpty l`.
pub fn is_empty(l: &LocalContext) -> bool {
    map(l).is_empty()
}
/// `LocalContext.isEmpty l` as `@[export lean_local_ctx_is_empty]` (an owned argument).
#[lean_obj::lean_export("Lean.LocalContext.isEmpty", symbol = "lean_local_ctx_is_empty", boxed)]
pub fn is_empty_export(l: LocalContext) -> bool {
    is_empty(&l)
}
fn add(l: LocalContext, decl: LocalDecl, aux: Option<(FVarId, Name)>) -> LocalContext {
    let fid = fvar_id(&decl);
    // The fields are taken out of the context (in place when it is exclusive), so that the map
    // insert and the array push update them in place too, as compiled Lean does.
    let mut o = l.into_obj();
    {
        let mut c = o.make_mut().expect("LocalContext: a constructor");
        let m = Map::from_obj(c.take(0)).insert(fid, decl.clone());
        c.set(0, m.into_obj());
        let d = push(Decls::from_obj(c.take(1)), decl);
        c.set(1, d.into_obj());
        if let Some((k, v)) = aux {
            let a =
                AuxNames::from_obj(c.take(2)).insert(quick_cmp, Name::from_obj(k.into_obj()), v);
            c.set(2, a.into_obj());
        }
    }
    LocalContext::from_obj(o)
}
/// `LocalContext.mkLocalDecl l fvarId userName type bi kind`.
#[lean_obj::lean_export("Lean.LocalContext.mkLocalDecl", boxed, repr(x4 = u8, x5 = u8))]
pub fn mk_local_decl(
    l: LocalContext,
    fvar_id: FVarId,
    user_name: Name,
    ty: Expr,
    bi: BinderInfo,
    kind: LocalDeclKind,
) -> LocalContext {
    let idx = decls(&l).size().clone();
    let decl = LocalDecl::cdecl(idx, fvar_id, user_name, ty, bi, kind);
    add(l, decl, None)
}
/// `LocalContext.mkLetDecl l fvarId userName type value nondep kind`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.LocalContext.mkLetDecl", boxed, repr(x6 = u8))]
pub fn mk_let_decl(
    l: LocalContext,
    fvar_id: FVarId,
    user_name: Name,
    ty: Expr,
    value: Expr,
    nondep: bool,
    kind: LocalDeclKind,
) -> LocalContext {
    let idx = decls(&l).size().clone();
    let decl = LocalDecl::ldecl(idx, fvar_id, user_name, ty, value, nondep, kind);
    add(l, decl, None)
}
/// `LocalContext.mkAuxDecl l fvarId userName type fullName`.
#[lean_obj::lean_export("Lean.LocalContext.mkAuxDecl")]
pub fn mk_aux_decl(
    l: LocalContext,
    fvar_id: FVarId,
    user_name: Name,
    ty: Expr,
    full_name: Name,
) -> LocalContext {
    let idx = decls(&l).size().clone();
    let decl = LocalDecl::cdecl(
        idx,
        fvar_id.clone(),
        user_name,
        ty,
        BinderInfo::Default,
        LocalDeclKind::AuxDecl,
    );
    add(l, decl, Some((fvar_id, full_name)))
}
/// `LocalContext.addDecl l newDecl`: at the next index.
#[lean_obj::lean_export("Lean.LocalContext.addDecl")]
pub fn add_decl(l: LocalContext, new_decl: LocalDecl) -> LocalContext {
    let idx = decls(&l).size().clone();
    add(l, set_index(new_decl, idx), None)
}
/// `LocalContext.find? l fvarId` (`lean_local_ctx_find`).
#[lean_obj::lean_export("Lean.LocalContext.find?", symbol = "lean_local_ctx_find")]
pub fn find_q(l: LocalContext, fvar_id: FVarId) -> LOption<LocalDecl> {
    LOption::from_option(map(&l).find(&fvar_id).cloned())
}
/// `LocalContext.findFVar? l e`.
#[lean_obj::lean_export("Lean.LocalContext.findFVar?", boxed)]
pub fn find_fvar_q(l: LocalContext, e: &Expr) -> LOption<LocalDecl> {
    find_q(l, crate::data::vocab::expr::fvar_id_bang(e))
}
/// `LocalContext.get! l fvarId`; an unknown one is the source's `panic!`
/// (Lean/LocalContext.lean:350), returning `default`.
#[lean_obj::lean_export("Lean.LocalContext.get!")]
pub fn get_bang(l: LocalContext, fvar_id: FVarId) -> LocalDecl {
    get_ref(&l, &fvar_id)
}
fn get_ref(l: &LocalContext, fvar_id: &FVarId) -> LocalDecl {
    match map(l).find(fvar_id) {
        Some(d) => d.clone(),
        None => crate::data::panic::panic_with_pos(
            ::lean_types::lean::local_context::lean_inst_inhabited_local_decl_default::<
                crate::data::derive_rt::Rt,
            >(),
            "Lean.LocalContext",
            "Lean.LocalContext.get!",
            340,
            14,
            "unknown free variable",
        ),
    }
}
/// `LocalContext.getFVar! l e`.
#[lean_obj::lean_export("Lean.LocalContext.getFVar!", boxed)]
pub fn get_fvar_bang(l: LocalContext, e: &Expr) -> LocalDecl {
    get_bang(l, crate::data::vocab::expr::fvar_id_bang(e))
}
/// `LocalContext.contains l fvarId`.
#[lean_obj::lean_export("Lean.LocalContext.contains", boxed)]
pub fn contains(l: &LocalContext, fvar_id: &FVarId) -> bool {
    map(l).contains(fvar_id)
}
/// `LocalContext.containsFVar l e`.
#[lean_obj::lean_export("Lean.LocalContext.containsFVar", boxed)]
pub fn contains_fvar(l: &LocalContext, e: &Expr) -> bool {
    contains(l, &crate::data::vocab::expr::fvar_id_bang(e))
}
/// The declarations, in order.
fn decl_list(l: &LocalContext) -> impl Iterator<Item = &LocalDecl> {
    let all = parr::elem_refs(as_parr(decls(l))).into_iter();
    all.filter_map(|o| LOption::cast_ref(o).get())
}
/// The first `some` that `f` gives of a declaration, from the last on where `BACK`.
fn find_decl<'a, const BACK: bool, T>(
    l: &'a LocalContext,
    mut f: impl FnMut(&'a LocalDecl) -> Option<T>,
) -> Option<T> {
    parr::find_map::<BACK, _, T>(decls(l), &mut |d| d.get().and_then(&mut f))
}
/// `LocalContext.getFVarIds l`: in order.
#[lean_obj::lean_export("Lean.LocalContext.getFVarIds", boxed)]
pub fn get_fvar_ids(l: &LocalContext) -> lean_obj::LArray<FVarId> {
    lean_obj::LArray::from_vec(decl_list(l).map(fvar_id).collect())
}
/// `LocalContext.getFVars l`.
#[lean_obj::lean_export("Lean.LocalContext.getFVars", boxed)]
pub fn get_fvars(l: &LocalContext) -> lean_obj::LArray<Expr> {
    lean_obj::LArray::from_vec(
        decl_list(l)
            .map(|d| crate::data::vocab::expr::mk_fvar(fvar_id(d)))
            .collect(),
    )
}
/// `popTailNoneAux a`: trailing `none`s dropped.
fn pop_tail_none(mut d: Decls) -> Decls {
    while last_index(&d).is_some_and(|i| at(&d, &i).get().is_none()) {
        d = pop_parr(d);
    }
    d
}
pub(crate) fn erase_ref(l: LocalContext, fvar_id: &FVarId) -> LocalContext {
    let Some(decl) = map(&l).find(fvar_id).cloned() else {
        return l;
    };
    update_fields(l, |m, d, a| {
        let m = m.erase(fvar_id);
        let d = pop_tail_none(set(d, &index(&decl), LOption::from_option(None)));
        let a = if is_aux_decl(&decl) {
            aux_erase(a, fvar_id)
        } else {
            a
        };
        (m, d, a)
    })
}
/// `LocalContext.erase l fvarId`.
pub fn erase(l: LocalContext, fvar_id: &FVarId) -> LocalContext {
    erase_ref(l, fvar_id)
}
/// `LocalContext.erase l fvarId` as `@[export lean_local_ctx_erase]` (owned arguments).
#[lean_obj::lean_export("Lean.LocalContext.erase", symbol = "lean_local_ctx_erase")]
pub fn erase_export(l: LocalContext, fvar_id: FVarId) -> LocalContext {
    erase_ref(l, &fvar_id)
}
/// `LocalContext.pop l`: the last declaration removed.
#[lean_obj::lean_export("Lean.LocalContext.pop")]
pub fn pop(l: LocalContext) -> LocalContext {
    let Some(decl) = last_index(decls(&l)).and_then(|i| at(decls(&l), &i).get().cloned()) else {
        return l;
    };
    let fid = fvar_id(&decl);
    update_fields(l, |m, d, a| {
        let m = m.erase(&fid);
        let d = pop_tail_none(pop_parr(d));
        let a = if is_aux_decl(&decl) {
            aux_erase(a, &fid)
        } else {
            a
        };
        (m, d, a)
    })
}
fn find_from_user_name<'a>(l: &'a LocalContext, n: &Name) -> Option<&'a LocalDecl> {
    find_decl::<true, _>(l, |d| (user_name_ref(d) == n).then_some(d))
}
/// `LocalContext.findFromUserName? l n`: the last declaration named `n`.
#[lean_obj::lean_export("Lean.LocalContext.findFromUserName?", boxed)]
pub fn find_from_user_name_q(l: &LocalContext, n: &Name) -> LOption<LocalDecl> {
    LOption::from_option(find_from_user_name(l, n).cloned())
}
/// `LocalContext.usesUserName l n`.
#[lean_obj::lean_export("Lean.LocalContext.usesUserName", boxed)]
pub fn uses_user_name(l: &LocalContext, n: &Name) -> bool {
    find_from_user_name(l, n).is_some()
}
/// `decls[i]!` out of range: Init's `outOfBounds` panic (Init/GetElem.lean:18), returning `none`.
fn decl_out_of_bounds() -> LOption<LocalDecl> {
    crate::data::panic::out_of_bounds(LOption::from_option(None))
}
/// `LocalContext.lastDecl l`: `decls[decls.size - 1]!` (empty: out of bounds). Held compiled:
/// the fallback must not call the compiled `lastDecl`, which is this function once held entries
/// are on.
#[lean_obj::lean_export("Lean.LocalContext.lastDecl", boxed)]
pub fn last_decl(l: &LocalContext) -> LOption<LocalDecl> {
    match last_index(decls(l)) {
        Some(i) => at(decls(l), &i),
        None => decl_out_of_bounds(),
    }
}
fn replace(l: LocalContext, decl: LocalDecl) -> LocalContext {
    update_fields(l, |m, d, a| {
        let m = m.insert(fvar_id(&decl), decl.clone());
        let d = set(d, &index(&decl), LOption::from_option(Some(decl)));
        (m, d, a)
    })
}
/// `LocalContext.setUserName l fvarId userName`.
#[lean_obj::lean_export("Lean.LocalContext.setUserName")]
pub fn lctx_set_user_name(l: LocalContext, fvar_id: FVarId, n: Name) -> LocalContext {
    let decl = set_user_name(get_ref(&l, &fvar_id), n);
    replace(l, decl)
}
/// `LocalContext.renameUserName l fromName toName`.
#[lean_obj::lean_export("Lean.LocalContext.renameUserName", boxed)]
pub fn rename_user_name(l: LocalContext, from: &Name, to: Name) -> LocalContext {
    match find_from_user_name(&l, from).cloned() {
        None => l,
        Some(decl) => replace(l, set_user_name(decl, to)),
    }
}
fn modify(
    l: LocalContext,
    fvar_id: &FVarId,
    f: impl FnOnce(LocalDecl) -> LocalDecl,
) -> LocalContext {
    match map(&l).find(fvar_id).cloned() {
        None => l,
        Some(decl) => replace(l, f(decl)),
    }
}
/// `LocalContext.setKind l fvarId kind`.
#[lean_obj::lean_export("Lean.LocalContext.setKind", boxed, repr(x2 = u8))]
pub fn lctx_set_kind(l: LocalContext, fvar_id: FVarId, k: LocalDeclKind) -> LocalContext {
    modify(l, &fvar_id, |d| set_kind(d, k))
}
/// `LocalContext.setBinderInfo l fvarId bi`.
#[lean_obj::lean_export("Lean.LocalContext.setBinderInfo", boxed, repr(x2 = u8))]
pub fn lctx_set_binder_info(l: LocalContext, fvar_id: FVarId, bi: BinderInfo) -> LocalContext {
    modify(l, &fvar_id, |d| set_binder_info(d, bi))
}
/// `LocalContext.setType l fvarId type`.
#[lean_obj::lean_export("Lean.LocalContext.setType")]
pub fn lctx_set_type(l: LocalContext, fvar_id: FVarId, t: Expr) -> LocalContext {
    modify(l, &fvar_id, |d| set_type(d, t))
}
/// `LocalContext.numIndices l` (`lean_local_ctx_num_indices`).
#[lean_obj::lean_export(
    "Lean.LocalContext.numIndices",
    symbol = "lean_local_ctx_num_indices",
    slot
)]
pub fn num_indices(l: LocalContext) -> Nat {
    decls(&l).size().clone()
}
/// `LocalContext.getAt? l i`: `decls[i]!` (out of range: out of bounds; held compiled, see
/// `last_decl`).
#[lean_obj::lean_export("Lean.LocalContext.getAt?", boxed)]
pub fn get_at_q(l: &LocalContext, i: &Nat) -> LOption<LocalDecl> {
    if i < size(decls(l)) {
        at(decls(l), i)
    } else {
        decl_out_of_bounds()
    }
}
/// `LocalContext.size l`: the number of declarations.
#[lean_obj::lean_export("Lean.LocalContext.size", boxed)]
pub fn lctx_size(l: &LocalContext) -> Nat {
    nat(decl_list(l).count() as u64)
}

// ----- leftovers the all-Rust work set reaches (runtime, assigned by olean/db) -----

/// `LocalContext.modifyLocalDecl l fvarId f`: the declaration replaced by `f decl` (in the map
/// under its new id and in the array at its new index), or `l` when `fvarId` is unknown.
pub fn modify_local_decl(l: LocalContext, fvar_id: &FVarId, f: &Obj) -> LocalContext {
    let Some(decl) = map(&l).find(fvar_id).cloned() else {
        return l;
    };
    let decl = LocalDecl::from_obj(
        lean_obj::closure::Closure::from_obj(f.clone()).into_apply1(decl.into_obj()),
    );
    replace(l, decl)
}

/// `isSubPrefixOfAux a₁ a₂ exceptFVars i j`: whether the declarations of `a₁` from `i` (but those
/// of `exceptFVars`) appear in order in `a₂` from `j`.
pub fn is_sub_prefix_of_aux(
    a1: &Decls,
    a2: &Decls,
    except: &lean_obj::LArray<Expr>,
    i: Nat,
    j: Nat,
) -> bool {
    // Both arrays are read in order from `i` and `j`: borrowed in one walk each, where `decls[i]`
    // descended the tree and cloned the declaration at every step.
    let elems = |a| parr::elems_by_index(as_parr(a));
    let (Some(e1), Some(e2)) = (elems(a1), elems(a2)) else {
        return is_sub_prefix_by_index(a1, a2, except, i, j);
    };
    fn decl(o: &Obj) -> Option<&LocalDecl> {
        LOption::<LocalDecl>::cast_ref(o).get()
    }
    let (mut i, mut j) = (i.cut().min(e1.len()), j.cut().min(e2.len()));
    loop {
        let Some(o1) = e1.get(i) else {
            return true;
        };
        let Some(d1) = decl(o1) else {
            i += 1;
            continue;
        };
        let f1 = fvar_id_ref(d1);
        if except
            .iter()
            .any(|x| crate::data::vocab::expr::fvar_id_bang(x) == *f1)
        {
            i += 1;
            continue;
        }
        let Some(o2) = e2.get(j) else {
            return false;
        };
        if let Some(d2) = decl(o2)
            && fvar_id_ref(d2) == f1
        {
            i += 1;
        }
        j += 1;
    }
}

/// [`is_sub_prefix_of_aux`] step by step as Lean has it, for arrays that a program has put together by hand.
#[cold]
fn is_sub_prefix_by_index(
    a1: &Decls,
    a2: &Decls,
    except: &lean_obj::LArray<Expr>,
    mut i: Nat,
    mut j: Nat,
) -> bool {
    let one = Nat::small(1);
    while &i < a1.size() {
        let d1 = at(a1, &i);
        let left_out = |d: &LocalDecl| {
            let f = fvar_id_ref(d);
            except
                .iter()
                .any(|x| crate::data::vocab::expr::fvar_id_bang(x) == *f)
        };
        let Some(d1) = d1.get().filter(|d| !left_out(d)) else {
            i = i.add(&one);
            continue;
        };
        if &j >= a2.size() {
            return false;
        }
        if at(a2, &j)
            .get()
            .is_some_and(|d2| fvar_id_ref(d2) == fvar_id_ref(d1))
        {
            i = i.add(&one);
        }
        j = j.add(&one);
    }
    true
}

/// `LocalContext.isSubPrefixOf l₁ l₂ exceptFVars`.
pub fn is_sub_prefix_of(
    l1: &LocalContext,
    l2: &LocalContext,
    except: &lean_obj::LArray<Expr>,
) -> bool {
    is_sub_prefix_of_aux(decls(l1), decls(l2), except, Nat::small(0), Nat::small(0))
}

/// `LocalDecl.replaceFVarId fvarId e d`: `fvarId` replaced by `e` in the type and value, unless
/// `d` declares `fvarId`.
pub fn local_decl_replace_fvar_id(f: &FVarId, e: &Expr, d: LocalDecl) -> LocalDecl {
    if fvar_id(&d) == *f {
        return d;
    }
    let ty = crate::data::vocab::expr2::replace_fvar_id(&ty(&d), f.clone(), e);
    let d2 = set_type(d, ty);
    match value_q(&d2, true).get().cloned() {
        Some(v) => {
            let v = crate::data::vocab::expr2::replace_fvar_id(&v, f.clone(), e);
            set_value(d2, v)
        }
        None => d2,
    }
}

/// `getUnusedName lctx suggestion`: the suggestion without macro scopes, indexed (`_1`, `_2`, …)
/// past the names the context uses.
pub fn get_unused_name(l: &LocalContext, suggestion: &Name) -> Name {
    let suggestion = slean_init::core_data::init::prelude::name_erase_macro_scopes(suggestion);
    if !uses_user_name(l, &suggestion) {
        return suggestion;
    }
    // (Lean's goes through the context for each name that it tries. The names in use are the same for all of them.)
    let used: FxHashSet<&Name> = decl_list(l).map(user_name_ref).collect();
    let mut tried = (1u64..).map(|i| {
        slean_init::core_data::init::meta::defs::name_append_index_after(
            suggestion.clone(),
            Nat::from_u64(i),
        )
    });
    tried.find(|n| !used.contains(n)).unwrap()
}

/// Port entries of the leftovers.
pub mod odb_entries {
    use super::*;

    /// `Lean.LocalContext.modifyLocalDecl`.
    #[lean_obj::lean_export("Lean.LocalContext.modifyLocalDecl")]
    pub fn modify_local_decl(l: LocalContext, fvar_id: FVarId, f: Obj) -> LocalContext {
        super::modify_local_decl(l, &fvar_id, &f)
    }
    /// `Lean.LocalContext.isSubPrefixOfAux`.
    #[lean_obj::lean_export("Lean.LocalContext.isSubPrefixOfAux", boxed)]
    pub fn is_sub_prefix_of_aux(
        a1: &Obj,
        a2: &Obj,
        except: &lean_obj::LArray<Expr>,
        i: Nat,
        j: Nat,
    ) -> bool {
        let (a1, a2) = (Decls::from_obj(a1.clone()), Decls::from_obj(a2.clone()));
        super::is_sub_prefix_of_aux(&a1, &a2, except, i, j)
    }
    /// `Lean.LocalContext.isSubPrefixOf`.
    #[lean_obj::lean_export("Lean.LocalContext.isSubPrefixOf", boxed)]
    pub fn is_sub_prefix_of(
        l1: &LocalContext,
        l2: &LocalContext,
        except: &lean_obj::LArray<Expr>,
    ) -> bool {
        super::is_sub_prefix_of(l1, l2, except)
    }
    /// `Lean.LocalDecl.replaceFVarId`.
    #[lean_obj::lean_export("Lean.LocalDecl.replaceFVarId", boxed)]
    pub fn local_decl_replace_fvar_id(f: FVarId, e: &Expr, d: LocalDecl) -> LocalDecl {
        super::local_decl_replace_fvar_id(&f, e, d)
    }
    /// `Lean.LocalContext.getUnusedName`.
    #[lean_obj::lean_export("Lean.LocalContext.getUnusedName", boxed)]
    pub fn get_unused_name(l: &LocalContext, suggestion: &Name) -> Name {
        super::get_unused_name(l, suggestion)
    }
}

/// `LocalContext.mkBinding isLambda lctx xs b usedLetOnly generalizeNondepLet`: `b` abstracted
/// over `xs`, each variable a binder (a `let` for a let-variable that is used or always kept).
pub fn mk_binding(
    is_lambda: bool,
    l: &LocalContext,
    xs: &lean_obj::LArray<Expr>,
    b: &Expr,
    used_let_only: bool,
    generalize_nondep_let: bool,
) -> Expr {
    let n = xs.len();
    let mut b = slean_leanobj::abstract_::abstract_range(b, &Nat::from_u64(n as u64), xs);
    for i in (0..n).rev() {
        let x = xs.get(i).expect("in range");
        let i_nat = Nat::from_u64(i as u64);
        let handle_cdecl = |name: &Name, ty: &Expr, bi: BinderInfo, b: Expr| -> Expr {
            let ty = slean_leanobj::abstract_::abstract_range(ty, &i_nat, xs);
            if is_lambda {
                Expr::lam(name.clone(), ty, b, bi)
            } else {
                Expr::forall_e(name.clone(), ty, b, bi)
            }
        };
        let decl = map(l)
            .find(&crate::data::vocab::expr::fvar_id_bang(x))
            .cloned();
        b = match decl.as_ref().map(|d| d.view()) {
            Some(LocalDeclView::Cdecl {
                user_name,
                r#type,
                bi,
                ..
            }) => handle_cdecl(user_name, r#type, bi, b),
            Some(LocalDeclView::Ldecl {
                user_name,
                r#type,
                value,
                nondep,
                ..
            }) => {
                if nondep && generalize_nondep_let {
                    handle_cdecl(user_name, r#type, BinderInfo::Default, b)
                } else if !used_let_only
                    || slean_leanobj::loose_bvars::has_loose_bvar_at(&b, &Nat::from_u64(0))
                {
                    let ty = slean_leanobj::abstract_::abstract_range(r#type, &i_nat, xs);
                    let val = slean_leanobj::abstract_::abstract_range(value, &i_nat, xs);
                    Expr::let_e(user_name.clone(), ty, val, b, nondep)
                } else {
                    slean_leanobj::loose_bvars::lower(&b, &Nat::from_u64(1), &Nat::from_u64(1))
                }
            }
            _ => {
                // `| none => panic! "unknown free variable"` (LocalContext.lean 576:14)
                let msg = slean_init::system::init::util::mk_panic_message_with_decl(
                    &lean_obj::LString::new("Lean.LocalContext"),
                    &lean_obj::LString::new("Lean.LocalContext.mkBinding"),
                    Nat::from_u64(576),
                    Nat::from_u64(14),
                    &lean_obj::LString::new("unknown free variable"),
                );
                lean_types::externs::init::prelude::panic_core(
                    crate::lean_globals::lean::expr::INST_INHABITED_EXPR.get(),
                    msg,
                )
            }
        };
    }
    b
}

/// Port entries of `mkLambda`/`mkForall`.
pub mod binding_entries {
    use super::*;

    /// `Lean.LocalContext.mkLambda`.
    #[lean_obj::lean_export("Lean.LocalContext.mkLambda", boxed)]
    pub fn mk_lambda(
        l: LocalContext,
        xs: &lean_obj::LArray<Expr>,
        b: &Expr,
        used_let_only: bool,
        generalize: bool,
    ) -> Expr {
        super::mk_binding(true, &l, xs, b, used_let_only, generalize)
    }
    /// `Lean.LocalContext.mkForall`.
    #[lean_obj::lean_export("Lean.LocalContext.mkForall", boxed)]
    pub fn mk_forall(
        l: LocalContext,
        xs: &lean_obj::LArray<Expr>,
        b: &Expr,
        used_let_only: bool,
        generalize: bool,
    ) -> Expr {
        super::mk_binding(false, &l, xs, b, used_let_only, generalize)
    }
}

/// `LocalContext.findFromUserNames lctx userNames start`: the visible declarations named in
/// `userNames`, scanning from the last declaration down to index `start` (the scan stops early
/// once every name is found or `start` is passed, which returns the matches reversed, as Lean's
/// `ExceptT.runCatch` does).
pub fn find_from_user_names(
    l: &LocalContext,
    user_names: lean_types::lean_std::data::hash_map::basic::HashMap<Name, Obj>,
    start: &Nat,
) -> lean_obj::LArray<LocalDecl> {
    use slean_rt::containers::hash_map::HashMapExt;
    let mut names = Some(user_names);
    let mut acc: Vec<LocalDecl> = Vec::new();
    let stopped = find_decl::<true, _>(l, |d| {
        let left = names.take()?;
        if left.size() == 0 || &index(d) < start {
            return Some(());
        }
        let n = user_name(d);
        if left.contains(&n) {
            names = Some(left.erase(&n));
            acc.push(d.clone());
        } else {
            names = Some(left);
        }
        None
    });
    if stopped.is_some() {
        // `throw acc`, then `Array.reverse`
        acc.reverse();
    }
    // `return acc.reverse`, then `Array.reverse`
    lean_obj::LArray::from_vec(acc)
}

/// Port entry of `findFromUserNames`.
#[lean_obj::lean_export("Lean.LocalContext.findFromUserNames", erased = [0], boxed, red_arg(x1, x2, x3 borrowed), red_arg_boxed)]
pub fn find_from_user_names_entry(
    l: LocalContext,
    user_names: lean_types::lean_std::data::hash_map::basic::HashMap<Name, Obj>,
    start: &Nat,
) -> lean_obj::LArray<LocalDecl> {
    find_from_user_names(&l, user_names, start)
}

/// `mkLetDeclExported l fvarId userName type value nondep` (private, `lean_local_ctx_mk_let_decl`):
/// `mkLetDecl` with the default kind.
#[lean_obj::lean_export(
    "_private.Lean.LocalContext.0.Lean.LocalContext.mkLetDeclExported",
    symbol = "lean_local_ctx_mk_let_decl",
    boxed
)]
pub fn mk_let_decl_exported(
    l: LocalContext,
    fvar_id: FVarId,
    user_name: Name,
    ty: Expr,
    value: Expr,
    nondep: bool,
) -> LocalContext {
    mk_let_decl(
        l,
        fvar_id,
        user_name,
        ty,
        value,
        nondep,
        LocalDeclKind::Default,
    )
}

/// `LocalContext.any l p`: some declaration satisfies `p`.
pub fn any_decl(l: &LocalContext, mut p: impl FnMut(&LocalDecl) -> bool) -> bool {
    find_decl::<false, _>(l, |d| p(d).then_some(())).is_some()
}

/// `LocalContext.mkLocalDeclExported` (`@[export lean_local_ctx_mk_local_decl]`,
/// src/Lean/LocalContext.lean): `mkLocalDecl lctx fvarId userName type bi` (kind `.default`).
#[lean_obj::lean_export("_private.Lean.LocalContext.0.Lean.LocalContext.mkLocalDeclExported", symbol = "lean_local_ctx_mk_local_decl", boxed, repr(x4 = u8))]
pub fn mk_local_decl_exported(
    l: LocalContext,
    fvar_id: FVarId,
    user_name: Name,
    ty: Expr,
    bi: BinderInfo,
) -> LocalContext {
    mk_local_decl(l, fvar_id, user_name, ty, bi, LocalDeclKind::Default)
}

/// `LocalContext.modifyLocalDecls lctx f` (src/Lean/LocalContext.lean): every declaration of
/// `lctx.decls` (in order) replaced by `f` of it, in the map and the array.
pub fn modify_local_decls(l: LocalContext, f: &Obj) -> LocalContext {
    let ds = decls(&l).clone();
    let f = lean_obj::closure::Closure::from_obj(f.clone());
    let mut acc = l;
    for o in parr::elem_refs(as_parr(&ds)) {
        if let Some(d) = LOption::<LocalDecl>::cast_ref(o).get() {
            acc = replace(
                acc,
                LocalDecl::from_obj(f.clone().into_apply1(d.clone().into_obj())),
            );
        }
    }
    acc
}

/// `LocalContext.modifyLocalDecls`, as exported.
#[lean_obj::lean_export("Lean.LocalContext.modifyLocalDecls")]
pub fn modify_local_decls_entry(l: LocalContext, f: Obj) -> LocalContext {
    modify_local_decls(l, &f)
}

/// `Name.hasMacroScopes n` (Init/Prelude.lean): a `_hyg` component last, under numeric ones.
fn name_has_macro_scopes(n: &Name) -> bool {
    use lean_types::init::prelude::NameView;
    match n.view() {
        NameView::Str { str, .. } => str.as_str() == "_hyg",
        NameView::Num { pre, .. } => name_has_macro_scopes(pre),
        _ => false,
    }
}

/// `LocalContext.sanitizeNames lctx : StateM NameSanitizerState LocalContext`
/// (src/Lean/LocalContext.lean): under `pp.sanitizeNames` (default true), from the last
/// declaration down, each user name with macro scopes or already seen gets `sanitizeName`'s
/// inaccessible name.
#[lean_obj::lean_export("Lean.LocalContext.sanitizeNames")]
pub fn sanitize_names(
    l: LocalContext,
    st: lean_types::lean::hygiene::NameSanitizerState,
) -> lean_types::Prod<LocalContext, lean_types::lean::hygiene::NameSanitizerState> {
    use lean_types::lean::hygiene::{NameSanitizerState, NameSanitizerStateApi as _};
    use lean_types::lean_std::data::hash_set::basic::HashSet;
    use lean_types::{Prod, ProdApi as _};
    use slean_rt::containers::HashSetExt;
    if !crate::data::data::options::get(
        st.options(),
        crate::lean_globals::lean::hygiene::PP_SANITIZE_NAMES.get(),
    ) {
        return Prod::new(l, st);
    }
    let mut seen: HashSet<Name> = HashSet::empty();
    let mut st = st;
    let mut l = l;
    // `lctx.decls.size.foldRevM`: from the last index down.
    let mut next = last_index(decls(&l));
    while let Some(i) = next {
        next = (!i.is_zero()).then(|| i.sub(&nat(1)));
        let Some(decl) = at(decls(&l), &i).get().cloned() else {
            continue;
        };
        let user_name = user_name(&decl);
        let rename = name_has_macro_scopes(&user_name) || seen.contains(&user_name);
        seen = seen.insert(user_name.clone());
        if rename {
            let r = Prod::<Name, NameSanitizerState>::from_obj(crate::env::hygiene::sanitize_name(
                user_name, st,
            ));
            let (new_name, st2) = (r.fst().clone(), r.snd().clone());
            st = st2;
            l = lctx_set_user_name(l, fvar_id(&decl), new_name);
        }
    }
    Prod::new(l, st)
}

/// `LocalContext.sortFVarsByContextOrder lctx hyps` (src/Lean/LocalContext.lean): the free
/// variables by their declaration index (0 when absent), sorted with `Array.qsort`'s exact steps.
#[lean_obj::lean_export("Lean.LocalContext.sortFVarsByContextOrder", boxed)]
pub fn sort_fvars_by_context_order(
    l: &LocalContext,
    hyps: lean_obj::LArray<FVarId>,
) -> lean_obj::LArray<FVarId> {
    let mut v: Vec<(Nat, FVarId)> = hyps
        .iter()
        .map(|f| match map(l).find(f) {
            None => (Nat::small(0), f.clone()),
            Some(d) => (index(d), f.clone()),
        })
        .collect();
    slean_base::sort::qsort(&mut v, |a, b| a.0 < b.0);
    lean_obj::LArray::from_vec(v.into_iter().map(|p| p.1).collect())
}

/// `LocalContext.getRoundtrippingUserName? lctx fvarId` (src/Lean/LocalContext.lean): the free
/// variable's user name when looking that name up finds the same variable.
#[lean_obj::lean_export("Lean.LocalContext.getRoundtrippingUserName?")]
pub fn get_roundtripping_user_name_q(l: LocalContext, fvar_id_: FVarId) -> LOption<Name> {
    let Some(d1) = find_q(l.clone(), fvar_id_).get().cloned() else {
        return LOption::none();
    };
    let n = user_name(&d1);
    match find_from_user_name(&l, &n) {
        Some(d2) if fvar_id(&d1) == fvar_id(d2) => LOption::some(n),
        _ => LOption::none(),
    }
}

/// `LocalContext.replaceFVarId fvarId e lctx` (src/Lean/LocalContext.lean): `fvarId` erased, then
/// every declaration's type and value with `fvarId` replaced by `e`, in the map and the array
/// (both mapped in place of their shapes). The mapping closures capture `fvarId` and `e` as fixed
/// arguments (spec 003 FR13).
#[lean_obj::lean_export("Lean.LocalContext.replaceFVarId")]
pub fn lctx_replace_fvar_id(fvar_id_: FVarId, e: Expr, l: LocalContext) -> LocalContext {
    use lean_obj::closure::Closure;
    let l = erase_ref(l, &fvar_id_);
    let caps = vec![fvar_id_.into_obj(), e.into_obj()];
    let fd = Closure::from_fn_with(caps.clone(), 1, |c, mut a| {
        local_decl_replace_fvar_id(
            FVarId::cast_ref(&c[0]),
            Expr::cast_ref(&c[1]),
            LocalDecl::from_obj(a[0].take()),
        )
        .into_obj()
    });
    let fo = Closure::from_fn_with(caps, 1, |c, a| {
        match LOption::<LocalDecl>::cast_ref(&a[0]).get() {
            Some(d) => LOption::some(local_decl_replace_fvar_id(
                FVarId::cast_ref(&c[0]),
                Expr::cast_ref(&c[1]),
                d.clone(),
            ))
            .into_obj(),
            None => a[0].clone(),
        }
    });
    update_fields(l, |m, d, a| {
        let unit = Obj::boxed(0);
        let m = crate::data::data::persistent_hash_map::map(
            lean_types::init::prelude::BEq::<Obj>::cast_ref(&unit),
            lean_types::init::prelude::Hashable::<Obj>::cast_ref(&unit),
            Value::from_obj(m.into_obj()),
            fd.into_obj(),
        );
        let d =
            crate::data::data::persistent_array::map(fo.into_obj(), Value::from_obj(d.into_obj()));
        (
            Map::from_obj(m.into_obj()),
            Decls::from_obj(d.into_obj()),
            a,
        )
    })
}

/// `LocalContext.foldrM lctx f init` (src/Lean/LocalContext.lean): the declarations from the
/// last, holes skipped.
#[lean_obj::lean_export("Lean.LocalContext.foldrM", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn lctx_foldr_m(
    inst: lean_types::init::prelude::Monad<Obj>,
    l: LocalContext,
    f: Obj,
    init: Obj,
) -> Obj {
    let f = declared(&inst, f, true);
    parr::foldr_m(inst, Value::from_obj(decls(&l).clone().into_obj()), f, init)
}

/// `f` over the declarations that a context's array holds, `pure acc` for a hole; `last`: `acc` is the second argument.
fn declared(inst: &lean_types::init::prelude::Monad<Obj>, f: Obj, last: bool) -> Obj {
    let f = Closure::from_fn_with([inst.as_obj().clone(), f], 2, move |c, mut a| {
        let decl = a.remove(!last as usize);
        let acc = a.remove(0);
        let Some(decl) = lean_types::Option::<Obj>::from_obj(decl).get().cloned() else {
            return Dict::of(&c[0]).pure(acc);
        };
        let args = if last { [decl, acc] } else { [acc, decl] };
        Closure::from_obj(c[1].take()).into_apply(args.to_vec())
    });
    f.into_obj()
}

/// `LocalContext.foldr lctx f init`: `Id.run <| lctx.foldrM (pure <| f · ·) init`.
#[lean_obj::lean_export("Lean.LocalContext.foldr", erased = [0], red_arg(x1, x2, x3))]
pub fn lctx_foldr(l: LocalContext, f: Obj, init: Obj) -> Obj {
    let f = lean_obj::closure::Closure::from_obj(f);
    let items =
        crate::data::data::persistent_array::elems(&Value::from_obj(decls(&l).clone().into_obj()));
    items.iter().rev().fold(init, |acc, o| {
        match lean_types::Option::<Obj>::cast_ref(o).get() {
            None => acc,
            Some(d) => f.clone().into_apply2(d.clone(), acc),
        }
    })
}

/// `LocalContext.foldlM lctx f init start` (src/Lean/LocalContext.lean): the declarations from
/// `start`, holes skipped.
#[lean_obj::lean_export("Lean.LocalContext.foldlM", erased = [0, 1], boxed, red_arg(x2, x3, x4, x5, x6 borrowed), red_arg_boxed)]
pub fn lctx_foldl_m(
    inst: lean_types::init::prelude::Monad<Obj>,
    l: LocalContext,
    f: Obj,
    init: Obj,
    start: &lean_obj::Nat,
) -> Obj {
    let f = declared(&inst, f, false);
    let decls = Value::from_obj(decls(&l).clone().into_obj());
    parr::foldl_m(inst, decls, f, init, start)
}

/// `f` over the declarations that a context's array holds, `pure none` for a hole.
fn found(inst: &lean_types::init::prelude::Monad<Obj>, f: Obj) -> Obj {
    let f = Closure::from_fn_with([inst.as_obj().clone(), f], 1, |c, a| {
        let decl = lean_types::Option::<Obj>::cast_ref(&a[0]);
        match decl.get() {
            None => Dict::of(&c[0]).pure(decl.as_obj().clone()),
            Some(decl) => Closure::from_obj(c[1].take()).into_apply1(decl.clone()),
        }
    });
    f.into_obj()
}

/// `LocalContext.findDeclM? lctx f`: `decls.findSomeM?`, a hole `pure none`.
#[lean_obj::lean_export("Lean.LocalContext.findDeclM?", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn lctx_find_decl_m_q(
    inst: lean_types::init::prelude::Monad<Obj>,
    l: LocalContext,
    f: Obj,
) -> Obj {
    let f = found(&inst, f);
    parr::find_some_m_q(inst, Value::from_obj(decls(&l).clone().into_obj()), f)
}

/// `LocalContext.findDeclRevM? lctx f`: `decls.findSomeRevM?`, a hole `pure none`.
#[lean_obj::lean_export("Lean.LocalContext.findDeclRevM?", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn lctx_find_decl_rev_m_q(
    inst: lean_types::init::prelude::Monad<Obj>,
    l: LocalContext,
    f: Obj,
) -> Obj {
    let f = found(&inst, f);
    parr::find_some_rev_m_q(inst, Value::from_obj(decls(&l).clone().into_obj()), f)
}

/// `LocalContext.mkBinding isLambda lctx xs b usedLetOnly generalizeNondepLet`: `mk_binding`,
/// the exported form.
#[lean_obj::lean_export("Lean.LocalContext.mkBinding", boxed)]
pub fn lctx_mk_binding(
    is_lambda: bool,
    l: LocalContext,
    xs: lean_obj::LArray<Expr>,
    b: &Expr,
    used_let_only: bool,
    generalize_nondep_let: bool,
) -> Expr {
    mk_binding(is_lambda, &l, &xs, b, used_let_only, generalize_nondep_let)
}

/// `LocalContext.empty : LocalContext := {}` (src/Lean/LocalContext.lean).
#[lean_obj::lean_export("Lean.LocalContext.empty", module = "Lean.LocalContext")]
pub fn lctx_empty() -> LocalContext {
    mk_empty(Obj::boxed(0))
}

/// `Std.HashMap.erase` on `findFromUserNames`' user names (`Raw₀.erase` specialized there, its
/// `_redArg` form, which compiled code calls): `m` without `k`.
#[lean_obj::lean_export(
    "Std.DHashMap.Internal.Raw₀.erase._at_.Lean.LocalContext.findFromUserNames.spec_1._redArg",
    boxed
)]
pub fn user_names_erase(m: Obj, k: &Obj) -> Obj {
    slean_rt::containers::hash_map::raw::erase(
        &slean_rt::containers::key::Static::<Name>::OPS,
        m,
        k,
    )
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "local_context/derived.rs"]
pub mod derived;
