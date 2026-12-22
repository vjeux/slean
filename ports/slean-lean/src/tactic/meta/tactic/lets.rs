//! `Lean.Meta.Tactic.Lets` (`Lean/Meta/Tactic/Lets.lean`): extracting and lifting `let`/`have`
//! expressions (`extract_lets`, `lift_lets`, `let_to_have` and their local-declaration forms).
//!
//! Safe code over lean-types and elaborator core's `MetaOps` (SAFETY.md tier 3). The module-local
//! monad `ExtractLets.M := ReaderT ExtractLetsConfig (MonadCacheT (Bool × ExprStructEq) Expr
//! (StateRefT State MetaM))` is Rust-native: [`Ctx`] holds the configuration, the cache and the
//! state, and every function of the monad takes it next to the `&mut MetaM` handle. No compiled
//! code outside the module runs that monad. Calls into compiled Lean go through [`calls`].

use crate::tactic::calls;
use crate::tactic::expr_util::{
    app_fn_args, is_atomic, mk_app_n, update_binder, update_let, update_mdata, update_proj,
};
use crate::tactic::meta::tactic::replace::{
    replace_local_decl_def_eq, replace_target_def_eq, with_reverted,
};
use crate::tactic::meta::tactic::util::{check_not_assigned, throw_tactic_ex};

use std::cell::RefCell;
use std::collections::HashMap;
use std::hash::{Hash, Hasher};

use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LeanStatic, Obj, Value};
use lean_types::containers::ListView;
use lean_types::expr_data::ExprDataApi;
use lean_types::init::meta_types::{
    ExtractLetsConfig, ExtractLetsConfigApi, LiftLetsConfig, LiftLetsConfigApi,
};
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::expr::{BinderInfo, Expr, ExprApi, ExprView, FVarId, MVarId};
use lean_types::lean::local_context::{LocalDecl, LocalDeclKind, LocalDeclView};
use lean_types::lean::message::MessageData;
use lean_types::prelude::*;
use lean_types::{List, Prod};

// ---------------------------------------------------------------------------------------------
// Closed terms (Lean builds them at module initialization; so does `init`).

static UNDERSCORE: LeanStatic<Name> = LeanStatic::new();
static NAME_A: LeanStatic<Name> = LeanStatic::new();
static NAME_EXTRACT_LETS: LeanStatic<Name> = LeanStatic::new();
static NAME_LIFT_LETS: LeanStatic<Name> = LeanStatic::new();
static NAME_LET_TO_HAVE: LeanStatic<Name> = LeanStatic::new();
static MSG_MADE_NO_PROGRESS: LeanStatic<MessageData> = LeanStatic::new();
static MSG_UNEXPECTED_TARGET: LeanStatic<MessageData> = LeanStatic::new();

fn simple_name(s: &str) -> Name {
    crate::tactic::names::simple(s)
}

/// The module's closed terms, built once at initialization (`ports.txt`'s `init` line).
pub fn init() {
    UNDERSCORE.set(simple_name("_"));
    NAME_A.set(simple_name("a"));
    NAME_EXTRACT_LETS.set(simple_name("extract_lets"));
    NAME_LIFT_LETS.set(simple_name("lift_lets"));
    NAME_LET_TO_HAVE.set(simple_name("let_to_have"));
    MSG_MADE_NO_PROGRESS.set(calls::string_to_message_data("made no progress"));
    MSG_UNEXPECTED_TARGET.set(calls::string_to_message_data("unexpected auxiliary target"));
}

/// The tactic names of the module's errors.
#[derive(Clone, Copy)]
enum Tactic {
    ExtractLets,
    LiftLets,
    LetToHave,
}

impl Tactic {
    fn name(self) -> &'static Name {
        match self {
            Tactic::ExtractLets => NAME_EXTRACT_LETS.get(),
            Tactic::LiftLets => NAME_LIFT_LETS.get(),
            Tactic::LetToHave => NAME_LET_TO_HAVE.get(),
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Names and free variables

/// `a == b` for names (`Name.beq`: structural).
fn name_eq(a: &Name, b: &Name) -> bool {
    if a.ptr_eq(b) {
        return true;
    }
    match (a.view(), b.view()) {
        (NameView::Anonymous, NameView::Anonymous) => true,
        (NameView::Str { pre: p, str: s }, NameView::Str { pre: q, str: t }) => {
            s.as_str() == t.as_str() && name_eq(p, q)
        }
        (NameView::Num { pre: p, i }, NameView::Num { pre: q, i: j }) => i == j && name_eq(p, q),
        _ => false,
    }
}

/// `a == b` for free variables (their derived `BEq`).
fn fvar_eq(a: &FVarId, b: &FVarId) -> bool {
    a == b
}

/// `n.hasMacroScopes`.
fn has_macro_scopes(n: &Name) -> bool {
    match n.view() {
        NameView::Str { str, .. } => str.as_str() == "_hyg",
        NameView::Num { pre, .. } => has_macro_scopes(pre),
        _ => false,
    }
}

fn is_anonymous(n: &Name) -> bool {
    matches!(n.view(), NameView::Anonymous)
}

fn fvar_id_of(e: &Expr) -> FVarId {
    match e.view() {
        ExprView::Fvar { fvar_id } => fvar_id.clone(),
        _ => unreachable!("`withLocalDecl`/`withLetDecl` pass a free variable"),
    }
}

fn mvar_id_of(e: &Expr) -> MVarId {
    match e.view() {
        ExprView::Mvar { mvar_id } => mvar_id.clone(),
        _ => unreachable!("a fresh metavariable"),
    }
}

// ---------------------------------------------------------------------------------------------
// Local declarations

fn decl_fvar_id(d: &LocalDecl) -> &FVarId {
    match d.view() {
        LocalDeclView::Cdecl { fvar_id, .. } | LocalDeclView::Ldecl { fvar_id, .. } => fvar_id,
        _ => unreachable!(),
    }
}

fn decl_user_name(d: &LocalDecl) -> &Name {
    match d.view() {
        LocalDeclView::Cdecl { user_name, .. } | LocalDeclView::Ldecl { user_name, .. } => {
            user_name
        }
        _ => unreachable!(),
    }
}

fn decl_type(d: &LocalDecl) -> &Expr {
    match d.view() {
        LocalDeclView::Cdecl { r#type, .. } | LocalDeclView::Ldecl { r#type, .. } => r#type,
        _ => unreachable!(),
    }
}

/// `d.value` (`LocalDecl.value`, `allowNondep := false`: a `cdecl` or a nondependent `ldecl`
/// has no value; extracted declarations are dependent `ldecl`s).
fn decl_value(d: &LocalDecl) -> Expr {
    match d.view() {
        LocalDeclView::Ldecl {
            value,
            nondep: false,
            ..
        } => value.clone(),
        _ => unreachable!("an extracted declaration is a dependent `ldecl`"),
    }
}

/// `d.isLet` (`allowNondep := false`) and `!d.isImplementationDetail`, for the value map.
fn is_mergeable_let(d: &LocalDecl) -> bool {
    match d.view() {
        LocalDeclView::Ldecl { nondep, kind, .. } => !nondep && kind == LocalDeclKind::Default,
        _ => false,
    }
}

// ---------------------------------------------------------------------------------------------
// Expressions

fn is_let(e: &Expr) -> bool {
    matches!(e.view(), ExprView::LetE { .. })
}

fn is_mdata(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Mdata { .. })
}

/// `e.hasAnyFVar p`.
fn has_any_fvar(e: &Expr, p: &mut impl FnMut(&FVarId) -> bool) -> bool {
    if !e.has_fvar() {
        return false;
    }
    match e.view() {
        ExprView::ForallE {
            binder_type, body, ..
        }
        | ExprView::Lam {
            binder_type, body, ..
        } => has_any_fvar(binder_type, p) || has_any_fvar(body, p),
        ExprView::Mdata { expr, .. } => has_any_fvar(expr, p),
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => has_any_fvar(r#type, p) || has_any_fvar(value, p) || has_any_fvar(body, p),
        ExprView::App { r#fn, arg } => has_any_fvar(r#fn, p) || has_any_fvar(arg, p),
        ExprView::Proj { r#struct, .. } => has_any_fvar(r#struct, p),
        ExprView::Fvar { fvar_id } => p(fvar_id),
        _ => false,
    }
}

/// `(e.find? (·.isLet)).isSome`: whether `e` contains a `let` or a `have` (shared subterms
/// visited once, as `find?`'s pointer cache does).
fn contains_let(e: &Expr) -> bool {
    fn go(e: &Expr, seen: &mut lean_obj::PtrMap<Expr, ()>) -> bool {
        if seen.insert(e.clone(), ()).is_some() {
            return false;
        }
        match e.view() {
            ExprView::LetE { .. } => true,
            ExprView::ForallE {
                binder_type, body, ..
            }
            | ExprView::Lam {
                binder_type, body, ..
            } => go(binder_type, seen) || go(body, seen),
            ExprView::Mdata { expr, .. } => go(expr, seen),
            ExprView::App { r#fn, arg } => go(r#fn, seen) || go(arg, seen),
            ExprView::Proj { r#struct, .. } => go(r#struct, seen),
            _ => false,
        }
    }
    go(e, &mut lean_obj::PtrMap::new())
}

/// `a == b` on expressions (`BEq Expr` is `Expr.eqv`: alpha-equivalence, binder annotations
/// ignored).
fn expr_eqv(a: &Expr, b: &Expr) -> bool {
    a.ptr_eq(b) || calls::expr_eqv(a, b)
}

// ---------------------------------------------------------------------------------------------
// `ExtractLets`

/// `ExtractLetsConfig`, read once.
#[derive(Clone, Copy)]
pub struct Config {
    proofs: bool,
    types: bool,
    implicits: bool,
    descend: bool,
    under_binder: bool,
    used_only: bool,
    merge: bool,
    use_context: bool,
    only_given_names: bool,
    preserve_binder_names: bool,
    lift: bool,
}

impl Config {
    pub fn of(c: &ExtractLetsConfig) -> Config {
        Config {
            proofs: c.proofs(),
            types: c.types(),
            implicits: c.implicits(),
            descend: c.descend(),
            under_binder: c.under_binder(),
            used_only: c.used_only(),
            merge: c.merge(),
            use_context: c.use_context(),
            only_given_names: c.only_given_names(),
            preserve_binder_names: c.preserve_binder_names(),
            lift: c.lift(),
        }
    }
}

/// `ExprStructEq` as a key: its `Hashable` (`Expr.hash`) and `BEq` (`Expr.equal`) instances.
#[derive(Clone)]
struct StructEq(Expr);

impl Hash for StructEq {
    fn hash<H: Hasher>(&self, h: &mut H) {
        h.write_u64(ExprDataApi::hash(&self.0));
    }
}

impl PartialEq for StructEq {
    fn eq(&self, o: &StructEq) -> bool {
        self.0.ptr_eq(&o.0) || calls::expr_equal(&self.0, &o.0)
    }
}

impl Eq for StructEq {}

/// `LocalDecl'`: an `ldecl` with `nondep := false`, and whether it was a `let` (else a `have`).
#[derive(Clone)]
struct Decl {
    decl: LocalDecl,
    is_let: bool,
}

/// `ExtractLets.State`.
struct State {
    /// Names to use for the extracted `let`s.
    given_names: List<Name>,
    /// The extracted declarations.
    decls: Vec<Decl>,
    /// `let` values to their free variables (`merge`).
    value_map: HashMap<StructEq, FVarId>,
}

/// `ExtractLets.M`'s reader, cache and state (the `MetaM` handle is passed beside it).
struct Ctx {
    cfg: Config,
    cache: RefCell<HashMap<(bool, StructEq), Expr>>,
    st: RefCell<State>,
}

/// The free variables of the binders `extractCore` went under (`fvars : List Expr`, all
/// `.fvar`s), as a shared list: `x :: fvars` costs one cell.
#[derive(Clone)]
enum Fvars {
    Nil,
    Cons(std::rc::Rc<(FVarId, Fvars)>),
}

impl Fvars {
    fn cons(&self, x: &Expr) -> Fvars {
        Fvars::Cons(std::rc::Rc::new((fvar_id_of(x), self.clone())))
    }

    /// `fvars.contains (.fvar id)`.
    fn contains(&self, id: &FVarId) -> bool {
        let mut l = self;
        while let Fvars::Cons(c) = l {
            if fvar_eq(&c.0, id) {
                return true;
            }
            l = &c.1;
        }
        false
    }
}

/// `hasNextName`: whether `nextName?` would return a name.
fn has_next_name(x: &Ctx) -> bool {
    !x.cfg.only_given_names || !x.st.borrow().given_names.is_nil()
}

/// `nextName?`: the next name to use for an extracted `let`.
fn next_name(x: &Ctx) -> Option<Name> {
    let mut st = x.st.borrow_mut();
    let next = match st.given_names.view() {
        ListView::Cons { head, tail } => Some((head.clone(), tail.clone())),
        ListView::Nil => None,
    };
    match next {
        Some((n, ns)) => {
            st.given_names = ns;
            Some(n)
        }
        None if x.cfg.only_given_names => None,
        None => Some(UNDERSCORE.get().clone()),
    }
}

/// `nextNameForBinderName? binderName`: a name for a new local declaration, possibly derived
/// from `binderName`; `none` iff `hasNextName` is false.
fn next_name_for_binder_name(
    m: &mut MetaM<'_>,
    x: &Ctx,
    binder_name: Name,
) -> MetaResult<Option<Name>> {
    let Some(n) = next_name(x) else {
        return Ok(None);
    };
    if !name_eq(&n, UNDERSCORE.get()) {
        return Ok(Some(n));
    }
    if is_anonymous(&binder_name) {
        // A nicer binder name than `[anonymous]`.
        return Ok(Some(calls::mk_fresh_user_name(m, NAME_A.get().clone())?));
    }
    if x.cfg.preserve_binder_names || has_macro_scopes(&n) {
        return Ok(Some(n));
    }
    Ok(Some(calls::mk_fresh_user_name(m, binder_name)?))
}

/// `extractable fvars e`: whether `e` depends on none of `fvars`.
fn extractable(fvars: &Fvars, e: &Expr) -> bool {
    !has_any_fvar(e, &mut |id| fvars.contains(id))
}

/// `isExtractableLet fvars n t v`: whether a let-like expression with type `t` and value `v` is
/// extractable given the binders `fvars` that inhibit extraction, and the name to use.
fn is_extractable_let(
    m: &mut MetaM<'_>,
    x: &Ctx,
    fvars: &Fvars,
    n: Name,
    t: &Expr,
    v: &Expr,
) -> MetaResult<(bool, Name)> {
    if has_next_name(x) && extractable(fvars, t) && extractable(fvars, v) {
        if let Some(n) = next_name_for_binder_name(m, x, n.clone())? {
            return Ok((true, n));
        }
    }
    // In lift mode, non-extractable lets are extracted for a while too, without `givenNames`:
    // they are flushed as let/have expressions keeping their binder name.
    if x.cfg.lift {
        return Ok((true, n));
    }
    Ok((false, n))
}

/// `addDecl decl isLet` (`decl` an `ldecl` with `nondep := false`).
fn add_decl(x: &Ctx, decl: LocalDecl, is_let: bool) {
    let mut st = x.st.borrow_mut();
    if x.cfg.merge {
        st.value_map
            .insert(StructEq(decl_value(&decl)), decl_fvar_id(&decl).clone());
    }
    st.decls.push(Decl { decl, is_let });
}

/// `flushDecls fvar`: removes and returns the declarations that depend on `fvar`, transitively.
fn flush_decls(x: &Ctx, fvar: FVarId) -> Vec<Decl> {
    let mut set = vec![fvar];
    let (mut to_save, mut to_flush) = (Vec::new(), Vec::new());
    let decls = std::mem::take(&mut x.st.borrow_mut().decls);
    for d in decls {
        let mut dep = |id: &FVarId| set.iter().any(|s| fvar_eq(s, id));
        if has_any_fvar(decl_type(&d.decl), &mut dep)
            || has_any_fvar(&decl_value(&d.decl), &mut dep)
        {
            set.push(decl_fvar_id(&d.decl).clone());
            to_flush.push(d);
        } else {
            to_save.push(d);
        }
    }
    x.st.borrow_mut().decls = to_save;
    to_flush
}

/// `withEnsuringDeclsInContext decls k`: runs `k` with those of `decls` not in the local
/// context added to it.
fn with_ensuring_decls_in_context<T>(
    m: &mut MetaM<'_>,
    decls: &[Decl],
    k: impl FnOnce(&mut MetaM<'_>) -> MetaResult<T>,
) -> MetaResult<T> {
    let lctx = m.lctx();
    let decls: Vec<LocalDecl> = decls
        .iter()
        .filter(|d| !calls::lctx_contains(lctx, decl_fvar_id(&d.decl)))
        .map(|d| d.decl.clone())
        .collect();
    m.with_existing_local_decls(&decls, k)
}

/// `mkLetDecls decls e`: closes the declarations `decls` over `e` as `let`s and `have`s (no
/// declaration needs to be in context).
fn mk_let_decls(decls: &[Decl], e: Expr) -> Expr {
    decls.iter().rev().fold(e, |e, d| {
        let fvar = Expr::fvar(decl_fvar_id(&d.decl).clone());
        Expr::let_e(
            decl_user_name(&d.decl).clone(),
            decl_type(&d.decl).clone(),
            decl_value(&d.decl),
            calls::abstract_(&e, &[fvar]),
            !d.is_let,
        )
    })
}

/// `ensureIsLet fvarId`: marks `fvarId`'s declaration as a `let` (lift + merge: a merged
/// declaration is a `let` if any of its versions was).
fn ensure_is_let(x: &Ctx, fvar_id: &FVarId) {
    for d in x.st.borrow_mut().decls.iter_mut() {
        if fvar_eq(decl_fvar_id(&d.decl), fvar_id) {
            d.is_let = true;
        }
    }
}

/// `withDeclInContext fvarId k`: runs `k` with `fvarId`'s declaration in context, adding the
/// extracted declarations up to and including it (they come before it in dependency order).
fn with_decl_in_context<T>(
    m: &mut MetaM<'_>,
    x: &Ctx,
    fvar_id: &FVarId,
    k: impl FnOnce(&mut MetaM<'_>) -> MetaResult<T>,
) -> MetaResult<T> {
    if calls::lctx_contains(m.lctx(), fvar_id) {
        // Pre-existing or already added.
        return k(m);
    }
    let decls = x.st.borrow().decls.clone();
    match decls
        .iter()
        .position(|d| fvar_eq(decl_fvar_id(&d.decl), fvar_id))
    {
        Some(idx) => with_ensuring_decls_in_context(m, &decls[..=idx], k),
        None => k(m),
    }
}

/// `initializeValueMap`: the local definitions that are not implementation details (`merge` with
/// `useContext`).
fn initialize_value_map(m: &mut MetaM<'_>, x: &Ctx) {
    let decls = calls::lctx_decls(m.lctx());
    for decl in decls {
        if is_mergeable_let(&decl) {
            let value = m.instantiate_mvars(decl_value(&decl));
            x.st.borrow_mut()
                .value_map
                .insert(StructEq(value), decl_fvar_id(&decl).clone());
        }
    }
}

/// `extractCore fvars e topLevel`: extracts the `let`s of `e`. `fvars` are the free variables
/// of the binders gone under (extracted `let`s are not among them); `topLevel` is whether this
/// is still the top-level expression (the body of an extracted top-level `let` is too), part of
/// the cache key. The result may refer to free variables in `decls` but not in context.
fn extract_core(
    m: &mut MetaM<'_>,
    x: &Ctx,
    fvars: &Fvars,
    e: Expr,
    top_level: bool,
) -> MetaResult<Expr> {
    if is_atomic(&e) || (!x.cfg.descend && !top_level) {
        return Ok(e);
    }
    let key = (top_level, StructEq(e.clone()));
    if let Some(b) = x.cache.borrow().get(&key) {
        return Ok(b.clone());
    }
    let b = extract_core_uncached(m, x, fvars, e, top_level)?;
    x.cache.borrow_mut().insert(key, b.clone());
    Ok(b)
}

fn extract_core_uncached(
    m: &mut MetaM<'_>,
    x: &Ctx,
    fvars: &Fvars,
    e: Expr,
    top_level: bool,
) -> MetaResult<Expr> {
    let cfg = x.cfg;
    if !contains_let(&e) {
        return Ok(e);
    }
    // `proofs := false` and `types := false` are not honored for top-level lets: not extracting
    // them would be confusing.
    if !(top_level && (is_let(&e) || is_mdata(&e))) {
        if !cfg.proofs && calls::is_proof(m, e.clone())? {
            return Ok(e);
        }
        if !cfg.types && calls::is_type(m, e.clone())? {
            return Ok(e);
        }
    }
    match e.view() {
        ExprView::Mdata { expr: inner, .. } => {
            let inner = extract_core(m, x, fvars, inner.clone(), top_level)?;
            Ok(update_mdata(&e, inner))
        }
        ExprView::LetE {
            decl_name,
            r#type,
            value,
            body,
            nondep,
        } => extract_let_like(
            m,
            x,
            fvars,
            &e,
            !nondep,
            decl_name.clone(),
            r#type.clone(),
            value.clone(),
            body.clone(),
            top_level,
        ),
        _ if !cfg.descend => Ok(e),
        ExprView::App { .. } => {
            let (f, args) = app_fn_args(&e);
            extract_app(m, x, fvars, f, args)
        }
        ExprView::Proj { r#struct, .. } => {
            let s = extract_core(m, x, fvars, r#struct.clone(), false)?;
            Ok(update_proj(&e, s))
        }
        ExprView::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        }
        | ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => extract_binder(
            m,
            x,
            fvars,
            &e,
            binder_name.clone(),
            binder_type.clone(),
            body.clone(),
            binder_info,
        ),
        _ => unreachable!("atomic expressions return early"),
    }
}

/// `extractCore.extractBinder`.
#[allow(clippy::too_many_arguments)]
fn extract_binder(
    m: &mut MetaM<'_>,
    x: &Ctx,
    fvars: &Fvars,
    e: &Expr,
    n: Name,
    t: Expr,
    b: Expr,
    i: BinderInfo,
) -> MetaResult<Expr> {
    let t = extract_core(m, x, fvars, t, false)?;
    if !x.cfg.under_binder {
        return Ok(update_binder(e, t, b));
    }
    m.with_local_decl(n, i, t.clone(), |m, fv| {
        let b = extract_core(m, x, &fvars.cons(&fv), calls::instantiate1(&b, &fv), false)?;
        let b = if x.cfg.lift {
            let to_flush = flush_decls(x, fvar_id_of(&fv));
            mk_let_decls(&to_flush, b)
        } else {
            b
        };
        Ok(update_binder(e, t, calls::abstract_(&b, &[fv])))
    })
}

/// `extractCore.extractLetLike`.
#[allow(clippy::too_many_arguments)]
fn extract_let_like(
    m: &mut MetaM<'_>,
    x: &Ctx,
    fvars: &Fvars,
    e: &Expr,
    is_let: bool,
    n: Name,
    t: Expr,
    v: Expr,
    b: Expr,
    top_level: bool,
) -> MetaResult<Expr> {
    let cfg = x.cfg;
    let t = extract_core(m, x, fvars, t, false)?;
    let v = extract_core(m, x, fvars, v, false)?;
    if cfg.used_only && b.loose_bvar_range() == 0 {
        return extract_core(m, x, fvars, b, top_level);
    }
    if cfg.merge {
        let merged = x.st.borrow().value_map.get(&StructEq(v.clone())).cloned();
        if let Some(fvar_id) = merged {
            if is_let && cfg.lift {
                ensure_is_let(x, &fvar_id);
            }
            let body = calls::instantiate1(&b, &Expr::fvar(fvar_id.clone()));
            return with_decl_in_context(m, x, &fvar_id, |m| {
                extract_core(m, x, fvars, body, top_level)
            });
        }
    }
    let (extract, n) = is_extractable_let(m, x, fvars, n, &t, &v)?;
    if !extract && (!cfg.under_binder || !cfg.descend) {
        return Ok(update_let(e, t, v, b));
    }
    // `LocalDeclKind.default` (constructor 0).
    m.with_let_decl(n, t.clone(), v.clone(), false, 0, |m, fv| {
        if extract {
            let decl = m.get_fvar_decl(&fvar_id_of(&fv))?;
            add_decl(x, decl, is_let);
            extract_core(m, x, fvars, calls::instantiate1(&b, &fv), top_level)
        } else {
            let b = extract_core(m, x, &fvars.cons(&fv), calls::instantiate1(&b, &fv), false)?;
            Ok(update_let(e, t, v, calls::abstract_(&b, &[fv])))
        }
    })
}

/// `extractCore.extractApp`.
fn extract_app(
    m: &mut MetaM<'_>,
    x: &Ctx,
    fvars: &Fvars,
    f: Expr,
    args: Vec<Expr>,
) -> MetaResult<Expr> {
    let f2 = extract_core(m, x, fvars, f.clone(), false)?;
    if x.cfg.implicits {
        let mut out = Vec::with_capacity(args.len());
        for a in args {
            out.push(extract_core(m, x, fvars, a, false)?);
        }
        return Ok(mk_app_n(f2, out));
    }
    let ty = m.infer_type(f)?;
    let explicit = calls::explicit_params(m, ty, &args)?;
    let mut out = args;
    for (i, a) in out.iter_mut().enumerate() {
        // One `ParamInfo` per argument (else `instantiateForallWithParamInfos` throws).
        if explicit.get(i).copied().unwrap_or(true) {
            *a = extract_core(m, x, fvars, a.clone(), false)?;
        }
    }
    Ok(mk_app_n(f2, out))
}

/// `extractTopLevel e`.
fn extract_top_level(m: &mut MetaM<'_>, x: &Ctx, e: Expr) -> MetaResult<Expr> {
    let e = m.instantiate_mvars(e);
    extract_core(m, x, &Fvars::Nil, e, true)
}

/// `extract es`: the main entry point of `let` extraction.
fn extract(m: &mut MetaM<'_>, x: &Ctx, es: &[Expr]) -> MetaResult<Vec<Expr>> {
    if x.cfg.merge && x.cfg.use_context {
        initialize_value_map(m, x);
    }
    es.iter()
        .map(|e| extract_top_level(m, x, e.clone()))
        .collect()
}

/// Runs `extract es` with `config`, an empty cache and `givenNames`: the results and the final
/// state.
fn run_extract(
    m: &mut MetaM<'_>,
    es: &[Expr],
    config: Config,
    given_names: List<Name>,
) -> MetaResult<(Vec<Expr>, State)> {
    let x = Ctx {
        cfg: config,
        cache: RefCell::new(HashMap::new()),
        st: RefCell::new(State {
            given_names,
            decls: Vec::new(),
            value_map: HashMap::new(),
        }),
    };
    let es = extract(m, &x, es)?;
    Ok((es, x.st.into_inner()))
}

// ---------------------------------------------------------------------------------------------
// `Lean.Meta`

/// `extractLetsImp es givenNames k config`: `k` runs in the local context extended with the
/// extracted `let`s, on their free variables, the post-extraction expressions and the remaining
/// given names.
pub fn extract_lets_imp_with<T>(
    m: &mut MetaM<'_>,
    es: &[Expr],
    given_names: List<Name>,
    config: Config,
    k: impl FnOnce(&mut MetaM<'_>, Vec<FVarId>, Vec<Expr>, List<Name>) -> MetaResult<T>,
) -> MetaResult<T> {
    let (es, st) = run_extract(m, es, config, given_names)?;
    let decls: Vec<LocalDecl> = st.decls.into_iter().map(|d| d.decl).collect();
    let fvar_ids: Vec<FVarId> = decls.iter().map(|d| decl_fvar_id(d).clone()).collect();
    let given = st.given_names;
    m.with_existing_local_decls(&decls, |m| k(m, fvar_ids, es, given))
}

/// `extractLetsImp es givenNames k config` for compiled callers: `k` is the Lean continuation
/// (`Array FVarId → Array Expr → List Name → MetaM α`).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Lets.0.Lean.Meta.extractLetsImp", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn extract_lets_imp(
    m: &mut MetaM<'_>,
    es: LArray<Expr>,
    given_names: List<Name>,
    k: Obj,
    config: &ExtractLetsConfig,
) -> MetaResult<Obj> {
    crate::tactic::init_ports();
    let es: Vec<Expr> = es.iter().cloned().collect();
    extract_lets_imp_with(
        m,
        &es,
        given_names,
        Config::of(config),
        |m, ids, es, names| {
            let args = vec![
                LArray::from_vec(ids).into_obj(),
                LArray::from_vec(es).into_obj(),
                names.into_obj(),
            ];
            Closure::from_obj(k)
                .into_call(m, args)
                .map_err(lean_types::lean::exception::Exception::from_obj)
        },
    )
}

/// `liftLets e config`: lifts the `let` and `have` expressions of `e` as far out as possible.
#[lean_obj::lean_export("Lean.Meta.liftLets", boxed)]
pub fn lift_lets(m: &mut MetaM<'_>, e: Expr, config: LiftLetsConfig) -> MetaResult<Expr> {
    crate::tactic::init_ports();
    lift_lets_cfg(m, e, Config::of(config.to_extract_lets_config()))
}

/// `liftLets` on the module's own configuration.
fn lift_lets_cfg(m: &mut MetaM<'_>, e: Expr, config: Config) -> MetaResult<Expr> {
    let config = Config {
        only_given_names: true,
        ..config
    };
    let (es, st) = run_extract(m, &[e], config, List::nil())?;
    let e = es.into_iter().next().expect("one expression in, one out");
    Ok(mk_let_decls(&st.decls, e))
}

/// `throwMadeNoProgress tactic mvarId`.
fn throw_made_no_progress<T>(m: &mut MetaM<'_>, tactic: Tactic, mvar_id: &MVarId) -> MetaResult<T> {
    throw_tactic_ex(m, tactic.name(), mvar_id, Some(MSG_MADE_NO_PROGRESS.get()))
}

/// `throwTacticEx tactic mvarId "unexpected auxiliary target"`.
fn throw_unexpected_target<T>(
    m: &mut MetaM<'_>,
    tactic: Tactic,
    mvar_id: &MVarId,
) -> MetaResult<T> {
    throw_tactic_ex(m, tactic.name(), mvar_id, Some(MSG_UNEXPECTED_TARGET.get()))
}

/// `mkFreshExprSyntheticOpaqueMVar target (← mvarId.getTag)` assigned to `mvarId` under `let`s of
/// `fvarIds` (`mkLetFVars (usedLetOnly := false)`): the new goal.
fn close_with_lets(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    fvar_ids: &[FVarId],
    target: Expr,
) -> MetaResult<Expr> {
    let tag = m.get_mvar_decl(mvar_id)?.user_name().clone();
    let g = calls::mk_fresh_expr_synthetic_opaque_mvar(m, target, tag)?;
    let xs: Vec<Expr> = fvar_ids.iter().map(|id| Expr::fvar(id.clone())).collect();
    let v = calls::mk_let_fvars(m, &xs, g.clone(), false, true, BinderInfo::Implicit)?;
    calls::assign(m, mvar_id, v);
    Ok(g)
}

/// `mvarId.getType`.
fn mvar_type(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<Expr> {
    Ok(m.get_mvar_decl(mvar_id)?.r#type().clone())
}

/// `mvarId.extractLets givenNames config`: extracts the `let`s and `have`s of the target; the
/// extracted declarations' free variables, the remaining names and the new goal.
#[lean_obj::lean_export("Lean.MVarId.extractLets", boxed)]
pub fn mvar_extract_lets(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    given_names: List<Name>,
    config: ExtractLetsConfig,
) -> MetaResult<Prod<Prod<LArray<FVarId>, List<Name>>, MVarId>> {
    crate::tactic::init_ports();
    let config = Config::of(&config);
    let ((ids, names), g) = m.with_mvar_context(&mvar_id, |m| {
        check_not_assigned(m, &mvar_id, Tactic::ExtractLets.name())?;
        let ty = mvar_type(m, &mvar_id)?;
        extract_lets_imp_with(
            m,
            &[ty.clone()],
            given_names,
            config,
            |m, ids, es, names| {
                let ty2 = es.into_iter().next().expect("one expression in, one out");
                if ids.is_empty() && expr_eqv(&ty, &ty2) {
                    return throw_made_no_progress(m, Tactic::ExtractLets, &mvar_id);
                }
                let g = close_with_lets(m, &mvar_id, &ids, ty2)?;
                Ok(((ids, names), mvar_id_of(&g)))
            },
        )
    })?;
    Ok(extract_result(ids, names, g))
}

/// The `((fvarIds, givenNames), mvarId)` result of `extractLets` and `extractLetsLocalDecl`.
fn extract_result(
    ids: Vec<FVarId>,
    names: List<Name>,
    g: MVarId,
) -> Prod<Prod<LArray<FVarId>, List<Name>>, MVarId> {
    Prod::new(Prod::new(LArray::from_vec(ids), names), g)
}

/// What the continuation of `withReverted` returns: a result, the free variables to
/// reintroduce (by position) and the goal to reintroduce them in.
pub type Reverted<R> = (R, Vec<Option<FVarId>>, MVarId);

/// `mvarId.extractLetsLocalDecl fvarId givenNames config`: like `extractLets`, on the type (and
/// value) of a local declaration, reverted first so that the result can refer to later ones.
#[lean_obj::lean_export("Lean.MVarId.extractLetsLocalDecl", boxed)]
pub fn mvar_extract_lets_local_decl(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    fvar_id: FVarId,
    given_names: List<Name>,
    config: ExtractLetsConfig,
) -> MetaResult<Prod<Prod<LArray<FVarId>, List<Name>>, MVarId>> {
    crate::tactic::init_ports();
    let config = Config::of(&config);
    check_not_assigned(m, &mvar_id, Tactic::ExtractLets.name())?;
    let (r, g) = with_reverted(
        m,
        &mvar_id.clone(),
        &[fvar_id],
        |m, mvar_id, fvars| {
            m.with_mvar_context(&mvar_id, |m| {
                let finalize = |m: &mut MetaM<'_>, ids: Vec<FVarId>, names: List<Name>, target| {
                    let g = close_with_lets(m, &mvar_id, &ids, target)?;
                    let r = (ids, names);
                    Ok((r, opt_fvars(&fvars), mvar_id_of(&g)))
                };
                let target = mvar_type(m, &mvar_id)?;
                match target.view() {
                    ExprView::ForallE {
                        binder_name,
                        binder_type,
                        body,
                        binder_info,
                    } => {
                        let (n, t, b, i) = (
                            binder_name.clone(),
                            binder_type.clone(),
                            body.clone(),
                            binder_info,
                        );
                        extract_lets_imp_with(
                            m,
                            &[t.clone()],
                            given_names.clone(),
                            config,
                            |m, ids, es, names| {
                                let t2 = es.into_iter().next().expect("one expression in, one out");
                                if ids.is_empty() && expr_eqv(&t, &t2) {
                                    return throw_made_no_progress(
                                        m,
                                        Tactic::ExtractLets,
                                        &mvar_id,
                                    );
                                }
                                finalize(m, ids, names, Expr::forall_e(n, t2, b, i))
                            },
                        )
                    }
                    ExprView::LetE {
                        decl_name,
                        r#type,
                        value,
                        body,
                        nondep,
                    } => {
                        let (n, t, v, b) = (
                            decl_name.clone(),
                            r#type.clone(),
                            value.clone(),
                            body.clone(),
                        );
                        extract_lets_imp_with(
                            m,
                            &[t.clone(), v.clone()],
                            given_names.clone(),
                            config,
                            |m, ids, es, names| {
                                let mut es = es.into_iter();
                                let t2 = es.next().expect("two expressions in, two out");
                                let v2 = es.next().expect("two expressions in, two out");
                                if ids.is_empty() && expr_eqv(&t, &t2) && expr_eqv(&v, &v2) {
                                    return throw_made_no_progress(
                                        m,
                                        Tactic::ExtractLets,
                                        &mvar_id,
                                    );
                                }
                                finalize(m, ids, names, Expr::let_e(n, t2, v2, b, nondep))
                            },
                        )
                    }
                    _ => throw_unexpected_target(m, Tactic::ExtractLets, &mvar_id),
                }
            })
        },
        false,
    )?;
    Ok(extract_result(r.0, r.1, g))
}

/// `mvarId.liftLets config`: lifts the `let`s and `have`s of the target as far out as possible
/// (top-level ones are not added to the local context); fails if nothing is lifted.
#[lean_obj::lean_export("Lean.MVarId.liftLets", boxed)]
pub fn mvar_lift_lets(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    config: LiftLetsConfig,
) -> MetaResult<MVarId> {
    crate::tactic::init_ports();
    let config = Config::of(config.to_extract_lets_config());
    m.with_mvar_context(&mvar_id, |m| {
        check_not_assigned(m, &mvar_id, Tactic::LiftLets.name())?;
        let ty = mvar_type(m, &mvar_id)?;
        let ty2 = lift_lets_cfg(m, ty.clone(), config)?;
        if expr_eqv(&ty, &ty2) {
            return throw_made_no_progress(m, Tactic::LiftLets, &mvar_id);
        }
        replace_target_def_eq(m, &mvar_id, ty2)
    })
}

/// `mvarId.liftLetsLocalDecl fvarId config`: like `liftLets`, on the type (and value) of a local
/// declaration (reverted first, which matters only with `merge` and `useContext`).
#[lean_obj::lean_export("Lean.MVarId.liftLetsLocalDecl", boxed)]
pub fn mvar_lift_lets_local_decl(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    fvar_id: FVarId,
    config: LiftLetsConfig,
) -> MetaResult<MVarId> {
    crate::tactic::init_ports();
    let config = Config::of(config.to_extract_lets_config());
    check_not_assigned(m, &mvar_id, Tactic::LiftLets.name())?;
    let ((), g) = with_reverted(
        m,
        &mvar_id.clone(),
        &[fvar_id],
        |m, mvar_id, fvars| {
            m.with_mvar_context(&mvar_id, |m| {
                let finalize = |m: &mut MetaM<'_>, target| {
                    let g = replace_target_def_eq(m, &mvar_id, target)?;
                    Ok(((), opt_fvars(&fvars), g))
                };
                let target = mvar_type(m, &mvar_id)?;
                match target.view() {
                    ExprView::ForallE {
                        binder_name,
                        binder_type,
                        body,
                        binder_info,
                    } => {
                        let t2 = lift_lets_cfg(m, binder_type.clone(), config)?;
                        if expr_eqv(binder_type, &t2) {
                            return throw_made_no_progress(m, Tactic::LiftLets, &mvar_id);
                        }
                        let target =
                            Expr::forall_e(binder_name.clone(), t2, body.clone(), binder_info);
                        finalize(m, target)
                    }
                    ExprView::LetE {
                        decl_name,
                        r#type,
                        value,
                        body,
                        nondep,
                    } => {
                        let t2 = lift_lets_cfg(m, r#type.clone(), config)?;
                        let v2 = lift_lets_cfg(m, value.clone(), config)?;
                        if expr_eqv(r#type, &t2) && expr_eqv(value, &v2) {
                            return throw_made_no_progress(m, Tactic::LiftLets, &mvar_id);
                        }
                        finalize(
                            m,
                            Expr::let_e(decl_name.clone(), t2, v2, body.clone(), nondep),
                        )
                    }
                    _ => throw_unexpected_target(m, Tactic::LiftLets, &mvar_id),
                }
            })
        },
        false,
    )?;
    Ok(g)
}

/// `mvarId.letToHave failIfUnchanged`: `let`s to `have`s in the target (`Meta.letToHave`).
#[lean_obj::lean_export("Lean.MVarId.letToHave", boxed)]
pub fn mvar_let_to_have(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    fail_if_unchanged: bool,
) -> MetaResult<MVarId> {
    crate::tactic::init_ports();
    m.with_mvar_context(&mvar_id, |m| {
        check_not_assigned(m, &mvar_id, Tactic::LetToHave.name())?;
        let ty = mvar_type(m, &mvar_id)?;
        let ty2 = calls::let_to_have(m, ty.clone())?;
        if fail_if_unchanged && expr_eqv(&ty, &ty2) {
            return throw_made_no_progress(m, Tactic::LetToHave, &mvar_id);
        }
        replace_target_def_eq(m, &mvar_id, ty2)
    })
}

/// `mvarId.letToHaveLocalDecl fvarId failIfUnchanged`: `let`s to `have`s in the type of a local
/// declaration.
#[lean_obj::lean_export("Lean.MVarId.letToHaveLocalDecl", boxed)]
pub fn mvar_let_to_have_local_decl(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    fvar_id: FVarId,
    fail_if_unchanged: bool,
) -> MetaResult<MVarId> {
    crate::tactic::init_ports();
    m.with_mvar_context(&mvar_id, |m| {
        check_not_assigned(m, &mvar_id, Tactic::LetToHave.name())?;
        let ty = decl_type(&m.get_fvar_decl(&fvar_id)?).clone();
        let ty2 = calls::let_to_have(m, ty.clone())?;
        if fail_if_unchanged && expr_eqv(&ty, &ty2) {
            return throw_made_no_progress(m, Tactic::LetToHave, &mvar_id);
        }
        replace_local_decl_def_eq(m, &mvar_id, &fvar_id, ty2)
    })
}

/// `fvars.map .some`.
fn opt_fvars(fvars: &[FVarId]) -> Vec<Option<FVarId>> {
    fvars.iter().map(|f| Some(f.clone())).collect()
}
