//! The kernel's local context over Lean's `LocalContext` objects (`kernel/local_ctx.cpp` of
//! Lean v4.37.0), with the fresh names of its variables (`util/name_generator.cpp`).

use lean_obj::{Obj, Value as _};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView};
use lean_types::lean::local_context::{
    LocalContext, LocalDecl as LDecl, LocalDeclKind, LocalDeclView,
};
use lean_types::prelude::*;
use slean_leanobj::replace::ReplaceRec;

lean_obj::import! {
    fn lean_mk_empty_local_ctx(u: Obj) -> Obj = "lean_mk_empty_local_ctx";
    fn lean_local_ctx_mk_local_decl(
        lctx: Obj,
        name: Obj,
        user_name: Obj,
        e: Obj,
        bi: u8,
    ) -> Obj = "lean_local_ctx_mk_local_decl";
    fn lean_local_ctx_mk_let_decl(
        lctx: Obj,
        name: Obj,
        user_name: Obj,
        ty: Obj,
        val: Obj,
        non_dep: u8,
    ) -> Obj = "lean_local_ctx_mk_let_decl";
    fn lean_local_ctx_find(lctx: Obj, name: Obj) -> Obj = "lean_local_ctx_find";
}

/// `local_decl`: `LocalDecl.cdecl` or `LocalDecl.ldecl`.
pub(crate) struct LocalDecl(LDecl);

impl LocalDecl {
    fn new_let(idx: u32, n: &Name, un: &Name, t: &Expr, v: &Expr) -> LocalDecl {
        LocalDecl(LDecl::ldecl(
            lean_obj::Nat::from_u64(u64::from(idx)),
            lean_obj::retype(n.clone()),
            un.clone(),
            t.clone(),
            v.clone(),
            false,
            LocalDeclKind::Default,
        ))
    }
    fn new_local(idx: u32, n: &Name, un: &Name, t: &Expr, bi: BinderInfo) -> LocalDecl {
        LocalDecl(LDecl::cdecl(
            lean_obj::Nat::from_u64(u64::from(idx)),
            lean_obj::retype(n.clone()),
            un.clone(),
            t.clone(),
            bi,
            LocalDeclKind::Default,
        ))
    }
    /// Its free variable's name.
    pub(crate) fn get_name(&self) -> &Name {
        match self.0.view() {
            LocalDeclView::Cdecl { fvar_id, .. } | LocalDeclView::Ldecl { fvar_id, .. } => {
                lean_obj::retype_ref(fvar_id)
            }
            _ => unreachable!("a local declaration"),
        }
    }
    pub(crate) fn get_user_name(&self) -> &Name {
        match self.0.view() {
            LocalDeclView::Cdecl { user_name, .. } | LocalDeclView::Ldecl { user_name, .. } => {
                user_name
            }
            _ => unreachable!("a local declaration"),
        }
    }
    pub(crate) fn get_type(&self) -> &Expr {
        match self.0.view() {
            LocalDeclView::Cdecl { r#type, .. } | LocalDeclView::Ldecl { r#type, .. } => r#type,
            _ => unreachable!("a local declaration"),
        }
    }
    /// `get_value`: a copy, like the C++ `optional<expr>` it returns.
    pub(crate) fn get_value(&self) -> Option<Expr> {
        match self.0.view() {
            LocalDeclView::Ldecl { value, .. } => Some(value.clone()),
            _ => None,
        }
    }
    /// `LocalDecl.binderInfo`: a `let` variable's is `default`.
    pub(crate) fn get_info(&self) -> BinderInfo {
        match self.0.view() {
            LocalDeclView::Cdecl { bi, .. } => bi,
            _ => BinderInfo::Default,
        }
    }
    /// `mk_ref`.
    pub(crate) fn mk_ref(&self) -> Expr {
        Expr::fvar(lean_obj::retype(self.get_name().clone()))
    }
}

/// `local_ctx`.
#[derive(Clone)]
pub(crate) struct LocalCtx(Obj);

impl LocalCtx {
    /// `local_ctx()`.
    pub(crate) fn new() -> LocalCtx {
        LocalCtx(lean_mk_empty_local_ctx(Obj::boxed(0)))
    }

    /// Wraps a `LocalContext` object.
    pub(crate) fn from_obj(o: Obj) -> LocalCtx {
        LocalCtx(o)
    }

    pub(crate) fn obj(&self) -> &Obj {
        &self.0
    }

    /// `LocalContext.numIndices`: the size of its declaration array, which holds fewer than 2^32
    /// declarations (objects of this process; C++'s `unsigned`).
    fn num_indices(&self) -> u32 {
        LocalContext::cast_ref(&self.0)
            .decls()
            .size()
            .to_u64()
            .and_then(|n| u32::try_from(n).ok())
            .expect("a local context holds fewer than 2^32 declarations")
    }

    /// The low-level `mk_local_decl(n, un, type, value)`.
    pub(crate) fn mk_let_decl_core(
        &mut self,
        n: &Name,
        un: &Name,
        ty: &Expr,
        value: &Expr,
    ) -> LocalDecl {
        let idx = self.num_indices();
        let old = std::mem::replace(&mut self.0, Obj::boxed(0));
        self.0 = lean_local_ctx_mk_let_decl(
            old,
            n.obj().clone(),
            un.obj().clone(),
            ty.obj().clone(),
            value.obj().clone(),
            0,
        );
        LocalDecl::new_let(idx, n, un, ty, value)
    }

    /// The low-level `mk_local_decl(n, un, type, bi)`.
    pub(crate) fn mk_local_decl_core(
        &mut self,
        n: &Name,
        un: &Name,
        ty: &Expr,
        bi: BinderInfo,
    ) -> LocalDecl {
        let idx = self.num_indices();
        let old = std::mem::replace(&mut self.0, Obj::boxed(0));
        self.0 = lean_local_ctx_mk_local_decl(
            old,
            n.obj().clone(),
            un.obj().clone(),
            ty.obj().clone(),
            bi as u8,
        );
        LocalDecl::new_local(idx, n, un, ty, bi)
    }

    /// `mk_local_decl(g, un, type, bi)`: a fresh free variable. The temporaries (the name, then
    /// the declaration) are released after `mk_ref`, in C++ destruction order.
    pub(crate) fn mk_local_decl(
        &mut self,
        g: &mut NameGenerator,
        un: &Name,
        ty: &Expr,
        bi: BinderInfo,
    ) -> Expr {
        let n = g.next();
        let d = self.mk_local_decl_core(&n, un, ty, bi);
        let r = d.mk_ref();
        drop(d);
        drop(n);
        r
    }

    /// `find_local_decl(n)`.
    pub(crate) fn find_local_decl(&self, n: &Name) -> Option<LocalDecl> {
        // `to_optional`: copy the payload, release the `some` cell.
        let o = lean_local_ctx_find(self.0.clone(), n.obj().clone());
        lean_types::Option::<LDecl>::cast_ref(&o)
            .get()
            .map(|d| LocalDecl(d.clone()))
    }

    /// The declaration of the free variable `x`.
    pub(crate) fn find_fvar(&self, x: &Expr) -> Option<LocalDecl> {
        let ExprView::Fvar { fvar_id } = x.view() else {
            return None;
        };
        self.find_local_decl(lean_obj::retype_ref(fvar_id))
    }

    /// `get_local_decl(n)`.
    pub(crate) fn get_local_decl(&self, n: &Name) -> crate::exception::R<LocalDecl> {
        match self.find_local_decl(n) {
            Some(d) => Ok(d),
            None => Err(crate::exception::exception(&format!(
                "unknown free variable: {}",
                crate::name::name_to_string(n)
            ))),
        }
    }

    fn mk_binding(&self, is_lambda: bool, fvars: &[Expr], b: &Expr, remove_dead_let: bool) -> Expr {
        use slean_leanobj::loose_bvars::{has_loose_bvar, lower_loose_bvars};
        let mut r = abstract_range(b, fvars.len(), fvars);
        let mut i = fvars.len();
        while i > 0 {
            i -= 1;
            let ExprView::Fvar { fvar_id } = fvars[i].view() else {
                panic!("not a free variable");
            };
            let decl = self
                .get_local_decl(lean_obj::retype_ref(fvar_id))
                .unwrap_or_else(|_| panic!("unknown free variable"));
            if let Some(val) = decl.get_value() {
                if !remove_dead_let || has_loose_bvar(&r, 0) {
                    let ty = abstract_range(decl.get_type(), i, fvars);
                    let value = abstract_range(&val, i, fvars);
                    r = Expr::let_e(decl.get_user_name().clone(), ty, value, r, false);
                } else {
                    r = lower_loose_bvars(&r, 1, 1);
                }
            } else if is_lambda {
                let ty = abstract_range(decl.get_type(), i, fvars);
                r = Expr::lam(decl.get_user_name().clone(), ty, r, decl.get_info());
            } else {
                let ty = abstract_range(decl.get_type(), i, fvars);
                r = Expr::forall_e(decl.get_user_name().clone(), ty, r, decl.get_info());
            }
        }
        r
    }

    /// `mk_lambda(fvars, e, remove_dead_let)`.
    pub(crate) fn mk_lambda(&self, fvars: &[Expr], e: &Expr, remove_dead_let: bool) -> Expr {
        self.mk_binding(true, fvars, e, remove_dead_let)
    }

    /// `mk_pi(fvars, e, remove_dead_let)`.
    pub(crate) fn mk_pi(&self, fvars: &[Expr], e: &Expr, remove_dead_let: bool) -> Expr {
        self.mk_binding(false, fvars, e, remove_dead_let)
    }
}

/// `abstract(e, n, subst)` (`kernel/abstract.cpp`): replaces the free variables `subst[..n]` by
/// bound variables.
fn abstract_range(e: &Expr, n: usize, subst: &[Expr]) -> Expr {
    if !e.has_fvar() {
        return e.clone();
    }
    slean_leanobj::replace::replace(e, |m, offset| bound(m, offset, &subst[..n]))
}

/// What `abstract` puts in the place of `m`, which stands under `offset` binders: nothing, where its parts have to be looked at.
fn bound(m: &Expr, offset: u32, subst: &[Expr]) -> Option<Expr> {
    if !m.has_fvar() {
        return Some(m.clone());
    }
    let ExprView::Fvar { fvar_id } = m.view() else {
        return None;
    };
    let is_it = |x: &Expr| matches!(x.view(), ExprView::Fvar { fvar_id: s } if s == fvar_id);
    let i = subst.iter().rposition(is_it)?;
    let idx = lean_obj::Nat::from_u64(u64::from(offset) + (subst.len() - i - 1) as u64);
    Some(Expr::bvar(idx))
}

type Bound<'a> = Box<dyn FnMut(&Expr, u32) -> Option<Expr> + 'a>;

/// `abstract` of terms that are parts of one: what two of them share, the answers share as those of the whole term would.
pub(crate) struct Abstract<'a> {
    walk: ReplaceRec<Bound<'a>>,
    /// The terms so far. The walk knows them by their addresses.
    held: Vec<Expr>,
}

impl<'a> Abstract<'a> {
    pub(crate) fn new(fvars: &'a [Expr]) -> Self {
        let bound: Bound<'a> = Box::new(|m, offset| bound(m, offset, fvars));
        Abstract {
            walk: ReplaceRec::new(bound, true),
            held: Vec::new(),
        }
    }

    /// The part `e`, which stands under `offset` binders there.
    pub(crate) fn part(&mut self, e: Expr, offset: usize) -> Expr {
        let offset = u32::try_from(offset).expect("fewer than 2^32 binders");
        let r = self.walk.apply(&e, offset);
        self.held.push(e);
        r
    }
}

/// `name_generator`.
pub(crate) struct NameGenerator {
    prefix: Name,
    next_idx: u32,
}

impl NameGenerator {
    /// `name_generator(prefix)`.
    pub(crate) fn new(prefix: &Name) -> NameGenerator {
        NameGenerator {
            prefix: prefix.clone(),
            next_idx: 0,
        }
    }

    /// `next`.
    pub(crate) fn next(&mut self) -> Name {
        let num = |p: &Name, k: u32| Name::num(p.clone(), lean_obj::Nat::from_u64(u64::from(k)));
        if self.next_idx == u32::MAX {
            self.prefix = num(&self.prefix, self.next_idx);
            self.next_idx = 0;
        }
        let r = num(&self.prefix, self.next_idx);
        self.next_idx += 1;
        r
    }
}
