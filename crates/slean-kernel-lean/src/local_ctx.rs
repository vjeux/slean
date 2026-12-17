//! The kernel's local context over Lean's `LocalContext` objects (`kernel/local_ctx.cpp` of
//! Lean v4.36.0).

use crate::expr::*;
use crate::instantiate::{abstract_range, has_loose_bvar, lower_loose_bvars};
use crate::name::NameGenerator;
use crate::obj::Obj;
use lean_obj::Value as _;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, FVarId};
use lean_types::lean::local_context::{
    LocalContext, LocalDecl as LDecl, LocalDeclKind, LocalDeclView,
};
use lean_types::prelude::*;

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

/// `local_decl`: `LocalDecl.cdecl` (tag 0) or `LocalDecl.ldecl` (tag 1).
pub struct LocalDecl(pub Obj);

impl LocalDecl {
    fn new_let(idx: u32, n: &Obj, un: &Obj, t: &Obj, v: &Obj) -> LocalDecl {
        LocalDecl(
            LDecl::ldecl(
                lean_obj::Nat::from_u64(u64::from(idx)),
                FVarId::cast_ref(n).clone(),
                Name::cast_ref(un).clone(),
                Expr::cast_ref(t).clone(),
                Expr::cast_ref(v).clone(),
                false,
                LocalDeclKind::Default,
            )
            .into_obj(),
        )
    }
    fn new_local(idx: u32, n: &Obj, un: &Obj, t: &Obj, bi: BinderInfo) -> LocalDecl {
        LocalDecl(
            LDecl::cdecl(
                lean_obj::Nat::from_u64(u64::from(idx)),
                FVarId::cast_ref(n).clone(),
                Name::cast_ref(un).clone(),
                Expr::cast_ref(t).clone(),
                lean_types::lean::expr::BinderInfo::from_repr(bi as u8),
                LocalDeclKind::Default,
            )
            .into_obj(),
        )
    }
    fn view(&self) -> LocalDeclView<'_> {
        LDecl::cast_ref(&self.0).view()
    }
    pub fn get_name(&self) -> &Obj {
        match self.view() {
            LocalDeclView::Cdecl { fvar_id, .. } | LocalDeclView::Ldecl { fvar_id, .. } => {
                fvar_id.as_obj()
            }
            _ => unreachable!(),
        }
    }
    pub fn get_user_name(&self) -> &Obj {
        match self.view() {
            LocalDeclView::Cdecl { user_name, .. } | LocalDeclView::Ldecl { user_name, .. } => {
                user_name.as_obj()
            }
            _ => unreachable!(),
        }
    }
    pub fn get_type(&self) -> &Obj {
        match self.view() {
            LocalDeclView::Cdecl { r#type, .. } | LocalDeclView::Ldecl { r#type, .. } => {
                r#type.as_obj()
            }
            _ => unreachable!(),
        }
    }
    /// `get_value`: a copy, like the C++ `optional<expr>` it returns.
    pub fn get_value(&self) -> Option<Obj> {
        match self.view() {
            LocalDeclView::Ldecl { value, .. } => Some(value.as_obj().clone()),
            _ => None,
        }
    }
    /// `LocalDecl.binderInfo`: a `let` variable's is `default`.
    pub fn get_info(&self) -> BinderInfo {
        match self.view() {
            LocalDeclView::Cdecl { bi, .. } => BinderInfo::from_u8(bi as u8),
            _ => BinderInfo::Default,
        }
    }
    /// `mk_ref`.
    pub fn mk_ref(&self) -> Obj {
        mk_fvar(self.get_name())
    }
}

/// `local_ctx`.
#[derive(Clone)]
pub struct LocalCtx(Obj);

impl Default for LocalCtx {
    fn default() -> Self {
        Self::new()
    }
}

impl LocalCtx {
    /// `local_ctx()`.
    pub fn new() -> LocalCtx {
        LocalCtx(lean_mk_empty_local_ctx(Obj::boxed(0)))
    }

    /// Wraps a `LocalContext` object.
    pub fn from_obj(o: Obj) -> LocalCtx {
        LocalCtx(o)
    }

    pub fn obj(&self) -> &Obj {
        &self.0
    }

    /// `LocalContext.numIndices`: the size of its declaration array.
    fn num_indices(&self) -> u32 {
        LocalContext::cast_ref(&self.0)
            .decls()
            .size()
            .to_u64()
            .unwrap_or(0) as u32
    }

    /// The low-level `mk_local_decl(n, un, type, value)`.
    pub fn mk_let_decl_core(&mut self, n: &Obj, un: &Obj, ty: &Obj, value: &Obj) -> LocalDecl {
        let idx = self.num_indices();
        let old = std::mem::replace(&mut self.0, Obj::boxed(0));
        self.0 =
            lean_local_ctx_mk_let_decl(old, n.clone(), un.clone(), ty.clone(), value.clone(), 0);
        LocalDecl::new_let(idx, n, un, ty, value)
    }

    /// The low-level `mk_local_decl(n, un, type, bi)`.
    pub fn mk_local_decl_core(&mut self, n: &Obj, un: &Obj, ty: &Obj, bi: BinderInfo) -> LocalDecl {
        let idx = self.num_indices();
        let old = std::mem::replace(&mut self.0, Obj::boxed(0));
        self.0 = lean_local_ctx_mk_local_decl(old, n.clone(), un.clone(), ty.clone(), bi as u8);
        LocalDecl::new_local(idx, n, un, ty, bi)
    }

    /// `mk_local_decl(g, un, type, bi)`: a fresh free variable. The temporaries (the name, then
    /// the declaration) are released after `mk_ref`, in C++ destruction order.
    pub fn mk_local_decl(
        &mut self,
        g: &mut NameGenerator,
        un: &Obj,
        ty: &Obj,
        bi: BinderInfo,
    ) -> Obj {
        let n = g.next();
        let d = self.mk_local_decl_core(&n, un, ty, bi);
        let r = d.mk_ref();
        drop(d);
        drop(n);
        r
    }

    /// `mk_local_decl(g, un, type, value)`: a fresh `let` variable.
    pub fn mk_let_decl(&mut self, g: &mut NameGenerator, un: &Obj, ty: &Obj, value: &Obj) -> Obj {
        let n = g.next();
        let d = self.mk_let_decl_core(&n, un, ty, value);
        let r = d.mk_ref();
        drop(d);
        drop(n);
        r
    }

    /// `find_local_decl(n)`.
    pub fn find_local_decl(&self, n: &Obj) -> Option<LocalDecl> {
        // `to_optional`: copy the payload, release the `some` cell.
        let o = lean_local_ctx_find(self.0.clone(), n.clone());
        lean_types::Option::<LDecl>::cast_ref(&o)
            .get()
            .map(|d| LocalDecl(d.as_obj().clone()))
    }

    /// `get_local_decl(n)`.
    pub fn get_local_decl(&self, n: &Obj) -> crate::exception::R<LocalDecl> {
        match self.find_local_decl(n) {
            Some(d) => Ok(d),
            None => Err(crate::exception::exception(&format!(
                "unknown free variable: {}",
                crate::name::name_to_string(n)
            ))),
        }
    }

    fn mk_binding(&self, is_lambda: bool, fvars: &[Obj], b: &Obj, remove_dead_let: bool) -> Obj {
        let mut r = abstract_range(b, fvars.len(), fvars);
        let mut i = fvars.len();
        while i > 0 {
            i -= 1;
            let decl = self
                .get_local_decl(fvar_name(&fvars[i]))
                .unwrap_or_else(|_| panic!("unknown free variable"));
            if let Some(val) = decl.get_value() {
                if !remove_dead_let || has_loose_bvar(&r, 0) {
                    let ty = abstract_range(decl.get_type(), i, fvars);
                    let value = abstract_range(&val, i, fvars);
                    r = mk_let(decl.get_user_name(), &ty, &value, &r, false);
                } else {
                    r = lower_loose_bvars(&r, 1, 1);
                }
            } else if is_lambda {
                let ty = abstract_range(decl.get_type(), i, fvars);
                r = mk_lambda(decl.get_user_name(), &ty, &r, decl.get_info());
            } else {
                let ty = abstract_range(decl.get_type(), i, fvars);
                r = mk_pi(decl.get_user_name(), &ty, &r, decl.get_info());
            }
        }
        r
    }

    /// `mk_lambda(fvars, e, remove_dead_let)`.
    pub fn mk_lambda(&self, fvars: &[Obj], e: &Obj, remove_dead_let: bool) -> Obj {
        self.mk_binding(true, fvars, e, remove_dead_let)
    }

    /// `mk_pi(fvars, e, remove_dead_let)`.
    pub fn mk_pi(&self, fvars: &[Obj], e: &Obj, remove_dead_let: bool) -> Obj {
        self.mk_binding(false, fvars, e, remove_dead_let)
    }
}
