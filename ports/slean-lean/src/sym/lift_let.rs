//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/LiftLet.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): `Sym.liftLets`, moving `let`/`have` declarations of a maximally
//! shared term toward its root, merging those with pointer-equal types and values.
//!
//! `LiftLet.State` never escapes `liftLets`, so it is plain Rust here. The environment `xs`
//! (a `PArray Expr` whose identity keys the cache) is an identity number and a window of one
//! stack the traversal shares: `xs.push x` is O(1) as `PArray.push` is (a vector copied per
//! `push` made a chain of n `let`s quadratic). An environment is only read while the traversal
//! is under it, so its window is never overwritten while in use. The empty environment is shared
//! as `PersistentArray.empty` is, and the caches are keyed by addresses (their terms kept
//! alive). Safe code over lean-types handles; its C entry is generated (by its
//! `#[lean_export]` attributes).

use crate::core::rt::core_m::CoreOps;
use crate::core::rt::trace::TraceM;
use crate::meta::basic::MetaOps;
use crate::sym::alpha_share_builder::{
    mk_bvar_s, mk_fvar_s, mk_let_s, update_app_s, update_mdata_s, update_proj_s,
};
use crate::sym::replace_s::replace_s;
use crate::sym::sym_m::lean_panic;
use lean_obj::Nat;
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::monad::SymM;
use lean_types::prelude::*;
use std::collections::HashMap;
use std::rc::Rc;

type Res<T> = Result<T, Exception>;

/// `LiftLet.Decl`.
struct Decl {
    fvar: Expr,
    user_name: Name,
    r#type: Expr,
    value: Expr,
    nondep: bool,
}

/// The traversal environment `xs : PArray Expr`: the identity of its object, and its entries,
/// `State::stack[base..base + len]`.
#[derive(Clone, Copy)]
struct Env {
    id: usize,
    base: usize,
    len: usize,
}

impl Env {
    /// `{}` for a closed subterm visited under `self`: an empty window above `self`'s, so
    /// declarations pushed under it leave `self`'s entries alone.
    fn empty_above(&self) -> Env {
        Env {
            id: 0,
            base: self.base + self.len,
            len: 0,
        }
    }
}

/// `LiftLet.State`, the caches keyed by addresses (each with its key terms alive).
#[derive(Default)]
struct State {
    cache: HashMap<(usize, usize), (Expr, Expr)>,
    cache_closed: HashMap<usize, (Expr, Expr)>,
    has_let_cache: HashMap<usize, (Expr, bool)>,
    decls: Vec<Decl>,
    value_map: HashMap<(usize, usize), (Expr, Expr, usize)>,
    next_env: usize,
    /// The entries of every live environment (`Env::base`, `Env::len`).
    stack: Rc<Vec<Expr>>,
}

/// `throwError msg` in `SymM`.
fn throw_error<T>(s: &mut SymM<'_>, msg: &str) -> Res<T> {
    let r = s.inner().inner().ref_();
    let msg = s
        .inner_mut()
        .add_message_context(crate::core::rt::message::of_str(msg))?;
    Err(Exception::error(r, msg))
}

impl State {
    /// `xs.push x`: a new environment object, `env`'s entries and `x`. Entries above `env`'s
    /// belong to environments the traversal has left.
    fn push(&mut self, env: &Env, x: Expr) -> Env {
        self.next_env += 1;
        let stack = Rc::make_mut(&mut self.stack);
        stack.truncate(env.base + env.len);
        stack.push(x);
        Env {
            id: self.next_env,
            base: env.base,
            len: env.len + 1,
        }
    }

    /// `xs[xs.size - idx - 1]`, when `idx < xs.size`.
    fn lookup(&self, env: &Env, idx: usize) -> Option<&Expr> {
        (idx < env.len).then(|| &self.stack[env.base + env.len - idx - 1])
    }

    /// `hasLiftableLet e`.
    fn has_liftable_let(&mut self, e: &Expr) -> bool {
        match e.view() {
            ExprView::LetE { .. } => true,
            ExprView::App { r#fn, arg } => {
                if let Some((_, r)) = self.has_let_cache.get(&e.obj().addr()) {
                    return *r;
                }
                let r = self.has_liftable_let(r#fn) || self.has_liftable_let(arg);
                self.has_let_cache.insert(e.obj().addr(), (e.clone(), r));
                r
            }
            ExprView::Mdata { expr: b, .. } | ExprView::Proj { r#struct: b, .. } => {
                if let Some((_, r)) = self.has_let_cache.get(&e.obj().addr()) {
                    return *r;
                }
                let r = self.has_liftable_let(b);
                self.has_let_cache.insert(e.obj().addr(), (e.clone(), r));
                r
            }
            _ => false,
        }
    }

    /// `mkDecl userName type value nondep`: the declaration's scratch free variable, merged
    /// with an earlier one of pointer-equal type and value.
    fn mk_decl(
        &mut self,
        s: &mut SymM<'_>,
        user_name: Name,
        ty: Expr,
        value: Expr,
        nondep: bool,
    ) -> Res<Expr> {
        let key = (ty.obj().addr(), value.obj().addr());
        if let Some((_, _, idx)) = self.value_map.get(&key) {
            let idx = *idx;
            if !nondep {
                self.decls[idx].nondep = false;
            }
            return Ok(self.decls[idx].fvar.clone());
        }
        let fvar_id = s.inner_mut().mk_fresh_fvar_id();
        let fvar = mk_fvar_s(s, fvar_id)?;
        let idx = self.decls.len();
        self.decls.push(Decl {
            fvar: fvar.clone(),
            user_name,
            r#type: ty.clone(),
            value: value.clone(),
            nondep,
        });
        self.value_map.insert(key, (ty, value, idx));
        Ok(fvar)
    }

    /// `substEnv xs e`: the loose bound variables of `e` replaced by their scratch variables.
    fn subst_env(&mut self, s: &mut SymM<'_>, env: &Env, e: &Expr) -> Res<Expr> {
        // The window is read by the replacement only; `push` runs again after it returns, the
        // stack unshared by then.
        let stack = self.stack.clone();
        let (base, n) = (env.base, env.len);
        replace_s(s, e, move |_, sub, offset| match sub.view() {
            ExprView::Bvar { de_bruijn_index } => {
                let idx = crate::sym::loose_bvars_s::small(de_bruijn_index);
                if idx >= offset {
                    let i = n.saturating_sub(idx - offset).saturating_sub(1);
                    Ok(Some(match (i < n).then(|| &stack[base + i]) {
                        Some(x) => x.clone(),
                        None => {
                            lean_panic("Error: index out of bounds");
                            crate::data::vocab::expr_consts::inst_inhabited_expr()
                        }
                    }))
                } else {
                    Ok(Some(sub.clone()))
                }
            }
            ExprView::Lit { .. }
            | ExprView::Mvar { .. }
            | ExprView::Fvar { .. }
            | ExprView::Const { .. }
            | ExprView::Sort { .. } => Ok(Some(sub.clone())),
            _ => {
                if offset >= sub.loose_bvar_range() as usize {
                    Ok(Some(sub.clone()))
                } else {
                    Ok(None)
                }
            }
        })
    }

    /// `go xs e`.
    fn go(&mut self, s: &mut SymM<'_>, env: &Env, e: &Expr) -> Res<Expr> {
        match e.view() {
            ExprView::Bvar { de_bruijn_index } => {
                let idx = crate::sym::loose_bvars_s::small(de_bruijn_index);
                if let Some(x) = self.lookup(env, idx) {
                    Ok(x.clone())
                } else {
                    throw_error(s, "`Sym.liftLets` internal error, input term is not closed")
                }
            }
            ExprView::Fvar { .. }
            | ExprView::Mvar { .. }
            | ExprView::Sort { .. }
            | ExprView::Const { .. }
            | ExprView::Lit { .. } => Ok(e.clone()),
            _ => {
                if e.loose_bvar_range() == 0 {
                    if !self.has_liftable_let(e) {
                        return Ok(e.clone());
                    }
                    if let Some((_, r)) = self.cache_closed.get(&e.obj().addr()) {
                        return Ok(r.clone());
                    }
                    let r = self.visit(s, &env.empty_above(), e)?;
                    self.cache_closed
                        .insert(e.obj().addr(), (e.clone(), r.clone()));
                    Ok(r)
                } else {
                    let key = (env.id, e.obj().addr());
                    if let Some((_, r)) = self.cache.get(&key) {
                        return Ok(r.clone());
                    }
                    let r = self.visit(s, env, e)?;
                    self.cache.insert(key, (e.clone(), r.clone()));
                    Ok(r)
                }
            }
        }
    }

    /// `go.visit xs e`.
    fn visit(&mut self, s: &mut SymM<'_>, env: &Env, e: &Expr) -> Res<Expr> {
        match e.view() {
            ExprView::LetE {
                decl_name,
                r#type,
                value,
                body,
                nondep,
            } => {
                let t = self.go(s, env, r#type)?;
                let v = self.go(s, env, value)?;
                let x = self.mk_decl(s, decl_name.clone(), t, v, nondep)?;
                let env2 = self.push(env, x);
                self.go(s, &env2, body)
            }
            ExprView::App { r#fn, arg } => {
                let f = self.go(s, env, r#fn)?;
                let a = self.go(s, env, arg)?;
                update_app_s(s, e, f, a)
            }
            ExprView::Mdata { expr, .. } => {
                let b = self.go(s, env, expr)?;
                update_mdata_s(s, e, b)
            }
            ExprView::Proj { r#struct, .. } => {
                let b = self.go(s, env, r#struct)?;
                update_proj_s(s, e, b)
            }
            ExprView::ForallE { .. } | ExprView::Lam { .. } => self.subst_env(s, env, e),
            _ => crate::sym::sym_m::panic_default(
                s,
                "PANIC at _private.Lean.Meta.Sym.LiftLet.0.Lean.Meta.Sym.LiftLet.go.visit Lean.Meta.Sym.LiftLet:213:73: unreachable code has been reached",
            ),
        }
    }

    /// `mkLets e`: `e` under the collected declarations, the scratch variables turned back
    /// into bound variables.
    fn mk_lets(&mut self, s: &mut SymM<'_>, e: Expr) -> Res<Expr> {
        if self.decls.is_empty() {
            return Ok(e);
        }
        let mut pos_map: HashMap<FVarId, usize> = HashMap::new();
        for (i, d) in self.decls.iter().enumerate() {
            pos_map.insert(crate::sym::sym_m::fvar_id_bang(&d.fvar), i);
        }
        let pos_map = Rc::new(pos_map);
        let abst = |s: &mut SymM<'_>, piece: &Expr, i: usize| -> Res<Expr> {
            let pos_map = pos_map.clone();
            replace_s(s, piece, move |b, sub, offset| match sub.view() {
                ExprView::Fvar { fvar_id } => {
                    if let Some(&p) = pos_map.get(fvar_id) {
                        if p >= i {
                            lean_panic(
                                "PANIC at _private.Lean.Meta.Sym.LiftLet.0.Lean.Meta.Sym.LiftLet.mkLets Lean.Meta.Sym.LiftLet:236:10: assertion violation: p < i\n          ",
                            );
                            return Err(slean_rt::containers::HashMapExt::empty());
                        }
                        Ok(Some(mk_bvar_s(b, Nat::small(offset + i - p - 1))?))
                    } else {
                        Ok(Some(sub.clone()))
                    }
                }
                ExprView::Lit { .. }
                | ExprView::Mvar { .. }
                | ExprView::Bvar { .. }
                | ExprView::Const { .. }
                | ExprView::Sort { .. } => Ok(Some(sub.clone())),
                _ => {
                    if !sub.has_fvar() {
                        Ok(Some(sub.clone()))
                    } else {
                        Ok(None)
                    }
                }
            })
        };
        let mut r = abst(s, &e, self.decls.len())?;
        let mut j = self.decls.len();
        for d in self.decls.iter().rev() {
            j -= 1;
            let t = abst(s, &d.r#type, j)?;
            let v = abst(s, &d.value, j)?;
            r = mk_let_s(s, d.user_name.clone(), t, v, r, d.nondep)?;
        }
        Ok(r)
    }
}

/// `liftLets e`: the `let`/`have` declarations of the closed, maximally shared `e` moved
/// toward the root; `e` itself when nothing is lifted.
#[lean_obj::lean_export("Lean.Meta.Sym.liftLets", boxed)]
pub fn lift_lets(s: &mut SymM<'_>, e: Expr) -> Res<Expr> {
    if e.loose_bvar_range() > 0 {
        return throw_error(
            s,
            "`Sym.liftLets` internal error, input term has loose bound variables",
        );
    }
    let mut st = State::default();
    let empty = Env {
        id: 0,
        base: 0,
        len: 0,
    };
    let r = st.go(s, &empty, &e)?;
    st.mk_lets(s, r)
}

// ----- `instHashableEnvPtr`, `instBEqEnvPtr` (private; `EnvPtr` is its one field, unboxed):
// `hashPtrEnv` and `isSameEnv` on the `PArray Expr`, closures of their exported lambdas.

/// `instHashableEnvPtr._lam_0 k`: `hashPtrEnv k.env` (the address shifted right by 3).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.LiftLet.0.Lean.Meta.Sym.LiftLet.instHashableEnvPtr._lam_0",
    boxed
)]
pub fn entry_inst_hashable_env_ptr_lam_0(k: &lean_obj::Obj) -> u64 {
    (k.addr() >> 3) as u64
}

/// `instBEqEnvPtr._lam_0 k₁ k₂`: `isSameEnv k₁.env k₂.env` (pointer equality).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.LiftLet.0.Lean.Meta.Sym.LiftLet.instBEqEnvPtr._lam_0",
    boxed
)]
pub fn entry_inst_beq_env_ptr_lam_0(a: &lean_obj::Obj, b: &lean_obj::Obj) -> u8 {
    u8::from(a.ptr_eq(b))
}

lean_obj::import! {
    pap fn hashable_env_ptr_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_instHashableEnvPtr___lam__0___boxed" / 1;
    pap fn beq_env_ptr_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_instBEqEnvPtr___lam__0___boxed" / 2;
}

/// `instHashableEnvPtr`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.LiftLet.0.Lean.Meta.Sym.LiftLet.instHashableEnvPtr",
    module = "Lean.Meta.Sym.LiftLet"
)]
pub fn inst_hashable_env_ptr() -> lean_obj::Obj {
    lean_obj::Value::into_obj(hashable_env_ptr_pap())
}

/// `instBEqEnvPtr`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.LiftLet.0.Lean.Meta.Sym.LiftLet.instBEqEnvPtr",
    module = "Lean.Meta.Sym.LiftLet"
)]
pub fn inst_beq_env_ptr() -> lean_obj::Obj {
    lean_obj::Value::into_obj(beq_env_ptr_pap())
}
