//! Port of `Lean.Compiler.LCNF.Internalize` (`src/Lean/Compiler/LCNF/Internalize.lean`): gives
//! the free variables of code fresh ids, storing their declarations in the local context.

use crate::lcnf::basic::FKey;
use crate::lcnf::basic::{
    alt_code, arg_update_type, let_value_update_args, let_value_update_box, let_value_update_fvar,
    let_value_update_is_shared, let_value_update_proj, let_value_update_reset,
    let_value_update_reuse, let_value_update_unbox,
};
use crate::lcnf::compiler_m::{
    FVarSubst, NormFVarResult, find_param, lctx_add_fun_decl, lctx_add_let_decl, lctx_add_param,
    mk_fresh_fvar_id, mk_return_erased, modify_lctx, next_idx, norm_arg_imp,
};
use lean_calls::lean::compiler::lcnf::types::{ANY_EXPR, ERASED_EXPR};
use lean_containers::hash_map::HashMapExt;
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::compiler::lcnf::basic::{
    Alt, AltView, Arg, ArgView, Cases, Code, CodeDecl, CodeDeclView, CodeView, Decl, DeclValue,
    DeclValueView, FunDecl, LetDecl, LetValue, LetValueView, Param, Purity,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use rustc_hash::FxHashMap;
use slean_core::rt::views::ExprUpdate;

type Res<T> = Result<T, Exception>;

/// `InternalizeM pu := ReaderT Context (StateRefT (FVarSubst pu) CompilerM)`: the substitution is
/// the run's own (`run'` drops it), the context its `uniqueIdents`.
pub(crate) struct Internalize<'m, 'a> {
    pub(crate) m: &'m mut CompilerM<'a>,
    pub(crate) pu: Purity,
    pub(crate) subst: Subst,
    pub(crate) unique_idents: bool,
}

/// `InternalizeM`'s substitution: the caller's [`FVarSubst`] (read-only here) under the bindings
/// this run adds, which go to a Rust map instead of the persistent `Std.HashMap` (an insert per
/// binder there, with its hashing and comparisons through the `FVarId` instances, was most of
/// internalization's cost). Every addition is kept in order: [`Subst::into_lean`] replays them on
/// the caller's map, so a run that hands its substitution back to Lean (`with_internalize_m`)
/// leaves exactly the map, iteration order included, that Lean's run leaves.
pub(crate) struct Subst {
    /// The caller's map; `None` is `{}` (`emptyWithCapacity 8`), built only when needed.
    base: Option<FVarSubst>,
    /// Each added key's latest entry in `added`.
    index: FxHashMap<FKey, usize>,
    /// The additions, in order (a key added twice appears twice, as Lean inserts it twice).
    added: Vec<(FVarId, Arg)>,
}

impl Subst {
    /// The substitution over the caller's map `base`.
    pub(crate) fn over(base: FVarSubst) -> Subst {
        Subst {
            base: Some(base),
            index: FxHashMap::default(),
            added: Vec::new(),
        }
    }

    /// `s.insert fvarId arg`.
    fn add(&mut self, fvar_id: FVarId, arg: Arg) {
        self.index.insert(FKey(fvar_id.clone()), self.added.len());
        self.added.push((fvar_id, arg));
    }

    /// `s[fvarId]?`.
    pub(crate) fn find(&self, fvar_id: &FVarId) -> Option<&Arg> {
        if !self.added.is_empty() {
            if let Some(&i) = self.index.get(&FKey(fvar_id.clone())) {
                return Some(&self.added[i].1);
            }
        }
        self.base.as_ref().and_then(|b| b.get(fvar_id))
    }

    /// `normFVarImp s fvarId (translator := true)`: one lookup, no chasing.
    fn norm_fvar(&self, fvar_id: &FVarId) -> NormFVarResult {
        match self.find(fvar_id) {
            Some(arg) => match arg.view() {
                ArgView::Fvar { fvar_id: f } => NormFVarResult::Fvar(f.clone()),
                // Types and type formers are only hints: erased in relevant positions.
                ArgView::Erased | ArgView::Type { .. } => NormFVarResult::Erased,
            },
            None => NormFVarResult::Fvar(fvar_id.clone()),
        }
    }

    /// `normArgImp s arg (translator := true)`.
    fn norm_arg(&self, arg: &Arg) -> Arg {
        match arg.view() {
            ArgView::Erased => arg.clone(),
            ArgView::Fvar { fvar_id } => match self.find(fvar_id) {
                Some(new) => new.clone(),
                None => arg.clone(),
            },
            // A type argument normalizes its expression over the whole map.
            ArgView::Type { .. } => norm_arg_imp(&self.to_lean(), arg, true),
        }
    }

    /// The Lean map this substitution stands for: the caller's, with the additions replayed.
    pub(crate) fn into_lean(self) -> FVarSubst {
        let mut s = self.base.unwrap_or_else(HashMapExt::empty);
        for (k, v) in self.added {
            s = s.insert(k, v);
        }
        s
    }

    /// [`Subst::into_lean`] of a copy.
    fn to_lean(&self) -> FVarSubst {
        Subst {
            base: self.base.clone(),
            index: FxHashMap::default(),
            added: self.added.clone(),
        }
        .into_lean()
    }
}

/// `Std.HashMap`'s operations, for the passes that build an [`Internalize`] with a substitution of
/// their own (`subst: HashMapExt::empty()`, then `insert`s).
impl HashMapExt<FVarId, Arg> for Subst {
    fn empty() -> Self {
        Subst {
            base: None,
            index: FxHashMap::default(),
            added: Vec::new(),
        }
    }
    fn with_capacity(capacity: usize) -> Self {
        Subst::over(FVarSubst::with_capacity(capacity))
    }
    fn size(&self) -> usize {
        let base = self.base.as_ref().map_or(0, |b| b.size());
        let new = self
            .index
            .keys()
            .filter(|k| !self.base.as_ref().is_some_and(|b| b.contains(&k.0)))
            .count();
        base + new
    }
    fn get(&self, k: &FVarId) -> Option<&Arg> {
        self.find(k)
    }
    fn get_key(&self, k: &FVarId) -> Option<&FVarId> {
        if let Some(&i) = self.index.get(&FKey(k.clone())) {
            return Some(&self.added[i].0);
        }
        self.base.as_ref().and_then(|b| b.get_key(k))
    }
    fn contains(&self, k: &FVarId) -> bool {
        self.find(k).is_some()
    }
    fn insert(mut self, k: FVarId, v: Arg) -> Self {
        self.add(k, v);
        self
    }
    fn insert_if_new(mut self, k: FVarId, v: Arg) -> Self {
        if !self.contains(&k) {
            self.add(k, v);
        }
        self
    }
    fn erase(self, k: &FVarId) -> Self {
        Subst::over(self.into_lean().erase(k))
    }
    fn fold<A>(&self, init: A, f: impl FnMut(A, &FVarId, &Arg) -> A) -> A {
        self.to_lean().fold(init, f)
    }
}
/// A declaration of the code spine, internalized, waiting for its continuation.
enum Frame {
    Let(LetDecl),
    Fun(FunDecl),
    Jp(FunDecl),
    Sset(FVarId, Nat, Nat, FVarId, Expr),
    Uset(FVarId, Nat, FVarId),
    Oset(FVarId, Nat, Arg),
    SetTag(FVarId, Nat),
    Inc(FVarId, Nat, bool, bool),
    Dec(FVarId, Nat, bool, bool, lean_types::Option<Nat>),
    Del(FVarId),
}

impl Internalize<'_, '_> {
    /// `refreshBinderName` (private).
    fn refresh_binder_name(&mut self, binder_name: &Name) -> Name {
        match binder_name.view() {
            NameView::Num { pre, .. } => Name::num(pre.clone(), next_idx(self.m)),
            _ if self.unique_idents => Name::num(binder_name.clone(), next_idx(self.m)),
            _ => binder_name.clone(),
        }
    }

    /// `normFVar` (translator): the substitution's variable for `fvar_id`.
    fn norm_fvar(&self, fvar_id: &FVarId) -> NormFVarResult {
        self.subst.norm_fvar(fvar_id)
    }

    /// `mkNewFVarId` (private).
    fn mk_new_fvar_id(&mut self, fvar_id: &FVarId) -> FVarId {
        let fresh = mk_fresh_fvar_id(self.m);
        self.subst.add(fvar_id.clone(), Arg::fvar(fresh.clone()));
        fresh
    }

    /// `internalizeExpr.goApp`.
    fn go_app(&mut self, e: &Expr) -> Expr {
        match e.view() {
            ExprView::App { r#fn, arg } => {
                let f = self.go_app(r#fn);
                let a = self.go(arg);
                e.update_app(f, a)
            }
            _ => self.go(e),
        }
    }

    /// `internalizeExpr.go`.
    fn go(&mut self, e: &Expr) -> Expr {
        if !e.has_fvar() {
            return e.clone();
        }
        match e.view() {
            ExprView::Fvar { fvar_id } => match self.subst.find(fvar_id).cloned() {
                Some(arg) => match arg.view() {
                    // In LCNF, types cannot depend on let-bound variables.
                    ArgView::Fvar { fvar_id: f } => {
                        if find_param(self.m, self.pu, f).is_some() {
                            Expr::fvar(f.clone())
                        } else {
                            ANY_EXPR.get().clone()
                        }
                    }
                    ArgView::Erased => ERASED_EXPR.get().clone(),
                    ArgView::Type { expr } => expr.clone(),
                },
                None => e.clone(),
            },
            ExprView::Lit { .. }
            | ExprView::Const { .. }
            | ExprView::Sort { .. }
            | ExprView::Mvar { .. }
            | ExprView::Bvar { .. } => e.clone(),
            ExprView::App { r#fn, arg } => {
                let f = self.go_app(r#fn);
                let a = self.go(arg);
                lean_calls::lean::expr::head_beta(e.update_app(f, a))
            }
            ExprView::Mdata { expr, .. } => {
                let b = self.go(expr);
                e.update_mdata(b)
            }
            ExprView::Proj { r#struct, .. } => {
                let b = self.go(r#struct);
                e.update_proj(b)
            }
            ExprView::ForallE {
                binder_type, body, ..
            } => {
                let d = self.go(binder_type);
                let b = self.go(body);
                e.update_forall(d, b)
            }
            ExprView::Lam {
                binder_type, body, ..
            } => {
                let d = self.go(binder_type);
                let b = self.go(body);
                e.update_lambda(d, b)
            }
            ExprView::LetE { .. } => crate::panic_at(
                Expr::bvar(Nat::from_u64(0)),
                "_private.Lean.Compiler.LCNF.Internalize.0.Lean.Compiler.LCNF.Internalize.internalizeExpr.go",
                "Lean.Compiler.LCNF.Internalize",
                88,
                20,
                "unreachable code has been reached",
            ),
        }
    }

    /// `internalizeExpr` (private): impure types have no free variables.
    pub(crate) fn internalize_expr(&mut self, e: &Expr) -> Expr {
        if self.pu == Purity::Impure {
            return e.clone();
        }
        self.go(e)
    }

    /// `Lean.Compiler.LCNF.Internalize.internalizeParam`.
    pub(crate) fn internalize_param(&mut self, p: &Param) -> Param {
        let binder_name = self.refresh_binder_name(p.binder_name());
        let ty = self.internalize_expr(p.r#type());
        let fvar_id = self.mk_new_fvar_id(p.fvar_id());
        let p = p
            .clone()
            .with_binder_name(binder_name)
            .with_fvar_id(fvar_id)
            .with_type(ty);
        let pu = self.pu;
        modify_lctx(self.m, |lctx| lctx_add_param(lctx, pu, p.clone()));
        p
    }

    /// `ps.mapM internalizeParam` (`Array.mapMUnsafe`: the array itself when empty).
    fn internalize_params(&mut self, ps: &LArray<Param>) -> LArray<Param> {
        if ps.is_empty() {
            return ps.clone();
        }
        let v: Vec<Param> = ps.iter().map(|p| self.internalize_param(p)).collect();
        LArray::from_vec(v)
    }

    /// `Lean.Compiler.LCNF.Internalize.internalizeArg`.
    pub(crate) fn internalize_arg(&mut self, arg: &Arg) -> Arg {
        match arg.view() {
            ArgView::Fvar { fvar_id } => match self.subst.find(fvar_id) {
                Some(new) => new.clone(),
                None => arg.clone(),
            },
            ArgView::Type { expr } => {
                let e = self.internalize_expr(expr);
                arg_update_type(arg, e)
            }
            ArgView::Erased => arg.clone(),
        }
    }

    /// `Lean.Compiler.LCNF.Internalize.internalizeArgs` (`Array.mapMUnsafe`).
    pub(crate) fn internalize_args(&mut self, args: &LArray<Arg>) -> LArray<Arg> {
        if args.is_empty() {
            return args.clone();
        }
        let v: Vec<Arg> = args.iter().map(|a| self.internalize_arg(a)).collect();
        LArray::from_vec(v)
    }

    /// `internalizeLetValue` (private).
    fn internalize_let_value(&mut self, e: &LetValue) -> LetValue {
        match e.view() {
            LetValueView::Erased | LetValueView::Lit { .. } => e.clone(),
            LetValueView::Proj {
                r#struct: fvar_id, ..
            }
            | LetValueView::Oproj { var: fvar_id, .. }
            | LetValueView::Sproj { var: fvar_id, .. }
            | LetValueView::Uproj { var: fvar_id, .. } => match self.norm_fvar(fvar_id) {
                NormFVarResult::Fvar(f) => let_value_update_proj(e, f),
                NormFVarResult::Erased => LetValue::erased(),
            },
            LetValueView::Const { args, .. }
            | LetValueView::Fap { args, .. }
            | LetValueView::Pap { args, .. }
            | LetValueView::Ctor { args, .. } => {
                let args = self.internalize_args(args);
                let_value_update_args(e, args)
            }
            LetValueView::Fvar { fvar_id, args } => match self.norm_fvar(fvar_id) {
                NormFVarResult::Fvar(f) => {
                    let args = self.internalize_args(args);
                    let_value_update_fvar(e, f, args)
                }
                NormFVarResult::Erased => LetValue::erased(),
            },
            LetValueView::Reset { n, var } => match self.norm_fvar(var) {
                NormFVarResult::Fvar(f) => let_value_update_reset(e, n.clone(), f),
                NormFVarResult::Erased => LetValue::erased(),
            },
            LetValueView::Reuse {
                var,
                i,
                update_header,
                args,
            } => match self.norm_fvar(var) {
                NormFVarResult::Fvar(f) => {
                    let args = self.internalize_args(args);
                    let_value_update_reuse(e, f, i.clone(), update_header, args)
                }
                NormFVarResult::Erased => LetValue::erased(),
            },
            LetValueView::Unbox { fvar_id } => match self.norm_fvar(fvar_id) {
                NormFVarResult::Fvar(f) => let_value_update_unbox(e, f),
                NormFVarResult::Erased => LetValue::erased(),
            },
            LetValueView::Box { ty, fvar_id } => match self.norm_fvar(fvar_id) {
                NormFVarResult::Fvar(f) => let_value_update_box(e, ty.clone(), f),
                NormFVarResult::Erased => LetValue::erased(),
            },
            LetValueView::IsShared { fvar_id } => match self.norm_fvar(fvar_id) {
                NormFVarResult::Fvar(f) => let_value_update_is_shared(e, f),
                NormFVarResult::Erased => LetValue::erased(),
            },
        }
    }

    /// `Lean.Compiler.LCNF.Internalize.internalizeLetDecl`.
    pub(crate) fn internalize_let_decl(&mut self, decl: &LetDecl) -> LetDecl {
        let binder_name = self.refresh_binder_name(decl.binder_name());
        let ty = self.internalize_expr(decl.r#type());
        let value = self.internalize_let_value(decl.value());
        let fvar_id = self.mk_new_fvar_id(decl.fvar_id());
        let decl = decl
            .clone()
            .with_binder_name(binder_name)
            .with_fvar_id(fvar_id)
            .with_type(ty)
            .with_value(value);
        let pu = self.pu;
        modify_lctx(self.m, |lctx| lctx_add_let_decl(lctx, pu, decl.clone()));
        decl
    }

    /// `Lean.Compiler.LCNF.Internalize.internalizeFunDecl`.
    pub(crate) fn internalize_fun_decl(&mut self, decl: &FunDecl) -> Res<FunDecl> {
        let ty = self.internalize_expr(decl.r#type());
        let binder_name = self.refresh_binder_name(decl.binder_name());
        let params = self.internalize_params(decl.params());
        let value = self.internalize_code(decl.value())?;
        let fvar_id = self.mk_new_fvar_id(decl.fvar_id());
        let decl = FunDecl::mk(fvar_id, binder_name, params, ty, value);
        let pu = self.pu;
        modify_lctx(self.m, |lctx| lctx_add_fun_decl(lctx, pu, decl.clone()));
        Ok(decl)
    }

    /// `Lean.Compiler.LCNF.Internalize.internalizeCode`. Each case internalizes its declaration
    /// before its continuation; the spine is walked here with the internalized declarations kept
    /// on a stack, and the code is rebuilt from the end.
    pub(crate) fn internalize_code(&mut self, code: &Code) -> Res<Code> {
        let mut frames: Vec<Frame> = Vec::new();
        let mut c = code.clone();
        let mut k = loop {
            let next = match c.view() {
                CodeView::Let { decl, k } => {
                    frames.push(Frame::Let(self.internalize_let_decl(decl)));
                    k.clone()
                }
                CodeView::Fun { decl, k } => {
                    frames.push(Frame::Fun(self.internalize_fun_decl(decl)?));
                    k.clone()
                }
                CodeView::Jp { decl, k } => {
                    frames.push(Frame::Jp(self.internalize_fun_decl(decl)?));
                    k.clone()
                }
                CodeView::Return { fvar_id } => match self.norm_fvar(fvar_id) {
                    NormFVarResult::Fvar(f) => break Code::r#return(f),
                    NormFVarResult::Erased => break mk_return_erased(self.m, self.pu)?,
                },
                CodeView::Jmp { fvar_id, args } => match self.norm_fvar(fvar_id) {
                    NormFVarResult::Fvar(f) => {
                        let args = self.internalize_args(args);
                        break Code::jmp(f, args);
                    }
                    NormFVarResult::Erased => break mk_return_erased(self.m, self.pu)?,
                },
                CodeView::Unreach { r#type } => break Code::unreach(self.internalize_expr(r#type)),
                CodeView::Cases { cases } => match self.norm_fvar(cases.discr()) {
                    NormFVarResult::Fvar(discr) => {
                        let result_type = self.internalize_expr(cases.result_type());
                        let alts = self.internalize_alts(cases.alts())?;
                        break Code::cases(Cases::mk(
                            cases.type_name().clone(),
                            result_type,
                            discr,
                            alts,
                        ));
                    }
                    NormFVarResult::Erased => break mk_return_erased(self.m, self.pu)?,
                },
                CodeView::Sset {
                    fvar_id,
                    i,
                    offset,
                    y,
                    ty,
                    k,
                } => match (self.norm_fvar(fvar_id), self.norm_fvar(y)) {
                    (NormFVarResult::Fvar(f), NormFVarResult::Fvar(y)) => {
                        let ty = self.internalize_expr(ty);
                        frames.push(Frame::Sset(f, i.clone(), offset.clone(), y, ty));
                        k.clone()
                    }
                    _ => break mk_return_erased(self.m, self.pu)?,
                },
                CodeView::Uset { fvar_id, i, y, k } => {
                    match (self.norm_fvar(fvar_id), self.norm_fvar(y)) {
                        (NormFVarResult::Fvar(f), NormFVarResult::Fvar(y)) => {
                            frames.push(Frame::Uset(f, i.clone(), y));
                            k.clone()
                        }
                        _ => break mk_return_erased(self.m, self.pu)?,
                    }
                }
                CodeView::Oset { fvar_id, i, y, k } => match self.norm_fvar(fvar_id) {
                    NormFVarResult::Fvar(f) => {
                        let y = self.subst.norm_arg(y);
                        frames.push(Frame::Oset(f, i.clone(), y));
                        k.clone()
                    }
                    NormFVarResult::Erased => break mk_return_erased(self.m, self.pu)?,
                },
                CodeView::SetTag { fvar_id, cidx, k } => match self.norm_fvar(fvar_id) {
                    NormFVarResult::Fvar(f) => {
                        frames.push(Frame::SetTag(f, cidx.clone()));
                        k.clone()
                    }
                    NormFVarResult::Erased => break mk_return_erased(self.m, self.pu)?,
                },
                CodeView::Inc {
                    fvar_id,
                    n,
                    check,
                    persistent,
                    k,
                } => match self.norm_fvar(fvar_id) {
                    NormFVarResult::Fvar(f) => {
                        frames.push(Frame::Inc(f, n.clone(), check, persistent));
                        k.clone()
                    }
                    NormFVarResult::Erased => break mk_return_erased(self.m, self.pu)?,
                },
                CodeView::Dec {
                    fvar_id,
                    n,
                    check,
                    persistent,
                    objs_q,
                    k,
                } => match self.norm_fvar(fvar_id) {
                    NormFVarResult::Fvar(f) => {
                        frames.push(Frame::Dec(f, n.clone(), check, persistent, objs_q.clone()));
                        k.clone()
                    }
                    NormFVarResult::Erased => break mk_return_erased(self.m, self.pu)?,
                },
                CodeView::Del { fvar_id, k } => match self.norm_fvar(fvar_id) {
                    NormFVarResult::Fvar(f) => {
                        frames.push(Frame::Del(f));
                        k.clone()
                    }
                    NormFVarResult::Erased => break mk_return_erased(self.m, self.pu)?,
                },
            };
            c = next;
        };
        while let Some(frame) = frames.pop() {
            k = match frame {
                Frame::Let(d) => Code::r#let(d, k),
                Frame::Fun(d) => Code::fun(d, k),
                Frame::Jp(d) => Code::jp(d, k),
                Frame::Sset(f, i, offset, y, ty) => Code::sset(f, i, offset, y, ty, k),
                Frame::Uset(f, i, y) => Code::uset(f, i, y, k),
                Frame::Oset(f, i, y) => Code::oset(f, i, y, k),
                Frame::SetTag(f, cidx) => Code::set_tag(f, cidx, k),
                Frame::Inc(f, n, check, persistent) => Code::inc(f, n, check, persistent, k),
                Frame::Dec(f, n, check, persistent, objs) => {
                    Code::dec(f, n, check, persistent, objs, k)
                }
                Frame::Del(f) => Code::del(f, k),
            };
        }
        Ok(k)
    }

    /// `c.alts.mapM`: every alternative rebuilt (`Array.mapMUnsafe`: the array itself when empty).
    fn internalize_alts(&mut self, alts: &LArray<Alt>) -> Res<LArray<Alt>> {
        if alts.is_empty() {
            return Ok(alts.clone());
        }
        let mut v = Vec::with_capacity(alts.len());
        for alt in alts.iter() {
            v.push(match alt.view() {
                AltView::Alt {
                    ctor_name, params, ..
                } => {
                    let params = self.internalize_params(params);
                    let k = self.internalize_code(alt_code(alt))?;
                    Alt::alt(ctor_name.clone(), params, k)
                }
                AltView::Default { code } => Alt::default(self.internalize_code(code)?),
                AltView::CtorAlt { info, code } => {
                    Alt::ctor_alt(info.clone(), self.internalize_code(code)?)
                }
            });
        }
        Ok(LArray::from_vec(v))
    }

    /// `Decl.internalize.go`.
    pub(crate) fn internalize_decl(&mut self, decl: &Decl) -> Res<Decl> {
        let sig = decl.to_signature();
        let ty = self.internalize_expr(sig.r#type());
        let params = self.internalize_params(sig.params());
        let value = match decl.value().view() {
            DeclValueView::Code { code } => DeclValue::code(self.internalize_code(code)?),
            DeclValueView::Extern { .. } => decl.value().clone(),
        };
        let sig = sig.clone().with_type(ty).with_params(params);
        Ok(decl.clone().with_to_signature(sig).with_value(value))
    }

    /// `internalizeCodeDecl` for the declarations of pure code (`let`, `fun`, `jp`).
    pub(crate) fn internalize_code_decl(&mut self, d: &CodeDecl) -> Res<CodeDecl> {
        Ok(match d.view() {
            CodeDeclView::Let { decl } => CodeDecl::r#let(self.internalize_let_decl(decl)),
            CodeDeclView::Fun { decl } => CodeDecl::fun(self.internalize_fun_decl(decl)?),
            CodeDeclView::Jp { decl } => CodeDecl::jp(self.internalize_fun_decl(decl)?),
            _ => unreachable!("internalizeCodeDecl: an impure declaration in pure code"),
        })
    }
}

/// `Lean.Compiler.LCNF.Code.internalize`.
pub fn code_internalize(
    m: &mut CompilerM<'_>,
    pu: Purity,
    code: Code,
    s: lean_obj::Obj,
    unique_idents: bool,
) -> Res<Code> {
    let mut i = Internalize {
        m,
        pu,
        subst: Subst::over(FVarSubst::from_obj(s)),
        unique_idents,
    };
    i.internalize_code(&code)
}

/// `Lean.Compiler.LCNF.Decl.internalize`.
pub fn decl_internalize(
    m: &mut CompilerM<'_>,
    pu: Purity,
    decl: Decl,
    s: lean_obj::Obj,
    unique_idents: bool,
) -> Res<Decl> {
    let mut i = Internalize {
        m,
        pu,
        subst: Subst::over(FVarSubst::from_obj(s)),
        unique_idents,
    };
    i.internalize_decl(&decl)
}

/// `Lean.Compiler.LCNF.normalizeFVarIds decl` (`CoreM`): `decl` internalized (`CompilerM.run`, from
/// an empty state in the base phase) under a fresh name generator (`{}`: `_uniq` from 1); the
/// caller's generator is restored afterwards, as Lean's `try … finally` does.
pub fn normalize_fvar_ids(
    m: &mut lean_types::monad::CoreM<'_>,
    pu: Purity,
    decl: Decl,
) -> Res<Decl> {
    use lean_obj::Value;
    use lean_obj::closure::Closure;
    use lean_types::init::meta_types::{NameGenerator, NameGeneratorApi};
    use lean_types::lean::core_m::StateApi;
    let saved = m.with_state(|s| s.ngen().clone());
    let fresh = NameGenerator::mk(
        crate::closed!(
            Name,
            Name::str(Name::anonymous(), lean_obj::LString::new("_uniq"))
        ),
        Nat::small(1),
    );
    m.state().update(|s| s.with_ngen(fresh));
    let pu_u8 = pu as u8;
    let x = Closure::from_monadic_fn_with::<lean_types::monad::CompilerFamily>(
        vec![decl.into_obj()],
        0,
        move |m, caps, _| {
            let decl = Decl::cast_ref(&caps[0]).clone();
            let pu = if pu_u8 == Purity::Pure as u8 {
                Purity::Pure
            } else {
                Purity::Impure
            };
            let subst: lean_types::lean_std::data::hash_map::basic::HashMap<FVarId, Arg> =
                HashMapExt::empty();
            decl_internalize(m, pu, decl, subst.into_obj(), false)
                .map(Value::into_obj)
                .map_err(Value::into_obj)
        },
    );
    let st = lean_types::lean::compiler::lcnf::compiler_m::State::mk(
        lean_calls::lean::compiler::lcnf::l_ctx::DEFAULT
            .get()
            .clone(),
        Nat::small(1),
    );
    let r = lean_calls::lean::compiler::lcnf::compiler_m::run::<Decl>(
        m,
        x.into_obj(),
        st,
        lean_types::lean::compiler::lcnf::compiler_m::Phase::Base as u8,
    );
    m.state().update(|s| s.with_ngen(saved));
    r
}

/// Runs `f` on an [`Internalize`] over `InternalizeM`'s layers: the `uniqueIdents` context and
/// the substitution cell, written back afterwards (a `StateRefT` cell keeps its updates when
/// `f` throws).
fn with_internalize_m<R>(
    m: &mut lean_types::monad::InternalizeM<'_>,
    pu: Purity,
    f: impl FnOnce(&mut Internalize<'_, '_>) -> Res<R>,
) -> Res<R> {
    let unique_idents = m.val() != 0;
    let st = m.inner_mut();
    let subst: FVarSubst = st.with_state(|s| s.clone());
    let (r, subst) = {
        let mut i = Internalize {
            m: st.inner_mut(),
            pu,
            subst: Subst::over(subst),
            unique_idents,
        };
        let r = f(&mut i);
        (r, i.subst.into_lean())
    };
    st.state().update(|_| subst);
    r
}

/// `Lean.Compiler.LCNF.Internalize.internalizeParam`'s C entry (`InternalizeM`).
pub fn entry_internalize_param(
    m: &mut lean_types::monad::InternalizeM<'_>,
    pu: Purity,
    p: Param,
) -> Res<Param> {
    with_internalize_m(m, pu, |i| Ok(i.internalize_param(&p)))
}

/// `Lean.Compiler.LCNF.Internalize.internalizeCode`'s C entry (`InternalizeM`).
pub fn entry_internalize_code(
    m: &mut lean_types::monad::InternalizeM<'_>,
    pu: Purity,
    code: Code,
) -> Res<Code> {
    with_internalize_m(m, pu, |i| i.internalize_code(&code))
}

/// `Lean.Compiler.LCNF.Internalize.internalizeCodeDecl`'s C entry (`InternalizeM`).
pub fn entry_internalize_code_decl(
    m: &mut lean_types::monad::InternalizeM<'_>,
    pu: Purity,
    decl: CodeDecl,
) -> Res<CodeDecl> {
    with_internalize_m(m, pu, |i| i.internalize_code_decl(&decl))
}
