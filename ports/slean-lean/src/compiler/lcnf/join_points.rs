//! Port of `Lean.Compiler.LCNF.JoinPoints` (`src/Lean/Compiler/LCNF/JoinPoints.lean`): local
//! functions that are always fully applied in tail position become join points
//! (`JoinPointFinder`), join points take the variables they use from outer scopes as parameters
//! (`JoinPointContextExtender`), and arguments every jump passes alike move into the join point
//! (`JoinPointCommonArgs`).
//!
//! Maps whose iteration order reaches the output are Lean `Std.HashMap`s built by the same
//! operations: the finder's candidates (folded to name the join points) and the extender's
//! per-join-point parameter maps (their `toArray` orders the new parameters and arguments).
//! The other maps and sets are Rust, scoped as the readers scope them.

use crate::compiler::lcnf::basic::{
    FKey, alt_code, alt_update_code, code_update_cases, code_update_fun, code_update_jmp,
    code_update_let, code_update_return, map_mono_m,
};
use crate::compiler::lcnf::compiler_m::{CompilerTrace, FVarSubst, norm_code};
use crate::compiler::lcnf::fvar_util::{arg_for_fvar, let_value_for_fvar};
use crate::core::rt::views::ExprUpdate;
use lean_obj::{LArray, Nat, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::basic::{
    AltView, Arg, ArgView, Code, CodeView, Decl, DeclValue, DeclValueView, FunDecl, LetValue,
    LetValueView, Param, Purity,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView, FVarId};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use slean_rt::containers::hash_map::HashMapExt;
use slean_rt::containers::key::Key;

type Res<T> = Result<T, Exception>;

const PURE: u8 = Purity::Pure as u8;

/// `decl.value.mapCodeM f`.
fn map_decl_code(decl: &Decl, f: impl FnOnce(&Code) -> Res<Code>) -> Res<Decl> {
    let value = match decl.value().view() {
        DeclValueView::Code { code } => DeclValue::code(f(code)?),
        DeclValueView::Extern { .. } => decl.value().clone(),
    };
    Ok(decl.clone().with_value(value))
}

/// `decl.updateValue value` (`updateFunDeclImp` with the same type and parameters).
fn fun_decl_update_value(m: &mut CompilerM<'_>, decl: &FunDecl, value: Code) -> Res<FunDecl> {
    let (ty, params) = (decl.r#type().clone(), decl.params().clone());
    crate::compiler::lcnf::compiler_m_ports::entries::update_fun_decl_imp(
        m,
        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
        decl.clone(),
        ty,
        params,
        value,
    )
}

// --- FVarUtil's `mapFVarM` (the extender's `goFVar`), with Lean's `update!` identities.

/// `Expr.mapFVarM`.
fn expr_map_fvar(e: &Expr, f: &mut impl FnMut(&FVarId) -> Res<FVarId>) -> Res<Expr> {
    if !e.has_fvar() {
        return Ok(e.clone());
    }
    Ok(match e.view() {
        ExprView::App { r#fn, arg } => {
            let f2 = expr_map_fvar(r#fn, f)?;
            let a2 = expr_map_fvar(arg, f)?;
            e.update_app(f2, a2)
        }
        ExprView::Fvar { fvar_id } => {
            let id = f(fvar_id)?;
            if id.as_obj().ptr_eq(fvar_id.as_obj()) {
                e.clone()
            } else {
                Expr::fvar(id)
            }
        }
        ExprView::Lam {
            binder_type, body, ..
        } => {
            let t = expr_map_fvar(binder_type, f)?;
            let b = expr_map_fvar(body, f)?;
            e.update_lambda(t, b)
        }
        ExprView::ForallE {
            binder_type, body, ..
        } => {
            let t = expr_map_fvar(binder_type, f)?;
            let b = expr_map_fvar(body, f)?;
            e.update_forall(t, b)
        }
        _ => e.clone(),
    })
}

/// `Arg.mapFVarM`.
fn arg_map_fvar(a: &Arg, f: &mut impl FnMut(&FVarId) -> Res<FVarId>) -> Res<Arg> {
    Ok(match a.view() {
        ArgView::Erased => Arg::erased(),
        ArgView::Type { expr } => {
            let e = expr_map_fvar(expr, f)?;
            if e.as_obj().ptr_eq(expr.as_obj()) {
                a.clone()
            } else {
                Arg::r#type(e)
            }
        }
        ArgView::Fvar { fvar_id } => {
            let id = f(fvar_id)?;
            if id.as_obj().ptr_eq(fvar_id.as_obj()) {
                a.clone()
            } else {
                Arg::fvar(id)
            }
        }
    })
}

/// `args.mapM (mapFVarM f)`: the same array when empty, a new one otherwise (the array is
/// shared, so `mapMUnsafe`'s writes copy it).
fn args_map_fvar(
    args: &LArray<Arg>,
    f: &mut impl FnMut(&FVarId) -> Res<FVarId>,
) -> Res<LArray<Arg>> {
    if args.is_empty() {
        return Ok(args.clone());
    }
    let v: Vec<Arg> = args
        .iter()
        .map(|a| arg_map_fvar(a, f))
        .collect::<Res<_>>()?;
    Ok(LArray::from_vec(v))
}

/// `LetValue.mapFVarM` (pure values).
fn let_value_map_fvar(e: &LetValue, f: &mut impl FnMut(&FVarId) -> Res<FVarId>) -> Res<LetValue> {
    Ok(match e.view() {
        LetValueView::Lit { .. } | LetValueView::Erased => e.clone(),
        LetValueView::Proj {
            type_name,
            idx,
            r#struct,
        } => {
            let id = f(r#struct)?;
            if id.as_obj().ptr_eq(r#struct.as_obj()) {
                e.clone()
            } else {
                LetValue::proj(type_name.clone(), idx.clone(), id)
            }
        }
        LetValueView::Const {
            decl_name,
            us,
            args,
        } => {
            let args2 = args_map_fvar(args, f)?;
            if args2.as_obj().ptr_eq(args.as_obj()) {
                e.clone()
            } else {
                LetValue::r#const(decl_name.clone(), us.clone(), args2)
            }
        }
        LetValueView::Fvar { fvar_id, args } => {
            let id = f(fvar_id)?;
            let args2 = args_map_fvar(args, f)?;
            if id.as_obj().ptr_eq(fvar_id.as_obj()) && args2.as_obj().ptr_eq(args.as_obj()) {
                e.clone()
            } else {
                LetValue::fvar(id, args2)
            }
        }
        _ => unreachable!("JoinPoints: an impure value"),
    })
}

// --- JoinPointFinder

/// `JoinPointFinder.FindCtx`; `scope` (only looked up) is restored after each `fun`'s
/// continuation.
struct Find {
    definition_depth: usize,
    scope: FxHashMap<FKey, usize>,
    current_function: Option<FVarId>,
    /// `FindState.candidates`, as Lean builds it (its order names the join points), with each
    /// candidate's arity.
    candidates: HashMap<FVarId, Nat>,
    /// `CandidateInfo.associated` of each candidate.
    associated: FxHashMap<FKey, Vec<FVarId>>,
}

impl Find {
    /// `eraseCandidate`: the candidate and, recursively, the ones relying on it.
    fn erase_candidate(&mut self, f: &FVarId) {
        let mut stack = vec![f.clone()];
        while let Some(f) = stack.pop() {
            if self.candidates.get(&f).is_none() {
                continue;
            }
            let c = std::mem::replace(&mut self.candidates, HashMapExt::empty());
            self.candidates = c.erase(&f);
            if let Some(assoc) = self.associated.get(&FKey(f.clone())) {
                stack.extend(assoc.iter().rev().cloned());
            }
        }
    }

    fn remove_candidates_in_arg(&mut self, a: &Arg) {
        let _ = arg_for_fvar::<()>(a, &mut |f| {
            self.erase_candidate(f);
            Ok(())
        });
    }

    fn remove_candidates_in_let_value(&mut self, e: &LetValue) {
        let _ = let_value_for_fvar::<()>(e, &mut |f| {
            self.erase_candidate(f);
            Ok(())
        });
    }

    /// `addDependency src target`: recorded only while `target` is a candidate (`modify`).
    fn add_dependency(&mut self, src: &FVarId, target: &FVarId) {
        if self.candidates.get(target).is_none() {
            return;
        }
        let assoc = self.associated.entry(FKey(target.clone())).or_default();
        if !assoc.iter().any(|a| a.key_eq(src)) {
            assoc.push(src.clone());
        }
    }

    /// `find.go`.
    fn go(&mut self, m: &mut CompilerM<'_>, code: &Code) -> Res<()> {
        let mut c = code;
        let mut restore: Vec<(FKey, Option<usize>)> = Vec::new();
        let r = loop {
            match c.view() {
                CodeView::Let { decl, k } => {
                    if let (
                        CodeView::Return { fvar_id: val_id },
                        LetValueView::Fvar { fvar_id, args },
                    ) = (k.view(), decl.value().view())
                    {
                        for a in args.iter() {
                            self.remove_candidates_in_arg(a);
                        }
                        if let Some(arity) = self.candidates.get(fvar_id).cloned() {
                            if !val_id.key_eq(decl.fvar_id()) || Nat::small(args.len()) != arity {
                                self.erase_candidate(fvar_id);
                            } else {
                                let curr_depth = self.definition_depth;
                                // `scope.get!`.
                                let callee_depth =
                                    self.scope.get(&FKey(fvar_id.clone())).copied().unwrap_or(0);
                                if curr_depth == callee_depth {
                                } else if callee_depth + 1 == curr_depth {
                                    let current =
                                        self.current_function.clone().expect("currentFunction");
                                    self.add_dependency(fvar_id, &current);
                                } else {
                                    self.erase_candidate(fvar_id);
                                }
                            }
                        }
                        break Ok(());
                    }
                    self.remove_candidates_in_let_value(decl.value());
                    c = k;
                }
                CodeView::Fun { decl, k } => {
                    // `addCandidate`.
                    let cs = std::mem::replace(&mut self.candidates, HashMapExt::empty());
                    self.candidates =
                        cs.insert(decl.fvar_id().clone(), Nat::small(decl.params().len()));
                    self.associated.remove(&FKey(decl.fvar_id().clone()));
                    // `withFnBody`.
                    let saved = (self.definition_depth, self.current_function.clone());
                    self.definition_depth += 1;
                    self.current_function = Some(decl.fvar_id().clone());
                    let r = self.go(m, decl.value());
                    (self.definition_depth, self.current_function) = saved;
                    if let Err(e) = r {
                        break Err(e);
                    }
                    // `withFnDefined`, for the rest of the walk.
                    let key = FKey(decl.fvar_id().clone());
                    let old = self.scope.insert(key.clone(), self.definition_depth);
                    restore.push((key, old));
                    c = k;
                }
                CodeView::Jp { decl, k } => {
                    if let Err(e) = self.go(m, decl.value()) {
                        break Err(e);
                    }
                    c = k;
                }
                CodeView::Jmp { args, .. } => {
                    for a in args.iter() {
                        self.remove_candidates_in_arg(a);
                    }
                    break Ok(());
                }
                CodeView::Return { fvar_id } => {
                    self.erase_candidate(fvar_id);
                    break Ok(());
                }
                CodeView::Cases { cases } => {
                    let mut r = Ok(());
                    for alt in cases.alts().iter() {
                        r = self.go(m, alt_code(alt));
                        if r.is_err() {
                            break;
                        }
                    }
                    break r;
                }
                CodeView::Unreach { .. } => break Ok(()),
                _ => unreachable!("JoinPoints: impure code"),
            }
        };
        for (key, old) in restore.into_iter().rev() {
            match old {
                Some(v) => self.scope.insert(key, v),
                None => self.scope.remove(&key),
            };
        }
        r
    }
}

/// `JoinPointFinder.replace.go`: `replace` maps each candidate to its join point name.
fn replace_go(m: &mut CompilerM<'_>, ctx: &FxHashMap<FKey, Name>, code: &Code) -> Res<Code> {
    enum Pending {
        Let(Code, lean_types::lean::compiler::lcnf::basic::LetDecl),
        Fun(Code, FunDecl),
        NewJp(FunDecl),
    }
    let mut pending = Vec::new();
    let mut c = code.clone();
    let mut k = loop {
        match c.view() {
            CodeView::Let { decl, k } => {
                if let (
                    CodeView::Return { fvar_id: val_id },
                    LetValueView::Fvar { fvar_id, args },
                ) = (k.view(), decl.value().view())
                {
                    if val_id.key_eq(decl.fvar_id()) && ctx.contains_key(&FKey(fvar_id.clone())) {
                        crate::compiler::lcnf::compiler_m_ports::entries::erase_let_decl(
                            m,
                            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                            decl,
                        )?;
                        break Code::jmp(fvar_id.clone(), args.clone());
                    }
                    break c.clone();
                }
                pending.push(Pending::Let(c.clone(), decl.clone()));
                let k = k.clone();
                c = k;
            }
            CodeView::Fun { decl, k } => {
                if let Some(replacement) = ctx.get(&FKey(decl.fvar_id().clone())) {
                    let new_value = replace_go(m, ctx, decl.value())?;
                    let new_decl = FunDecl::mk(
                        decl.fvar_id().clone(),
                        replacement.clone(),
                        decl.params().clone(),
                        decl.r#type().clone(),
                        new_value,
                    );
                    let d2 = new_decl.clone();
                    crate::compiler::lcnf::lctx_store::add_fun_decl(m, Purity::Pure, d2);
                    pending.push(Pending::NewJp(new_decl));
                } else {
                    let new_value = replace_go(m, ctx, decl.value())?;
                    let new_decl = fun_decl_update_value(m, decl, new_value)?;
                    pending.push(Pending::Fun(c.clone(), new_decl));
                }
                let k = k.clone();
                c = k;
            }
            CodeView::Jp { decl, k } => {
                let new_value = replace_go(m, ctx, decl.value())?;
                let new_decl = fun_decl_update_value(m, decl, new_value)?;
                pending.push(Pending::Fun(c.clone(), new_decl));
                let k = k.clone();
                c = k;
            }
            CodeView::Cases { cases } => {
                let alts = map_mono_m(cases.alts(), |alt| {
                    Ok(alt_update_code(alt, replace_go(m, ctx, alt_code(alt))?))
                })?;
                break code_update_cases(
                    &c,
                    cases.result_type().clone(),
                    cases.discr().clone(),
                    alts,
                );
            }
            CodeView::Jmp { .. } | CodeView::Return { .. } | CodeView::Unreach { .. } => {
                break c.clone();
            }
            _ => unreachable!("JoinPoints: impure code"),
        }
    };
    while let Some(p) = pending.pop() {
        k = match p {
            Pending::Let(node, decl) => code_update_let(&node, decl, k),
            Pending::Fun(node, decl) => code_update_fun(&node, decl, k),
            Pending::NewJp(decl) => Code::jp(decl, k),
        };
    }
    Ok(k)
}

/// `Lean.Compiler.LCNF.Decl.findJoinPoints` (`findJoinPoints?` with the declaration itself for
/// `none`).
#[lean_obj::lean_export("Lean.Compiler.LCNF.Decl.findJoinPoints", boxed)]
pub fn decl_find_join_points(m: &mut CompilerM<'_>, decl: Decl) -> Res<Decl> {
    let mut f = Find {
        definition_depth: 0,
        scope: FxHashMap::default(),
        current_function: None,
        candidates: HashMapExt::empty(),
        associated: FxHashMap::default(),
    };
    if let DeclValueView::Code { code } = decl.value().view() {
        f.go(m, code)?;
    }
    let size = f.candidates.size();
    let c = Name::str(
        Name::str(Name::anonymous(), lean_obj::LString::new("Compiler")),
        lean_obj::LString::new("findJoinPoints"),
    );
    if crate::core::rt::trace::is_tracing_enabled_for(m.inner(), &c) {
        let msg = crate::m!(
            "Found ",
            size,
            " jp candidates for ",
            decl.to_signature().name().clone()
        );
        crate::core::rt::trace::add_trace(&mut CompilerTrace(m), &c, msg)?;
    }
    if size == 0 {
        return Ok(decl);
    }
    // `state.candidates.foldM (init := ∅) mapper`: fresh names in the map's order.
    let names: Vec<FVarId> = f.candidates.fold(Vec::new(), |mut acc, k, _| {
        acc.push(k.clone());
        acc
    });
    let mut ctx: FxHashMap<FKey, Name> = FxHashMap::default();
    for k in names {
        let n = crate::compiler::lcnf::compiler_m_ports::entries::mk_fresh_jp_name(m)?;
        ctx.insert(FKey(k), n);
    }
    map_decl_code(&decl, |code| replace_go(m, &ctx, code))
}

// --- JoinPointContextExtender

/// `ExtendContext`, `ExtendState` and `ScopeM`'s scope.
struct Extend {
    current_jp: Option<FVarId>,
    candidates: FxHashSet<FKey>,
    /// `fvarMap`: each join point's map from outer variables to its new parameters, as Lean
    /// builds it (`toArray` orders the parameters and arguments).
    fvar_map: FxHashMap<FKey, HashMap<FVarId, Param>>,
    scope: FxHashSet<FKey>,
    /// The keys [`Extend::scope_insert`] added to `scope`, in order: a backtracking scope removes its
    /// own (an undo trail; Lean's scope is persistent, a copy of ours per alternative was O(scope)).
    trail: Vec<FKey>,
}

impl Extend {
    /// `scope.insert k`, noted on the trail when new.
    fn scope_insert(&mut self, k: FKey) {
        if self.scope.insert(k.clone()) {
            self.trail.push(k);
        }
    }

    /// `fvarMap[jp]!`.
    fn translator(&self, jp: &FVarId) -> HashMap<FVarId, Param> {
        self.fvar_map
            .get(&FKey(jp.clone()))
            .cloned()
            .unwrap_or_else(HashMapExt::empty)
    }

    /// `replaceFVar`.
    fn replace_fvar(&self, f: &FVarId) -> FVarId {
        if self.candidates.contains(&FKey(f.clone())) {
            if let Some(jp) = &self.current_jp {
                if let Some(p) = self.fvar_map.get(&FKey(jp.clone())).and_then(|t| t.get(f)) {
                    return p.fvar_id().clone();
                }
            }
        }
        f.clone()
    }

    /// `extendByIfNecessary`.
    fn extend_by_if_necessary(&mut self, m: &mut CompilerM<'_>, f: &FVarId) -> Res<()> {
        let Some(jp) = &self.current_jp else {
            return Ok(());
        };
        let key = FKey(f.clone());
        let jp_key = FKey(jp.clone());
        if !self.scope.contains(&key)
            && self.candidates.contains(&key)
            && self
                .fvar_map
                .get(&jp_key)
                .is_none_or(|t| t.get(f).is_none())
        {
            let ty = crate::compiler::lcnf::compiler_m_ports::entries::get_type(m, f.clone())?;
            let p = crate::compiler::lcnf::compiler_m_ports::entries::mk_aux_param(
                m,
                lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                ty,
                false,
            )?;
            // (taken out, so the insert is in place)
            let translator = self
                .fvar_map
                .remove(&jp_key)
                .unwrap_or_else(HashMapExt::empty);
            self.fvar_map
                .insert(jp_key, translator.insert(f.clone(), p));
        }
        Ok(())
    }

    /// `goFVar`.
    fn go_fvar(&mut self, m: &mut CompilerM<'_>, f: &FVarId) -> Res<FVarId> {
        self.extend_by_if_necessary(m, f)?;
        Ok(self.replace_fvar(f))
    }

    /// `withNewCandidates` (inside a join point only, the variables also enter the scope).
    fn with_new_candidates<R>(&mut self, fvars: &[FVarId], x: impl FnOnce(&mut Self) -> R) -> R {
        if self.current_jp.is_none() {
            return x(self);
        }
        let mut added = Vec::new();
        for f in fvars {
            let key = FKey(f.clone());
            self.scope_insert(key.clone());
            if self.candidates.insert(key.clone()) {
                added.push(key);
            }
        }
        let r = x(self);
        for key in added {
            self.candidates.remove(&key);
        }
        r
    }

    /// `ScopeM.withNewScope`: an empty scope for `x`, then the previous one.
    fn with_new_scope<R>(&mut self, x: impl FnOnce(&mut Self) -> R) -> R {
        let saved = (
            std::mem::take(&mut self.scope),
            std::mem::take(&mut self.trail),
        );
        let r = x(self);
        (self.scope, self.trail) = saved;
        r
    }

    /// `ScopeM.withBackTrackingScope`: what `x` adds to the scope leaves it afterwards.
    fn with_back_tracking_scope<R>(&mut self, x: impl FnOnce(&mut Self) -> R) -> R {
        let mark = self.trail.len();
        let r = x(self);
        for k in self.trail.drain(mark..) {
            self.scope.remove(&k);
        }
        r
    }

    /// `mergeJpContextIfNecessary`.
    fn merge_jp_context_if_necessary(&mut self, m: &mut CompilerM<'_>, jp: &FVarId) -> Res<()> {
        if self.current_jp.is_none() {
            return Ok(());
        }
        let fvars: Vec<FVarId> = self.translator(jp).fold(Vec::new(), |mut acc, k, _| {
            acc.push(k.clone());
            acc
        });
        for f in fvars {
            self.extend_by_if_necessary(m, &f)?;
        }
        Ok(())
    }

    /// `extend.go`: the declarations of the spine are handled in order, each in scope (and a
    /// candidate) for the rest of the spine, which `go` walks iteratively.
    fn go(&mut self, m: &mut CompilerM<'_>, code: &Code) -> Res<Code> {
        let mut pending: Vec<SpinePending> = Vec::new();
        let mut added: Vec<FKey> = Vec::new();
        let r = self.go_spine(m, code, &mut pending, &mut added);
        for key in added.into_iter().rev() {
            self.candidates.remove(&key);
        }
        let mut k = r?;
        while let Some(p) = pending.pop() {
            k = match p {
                SpinePending::Let(node, decl) => code_update_let(&node, decl, k),
                SpinePending::Fun(node, decl) => code_update_fun(&node, decl, k),
            };
        }
        Ok(k)
    }

    /// `withNewCandidate fvar` for the rest of the spine: in scope from now on, and a candidate
    /// (inside a join point) until the spine's end.
    fn new_candidate(&mut self, f: &FVarId, added: &mut Vec<FKey>) {
        self.scope_insert(FKey(f.clone()));
        if self.current_jp.is_some() {
            let key = FKey(f.clone());
            if self.candidates.insert(key.clone()) {
                added.push(key);
            }
        }
    }

    fn go_spine(
        &mut self,
        m: &mut CompilerM<'_>,
        code: &Code,
        pending: &mut Vec<SpinePending>,
        added: &mut Vec<FKey>,
    ) -> Res<Code> {
        let mut c = code.clone();
        loop {
            match c.view() {
                CodeView::Let { decl, k } => {
                    let value = let_value_map_fvar(decl.value(), &mut |f| self.go_fvar(m, f))?;
                    let ty = decl.r#type().clone();
                    let decl2 =
                        crate::compiler::lcnf::compiler_m_ports::entries::update_let_decl_imp(
                            m,
                            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                            decl.clone(),
                            ty,
                            value,
                        )?;
                    self.new_candidate(decl2.fvar_id(), added);
                    pending.push(SpinePending::Let(c.clone(), decl2));
                    let k = k.clone();
                    c = k;
                }
                CodeView::Jp { decl, k } => {
                    // `withNewJpScope`.
                    let saved_jp = self.current_jp.replace(decl.fvar_id().clone());
                    self.fvar_map
                        .insert(FKey(decl.fvar_id().clone()), HashMapExt::empty());
                    let params: Vec<FVarId> =
                        decl.params().iter().map(|p| p.fvar_id().clone()).collect();
                    let r = self.with_new_scope(|s| {
                        s.with_new_candidates(&params, |s| -> Res<FunDecl> {
                            let value = s.go(m, decl.value())?;
                            let additional: Vec<Param> =
                                s.translator(decl.fvar_id())
                                    .fold(Vec::new(), |mut acc, _, p| {
                                        acc.push(p.clone());
                                        acc
                                    });
                            let new_type =
                                additional
                                    .iter()
                                    .rev()
                                    .fold(decl.r#type().clone(), |acc, p| {
                                        Expr::forall_e(
                                            p.binder_name().clone(),
                                            p.r#type().clone(),
                                            acc,
                                            BinderInfo::Default,
                                        )
                                    });
                            // `additionalParams ++ decl.params`: a new array.
                            let mut new_params = additional;
                            new_params.extend(decl.params().iter().cloned());
                            crate::compiler::lcnf::compiler_m_ports::entries::update_fun_decl_imp(
                                m,
                                lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                                decl.clone(),
                                new_type,
                                LArray::from_vec(new_params),
                                value,
                            )
                        })
                    });
                    self.current_jp = saved_jp;
                    let decl2 = r?;
                    self.merge_jp_context_if_necessary(m, decl2.fvar_id())?;
                    self.new_candidate(decl2.fvar_id(), added);
                    pending.push(SpinePending::Fun(c.clone(), decl2));
                    let k = k.clone();
                    c = k;
                }
                CodeView::Fun { decl, k } => {
                    // `withNewFunScope`.
                    let saved_jp = self.current_jp.take();
                    let saved_candidates = std::mem::take(&mut self.candidates);
                    let r = self.with_new_scope(|s| {
                        let value = s.go(m, decl.value())?;
                        fun_decl_update_value(m, decl, value)
                    });
                    self.current_jp = saved_jp;
                    self.candidates = saved_candidates;
                    let decl2 = r?;
                    self.new_candidate(decl2.fvar_id(), added);
                    pending.push(SpinePending::Fun(c.clone(), decl2));
                    let k = k.clone();
                    c = k;
                }
                CodeView::Cases { cases } => {
                    self.extend_by_if_necessary(m, cases.discr())?;
                    let discr = self.replace_fvar(cases.discr());
                    let alts = map_mono_m(cases.alts(), |alt| {
                        let params: Vec<FVarId> = match alt.view() {
                            AltView::Alt { params, .. } => {
                                params.iter().map(|p| p.fvar_id().clone()).collect()
                            }
                            _ => Vec::new(),
                        };
                        self.with_back_tracking_scope(|s| {
                            s.with_new_candidates(&params, |s| {
                                Ok(alt_update_code(alt, s.go(m, alt_code(alt))?))
                            })
                        })
                    })?;
                    return Ok(code_update_cases(
                        &c,
                        cases.result_type().clone(),
                        discr,
                        alts,
                    ));
                }
                CodeView::Jmp { fvar_id, args } => {
                    let new_args = args_map_fvar(args, &mut |f| self.go_fvar(m, f))?;
                    let additional: Vec<FVarId> =
                        self.translator(fvar_id).fold(Vec::new(), |mut acc, k, _| {
                            acc.push(k.clone());
                            acc
                        });
                    let mut all: Vec<Arg> = Vec::new();
                    if self.current_jp.is_some() {
                        for f in &additional {
                            all.push(Arg::fvar(self.go_fvar(m, f)?));
                        }
                    } else {
                        all.extend(additional.into_iter().map(Arg::fvar));
                    }
                    all.extend(new_args.iter().cloned());
                    return Ok(code_update_jmp(&c, fvar_id.clone(), LArray::from_vec(all)));
                }
                CodeView::Return { fvar_id } => {
                    self.extend_by_if_necessary(m, fvar_id)?;
                    return Ok(code_update_return(&c, self.replace_fvar(fvar_id)));
                }
                CodeView::Unreach { .. } => return Ok(c.clone()),
                _ => unreachable!("JoinPoints: impure code"),
            }
        }
    }
}

/// A spine declaration waiting for its continuation.
enum SpinePending {
    Let(Code, lean_types::lean::compiler::lcnf::basic::LetDecl),
    Fun(Code, FunDecl),
}

/// `Lean.Compiler.LCNF.Decl.extendJoinPointContext` (`JoinPointContextExtender.extend`).
#[lean_obj::lean_export("Lean.Compiler.LCNF.Decl.extendJoinPointContext", boxed)]
pub fn decl_extend_join_point_context(m: &mut CompilerM<'_>, decl: Decl) -> Res<Decl> {
    let mut s = Extend {
        current_jp: None,
        candidates: FxHashSet::default(),
        fvar_map: FxHashMap::default(),
        scope: FxHashSet::default(),
        trail: Vec::new(),
    };
    let decl = map_decl_code(&decl, |code| s.go(m, code))?;
    crate::compiler::lcnf::pull_fun_decls::decl_pull_fun_decls(m, decl)
}

// --- JoinPointCommonArgs

/// `ReduceAnalysisM`'s context, state and scope.
struct Analysis {
    /// `jpScopes`: the scope at each join point's definition, as the scope instance and the stamp
    /// it had there: a variable is in it when it entered that instance before (instances only
    /// grow, and each variable enters once), so no copy of the scope is kept per join point.
    jp_scopes: FxHashMap<FKey, (u32, u64)>,
    /// `jpJmpArgs`: for each join point, the arguments all its jumps so far pass alike.
    jp_jmp_args: FxHashMap<FKey, FVarSubst>,
    /// The current scope instance (`withNewScope` starts a fresh one), the instances made so far,
    /// and the stamps given so far.
    scope_id: u32,
    scopes: u32,
    stamp: u64,
    /// Each variable in scope: the instance it entered and its stamp there.
    entered: FxHashMap<FKey, (u32, u64)>,
}

impl Analysis {
    fn with_new_scope<R>(&mut self, x: impl FnOnce(&mut Self) -> R) -> R {
        self.scopes += 1;
        let saved = std::mem::replace(&mut self.scope_id, self.scopes);
        let r = x(self);
        self.scope_id = saved;
        r
    }

    /// `scope.insert k`: `k` enters the current instance.
    fn enter(&mut self, k: FKey) {
        self.stamp += 1;
        self.entered.insert(k, (self.scope_id, self.stamp));
    }

    /// `goAnalyzeFunDecl`.
    fn fun_decl(&mut self, m: &mut CompilerM<'_>, decl: &FunDecl) -> Res<()> {
        self.with_new_scope(|s| {
            for p in decl.params().iter() {
                s.enter(FKey(p.fvar_id().clone()));
            }
            s.go(m, decl.value())
        })
    }

    /// `goAnalyze`.
    fn go(&mut self, m: &mut CompilerM<'_>, code: &Code) -> Res<()> {
        let mut c = code;
        let mut restore: Vec<(FKey, Option<(u32, u64)>)> = Vec::new();
        let r = loop {
            match c.view() {
                CodeView::Let { decl, k } => {
                    self.enter(FKey(decl.fvar_id().clone()));
                    c = k;
                }
                CodeView::Jp { decl, k } => {
                    if let Err(e) = self.fun_decl(m, decl) {
                        break Err(e);
                    }
                    // `withReader (jpScopes.insert decl.fvarId scope)` for the rest of the walk.
                    let key = FKey(decl.fvar_id().clone());
                    let old = self
                        .jp_scopes
                        .insert(key.clone(), (self.scope_id, self.stamp));
                    restore.push((key, old));
                    self.enter(FKey(decl.fvar_id().clone()));
                    c = k;
                }
                CodeView::Fun { decl, k } => {
                    if let Err(e) = self.fun_decl(m, decl) {
                        break Err(e);
                    }
                    self.enter(FKey(decl.fvar_id().clone()));
                    c = k;
                }
                CodeView::Cases { cases } => {
                    let mut r = Ok(());
                    for alt in cases.alts().iter() {
                        r = self.with_new_scope(|s| {
                            if let AltView::Alt { params, .. } = alt.view() {
                                for p in params.iter() {
                                    s.enter(FKey(p.fvar_id().clone()));
                                }
                            }
                            s.go(m, alt_code(alt))
                        });
                        if r.is_err() {
                            break;
                        }
                    }
                    break r;
                }
                CodeView::Jmp { fvar_id, args } => {
                    break self.jmp(m, fvar_id, args);
                }
                CodeView::Return { .. } | CodeView::Unreach { .. } => break Ok(()),
                _ => unreachable!("JoinPoints: impure code"),
            }
        };
        for (key, old) in restore.into_iter().rev() {
            match old {
                Some(v) => self.jp_scopes.insert(key, v),
                None => self.jp_scopes.remove(&key),
            };
        }
        r
    }

    /// `goAnalyze`'s `jmp` case.
    fn jmp(&mut self, m: &mut CompilerM<'_>, f: &FVarId, args: &LArray<Arg>) -> Res<()> {
        let decl = crate::compiler::lcnf::compiler_m_ports::entries::get_fun_decl(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
            f.clone(),
        )?;
        let key = FKey(f.clone());
        if let Some(known) = self.jp_jmp_args.get(&key).cloned() {
            let mut new_args = known;
            for (param, arg) in decl.params().iter().zip(args.iter()) {
                if let Some(known_val) = new_args.get(param.fvar_id()) {
                    if !::lean_types::lean::compiler::lcnf::basic::lean_compiler_lcnf_inst_beq_arg_beq::<crate::data::derive_rt::Rt, _>(PURE, arg, known_val) {
                        new_args = new_args.erase(param.fvar_id());
                    }
                }
            }
            self.jp_jmp_args.insert(key, new_args);
        } else {
            // `isInJpScope`: `jpScopes.get!`.
            let at = self.jp_scopes.get(&key).copied();
            let entered = &self.entered;
            let mut interesting: FVarSubst = HashMapExt::empty();
            for (param, arg) in decl.params().iter().zip(args.iter()) {
                let in_scope = arg_for_fvar::<()>(arg, &mut |v| {
                    if at.is_some_and(|(id, st)| {
                        entered
                            .get(&FKey(v.clone()))
                            .is_some_and(|&(vid, vst)| vid == id && vst < st)
                    }) {
                        Ok(())
                    } else {
                        Err(())
                    }
                })
                .is_ok();
                if in_scope {
                    interesting = interesting.insert(param.fvar_id().clone(), arg.clone());
                }
            }
            self.jp_jmp_args.insert(key, interesting);
        }
        Ok(())
    }
}

/// `goReduce`, walking the spine iteratively. A reduced join point is updated after its
/// continuation is reduced, as Lean orders it.
fn reduce_go(m: &mut CompilerM<'_>, a: &FxHashMap<FKey, FVarSubst>, code: &Code) -> Res<Code> {
    enum Pending {
        Let(Code, lean_types::lean::compiler::lcnf::basic::LetDecl),
        Fun(Code, FunDecl),
        Jp(Code, FunDecl, Expr, LArray<Param>, Code),
    }
    let mut pending = Vec::new();
    let mut c = code.clone();
    let mut k = loop {
        match c.view() {
            CodeView::Jp { decl, k } => {
                let Some(reducible) = a.get(&FKey(decl.fvar_id().clone())) else {
                    pending.push(Pending::Fun(c.clone(), decl.clone()));
                    let k = k.clone();
                    c = k;
                    continue;
                };
                // `decl.params.filterM`: a new array, or the module's `#[]` when none is kept.
                let mut kept: Vec<Param> = Vec::new();
                for p in decl.params().iter() {
                    if reducible.get(p.fvar_id()).is_some() {
                        crate::compiler::lcnf::compiler_m_ports::entries::erase_param(
                            m,
                            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                            p,
                        )?;
                    } else {
                        kept.push(p.clone());
                    }
                }
                let new_params = if kept.is_empty() {
                    crate::compiler::closed!(LArray<Param>, LArray::new())
                } else {
                    LArray::from_vec(kept)
                };
                let new_value = reduce_go(m, a, decl.value())?;
                let new_value = norm_code(m, reducible, &new_value, false)?;
                let new_type = if new_params.len() != decl.params().len() {
                    let ty = crate::compiler::lcnf::infer_type::entries::code_infer_type(
                        m,
                        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                        new_value.clone(),
                    )?;
                    crate::compiler::lcnf::reduce_arity::mk_forall_params(m, &new_params, ty)?
                } else {
                    decl.r#type().clone()
                };
                pending.push(Pending::Jp(
                    c.clone(),
                    decl.clone(),
                    new_type,
                    new_params,
                    new_value,
                ));
                let k = k.clone();
                c = k;
            }
            CodeView::Jmp { fvar_id, args } => {
                // `jpJmpArgs.get!`.
                let empty: FVarSubst = HashMapExt::empty();
                let reducible = a.get(&FKey(fvar_id.clone())).unwrap_or(&empty);
                let decl = crate::compiler::lcnf::compiler_m_ports::entries::get_fun_decl(
                    m,
                    lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                    fvar_id.clone(),
                )?;
                // `decl.params.zip args |>.filter … |>.map Prod.snd`: the module's `#[]` when
                // none is kept.
                let kept: Vec<Arg> = decl
                    .params()
                    .iter()
                    .zip(args.iter())
                    .filter(|(p, _)| reducible.get(p.fvar_id()).is_none())
                    .map(|(_, a)| a.clone())
                    .collect();
                let new_args = if kept.is_empty() {
                    crate::compiler::closed!(LArray<Arg>, LArray::new())
                } else {
                    LArray::from_vec(kept)
                };
                break code_update_jmp(&c, fvar_id.clone(), new_args);
            }
            CodeView::Let { decl, k } => {
                pending.push(Pending::Let(c.clone(), decl.clone()));
                let k = k.clone();
                c = k;
            }
            CodeView::Fun { decl, k } => {
                let value = reduce_go(m, a, decl.value())?;
                let decl = fun_decl_update_value(m, decl, value)?;
                pending.push(Pending::Fun(c.clone(), decl));
                let k = k.clone();
                c = k;
            }
            CodeView::Cases { cases } => {
                let alts = map_mono_m(cases.alts(), |alt| {
                    Ok(alt_update_code(alt, reduce_go(m, a, alt_code(alt))?))
                })?;
                break code_update_cases(
                    &c,
                    cases.result_type().clone(),
                    cases.discr().clone(),
                    alts,
                );
            }
            CodeView::Return { .. } | CodeView::Unreach { .. } => break c.clone(),
            _ => unreachable!("JoinPoints: impure code"),
        }
    };
    while let Some(p) = pending.pop() {
        k = match p {
            Pending::Let(node, decl) => code_update_let(&node, decl, k),
            Pending::Fun(node, decl) => code_update_fun(&node, decl, k),
            Pending::Jp(node, decl, new_type, new_params, new_value) => {
                let decl = crate::compiler::lcnf::compiler_m_ports::entries::update_fun_decl_imp(
                    m,
                    lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                    decl,
                    new_type,
                    new_params,
                    new_value,
                )?;
                code_update_fun(&node, decl, k)
            }
        };
    }
    Ok(k)
}

/// `Lean.Compiler.LCNF.Decl.commonJoinPointArgs` (`JoinPointCommonArgs.reduce`).
#[lean_obj::lean_export("Lean.Compiler.LCNF.Decl.commonJoinPointArgs", boxed)]
pub fn decl_common_join_point_args(m: &mut CompilerM<'_>, decl: Decl) -> Res<Decl> {
    let mut an = Analysis {
        jp_scopes: FxHashMap::default(),
        jp_jmp_args: FxHashMap::default(),
        scope_id: 0,
        scopes: 0,
        stamp: 0,
        entered: FxHashMap::default(),
    };
    if let DeclValueView::Code { code } = decl.value().view() {
        an.go(m, code)?;
    }
    let jp_jmp_args = an.jp_jmp_args;
    map_decl_code(&decl, |code| reduce_go(m, &jp_jmp_args, code))
}

lean_obj::import! {
    /// `Decl.commonJoinPointArgs` as a closure over its exported entry.
    pub pap fn decl_common_join_point_args_closure() -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_Decl_commonJoinPointArgs___boxed" / 6;
}

/// `commonJoinPointArgs : Pass := .mkPerDeclaration `commonJoinPointArgs .mono
/// Decl.commonJoinPointArgs`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.commonJoinPointArgs",
    module = "Lean.Compiler.LCNF.JoinPoints"
)]
pub fn common_join_point_args() -> lean_types::lean::compiler::lcnf::pass_manager::Pass {
    use lean_types::init::prelude::Name;
    crate::compiler::lcnf::pass_manager::pass_entries::mk_per_declaration(
        Name::str(
            Name::anonymous(),
            lean_obj::LString::new("commonJoinPointArgs"),
        ),
        lean_types::lean::compiler::lcnf::compiler_m::Phase::from_repr(
            lean_types::lean::compiler::lcnf::compiler_m::Phase::Mono as u8,
        ),
        lean_obj::Value::into_obj(decl_common_join_point_args_closure()),
        lean_obj::Nat::small(0),
    )
}

/// The value of `extendJoinPointContext._auto_1` (JoinPoints.lean): the tactic of its `(_h : phase
/// ≠ .base := by simp)` parameter. `simp` is `syntax (name := simp) "simp" optConfig (discharger)?
/// (&" only")? (" [" … "]")? (location)? : tactic` (Init/Tactics.lean): with no options, an empty
/// `optConfig` and four absent optionals (empty null nodes).
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.extendJoinPointContext._auto_1",
    module = "Lean.Compiler.LCNF.JoinPoints"
)]
pub fn simp_auto() -> lean_types::init::prelude::Syntax {
    use crate::compiler::lcnf::basic::{auto_kind, auto_tactic_seq};
    use lean_obj::{LArray, LString};
    use lean_types::init::prelude::{SourceInfo, Syntax};
    let null = || Syntax::node(SourceInfo::none(), auto_kind(&["null"]), LArray::new());
    let opt_config = Syntax::node(
        SourceInfo::none(),
        auto_kind(&["Lean", "Parser", "Tactic", "optConfig"]),
        LArray::from_vec(vec![null()]),
    );
    auto_tactic_seq(Syntax::node(
        SourceInfo::none(),
        auto_kind(&["Lean", "Parser", "Tactic", "simp"]),
        LArray::from_vec(vec![
            Syntax::atom(SourceInfo::none(), LString::new("simp")),
            opt_config,
            null(),
            null(),
            null(),
            null(),
        ]),
    ))
}

/// `JoinPoints.lean`'s remaining definitions at Lean's ABI (spec 002 FR3) that need no
/// pass-internal monad: the passes and the per-declaration drivers. `JoinPointFinder`'s,
/// `JoinPointContextExtender`'s and `JoinPointCommonArgs`' monadic helpers wait for their monads'
/// handles.
pub mod entries {
    use super::*;
    use lean_types::lean::compiler::lcnf::pass_manager::Pass;

    mod paps {
        lean_obj::import! {
            /// `Decl.findJoinPoints` as a closure over its exported entry.
            pub pap fn decl_find_join_points() -> lean_obj::closure::Closure =
                "l_Lean_Compiler_LCNF_Decl_findJoinPoints___boxed" / 6;
            /// `Decl.extendJoinPointContext` as a closure over its exported entry.
            pub pap fn decl_extend_join_point_context() -> lean_obj::closure::Closure =
                "l_Lean_Compiler_LCNF_Decl_extendJoinPointContext___boxed" / 6;
            /// `extendJoinPointContext`'s `fun h => .mkPerDeclaration …` (exported below).
            pub pap fn extend_lam(phase: lean_obj::Obj, decl_fn: lean_obj::Obj, occurrence: lean_obj::Obj) -> lean_obj::closure::Closure =
                "l_Lean_Compiler_LCNF_extendJoinPointContext___redArg___lam__0___boxed" / 4;
        }
    }

    fn name1(s: &str) -> Name {
        Name::str(Name::anonymous(), lean_obj::LString::new(s))
    }

    /// `findJoinPoints occurrence`: `.mkPerDeclaration `findJoinPoints .base Decl.findJoinPoints`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.findJoinPoints")]
    pub fn find_join_points(occurrence: Nat) -> Pass {
        crate::compiler::lcnf::pass_manager::pass_entries::mk_per_declaration(
            crate::compiler::closed!(Name, name1("findJoinPoints")),
            lean_types::lean::compiler::lcnf::compiler_m::Phase::from_repr(
                lean_types::lean::compiler::lcnf::compiler_m::Phase::Base as u8,
            ),
            crate::compiler::closed!(lean_obj::Obj, paps::decl_find_join_points().into_obj()),
            occurrence,
        )
    }

    /// `extendJoinPointContext occurrence phase _`: `phase.withPurityCheck .pure fun h =>
    /// .mkPerDeclaration `extendJoinPointContext phase (h ▸ Decl.extendJoinPointContext) occurrence`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.extendJoinPointContext", erased = [2], boxed, red_arg(x0, x1), red_arg_boxed, repr(x1 = u8))]
    pub fn extend_join_point_context(
        occurrence: Nat,
        phase: lean_types::lean::compiler::lcnf::compiler_m::Phase,
    ) -> Pass {
        let k = paps::extend_lam(
            lean_obj::Obj::boxed(phase as usize),
            crate::compiler::closed!(
                lean_obj::Obj,
                paps::decl_extend_join_point_context().into_obj()
            ),
            occurrence.into_obj(),
        );
        ::lean_obj::retype(
            crate::compiler::lcnf::pass_manager::pass_entries::with_purity_check(
                ::lean_obj::retype_ref(
                    crate::lean_globals::lean::compiler::lcnf::pass_manager::INST_INHABITED_PASS
                        .get(),
                ),
                lean_types::lean::compiler::lcnf::compiler_m::Phase::from_repr(phase as u8),
                Purity::Pure,
                k.into_obj(),
            ),
        )
    }

    /// `extendJoinPointContext._lam_0 phase declFn occurrence _`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.extendJoinPointContext._redArg._lam_0", erased = [3], boxed)]
    pub fn extend_lam_0(
        phase: u8,
        decl_fn: lean_obj::Obj,
        occurrence: lean_obj::Obj,
    ) -> lean_obj::Obj {
        crate::compiler::lcnf::pass_manager::pass_entries::mk_per_declaration(
            crate::compiler::closed!(Name, name1("extendJoinPointContext")),
            lean_types::lean::compiler::lcnf::compiler_m::Phase::from_repr(phase),
            decl_fn,
            Nat::from_obj(occurrence),
        )
        .into_obj()
    }

    /// `JoinPointContextExtender.extend decl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.JoinPointContextExtender.extend", boxed)]
    pub fn extend(m: &mut CompilerM<'_>, decl: Decl) -> Res<Decl> {
        decl_extend_join_point_context(m, decl)
    }

    /// `JoinPointCommonArgs.reduce decl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.JoinPointCommonArgs.reduce", boxed)]
    pub fn reduce(m: &mut CompilerM<'_>, decl: Decl) -> Res<Decl> {
        decl_common_join_point_args(m, decl)
    }
}

/// `JoinPointFinder`'s `FindM`/`ReplaceM` functions at Lean's ABI, over Lean's `FindCtx` and
/// `FindState` (the handles); `replace.go` hands its context to this module's Rust walk.
pub mod finder_entries {
    use super::*;
    use lean_obj::Obj;
    use lean_obj::closure::Closure;
    use lean_types::lean::compiler::lcnf::join_points::{
        CandidateInfo, CandidateInfoApi, FindCtx, FindCtxApi, FindState, FindStateApi,
    };
    use lean_types::lean_std::data::hash_set::basic::HashSet;
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    use lean_types::monad::{JpFindM, JpReplaceM};
    use slean_rt::containers::hash_set::HashSetExt;
    use slean_rt::containers::tree_map::TreeMapExt;
    use std::convert::Infallible;

    type Candidates = HashMap<FVarId, CandidateInfo>;
    type Scope = TreeMap<FVarId, Nat>;

    fn fcmp(a: &FVarId, b: &FVarId) -> std::cmp::Ordering {
        use lean_types::lean::expr::FVarIdApi;
        slean_rt::containers::name::quick_cmp(a.name(), b.name())
    }

    fn candidates(f: &JpFindM<'_>) -> Candidates {
        f.with_state(|s| s.candidates().clone())
    }

    fn set_candidates(f: &mut JpFindM<'_>, c: Candidates) {
        f.state().update(|_| FindState::mk(c));
    }

    /// `findCandidate? fvarId`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.JoinPoints.0.Lean.Compiler.LCNF.JoinPointFinder.findCandidate?", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn find_candidate_q(
        f: &mut JpFindM<'_>,
        fvar_id: FVarId,
    ) -> Res<lean_types::Option<CandidateInfo>> {
        Ok(lean_types::Option::from_option(
            f.with_state(|s| s.candidates().get(&fvar_id).cloned()),
        ))
    }

    /// `modifyCandidates f`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.JoinPoints.0.Lean.Compiler.LCNF.JoinPointFinder.modifyCandidates", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn modify_candidates(f: &mut JpFindM<'_>, g: Obj) -> Res<()> {
        let c = candidates(f);
        let c = Candidates::from_obj(Closure::cast_ref(&g).apply1(c.into_obj()));
        set_candidates(f, c);
        Ok(())
    }

    /// `eraseCandidate fvarId`: the candidate and, recursively, those associated with it.
    pub fn erase_candidate(f: &mut JpFindM<'_>, fvar_id: FVarId) -> Res<()> {
        let Some(info) = f.with_state(|s| s.candidates().get(&fvar_id).cloned()) else {
            return Ok(());
        };
        let c = candidates(f).erase(&fvar_id);
        set_candidates(f, c);
        let assoc: Vec<FVarId> = info.associated().fold(Vec::new(), |mut acc, k| {
            acc.push(k.clone());
            acc
        });
        for a in assoc {
            erase_candidate(f, a)?;
        }
        Ok(())
    }

    /// `removeCandidatesInArg a`.
    pub fn remove_candidates_in_arg(f: &mut JpFindM<'_>, a: &Arg) -> Res<()> {
        arg_for_fvar(a, &mut |x| erase_candidate(f, x.clone()))
    }

    /// `removeCandidatesInLetValue e`.
    pub fn remove_candidates_in_let_value(f: &mut JpFindM<'_>, e: &LetValue) -> Res<()> {
        let_value_for_fvar(e, &mut |x| erase_candidate(f, x.clone()))
    }

    /// `addCandidate fvarId arity`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.JoinPoints.0.Lean.Compiler.LCNF.JoinPointFinder.addCandidate", boxed, red_arg(x0, x1, x3 borrowed, void), red_arg_boxed)]
    pub fn add_candidate(f: &mut JpFindM<'_>, fvar_id: FVarId, arity: Nat) -> Res<()> {
        let c = candidates(f).insert(fvar_id, CandidateInfo::mk(arity, HashSetExt::empty()));
        set_candidates(f, c);
        Ok(())
    }

    /// `addDependency src target`: `src` joins `target`'s associated candidates (if `target` is
    /// one).
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.JoinPoints.0.Lean.Compiler.LCNF.JoinPointFinder.addDependency", boxed, red_arg(x0, x1, x3 borrowed, void), red_arg_boxed)]
    pub fn add_dependency(f: &mut JpFindM<'_>, src: FVarId, target: FVarId) -> Res<()> {
        let c = candidates(f);
        let Some(info) = c.get(&target).cloned() else {
            return Ok(());
        };
        let assoc: HashSet<FVarId> = info.associated().clone().insert(src);
        let info = CandidateInfo::mk(info.arity().clone(), assoc);
        set_candidates(f, c.insert(target, info));
        Ok(())
    }

    fn with_ctx_run(f: &mut JpFindM<'_>, ctx: FindCtx, x: &Obj) -> Res<Obj> {
        f.with_ctx(&ctx, |f| {
            Closure::cast_ref(x)
                .call(f, vec![])
                .map_err(Exception::from_obj)
        })
    }

    /// `withFnBody decl x`: one definition deeper, inside `decl`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.JoinPoints.0.Lean.Compiler.LCNF.JoinPointFinder.withFnBody", erased = [0], boxed, red_arg(x1 borrowed, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn with_fn_body(f: &mut JpFindM<'_>, decl: &FunDecl, x: Obj) -> Res<Obj> {
        let ctx = f.ctx().clone();
        let depth = Nat::add(ctx.definition_depth(), &Nat::from_u64(1));
        let ctx = ctx
            .with_definition_depth(depth)
            .with_current_function(lean_types::Option::some(decl.fvar_id().clone()));
        with_ctx_run(f, ctx, &x)
    }

    /// `withFnDefined decl x`: `decl` in scope at the current depth.
    pub fn with_fn_defined(f: &mut JpFindM<'_>, decl: &FunDecl, x: Obj) -> Res<Obj> {
        let ctx = f.ctx().clone();
        let scope = Scope::from_obj(ctx.scope().clone()).insert(
            fcmp,
            decl.fvar_id().clone(),
            ctx.definition_depth().clone(),
        );
        let ctx = ctx.with_scope(scope.into_obj());
        with_ctx_run(f, ctx, &x)
    }

    /// `find.go code`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.JoinPoints.0.Lean.Compiler.LCNF.JoinPointFinder.find.go", owned_slots = [0], boxed)]
    pub fn find_go(f: &mut JpFindM<'_>, code: Code) -> Res<()> {
        match code.view() {
            CodeView::Let { decl, k } => {
                if let (
                    CodeView::Return { fvar_id: val_id },
                    LetValueView::Fvar { fvar_id, args },
                ) = (k.view(), decl.value().view())
                {
                    for a in args.iter() {
                        remove_candidates_in_arg(f, a)?;
                    }
                    let Some(info) = f.with_state(|s| s.candidates().get(fvar_id).cloned()) else {
                        return Ok(());
                    };
                    if !val_id.key_eq(decl.fvar_id())
                        || Nat::from_u64(args.len() as u64) != *info.arity()
                    {
                        return erase_candidate(f, fvar_id.clone());
                    }
                    let ctx = f.ctx().clone();
                    let curr = ctx.definition_depth().clone();
                    // `scope.get! fvarId` (`0` past the map, after Lean's panic).
                    let callee = Scope::cast_ref(ctx.scope())
                        .get(fcmp, fvar_id)
                        .cloned()
                        .unwrap_or_else(|| {
                            crate::compiler::panic_at(
                                Nat::from_u64(0),
                                "Lean.Compiler.LCNF.JoinPointFinder.find.go",
                                "Lean.Compiler.LCNF.JoinPoints",
                                0,
                                0,
                                "key is not in the map",
                            )
                        });
                    if curr == callee {
                        return Ok(());
                    }
                    if Nat::add(&callee, &Nat::from_u64(1)) == curr {
                        // `currentFunction.get!` (the default `FVarId` after Lean's panic).
                        let target = ctx.current_function().get().cloned().unwrap_or_else(|| {
                            crate::compiler::panic_at(
                                FVarId::mk(Name::anonymous()),
                                "Lean.Compiler.LCNF.JoinPointFinder.find.go",
                                "Lean.Compiler.LCNF.JoinPoints",
                                0,
                                0,
                                "value is none",
                            )
                        });
                        return add_dependency(f, fvar_id.clone(), target);
                    }
                    return erase_candidate(f, fvar_id.clone());
                }
                remove_candidates_in_let_value(f, decl.value())?;
                find_go(f, k.clone())
            }
            CodeView::Fun { decl, k } => {
                let arity = Nat::from_u64(decl.params().len() as u64);
                add_candidate(f, decl.fvar_id().clone(), arity)?;
                let body = decl.value().clone();
                let ctx = f.ctx().clone();
                let depth = Nat::add(ctx.definition_depth(), &Nat::from_u64(1));
                let body_ctx = ctx
                    .clone()
                    .with_definition_depth(depth)
                    .with_current_function(lean_types::Option::some(decl.fvar_id().clone()));
                f.with_ctx(&body_ctx, |f| find_go(f, body))?;
                let scope = Scope::from_obj(ctx.scope().clone()).insert(
                    fcmp,
                    decl.fvar_id().clone(),
                    ctx.definition_depth().clone(),
                );
                let k_ctx = ctx.with_scope(scope.into_obj());
                let k = k.clone();
                f.with_ctx(&k_ctx, |f| find_go(f, k))
            }
            CodeView::Jp { decl, k } => {
                find_go(f, decl.value().clone())?;
                find_go(f, k.clone())
            }
            CodeView::Jmp { args, .. } => {
                for a in args.iter() {
                    remove_candidates_in_arg(f, a)?;
                }
                Ok(())
            }
            CodeView::Return { fvar_id } => erase_candidate(f, fvar_id.clone()),
            CodeView::Cases { cases } => {
                for alt in cases.alts().iter() {
                    find_go(f, alt_code(alt).clone())?;
                }
                Ok(())
            }
            CodeView::Unreach { .. } => Ok(()),
            _ => unreachable!("JoinPointFinder.find.go: impure code"),
        }
    }

    /// `eraseCandidate fvarId` (the export: borrowed).
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.JoinPoints.0.Lean.Compiler.LCNF.JoinPointFinder.eraseCandidate",
        boxed
    )]
    pub fn erase_candidate_entry(f: &mut JpFindM<'_>, fvar_id: &FVarId) -> Res<()> {
        erase_candidate(f, fvar_id.clone())
    }

    /// `removeCandidatesInArg a` (the export: owned).
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.JoinPoints.0.Lean.Compiler.LCNF.JoinPointFinder.removeCandidatesInArg",
        boxed
    )]
    pub fn remove_candidates_in_arg_entry(f: &mut JpFindM<'_>, a: Arg) -> Res<()> {
        remove_candidates_in_arg(f, &a)
    }

    /// `removeCandidatesInLetValue e` (the export: owned).
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.JoinPoints.0.Lean.Compiler.LCNF.JoinPointFinder.removeCandidatesInLetValue",
        boxed
    )]
    pub fn remove_candidates_in_let_value_entry(f: &mut JpFindM<'_>, e: LetValue) -> Res<()> {
        remove_candidates_in_let_value(f, &e)
    }

    /// `withFnDefined decl x` (the export: owned).
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.JoinPoints.0.Lean.Compiler.LCNF.JoinPointFinder.withFnDefined", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn with_fn_defined_entry(f: &mut JpFindM<'_>, decl: FunDecl, x: Obj) -> Res<Obj> {
        with_fn_defined(f, &decl, x)
    }

    /// `find decl`: the candidates, from an empty context and state.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.JoinPointFinder.find", boxed)]
    pub fn find(m: &mut CompilerM<'_>, decl: Decl) -> Res<FindState> {
        use lean_obj::monad::MonadHandle as _;
        let ctx = FindCtx::mk(
            Nat::from_u64(0),
            Scope::empty().into_obj(),
            lean_types::Option::none(),
        );
        let init = FindState::mk(HashMapExt::empty());
        let code = match decl.value().view() {
            DeclValueView::Code { code } => Some(code.clone()),
            _ => None,
        };
        let (r, s) = lean_obj::monad::Layer::run(&ctx, init, m.reborrow(), |f| {
            let mut f = f.reborrow();
            match code {
                Some(c) => find_go(&mut f, c),
                None => Ok(()),
            }
        });
        r?;
        Ok(s)
    }

    /// `replace decl state`: candidates become join points (fresh names, in the map's order).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.JoinPointFinder.replace", boxed)]
    pub fn replace(m: &mut CompilerM<'_>, decl: Decl, state: &FindState) -> Res<Decl> {
        let names: Vec<FVarId> = state.candidates().fold(Vec::new(), |mut acc, k, _| {
            acc.push(k.clone());
            acc
        });
        let mut ctx: FxHashMap<FKey, Name> = FxHashMap::default();
        for k in names {
            let n = crate::compiler::lcnf::compiler_m_ports::entries::mk_fresh_jp_name(m)?;
            ctx.insert(FKey(k), n);
        }
        map_decl_code(&decl, |code| replace_go(m, &ctx, code))
    }

    /// `replace.go code`: this module's walk over the reader's map.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.JoinPoints.0.Lean.Compiler.LCNF.JoinPointFinder.replace.go",
        boxed
    )]
    pub fn replace_go_entry(r: &mut JpReplaceM<'_>, code: Code) -> Res<Code> {
        let ctx: FxHashMap<FKey, Name> = r.ctx().fold(FxHashMap::default(), |mut acc, k, v| {
            acc.insert(FKey(k.clone()), v.clone());
            acc
        });
        replace_go(r.inner_mut(), &ctx, &code)
    }

    /// `Decl.findJoinPoints? decl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Decl.findJoinPoints?", boxed)]
    pub fn decl_find_join_points_q(
        m: &mut CompilerM<'_>,
        decl: Decl,
    ) -> Res<lean_types::Option<Decl>> {
        let state = find(m, decl.clone())?;
        let size = state.candidates().size();
        let c = Name::str(
            Name::str(Name::anonymous(), lean_obj::LString::new("Compiler")),
            lean_obj::LString::new("findJoinPoints"),
        );
        if crate::core::rt::trace::is_tracing_enabled_for(m.inner(), &c) {
            let msg = crate::m!(
                "Found ",
                size,
                " jp candidates for ",
                decl.to_signature().name().clone()
            );
            crate::core::rt::trace::add_trace(&mut CompilerTrace(m), &c, msg)?;
        }
        if size == 0 {
            return Ok(lean_types::Option::none());
        }
        Ok(lean_types::Option::some(replace(m, decl, &state)?))
    }

    #[allow(dead_code)]
    fn _unused(_: Infallible) {}
}

/// `JoinPointContextExtender`'s `ExtendM` functions at Lean's ABI, over Lean's `ExtendContext`,
/// `ExtendState` and `ScopeM`'s scope (the handle), as `JoinPoints.lean` writes them.
pub mod extender_entries {
    use super::*;
    use lean_obj::Obj;
    use lean_obj::closure::Closure;
    use lean_types::lean::compiler::lcnf::basic::Alt;
    use lean_types::lean::compiler::lcnf::join_points::{
        ExtendContext, ExtendContextApi, ExtendState, ExtendStateApi,
    };
    use lean_types::lean_std::data::tree_set::basic::TreeSet;
    use lean_types::monad::JpExtendM;
    use slean_rt::containers::tree_set::TreeSetExt;

    type Translator = HashMap<FVarId, Param>;
    type FVarMap = HashMap<FVarId, Translator>;

    fn fcmp(a: &FVarId, b: &FVarId) -> std::cmp::Ordering {
        use lean_types::lean::expr::FVarIdApi;
        slean_rt::containers::name::quick_cmp(a.name(), b.name())
    }

    fn fvar_map(e: &JpExtendM<'_>) -> FVarMap {
        e.with_state(|s| s.fvar_map().clone())
    }

    /// `fvarMap[jp]!` (an empty map past it, after Lean's panic).
    fn translator(e: &JpExtendM<'_>, jp: &FVarId) -> Translator {
        e.with_state(|s| s.fvar_map().get(jp).cloned())
            .unwrap_or_else(|| {
                crate::compiler::panic_at(
                    HashMapExt::empty(),
                    "Lean.Compiler.LCNF.JoinPointContextExtender",
                    "Lean.Compiler.LCNF.JoinPoints",
                    0,
                    0,
                    "key is not in the map",
                )
            })
    }

    fn scope_contains(e: &JpExtendM<'_>, f: &FVarId) -> bool {
        e.inner().with_state(|s| s.contains(fcmp, f))
    }

    fn add_to_scope(e: &mut JpExtendM<'_>, f: &FVarId) {
        e.inner_mut().state().update(|s| s.insert(fcmp, f.clone()));
    }

    fn get_scope(e: &JpExtendM<'_>) -> TreeSet<FVarId> {
        e.inner().with_state(|s| s.clone())
    }

    fn set_scope(e: &mut JpExtendM<'_>, s: TreeSet<FVarId>) {
        e.inner_mut().state().update(|_| s);
    }

    /// `withBackTrackingScope x`: `x`, then the scope it started with (also on errors).
    fn with_back_tracking_scope<R>(
        e: &mut JpExtendM<'_>,
        x: impl FnOnce(&mut JpExtendM<'_>) -> Res<R>,
    ) -> Res<R> {
        let saved = get_scope(e);
        let r = x(e);
        set_scope(e, saved);
        r
    }

    /// `withNewScope x`: `x` from an empty scope, then the previous one.
    fn with_new_scope<R>(
        e: &mut JpExtendM<'_>,
        x: impl FnOnce(&mut JpExtendM<'_>) -> Res<R>,
    ) -> Res<R> {
        with_back_tracking_scope(e, |e| {
            set_scope(e, TreeSet::empty());
            x(e)
        })
    }

    fn run(e: &mut JpExtendM<'_>, x: &Obj) -> Res<Obj> {
        Closure::cast_ref(x)
            .call(e, vec![])
            .map_err(Exception::from_obj)
    }

    /// `replaceFVar fvar`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.JoinPointContextExtender.replaceFVar", boxed, red_arg(x0, x1 borrowed, x2 borrowed, void), red_arg_boxed)]
    pub fn replace_fvar(e: &mut JpExtendM<'_>, fvar: FVarId) -> Res<FVarId> {
        let ctx = e.ctx().clone();
        if ctx.candidates().contains(fcmp, &fvar) {
            if let Some(jp) = ctx.current_jp_q().get() {
                if let Some(p) = translator(e, jp).get(&fvar) {
                    return Ok(p.fvar_id().clone());
                }
            }
        }
        Ok(fvar)
    }

    fn with_candidates<R>(
        e: &mut JpExtendM<'_>,
        candidates: TreeSet<FVarId>,
        x: impl FnOnce(&mut JpExtendM<'_>) -> Res<R>,
    ) -> Res<R> {
        let ctx = e.ctx().clone();
        let ctx = ExtendContext::mk(ctx.current_jp_q().clone(), candidates);
        e.with_ctx(&ctx, x)
    }

    /// `withNewCandidate fvar x` with a Rust continuation.
    fn new_candidate<R>(
        e: &mut JpExtendM<'_>,
        fvar: &FVarId,
        x: impl FnOnce(&mut JpExtendM<'_>) -> Res<R>,
    ) -> Res<R> {
        add_to_scope(e, fvar);
        if e.ctx().current_jp_q().get().is_some() {
            let c = e.ctx().candidates().clone().insert(fcmp, fvar.clone());
            with_candidates(e, c, x)
        } else {
            x(e)
        }
    }

    /// `withNewCandidates fvars x` with a Rust continuation.
    fn new_candidates<R>(
        e: &mut JpExtendM<'_>,
        fvars: &[FVarId],
        x: impl FnOnce(&mut JpExtendM<'_>) -> Res<R>,
    ) -> Res<R> {
        if e.ctx().current_jp_q().get().is_none() {
            return x(e);
        }
        let mut c = e.ctx().candidates().clone();
        for f in fvars {
            add_to_scope(e, f);
            c = c.insert(fcmp, f.clone());
        }
        with_candidates(e, c, x)
    }

    /// `withNewCandidate fvar x`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.JoinPointContextExtender.withNewCandidate", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn with_new_candidate(e: &mut JpExtendM<'_>, fvar: FVarId, x: Obj) -> Res<Obj> {
        new_candidate(e, &fvar, |e| run(e, &x))
    }

    /// `withNewCandidates fvars x`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.JoinPointContextExtender.withNewCandidates", erased = [0], boxed, red_arg(x1 borrowed, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn with_new_candidates(e: &mut JpExtendM<'_>, fvars: &LArray<FVarId>, x: Obj) -> Res<Obj> {
        let v: Vec<FVarId> = fvars.iter().cloned().collect();
        new_candidates(e, &v, |e| run(e, &x))
    }

    /// `extendByIfNecessary fvar`.
    pub fn extend_by_if_necessary(e: &mut JpExtendM<'_>, fvar: &FVarId) -> Res<()> {
        let Some(jp) = e.ctx().current_jp_q().get().cloned() else {
            return Ok(());
        };
        let t = translator(e, &jp);
        let in_scope = scope_contains(e, fvar);
        if !in_scope && t.get(fvar).is_none() && e.ctx().candidates().contains(fcmp, fvar) {
            let m = e.inner_mut().inner_mut();
            let ty = crate::compiler::lcnf::compiler_m_ports::entries::get_type(m, fvar.clone())?;
            let p = crate::compiler::lcnf::compiler_m_ports::entries::mk_aux_param(
                m,
                lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                ty,
                false,
            )?;
            let t = t.insert(fvar.clone(), p);
            e.state()
                .update(|s| ExtendState::mk(s.fvar_map().clone().insert(jp, t)));
        }
        Ok(())
    }

    /// `extendByIfNecessary fvar` (the export: the variable owned).
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.JoinPointContextExtender.extendByIfNecessary",
        boxed
    )]
    pub fn extend_by_if_necessary_entry(e: &mut JpExtendM<'_>, fvar: FVarId) -> Res<()> {
        extend_by_if_necessary(e, &fvar)
    }

    /// `mergeJpContextIfNecessary jp`.
    pub fn merge_jp_context_if_necessary(e: &mut JpExtendM<'_>, jp: &FVarId) -> Res<()> {
        if e.ctx().current_jp_q().get().is_none() {
            return Ok(());
        }
        let fvars: Vec<FVarId> = translator(e, jp).fold(Vec::new(), |mut acc, k, _| {
            acc.push(k.clone());
            acc
        });
        for f in fvars {
            extend_by_if_necessary(e, &f)?;
        }
        Ok(())
    }

    /// `mergeJpContextIfNecessary jp` (the export).
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.JoinPointContextExtender.mergeJpContextIfNecessary",
        boxed
    )]
    pub fn merge_jp_context_if_necessary_entry(e: &mut JpExtendM<'_>, jp: &FVarId) -> Res<()> {
        merge_jp_context_if_necessary(e, jp)
    }

    fn fun_scope<R>(e: &mut JpExtendM<'_>, x: impl FnOnce(&mut JpExtendM<'_>) -> Res<R>) -> Res<R> {
        let ctx = ExtendContext::mk(lean_types::Option::none(), TreeSet::empty());
        e.with_ctx(&ctx, |e| with_new_scope(e, x))
    }

    fn jp_scope<R>(
        e: &mut JpExtendM<'_>,
        decl: &FunDecl,
        x: impl FnOnce(&mut JpExtendM<'_>) -> Res<R>,
    ) -> Res<R> {
        let ctx = ExtendContext::mk(
            lean_types::Option::some(decl.fvar_id().clone()),
            e.ctx().candidates().clone(),
        );
        let params: Vec<FVarId> = decl.params().iter().map(|p| p.fvar_id().clone()).collect();
        e.with_ctx(&ctx, |e| {
            e.state().update(|s| {
                ExtendState::mk(
                    s.fvar_map()
                        .clone()
                        .insert(decl.fvar_id().clone(), HashMapExt::empty()),
                )
            });
            with_new_scope(e, |e| new_candidates(e, &params, x))
        })
    }

    fn alt_scope<R>(
        e: &mut JpExtendM<'_>,
        alt: &Alt,
        x: impl FnOnce(&mut JpExtendM<'_>) -> Res<R>,
    ) -> Res<R> {
        let params: Vec<FVarId> = match alt.view() {
            AltView::Alt { params, .. } => params.iter().map(|p| p.fvar_id().clone()).collect(),
            _ => Vec::new(),
        };
        with_back_tracking_scope(e, |e| new_candidates(e, &params, x))
    }

    /// `withNewFunScope x`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.JoinPointContextExtender.withNewFunScope", erased = [0], boxed, red_arg(x1, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn with_new_fun_scope(e: &mut JpExtendM<'_>, x: Obj) -> Res<Obj> {
        fun_scope(e, |e| run(e, &x))
    }

    /// `withNewJpScope decl x`.
    pub fn with_new_jp_scope(e: &mut JpExtendM<'_>, decl: &FunDecl, x: Obj) -> Res<Obj> {
        jp_scope(e, decl, |e| run(e, &x))
    }

    /// `withNewJpScope decl x` (the export: owned).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.JoinPointContextExtender.withNewJpScope", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn with_new_jp_scope_entry(e: &mut JpExtendM<'_>, decl: FunDecl, x: Obj) -> Res<Obj> {
        with_new_jp_scope(e, &decl, x)
    }

    /// `withNewAltScope alt x`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.JoinPointContextExtender.withNewAltScope", erased = [0], boxed, red_arg(x1 borrowed, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn with_new_alt_scope(e: &mut JpExtendM<'_>, alt: &Alt, x: Obj) -> Res<Obj> {
        alt_scope(e, alt, |e| run(e, &x))
    }

    /// `extend.goFVar fvar`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.JoinPoints.0.Lean.Compiler.LCNF.JoinPointContextExtender.extend.goFVar",
        boxed
    )]
    pub fn go_fvar(e: &mut JpExtendM<'_>, fvar: FVarId) -> Res<FVarId> {
        extend_by_if_necessary(e, &fvar)?;
        replace_fvar(e, fvar)
    }

    /// `extend.go code`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.JoinPoints.0.Lean.Compiler.LCNF.JoinPointContextExtender.extend.go",
        boxed
    )]
    pub fn go(e: &mut JpExtendM<'_>, code: Code) -> Res<Code> {
        match code.view() {
            CodeView::Let { decl, k } => {
                let value = let_value_map_fvar(decl.value(), &mut |f| go_fvar(e, f.clone()))?;
                let decl2 = crate::compiler::lcnf::compiler_m_ports::entries::update_let_decl_imp(
                    e.inner_mut().inner_mut(),
                    lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                    decl.clone(),
                    decl.r#type().clone(),
                    value,
                )?;
                let k = k.clone();
                let f = decl2.fvar_id().clone();
                new_candidate(e, &f, |e| Ok(code_update_let(&code, decl2, go(e, k)?)))
            }
            CodeView::Jp { decl, k } => {
                let decl2 = jp_scope(e, decl, |e| {
                    let value = go(e, decl.value().clone())?;
                    let additional: Vec<Param> =
                        translator(e, decl.fvar_id()).fold(Vec::new(), |mut acc, _, p| {
                            acc.push(p.clone());
                            acc
                        });
                    let new_type = additional
                        .iter()
                        .rev()
                        .fold(decl.r#type().clone(), |acc, p| {
                            Expr::forall_e(
                                p.binder_name().clone(),
                                p.r#type().clone(),
                                acc,
                                BinderInfo::Default,
                            )
                        });
                    let mut new_params = additional;
                    new_params.extend(decl.params().iter().cloned());
                    crate::compiler::lcnf::compiler_m_ports::entries::update_fun_decl_imp(
                        e.inner_mut().inner_mut(),
                        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                        decl.clone(),
                        new_type,
                        LArray::from_vec(new_params),
                        value,
                    )
                })?;
                merge_jp_context_if_necessary(e, decl2.fvar_id())?;
                let k = k.clone();
                let f = decl2.fvar_id().clone();
                new_candidate(e, &f, |e| Ok(code_update_fun(&code, decl2, go(e, k)?)))
            }
            CodeView::Fun { decl, k } => {
                let decl2 = fun_scope(e, |e| {
                    let value = go(e, decl.value().clone())?;
                    fun_decl_update_value(e.inner_mut().inner_mut(), decl, value)
                })?;
                let k = k.clone();
                let f = decl2.fvar_id().clone();
                new_candidate(e, &f, |e| Ok(code_update_fun(&code, decl2, go(e, k)?)))
            }
            CodeView::Cases { cases } => {
                extend_by_if_necessary(e, cases.discr())?;
                let discr = replace_fvar(e, cases.discr().clone())?;
                let alts = map_mono_m(cases.alts(), |alt| {
                    alt_scope(e, alt, |e| {
                        Ok(alt_update_code(alt, go(e, alt_code(alt).clone())?))
                    })
                })?;
                Ok(code_update_cases(
                    &code,
                    cases.result_type().clone(),
                    discr,
                    alts,
                ))
            }
            CodeView::Jmp { fvar_id, args } => {
                let new_args = args_map_fvar(args, &mut |f| go_fvar(e, f.clone()))?;
                let additional: Vec<FVarId> =
                    translator(e, fvar_id).fold(Vec::new(), |mut acc, k, _| {
                        acc.push(k.clone());
                        acc
                    });
                let mut all: Vec<Arg> = Vec::new();
                if e.ctx().current_jp_q().get().is_some() {
                    for f in additional {
                        all.push(Arg::fvar(go_fvar(e, f)?));
                    }
                } else {
                    all.extend(additional.into_iter().map(Arg::fvar));
                }
                all.extend(new_args.iter().cloned());
                Ok(code_update_jmp(
                    &code,
                    fvar_id.clone(),
                    LArray::from_vec(all),
                ))
            }
            CodeView::Return { fvar_id } => {
                extend_by_if_necessary(e, fvar_id)?;
                let v = replace_fvar(e, fvar_id.clone())?;
                Ok(code_update_return(&code, v))
            }
            CodeView::Unreach { .. } => Ok(code.clone()),
            _ => unreachable!("JoinPoints: impure code"),
        }
    }

    #[allow(dead_code)]
    fn _types(m: &FVarMap) -> &FVarMap {
        m
    }

    #[allow(dead_code)]
    fn _fvar_map(e: &JpExtendM<'_>) -> FVarMap {
        fvar_map(e)
    }
}

/// `JoinPointCommonArgs`' `ReduceAnalysisM`/`ReduceActionM` functions at Lean's ABI, over Lean's
/// `AnalysisCtx`, `AnalysisState` and `ScopeM`'s scope; `goReduce` hands its reader to this
/// module's Rust walk.
pub mod common_args_entries {
    use super::*;
    use lean_types::lean::compiler::lcnf::basic::Alt;
    use lean_types::lean::compiler::lcnf::join_points::{
        AnalysisCtx, AnalysisCtxApi, AnalysisState, AnalysisStateApi,
    };
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    use lean_types::lean_std::data::tree_set::basic::TreeSet;
    use lean_types::monad::{JpReduceActionM, JpReduceAnalysisM};
    use slean_rt::containers::tree_map::TreeMapExt;
    use slean_rt::containers::tree_set::TreeSetExt;

    type Scopes = TreeMap<FVarId, TreeSet<FVarId>>;
    type JmpArgs = TreeMap<FVarId, FVarSubst>;

    fn fcmp(a: &FVarId, b: &FVarId) -> std::cmp::Ordering {
        use lean_types::lean::expr::FVarIdApi;
        slean_rt::containers::name::quick_cmp(a.name(), b.name())
    }

    fn add_to_scope(a: &mut JpReduceAnalysisM<'_>, f: &FVarId) {
        a.inner_mut().state().update(|s| s.insert(fcmp, f.clone()));
    }

    fn with_new_scope<R>(
        a: &mut JpReduceAnalysisM<'_>,
        x: impl FnOnce(&mut JpReduceAnalysisM<'_>) -> Res<R>,
    ) -> Res<R> {
        let saved = a.inner().with_state(|s| s.clone());
        a.inner_mut().state().update(|_| TreeSet::empty());
        let r = x(a);
        a.inner_mut().state().update(|_| saved);
        r
    }

    /// `isInJpScope jp var`: `jpScopes.get! jp |>.contains var`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.JoinPointCommonArgs.isInJpScope", boxed, red_arg(x0 borrowed, x1 borrowed, x2 borrowed, void), red_arg_boxed)]
    pub fn is_in_jp_scope(a: &mut JpReduceAnalysisM<'_>, jp: &FVarId, var: &FVarId) -> Res<bool> {
        let scopes = Scopes::cast_ref(a.ctx().jp_scopes());
        Ok(match scopes.get(fcmp, jp) {
            Some(s) => s.contains(fcmp, var),
            None => crate::compiler::panic_at(
                TreeSet::<FVarId>::empty(),
                "Lean.Compiler.LCNF.JoinPointCommonArgs.isInJpScope",
                "Lean.Compiler.LCNF.JoinPoints",
                0,
                0,
                "key is not in the map",
            )
            .contains(fcmp, var),
        })
    }

    /// `reduce.goAnalyzeFunDecl fn`.
    pub fn go_analyze_fun_decl(a: &mut JpReduceAnalysisM<'_>, decl: &FunDecl) -> Res<()> {
        with_new_scope(a, |a| {
            for p in decl.params().iter() {
                add_to_scope(a, p.fvar_id());
            }
            go_analyze(a, decl.value().clone())
        })
    }

    /// `reduce.goAnalyzeFunDecl fn` (the export: owned).
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.JoinPoints.0.Lean.Compiler.LCNF.JoinPointCommonArgs.reduce.goAnalyzeFunDecl",
        boxed
    )]
    pub fn go_analyze_fun_decl_entry(a: &mut JpReduceAnalysisM<'_>, decl: FunDecl) -> Res<()> {
        go_analyze_fun_decl(a, &decl)
    }

    /// `reduce.goAnalyze code`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.JoinPoints.0.Lean.Compiler.LCNF.JoinPointCommonArgs.reduce.goAnalyze", owned_slots = [0], boxed)]
    pub fn go_analyze(a: &mut JpReduceAnalysisM<'_>, code: Code) -> Res<()> {
        match code.view() {
            CodeView::Let { decl, k } => {
                add_to_scope(a, decl.fvar_id());
                go_analyze(a, k.clone())
            }
            CodeView::Jp { decl, k } => {
                go_analyze_fun_decl(a, decl)?;
                let scope = a.inner().with_state(|s| s.clone());
                let scopes = Scopes::from_obj(a.ctx().jp_scopes().clone()).insert(
                    fcmp,
                    decl.fvar_id().clone(),
                    scope,
                );
                let ctx = AnalysisCtx::mk(scopes.into_obj());
                let k = k.clone();
                a.with_ctx(&ctx, |a| {
                    add_to_scope(a, decl.fvar_id());
                    go_analyze(a, k)
                })
            }
            CodeView::Fun { decl, k } => {
                go_analyze_fun_decl(a, decl)?;
                add_to_scope(a, decl.fvar_id());
                go_analyze(a, k.clone())
            }
            CodeView::Cases { cases } => {
                for alt in cases.alts().iter() {
                    let alt: &Alt = alt;
                    with_new_scope(a, |a| {
                        if let AltView::Alt { params, .. } = alt.view() {
                            for p in params.iter() {
                                add_to_scope(a, p.fvar_id());
                            }
                        }
                        go_analyze(a, alt_code(alt).clone())
                    })?;
                }
                Ok(())
            }
            CodeView::Jmp { fvar_id, args } => {
                let decl = crate::compiler::lcnf::compiler_m_ports::entries::get_fun_decl(
                    a.inner_mut().inner_mut(),
                    lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                    fvar_id.clone(),
                )?;
                let jmp_args = a.with_state(|s| JmpArgs::cast_ref(s.jp_jmp_args()).clone());
                let new = if let Some(known) = jmp_args.get(fcmp, fvar_id).cloned() {
                    let mut new_args = known;
                    for (param, arg) in decl.params().iter().zip(args.iter()) {
                        if let Some(known_val) = new_args.get(param.fvar_id()) {
                            if !::lean_types::lean::compiler::lcnf::basic::lean_compiler_lcnf_inst_beq_arg_beq::<crate::data::derive_rt::Rt, _>(
                                PURE, arg, known_val,
                            ) {
                                new_args = new_args.erase(param.fvar_id());
                            }
                        }
                    }
                    new_args
                } else {
                    let mut interesting: FVarSubst = HashMapExt::empty();
                    for (param, arg) in decl.params().iter().zip(args.iter()) {
                        // `allFVarM (isInJpScope fn) arg`.
                        let mut all = true;
                        let r = arg_for_fvar::<Exception>(arg, &mut |v| {
                            if all && !is_in_jp_scope(a, fvar_id, v)? {
                                all = false;
                            }
                            Ok(())
                        });
                        r?;
                        if all {
                            interesting = interesting.insert(param.fvar_id().clone(), arg.clone());
                        }
                    }
                    interesting
                };
                let jmp_args = jmp_args.insert(fcmp, fvar_id.clone(), new);
                a.state().update(|_| AnalysisState::mk(jmp_args.into_obj()));
                Ok(())
            }
            CodeView::Return { .. } | CodeView::Unreach { .. } => Ok(()),
            _ => unreachable!("JoinPoints: impure code"),
        }
    }

    /// `reduce.goReduce code`: this module's walk over the reader's analysis.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.JoinPoints.0.Lean.Compiler.LCNF.JoinPointCommonArgs.reduce.goReduce",
        boxed
    )]
    pub fn go_reduce(r: &mut JpReduceActionM<'_>, code: Code) -> Res<Code> {
        let args = JmpArgs::cast_ref(r.ctx().jp_jmp_args());
        let map: FxHashMap<FKey, FVarSubst> = args.foldl(FxHashMap::default(), |mut acc, k, v| {
            acc.insert(FKey(k.clone()), v.clone());
            acc
        });
        reduce_go(r.inner_mut(), &map, &code)
    }
}
