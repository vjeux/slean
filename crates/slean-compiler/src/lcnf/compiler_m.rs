//! Port of `Lean.Compiler.LCNF.CompilerM` (`src/Lean/Compiler/LCNF/CompilerM.lean`): the free
//! variable substitution's normalizers.

use crate::lcnf::basic::{
    alt_update_alt, alt_update_code, arg_update_type, code_update_cases, code_update_fun,
    code_update_jmp, code_update_let, code_update_return, code_update_unreach,
    let_value_update_args, let_value_update_fvar, let_value_update_proj, map_mono_m,
};
use lean_calls::lean::compiler::lcnf::l_ctx;
use lean_calls::lean::compiler::lcnf::types::ERASED_EXPR;
use lean_containers::hash_map::HashMapExt;
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::basic::{
    AltView, Arg, ArgView, Code, CodeView, FunDecl, LetDecl, LetValue, LetValueView, Param, Purity,
};
use lean_types::lean::compiler::lcnf::compiler_m::Phase;
use lean_types::lean::compiler::lcnf::l_ctx::LCtx;
use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::lean::message::MessageData;
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::monad::{CompilerM, CoreM};
use lean_types::prelude::*;
use slean_core::rt::trace::TraceM;
use slean_core::rt::views::ExprUpdate;

/// `Lean.Compiler.LCNF.FVarSubst` (`Std.HashMap FVarId (Arg pu)`).
pub type FVarSubst = HashMap<FVarId, Arg>;

/// `Lean.Compiler.LCNF.NormFVarResult`.
pub(crate) enum NormFVarResult {
    /// A new free variable.
    Fvar(FVarId),
    /// The free variable has been erased.
    Erased,
}

/// `normExprImp.goApp`.
pub(crate) fn norm_expr_go_app(s: &FVarSubst, e: &Expr, translator: bool) -> Expr {
    match e.view() {
        ExprView::App { r#fn, arg } => e.update_app(
            norm_expr_go_app(s, r#fn, translator),
            norm_expr_go(s, arg, translator),
        ),
        _ => norm_expr_go(s, e, translator),
    }
}

/// `normExprImp.go`.
pub(crate) fn norm_expr_go(s: &FVarSubst, e: &Expr, translator: bool) -> Expr {
    if !e.has_fvar() {
        return e.clone();
    }
    match e.view() {
        ExprView::Fvar { fvar_id } => match s.get(fvar_id) {
            Some(arg) => match arg.view() {
                ArgView::Fvar { fvar_id: f } => {
                    if translator {
                        Expr::fvar(f.clone())
                    } else {
                        norm_expr_go(s, &Expr::fvar(f.clone()), translator)
                    }
                }
                ArgView::Type { expr } => {
                    if translator {
                        expr.clone()
                    } else {
                        norm_expr_go(s, expr, translator)
                    }
                }
                ArgView::Erased => ERASED_EXPR.get().clone(),
            },
            None => e.clone(),
        },
        ExprView::Lit { .. }
        | ExprView::Const { .. }
        | ExprView::Sort { .. }
        | ExprView::Mvar { .. }
        | ExprView::Bvar { .. } => e.clone(),
        ExprView::App { r#fn, arg } => {
            let f = norm_expr_go_app(s, r#fn, translator);
            let a = norm_expr_go(s, arg, translator);
            lean_calls::lean::expr::head_beta(e.update_app(f, a))
        }
        ExprView::Mdata { expr, .. } => e.update_mdata(norm_expr_go(s, expr, translator)),
        ExprView::Proj { r#struct, .. } => e.update_proj(norm_expr_go(s, r#struct, translator)),
        ExprView::ForallE {
            binder_type, body, ..
        } => {
            let d = norm_expr_go(s, binder_type, translator);
            let b = norm_expr_go(s, body, translator);
            e.update_forall(d, b)
        }
        ExprView::Lam {
            binder_type, body, ..
        } => {
            let d = norm_expr_go(s, binder_type, translator);
            let b = norm_expr_go(s, body, translator);
            e.update_lambda(d, b)
        }
        // Valid LCNF has no `let` expressions: `unreachable!` returns `Expr`'s default.
        ExprView::LetE { .. } => crate::panic_at(
            Expr::bvar(Nat::from_u64(0)),
            "_private.Lean.Compiler.LCNF.CompilerM.0.Lean.Compiler.LCNF.normExprImp.go",
            "Lean.Compiler.LCNF.CompilerM",
            215,
            20,
            "unreachable code has been reached",
        ),
    }
}

/// `normExprImp`: replaces the free variables of `e` by the substitution (`translator`: its range
/// is another local context, so replacements are not normalized again).
pub(crate) fn norm_expr_imp(s: &FVarSubst, e: &Expr, translator: bool) -> Expr {
    norm_expr_go(s, e, translator)
}

/// `normFVarImp`.
pub(crate) fn norm_fvar_imp(s: &FVarSubst, fvar_id: &FVarId, translator: bool) -> NormFVarResult {
    let mut fvar_id = fvar_id.clone();
    loop {
        match s.get(&fvar_id) {
            Some(arg) => match arg.view() {
                ArgView::Fvar { fvar_id: f } => {
                    if translator {
                        return NormFVarResult::Fvar(f.clone());
                    }
                    fvar_id = f.clone();
                }
                // Types and type formers are only hints: erased in relevant positions.
                ArgView::Erased | ArgView::Type { .. } => return NormFVarResult::Erased,
            },
            None => return NormFVarResult::Fvar(fvar_id),
        }
    }
}

/// `normArgImp`.
pub(crate) fn norm_arg_imp(s: &FVarSubst, arg: &Arg, translator: bool) -> Arg {
    match arg.view() {
        ArgView::Erased => arg.clone(),
        ArgView::Fvar { fvar_id } => match s.get(fvar_id) {
            Some(new) => match new.view() {
                ArgView::Fvar { .. } => {
                    if translator {
                        new.clone()
                    } else {
                        norm_arg_imp(s, new, translator)
                    }
                }
                ArgView::Erased | ArgView::Type { .. } => new.clone(),
            },
            None => arg.clone(),
        },
        ArgView::Type { expr } => arg_update_type(arg, norm_expr_imp(s, expr, translator)),
    }
}

/// `normArgsImp`: `args.mapMono`.
pub(crate) fn norm_args_imp(s: &FVarSubst, args: &LArray<Arg>, translator: bool) -> LArray<Arg> {
    match map_mono_m(args, |a| {
        Ok::<_, std::convert::Infallible>(norm_arg_imp(s, a, translator))
    }) {
        Ok(v) => v,
        Err(e) => match e {},
    }
}

/// `normLetValueImp` on a pure value.
pub(crate) fn norm_let_value_imp(s: &FVarSubst, e: &LetValue, translator: bool) -> LetValue {
    match e.view() {
        LetValueView::Erased | LetValueView::Lit { .. } => e.clone(),
        LetValueView::Proj {
            r#struct: fvar_id, ..
        } => match norm_fvar_imp(s, fvar_id, translator) {
            NormFVarResult::Fvar(f) => let_value_update_proj(e, f),
            NormFVarResult::Erased => LetValue::erased(),
        },
        LetValueView::Const { args, .. } => {
            let_value_update_args(e, norm_args_imp(s, args, translator))
        }
        LetValueView::Fvar { fvar_id, args } => match norm_fvar_imp(s, fvar_id, translator) {
            NormFVarResult::Fvar(f) => {
                let_value_update_fvar(e, f, norm_args_imp(s, args, translator))
            }
            NormFVarResult::Erased => LetValue::erased(),
        },
        _ => unreachable!("normLetValueImp: an impure value in pure code"),
    }
}

/// `normParam`: `p.update (← normExpr p.type)`, at purity `pu`.
pub(crate) fn norm_param_at(
    m: &mut CompilerM<'_>,
    pu: Purity,
    s: &FVarSubst,
    p: &Param,
    translator: bool,
) -> Result<Param, Exception> {
    let ty = norm_expr_imp(s, p.r#type(), translator);
    lean_calls::lean::compiler::lcnf::compiler_m::update_param_imp(m, pu as u8, p.clone(), ty)
}

/// `normParams`: `ps.mapMonoM normParam`, at purity `pu`.
pub(crate) fn norm_params_at(
    m: &mut CompilerM<'_>,
    pu: Purity,
    s: &FVarSubst,
    ps: &LArray<Param>,
    translator: bool,
) -> Result<LArray<Param>, Exception> {
    map_mono_m(ps, |p| norm_param_at(m, pu, s, p, translator))
}

/// [`norm_params_at`] on pure code.
pub(crate) fn norm_params(
    m: &mut CompilerM<'_>,
    s: &FVarSubst,
    ps: &LArray<Param>,
    translator: bool,
) -> Result<LArray<Param>, Exception> {
    norm_params_at(m, Purity::Pure, s, ps, translator)
}

/// `normLetDecl`: `decl.update (← normExpr decl.type) (← normLetValue decl.value)`, at purity
/// `pu`.
pub(crate) fn norm_let_decl_at(
    m: &mut CompilerM<'_>,
    pu: Purity,
    s: &FVarSubst,
    decl: &LetDecl,
    translator: bool,
) -> Result<LetDecl, Exception> {
    let ty = norm_expr_imp(s, decl.r#type(), translator);
    let value = norm_let_value_imp(s, decl.value(), translator);
    lean_calls::lean::compiler::lcnf::compiler_m::update_let_decl_imp(
        m,
        pu as u8,
        decl.clone(),
        ty,
        value,
    )
}

/// [`norm_let_decl_at`] on pure code.
pub(crate) fn norm_let_decl(
    m: &mut CompilerM<'_>,
    s: &FVarSubst,
    decl: &LetDecl,
    translator: bool,
) -> Result<LetDecl, Exception> {
    norm_let_decl_at(m, Purity::Pure, s, decl, translator)
}

/// `normFunDeclImp` at purity `pu`.
pub(crate) fn norm_fun_decl_at(
    m: &mut CompilerM<'_>,
    pu: Purity,
    s: &FVarSubst,
    decl: &FunDecl,
    translator: bool,
) -> Result<FunDecl, Exception> {
    let ty = norm_expr_imp(s, decl.r#type(), translator);
    let params = norm_params_at(m, pu, s, decl.params(), translator)?;
    let value = norm_code_at(m, pu, s, decl.value(), translator)?;
    lean_calls::lean::compiler::lcnf::compiler_m::update_fun_decl_imp(
        m,
        pu as u8,
        decl.clone(),
        ty,
        params,
        value,
    )
}

/// [`norm_fun_decl_at`] on pure code.
pub(crate) fn norm_fun_decl(
    m: &mut CompilerM<'_>,
    s: &FVarSubst,
    decl: &FunDecl,
    translator: bool,
) -> Result<FunDecl, Exception> {
    norm_fun_decl_at(m, Purity::Pure, s, decl, translator)
}

/// `normCodeImp` at purity `pu`: a declaration is normalized before its continuation, the
/// spine walked with the pending rebuilds on a stack; an impure instruction on a variable the
/// substitution erases ends the code with `mkReturnErased` (`withNormFVarResult`), its
/// continuation unvisited.
pub(crate) fn norm_code_at(
    m: &mut CompilerM<'_>,
    pu: Purity,
    s: &FVarSubst,
    code: &Code,
    translator: bool,
) -> Result<Code, Exception> {
    use crate::lcnf::basic_ports::entries as up;
    enum Pending {
        Let(Code, LetDecl),
        Fun(Code, FunDecl),
        Sset(Code, FVarId, Nat, Nat, FVarId, Expr),
        Oset(Code, FVarId, Nat, Arg),
        Uset(Code, FVarId, Nat, FVarId),
        SetTag(Code, FVarId, Nat),
        Inc(Code, FVarId, Nat, bool, bool),
        Dec(Code, FVarId, Nat, bool, bool, lean_types::Option<Nat>),
        Del(Code, FVarId),
    }
    let fvar = |f: &FVarId| match norm_fvar_imp(s, f, translator) {
        NormFVarResult::Fvar(f) => Some(f),
        NormFVarResult::Erased => None,
    };
    let mut pending = Vec::new();
    let mut c = code.clone();
    let mut k = loop {
        let next = match c.view() {
            CodeView::Let { decl, k } => {
                pending.push(Pending::Let(
                    c.clone(),
                    norm_let_decl_at(m, pu, s, decl, translator)?,
                ));
                k.clone()
            }
            CodeView::Fun { decl, k } | CodeView::Jp { decl, k } => {
                pending.push(Pending::Fun(
                    c.clone(),
                    norm_fun_decl_at(m, pu, s, decl, translator)?,
                ));
                k.clone()
            }
            CodeView::Return { fvar_id } => match fvar(fvar_id) {
                Some(f) => break code_update_return(&c, f),
                None => break mk_return_erased(m, pu)?,
            },
            CodeView::Jmp { fvar_id, args } => match fvar(fvar_id) {
                Some(f) => break code_update_jmp(&c, f, norm_args_imp(s, args, translator)),
                None => break mk_return_erased(m, pu)?,
            },
            CodeView::Unreach { r#type } => {
                break code_update_unreach(&c, norm_expr_imp(s, r#type, translator));
            }
            CodeView::Cases { cases } => {
                let result_type = norm_expr_imp(s, cases.result_type(), translator);
                match fvar(cases.discr()) {
                    Some(discr) => {
                        let alts = map_mono_m(cases.alts(), |alt| match alt.view() {
                            AltView::Alt { params, code, .. } => {
                                let params = norm_params_at(m, pu, s, params, translator)?;
                                let code = norm_code_at(m, pu, s, code, translator)?;
                                Ok(alt_update_alt(alt, params, code))
                            }
                            AltView::Default { code } | AltView::CtorAlt { code, .. } => Ok(
                                alt_update_code(alt, norm_code_at(m, pu, s, code, translator)?),
                            ),
                        })?;
                        break code_update_cases(&c, result_type, discr, alts);
                    }
                    None => break mk_return_erased(m, pu)?,
                }
            }
            CodeView::Sset {
                fvar_id,
                i,
                offset,
                y,
                ty,
                k,
            } => match (fvar(fvar_id), fvar(y)) {
                (Some(f), Some(y)) => {
                    let ty = norm_expr_imp(s, ty, translator);
                    pending.push(Pending::Sset(
                        c.clone(),
                        f,
                        i.clone(),
                        offset.clone(),
                        y,
                        ty,
                    ));
                    k.clone()
                }
                _ => break mk_return_erased(m, pu)?,
            },
            CodeView::Oset { fvar_id, i, y, k } => match fvar(fvar_id) {
                Some(f) => {
                    let y = norm_arg_imp(s, y, translator);
                    pending.push(Pending::Oset(c.clone(), f, i.clone(), y));
                    k.clone()
                }
                None => break mk_return_erased(m, pu)?,
            },
            CodeView::Uset { fvar_id, i, y, k } => match (fvar(fvar_id), fvar(y)) {
                (Some(f), Some(y)) => {
                    pending.push(Pending::Uset(c.clone(), f, i.clone(), y));
                    k.clone()
                }
                _ => break mk_return_erased(m, pu)?,
            },
            CodeView::SetTag { fvar_id, cidx, k } => match fvar(fvar_id) {
                Some(f) => {
                    pending.push(Pending::SetTag(c.clone(), f, cidx.clone()));
                    k.clone()
                }
                None => break mk_return_erased(m, pu)?,
            },
            CodeView::Inc {
                fvar_id,
                n,
                check,
                persistent,
                k,
            } => match fvar(fvar_id) {
                Some(f) => {
                    pending.push(Pending::Inc(c.clone(), f, n.clone(), check, persistent));
                    k.clone()
                }
                None => break mk_return_erased(m, pu)?,
            },
            CodeView::Dec {
                fvar_id,
                n,
                check,
                persistent,
                objs_q,
                k,
            } => match fvar(fvar_id) {
                Some(f) => {
                    pending.push(Pending::Dec(
                        c.clone(),
                        f,
                        n.clone(),
                        check,
                        persistent,
                        objs_q.clone(),
                    ));
                    k.clone()
                }
                None => break mk_return_erased(m, pu)?,
            },
            CodeView::Del { fvar_id, k } => match fvar(fvar_id) {
                Some(f) => {
                    pending.push(Pending::Del(c.clone(), f));
                    k.clone()
                }
                None => break mk_return_erased(m, pu)?,
            },
        };
        c = next;
    };
    while let Some(p) = pending.pop() {
        k = match p {
            Pending::Let(node, decl) => code_update_let(&node, decl, k),
            Pending::Fun(node, decl) => code_update_fun(&node, decl, k),
            Pending::Sset(node, f, i, offset, y, ty) => {
                up::update_sset_imp(pu, node, f, i, offset, y, ty, k)
            }
            Pending::Oset(node, f, i, y) => up::update_oset_imp(pu, node, f, i, y, k),
            Pending::Uset(node, f, i, y) => up::update_uset_imp(pu, node, f, i, y, k),
            Pending::SetTag(node, f, cidx) => up::update_set_tag_imp(pu, node, f, cidx, k),
            Pending::Inc(node, f, n, check, persistent) => {
                up::update_inc_imp(pu, node, f, n, check, persistent, k)
            }
            Pending::Dec(node, f, n, check, persistent, objs) => {
                up::update_dec_imp(pu, node, f, n, check, persistent, objs, k)
            }
            Pending::Del(node, f) => up::update_del_imp(pu, node, f, k),
        };
    }
    Ok(k)
}

/// [`norm_code_at`] on pure code.
pub(crate) fn norm_code(
    m: &mut CompilerM<'_>,
    s: &FVarSubst,
    code: &Code,
    translator: bool,
) -> Result<Code, Exception> {
    norm_code_at(m, Purity::Pure, s, code, translator)
}

/// `throwError msg` in `CompilerM`: the error at the current reference, with CompilerM's message
/// context (the generic `AddErrorMessageContext` of a monad with `AddMessageContext`).
pub(crate) fn throw_error<T>(
    m: &mut CompilerM<'_>,
    msg: impl slean_core::rt::message::ToMessageData,
) -> Result<T, Exception> {
    let msg = CompilerTrace(m).add_message_context(msg.to_message_data())?;
    Err(Exception::error(
        slean_core::rt::core_m::CoreOps::ref_(m.inner()),
        msg,
    ))
}

/// Runs `f` with CoreM's `currRecDepth` set to `depth` (`withRecDepth`, seen from CompilerM):
/// Lean code called from `f` sees the depth Lean's own recursion would have reached.
pub(crate) fn with_rec_depth<R>(
    m: &mut CompilerM<'_>,
    depth: usize,
    f: impl FnOnce(&mut CompilerM<'_>) -> R,
) -> R {
    let ctx = m
        .inner()
        .ctx()
        .clone()
        .with_curr_rec_depth(Nat::from_u64(depth as u64));
    let mut m2 = m.map_inner(|core| core.reborrow_with_ctx(&ctx));
    f(&mut m2)
}

/// CoreM's `(currRecDepth, maxRecDepth)`.
pub(crate) fn rec_depth(m: &CompilerM<'_>) -> (usize, usize) {
    let ctx = m.inner().ctx();
    let curr = ctx
        .curr_rec_depth()
        .to_u64()
        .map_or(usize::MAX, |d| d as usize);
    let max = ctx
        .to_cold()
        .max_rec_depth()
        .to_u64()
        .map_or(usize::MAX, |d| d as usize);
    (curr, max)
}

/// `Nat` + 1, for counters that stay small (`nextIdx`, a name generator's index).
fn succ(n: &Nat) -> Nat {
    Nat::from_u64(n.to_u64().expect("a counter beyond 64 bits") + 1)
}

/// `findParam?`.
pub(crate) fn find_param(m: &CompilerM<'_>, pu: Purity, fvar_id: &FVarId) -> Option<Param> {
    m.with_state(|s| {
        let lctx = s.lctx();
        let params = match pu {
            Purity::Pure => lctx.params_pure(),
            Purity::Impure => lctx.params_impure(),
        };
        params.get(fvar_id).cloned()
    })
}

/// `Lean.mkFreshFVarId` in `CoreM` (`mkFreshId`): the name generator's current name, and the
/// generator advanced.
pub(crate) fn mk_fresh_fvar_id(m: &mut CompilerM<'_>) -> FVarId {
    // `modifyGet fun s => (s.ngen.curr, { s with ngen := s.ngen.next })`: the generator moved out
    // of the state (field 2), so that `next` updates it in place when nothing else holds it, as
    // slean-meta's `mkFreshId` does (spec 021 FR10); a clone would make `next` copy it.
    let mut out = None;
    m.inner_mut().state().update(|s| {
        let mut o = s.into_obj();
        {
            let mut sm = o.make_mut().expect("Core.State: a constructor");
            let g = lean_types::init::meta_types::NameGenerator::from_obj(sm.take(2));
            out = Some(Name::num(g.name_prefix().clone(), g.idx().clone()));
            let next = succ(g.idx());
            sm.set(2, g.with_idx(next).into_obj());
        }
        lean_types::lean::core_m::State::from_obj(o)
    });
    FVarId::mk(out.expect("set by the update"))
}

/// `modifyGetThe CompilerM.State fun s => (s.nextIdx, { s with nextIdx := s.nextIdx + 1 })`.
pub(crate) fn next_idx(m: &mut CompilerM<'_>) -> Nat {
    let mut out = None;
    m.state().update(|s| {
        let n = s.next_idx().clone();
        let next = succ(&n);
        out = Some(n);
        s.with_next_idx(next)
    });
    out.expect("set by the update")
}

/// `modifyLCtx f`: the local context taken out of the state (so `f` updates it in place when
/// nothing else holds it, as Lean's `modify` does) and put back. The placeholder is the persistent
/// default context.
pub(crate) fn modify_lctx(m: &mut CompilerM<'_>, f: impl FnOnce(LCtx) -> LCtx) {
    let placeholder = l_ctx::DEFAULT.get().clone();
    m.state().update(|s| {
        let lctx = s.lctx().clone();
        let s = s.with_lctx(placeholder);
        s.with_lctx(f(lctx))
    });
}

/// `map.insert k v` with the map taken out of its owner first (`take`/`put`), so that it is
/// updated in place when the owner was its only holder.
fn insert_field<V: lean_obj::Value>(
    owner: LCtx,
    take: impl Fn(&LCtx) -> &HashMap<FVarId, V>,
    put: impl Fn(LCtx, HashMap<FVarId, V>) -> LCtx,
    k: FVarId,
    v: V,
) -> LCtx {
    let map = take(&owner).clone();
    let owner = put(owner, take(l_ctx::DEFAULT.get()).clone());
    put(owner, map.insert(k, v))
}

/// `LCtx.addParam`.
pub(crate) fn lctx_add_param(lctx: LCtx, pu: Purity, p: Param) -> LCtx {
    let k = p.fvar_id().clone();
    match pu {
        Purity::Pure => insert_field(
            lctx,
            |l| l.params_pure(),
            |l, m| l.with_params_pure(m),
            k,
            p,
        ),
        Purity::Impure => insert_field(
            lctx,
            |l| l.params_impure(),
            |l, m| l.with_params_impure(m),
            k,
            p,
        ),
    }
}

/// `LCtx.addLetDecl`.
pub(crate) fn lctx_add_let_decl(lctx: LCtx, pu: Purity, d: LetDecl) -> LCtx {
    let k = d.fvar_id().clone();
    match pu {
        Purity::Pure => insert_field(
            lctx,
            |l| l.let_decls_pure(),
            |l, m| l.with_let_decls_pure(m),
            k,
            d,
        ),
        Purity::Impure => insert_field(
            lctx,
            |l| l.let_decls_impure(),
            |l, m| l.with_let_decls_impure(m),
            k,
            d,
        ),
    }
}

/// `LCtx.addFunDecl`.
pub(crate) fn lctx_add_fun_decl(lctx: LCtx, pu: Purity, d: FunDecl) -> LCtx {
    let k = d.fvar_id().clone();
    match pu {
        Purity::Pure => insert_field(
            lctx,
            |l| l.fun_decls_pure(),
            |l, m| l.with_fun_decls_pure(m),
            k,
            d,
        ),
        Purity::Impure => insert_field(
            lctx,
            |l| l.fun_decls_impure(),
            |l, m| l.with_fun_decls_impure(m),
            k,
            d,
        ),
    }
}

/// `mkReturnErased`: `let _x := ◾; return _x`.
pub(crate) fn mk_return_erased(m: &mut CompilerM<'_>, pu: Purity) -> Result<Code, Exception> {
    lean_calls::lean::compiler::lcnf::compiler_m::mk_return_erased(m, pu as u8)
}

/// `getPurity`: the purity of the current phase.
pub(crate) fn get_purity(m: &CompilerM<'_>) -> Purity {
    match m.ctx().phase() {
        Phase::Base | Phase::Mono => Purity::Pure,
        Phase::Impure => Purity::Impure,
    }
}

/// `CompilerM` as a traced monad (`instance : AddMessageContext CompilerM`): a message gets the
/// environment, the LCNF local context as a `LocalContext` of the current purity, the options and
/// an empty metavariable context.
pub(crate) struct CompilerTrace<'m, 'a>(pub(crate) &'m mut CompilerM<'a>);

impl<'a> TraceM<'a> for CompilerTrace<'_, 'a> {
    fn trace_core(&self) -> &CoreM<'a> {
        self.0.inner()
    }
    fn trace_core_mut(&mut self) -> &mut CoreM<'a> {
        self.0.inner_mut()
    }
    fn add_message_context(&mut self, msg: MessageData) -> Result<MessageData, Exception> {
        let env = self.0.inner().with_state(|s| s.env().clone());
        let pu = get_purity(self.0);
        let lctx = self.0.with_state(|s| {
            lean_calls::lean::compiler::lcnf::l_ctx::to_local_context(s.lctx(), pu as u8)
        });
        let opts = self.0.inner().ctx().to_cold().options().clone();
        Ok(slean_core::rt::trace::with_context(
            env,
            slean_core::rt::imports::metavar_context_default(),
            lctx,
            opts,
            msg,
        ))
    }
}
