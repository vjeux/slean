//! Port of `Lean.Compiler.LCNF.CompilerM` (`src/Lean/Compiler/LCNF/CompilerM.lean`): the free
//! variable substitution's normalizers.

use crate::compiler::lcnf::basic::{
    alt_update_alt, alt_update_code, arg_update_type, code_update_cases, code_update_fun,
    code_update_jmp, code_update_let, code_update_return, code_update_unreach,
    let_value_update_args, let_value_update_box, let_value_update_fvar, let_value_update_is_shared,
    let_value_update_proj, let_value_update_reset, let_value_update_reuse, let_value_update_unbox,
    map_mono_m,
};
use crate::core::rt::trace::TraceM;
use crate::core::rt::views::ExprUpdate;
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::basic::{
    AltView, Arg, ArgView, Code, CodeView, FunDecl, LetDecl, LetValue, LetValueView, Param, Purity,
};
use lean_types::lean::compiler::lcnf::compiler_m::Phase;
use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::lean::message::MessageData;
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::monad::{CompilerM, CoreM};
use lean_types::prelude::*;
use slean_rt::containers::hash_map::HashMapExt;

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
                ArgView::Erased => crate::lean_globals::lean::compiler::lcnf::types::ERASED_EXPR
                    .get()
                    .clone(),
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
            crate::data::vocab::expr2::head_beta(e.update_app(f, a))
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
        ExprView::LetE { .. } => crate::compiler::panic_at(
            crate::data::vocab::expr_consts::inst_inhabited_expr(),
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

/// `normLetValueImp`.
pub(crate) fn norm_let_value_imp(s: &FVarSubst, e: &LetValue, translator: bool) -> LetValue {
    match e.view() {
        LetValueView::Erased | LetValueView::Lit { .. } => e.clone(),
        LetValueView::Proj {
            r#struct: fvar_id, ..
        }
        | LetValueView::Sproj { var: fvar_id, .. }
        | LetValueView::Uproj { var: fvar_id, .. }
        | LetValueView::Oproj { var: fvar_id, .. } => match norm_fvar_imp(s, fvar_id, translator) {
            NormFVarResult::Fvar(f) => let_value_update_proj(e, f),
            NormFVarResult::Erased => LetValue::erased(),
        },
        LetValueView::Const { args, .. }
        | LetValueView::Ctor { args, .. }
        | LetValueView::Fap { args, .. }
        | LetValueView::Pap { args, .. } => {
            let_value_update_args(e, norm_args_imp(s, args, translator))
        }
        LetValueView::Reset { n, var } => match norm_fvar_imp(s, var, translator) {
            NormFVarResult::Fvar(f) => let_value_update_reset(e, n.clone(), f),
            NormFVarResult::Erased => LetValue::erased(),
        },
        LetValueView::Reuse {
            var,
            i,
            update_header,
            args,
        } => match norm_fvar_imp(s, var, translator) {
            NormFVarResult::Fvar(f) => {
                let args = norm_args_imp(s, args, translator);
                let_value_update_reuse(e, f, i.clone(), update_header, args)
            }
            NormFVarResult::Erased => LetValue::erased(),
        },
        LetValueView::Box { ty, fvar_id } => match norm_fvar_imp(s, fvar_id, translator) {
            NormFVarResult::Fvar(f) => let_value_update_box(e, ty.clone(), f),
            NormFVarResult::Erased => LetValue::erased(),
        },
        LetValueView::Unbox { fvar_id } => match norm_fvar_imp(s, fvar_id, translator) {
            NormFVarResult::Fvar(f) => let_value_update_unbox(e, f),
            NormFVarResult::Erased => LetValue::erased(),
        },
        LetValueView::IsShared { fvar_id } => match norm_fvar_imp(s, fvar_id, translator) {
            NormFVarResult::Fvar(f) => let_value_update_is_shared(e, f),
            NormFVarResult::Erased => LetValue::erased(),
        },
        LetValueView::Fvar { fvar_id, args } => match norm_fvar_imp(s, fvar_id, translator) {
            NormFVarResult::Fvar(f) => {
                let_value_update_fvar(e, f, norm_args_imp(s, args, translator))
            }
            NormFVarResult::Erased => LetValue::erased(),
        },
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
    crate::compiler::lcnf::compiler_m_ports::entries::update_param_imp(m, pu, p.clone(), ty)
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
    crate::compiler::lcnf::compiler_m_ports::entries::update_let_decl_imp(
        m,
        pu,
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
    crate::compiler::lcnf::compiler_m_ports::entries::update_fun_decl_imp(
        m,
        pu,
        decl.clone(),
        ty,
        params,
        value,
    )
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
    use crate::compiler::lcnf::basic_ports::entries as up;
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
            Pending::Del(node, f) => up::update_del_imp(pu, &node, f, k),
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

/// Work that Lean doesn't do here, and that leaves nothing behind but its answer: what follows gets the names that it gets in Lean, as many
/// heartbeats, and no trace or message of it.
pub fn beside_leans<T>(m: &mut CompilerM<'_>, f: impl FnOnce(&mut CompilerM<'_>) -> T) -> T {
    let before = m.inner().get_state();
    let heartbeats = slean_leanobj::abi::heartbeats();
    let r = crate::compiler::lcnf::arena::steps::aside(|| f(m));
    slean_leanobj::abi::set_heartbeats(heartbeats);
    m.inner_mut().state().set(before);
    r
}

/// `throwError msg` in `CompilerM`: the error at the current reference, with CompilerM's message
/// context (the generic `AddErrorMessageContext` of a monad with `AddMessageContext`).
pub(crate) fn throw_error<T>(
    m: &mut CompilerM<'_>,
    msg: impl crate::core::rt::message::ToMessageData,
) -> Result<T, Exception> {
    let msg = msg.to_message_data();
    // (what's done beside Lean's work says no error of its own, and a context has all that's declared)
    let msg = match crate::compiler::lcnf::arena::steps::is_aside() {
        true => msg,
        false => CompilerTrace(m).add_message_context(msg)?,
    };
    Err(Exception::error(
        crate::core::rt::core_m::CoreOps::ref_(m.inner()),
        msg,
    ))
}

/// Runs `f` with CoreM's `currRecDepth` set to `depth` (`withRecDepth`, seen from CompilerM):
/// Lean code called from `f` sees the depth Lean's own recursion would have reached.
pub(crate) fn with_rec_depth<R>(
    m: &mut CompilerM<'_>,
    depth: Nat,
    f: impl FnOnce(&mut CompilerM<'_>) -> R,
) -> R {
    let ctx = crate::core::rt::core_m::at_depth(m.inner().ctx(), depth);
    let mut m2 = m.map_inner(|core| core.reborrow_with_ctx(&ctx));
    f(&mut m2)
}

/// `Nat` + 1, for counters that stay small (`nextIdx`, a name generator's index).
fn succ(n: &Nat) -> Nat {
    n.add(&Nat::small(1))
}

/// `findParam?`.
#[inline]
pub(crate) fn find_param(m: &CompilerM<'_>, pu: Purity, fvar_id: &FVarId) -> Option<Param> {
    crate::compiler::lcnf::lctx_store::find_param(m, pu, fvar_id)
}

/// `Lean.mkFreshFVarId` in `CoreM` (`mkFreshId`): the name generator's current name, and the
/// generator advanced.
pub(crate) fn mk_fresh_fvar_id(m: &mut CompilerM<'_>) -> FVarId {
    // `modifyGet fun s => (s.ngen.curr, { s with ngen := s.ngen.next })`: the generator moved out
    // of the state (field 2), so that `next` updates it in place when nothing else holds it, as
    // slean-meta's `mkFreshId` does (spec 023 FR20); a clone would make `next` copy it.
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

/// Advances CoreM's name generator by `n` names, as `n` calls of `mkFreshFVarId` would.
pub(crate) fn advance_fresh_fvar_ids(m: &mut CompilerM<'_>, n: u64) {
    if n == 0 {
        return;
    }
    m.inner_mut().state().update(|s| {
        let mut o = s.into_obj();
        {
            let mut sm = o.make_mut().expect("Core.State: a constructor");
            let g = lean_types::init::meta_types::NameGenerator::from_obj(sm.take(2));
            let next = g.idx().add(&Nat::from_u64(n));
            sm.set(2, g.with_idx(next).into_obj());
        }
        lean_types::lean::core_m::State::from_obj(o)
    });
}

/// Advances `nextIdx` by `n`, as `n` calls of `mkFreshBinderName` would.
pub(crate) fn advance_next_idx(m: &mut CompilerM<'_>, n: u64) {
    if n == 0 {
        return;
    }
    m.state().update(|s| {
        let next = s.next_idx().add(&Nat::from_u64(n));
        s.with_next_idx(next)
    });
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

/// `mkReturnErased`: `let _x := ◾; return _x`.
pub(crate) fn mk_return_erased(m: &mut CompilerM<'_>, pu: Purity) -> Result<Code, Exception> {
    crate::compiler::lcnf::compiler_m_ports::entries::mk_return_erased(m, pu)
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
        let lctx = crate::compiler::lcnf::l_ctx::entries::to_local_context(
            &crate::compiler::lcnf::lctx_store::lctx(self.0),
            pu,
        );
        let opts = self.0.inner().ctx().to_cold().options().clone();
        Ok(crate::core::rt::trace::with_context(
            env,
            crate::core::rt::imports::metavar_context_default(),
            lctx,
            opts,
            msg,
        ))
    }
}
