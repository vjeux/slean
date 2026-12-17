//! Port of `Lean.Compiler.LCNF.ExplicitBoxing` (`src/Lean/Compiler/LCNF/ExplicitBoxing.lean`):
//! `box`/`unbox` operations where scalar and object representations meet, and the `_boxed`
//! versions of declarations. `BoxM`'s context and state are Rust data (spec 019 FR3); the pass
//! structure stays Lean's.

use crate::compiler::lcnf::impure::lcnf_m::{
    code_update_jmp, code_update_jp, code_update_let, code_update_return, code_update_unreach,
    expr_is_scalar, expr_is_void, find_fun_decl, get_type, let_decl_update, let_value_update_args,
};
use crate::compiler_ir::compiler::extern_attr::is_extern;
use crate::core::rt::core_m::CoreOps;
use lean_obj::{LArray, LString, Nat, Value};
use lean_types::init::prelude::{Name, NameApi, NameView};
use lean_types::lean::compiler::lcnf::basic::{
    AltApi, AltView, Arg, ArgView, Cases, CasesApi, Code, CodeApi, CodeView, Decl, DeclApi,
    DeclValue, DeclValueApi, DeclValueView, LetDecl, LetDeclApi, LetValue, LetValueApi,
    LetValueView, LitValueView, Param, ParamApi, Purity, Signature, SignatureApi,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprApi, FVarId};
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use lean_types::{List, ListApi, Option as LOption, OptionApi};

type Res<T> = Result<T, Exception>;
const IMPURE: u8 = Purity::Impure as u8;

crate::static_name! {
    RES = "res";
    R = "r";
    USIZE_N = "USize";
    OBJ_N = "obj";
    TOBJ_N = "tobj";
    TAGGED_N = "tagged";
}

fn ty(n: &Name) -> Expr {
    Expr::r#const(n.clone(), List::nil())
}

fn boxed(t: &Expr) -> Expr {
    crate::compiler::lcnf::types::entries::boxed(t)
}

/// `Lean.Compiler.LCNF.mkBoxedName`.
fn mk_boxed_name(n: &Name) -> Name {
    Name::str(n.clone(), LString::new("_boxed"))
}

/// `Lean.Compiler.LCNF.requiresBoxedVersion`.
pub fn requires_boxed_version(m: &mut CompilerM<'_>, sig: &Signature) -> bool {
    let ps = sig.params();
    let env = m.inner().env();
    let max = crate::lean_globals::lean::runtime::CLOSURE_MAX_ARGS
        .get()
        .to_u64()
        .map_or(usize::MAX, |n| n as usize);
    (!ps.is_empty()
        && (expr_is_scalar(sig.r#type())
            || ps
                .iter()
                .any(|p| expr_is_scalar(p.r#type()) || p.borrow() || expr_is_void(p.r#type()))
            || is_extern(env, sig.name().clone())))
        || ps.len() > max
}

/// `Lean.Compiler.LCNF.mkBoxedVersion`: the `_boxed` declaration of `sig`, saved.
pub fn mk_boxed_version(m: &mut CompilerM<'_>, sig: &Signature) -> Res<Decl> {
    let mut new_params = Vec::with_capacity(sig.params().len());
    for p in sig.params().iter() {
        new_params.push(crate::compiler::lcnf::compiler_m_ports::entries::mk_param(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(IMPURE),
            p.binder_name().clone(),
            boxed(p.r#type()),
            false,
        )?);
    }
    let mut body: Vec<LetDecl> = Vec::new();
    let mut args = Vec::with_capacity(new_params.len());
    for (old, new) in sig.params().iter().zip(new_params.iter()) {
        if !expr_is_scalar(old.r#type()) {
            args.push(Arg::fvar(new.fvar_id().clone()));
        } else {
            let name = Name::str(old.binder_name().clone(), LString::new("boxed"));
            let d = crate::compiler::lcnf::compiler_m_ports::entries::mk_let_decl(
                m,
                lean_types::lean::compiler::lcnf::basic::Purity::from_repr(IMPURE),
                name,
                old.r#type().clone(),
                LetValue::unbox(new.fvar_id().clone()),
            )?;
            args.push(Arg::fvar(d.fvar_id().clone()));
            body.push(d);
        }
    }
    let app = crate::compiler::lcnf::compiler_m_ports::entries::mk_let_decl(
        m,
        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(IMPURE),
        RES.get().clone(),
        sig.r#type().clone(),
        LetValue::fap(sig.name().clone(), LArray::from_vec(args)),
    )?;
    body.push(app.clone());
    let ret = if !expr_is_scalar(sig.r#type()) {
        app.fvar_id().clone()
    } else {
        let d = crate::compiler::lcnf::compiler_m_ports::entries::mk_let_decl(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(IMPURE),
            R.get().clone(),
            boxed(sig.r#type()),
            LetValue::r#box(sig.r#type().clone(), app.fvar_id().clone()),
        )?;
        body.push(d.clone());
        d.fvar_id().clone()
    };
    let value = body
        .into_iter()
        .rev()
        .fold(Code::r#return(ret), |k, d| Code::r#let(d, k));
    let decl = mk_decl(
        mk_boxed_name(sig.name()),
        boxed(sig.r#type()),
        LArray::from_vec(new_params),
        value,
    );
    crate::compiler::lcnf::phase_ext::decl_save_impure(m.inner_mut(), decl.clone())?;
    Ok(decl)
}

/// `{ name, levelParams := [], type, params, value := .code value, inlineAttr? := none }`.
fn mk_decl(name: Name, t: Expr, params: LArray<Param>, value: Code) -> Decl {
    Decl::mk(
        Signature::mk(name, List::nil(), t, params, true),
        DeclValue::code(value),
        false,
        LOption::none(),
    )
}

/// `Lean.Compiler.LCNF.addBoxedVersions`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.addBoxedVersions", boxed)]
pub fn add_boxed_versions(m: &mut CompilerM<'_>, decls: LArray<Decl>) -> Res<LArray<Decl>> {
    let mut out: Vec<Decl> = decls.iter().cloned().collect();
    for d in decls.iter() {
        if requires_boxed_version(m, d.to_signature()) {
            out.push(mk_boxed_version(m, d.to_signature())?);
        }
    }
    Ok(LArray::from_vec(out))
}

/// `Lean.Compiler.LCNF.typesEqvForBoxing`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ExplicitBoxing.0.Lean.Compiler.LCNF.typesEqvForBoxing",
    boxed
)]
pub fn types_eqv_for_boxing(t1: &Expr, t2: &Expr) -> bool {
    expr_is_scalar(t1) == expr_is_scalar(t2) && (!expr_is_scalar(t1) || t1 == t2)
}

/// `BoxM`'s `Ctx` and `State`.
struct Box {
    curr_decl: Name,
    result_type: Expr,
    aux_decls: Vec<Decl>,
    next_aux_idx: u64,
}

impl Box {
    /// `isExpensiveConstantValueBoxing`.
    fn is_expensive_constant_value_boxing(
        &self,
        m: &mut CompilerM<'_>,
        x: &FVarId,
        x_type: &Expr,
    ) -> Res<Option<LetValue>> {
        if matches!(
            crate::compiler::to_ir_type::impure_type(x_type),
            Some(
                crate::compiler::to_ir_type::ImpureType::Uint8
                    | crate::compiler::to_ir_type::ImpureType::Uint16
            )
        ) {
            return Ok(None);
        }
        let Some(val) = crate::compiler::lcnf::compiler_m_ports::entries::find_let_value_q(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(IMPURE),
            x,
        )?
        .get()
        .cloned() else {
            return Ok(None);
        };
        Ok(match val.view() {
            LetValueView::Lit { .. } => Some(val.clone()),
            LetValueView::Fap { args, .. } if args.is_empty() => Some(val.clone()),
            _ => None,
        })
    }

    /// `mkCast`.
    fn mk_cast(
        &mut self,
        m: &mut CompilerM<'_>,
        x: &FVarId,
        x_type: &Expr,
        expected: &Expr,
    ) -> Res<LetValue> {
        if expr_is_scalar(expected) {
            return Ok(LetValue::unbox(x.clone()));
        }
        match self.is_expensive_constant_value_boxing(m, x, x_type)? {
            None => Ok(LetValue::r#box(x_type.clone(), x.clone())),
            Some(v) => {
                let x1 = crate::compiler::lcnf::compiler_m_ports::entries::mk_let_decl(
                    m,
                    lean_types::lean::compiler::lcnf::basic::Purity::from_repr(IMPURE),
                    Name::anonymous(),
                    x_type.clone(),
                    v,
                )?;
                let x2 = crate::compiler::lcnf::compiler_m_ports::entries::mk_let_decl(
                    m,
                    lean_types::lean::compiler::lcnf::basic::Purity::from_repr(IMPURE),
                    Name::anonymous(),
                    expected.clone(),
                    LetValue::r#box(x_type.clone(), x1.fvar_id().clone()),
                )?;
                let body = Code::r#let(
                    x1,
                    Code::r#let(x2.clone(), Code::r#return(x2.fvar_id().clone())),
                );
                let suffix = format!("_boxed_const_{}", self.next_aux_idx);
                let name = slean_init::core_data::init::prelude::name_append(
                    self.curr_decl.clone(),
                    Name::str(Name::anonymous(), LString::new(&suffix)),
                );
                let aux = mk_decl(name, expected.clone(), LArray::new(), body);
                let r =
                    crate::compiler::lcnf::aux_decl_cache::cache_aux_decl(m, Purity::Impure, &aux)?;
                match r {
                    crate::compiler::lcnf::aux_decl_cache::CacheAuxDeclResult::AlreadyCached(n) => {
                        crate::compiler::lcnf::compiler_m_ports::entries::decl_erase(
                            m,
                            Purity::Impure,
                            aux,
                        )?;
                        Ok(LetValue::fap(n, LArray::new()))
                    }
                    _ => {
                        self.aux_decls.push(aux.clone());
                        self.next_aux_idx += 1;
                        crate::compiler::lcnf::phase_ext::decl_save_impure(
                            m.inner_mut(),
                            aux.clone(),
                        )?;
                        Ok(LetValue::fap(
                            aux.to_signature().name().clone(),
                            LArray::new(),
                        ))
                    }
                }
            }
        }
    }

    /// `castVarIfNeeded`: `k x` with `x` cast to `expected` first if needed.
    fn cast_var_if_needed(
        &mut self,
        m: &mut CompilerM<'_>,
        x: &FVarId,
        expected: &Expr,
        k: impl FnOnce(&mut Self, &mut CompilerM<'_>, FVarId) -> Res<Code>,
    ) -> Res<Code> {
        let x_type = get_type(m, x)?;
        if types_eqv_for_boxing(&x_type, expected) {
            k(self, m, x.clone())
        } else {
            let v = self.mk_cast(m, x, &x_type, expected)?;
            let d = crate::compiler::lcnf::compiler_m_ports::entries::mk_let_decl(
                m,
                lean_types::lean::compiler::lcnf::basic::Purity::from_repr(IMPURE),
                Name::anonymous(),
                expected.clone(),
                v,
            )?;
            let f = d.fvar_id().clone();
            Ok(Code::r#let(d, k(self, m, f)?))
        }
    }

    /// `castArgsIfNeededAux`: the arguments cast to their expected types, and the casts.
    fn cast_args_if_needed_aux(
        &mut self,
        m: &mut CompilerM<'_>,
        args: &LArray<Arg>,
        expected: impl Fn(usize) -> Expr,
    ) -> Res<(LArray<Arg>, Vec<LetDecl>)> {
        let mut new_args = Vec::with_capacity(args.len());
        let mut casters = Vec::new();
        for (i, a) in args.iter().enumerate() {
            let e = expected(i);
            match a.view() {
                ArgView::Fvar { fvar_id } => {
                    let t = get_type(m, fvar_id)?;
                    if types_eqv_for_boxing(&t, &e) {
                        new_args.push(a.clone());
                    } else {
                        let v = self.mk_cast(m, fvar_id, &t, &e)?;
                        let d = crate::compiler::lcnf::compiler_m_ports::entries::mk_let_decl(
                            m,
                            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(IMPURE),
                            Name::anonymous(),
                            e,
                            v,
                        )?;
                        new_args.push(Arg::fvar(d.fvar_id().clone()));
                        casters.push(d);
                    }
                }
                _ => new_args.push(a.clone()),
            }
        }
        // `newArgs` stays the same array when nothing was cast (`Array.push` of the same args).
        Ok((LArray::from_vec(new_args), casters))
    }

    /// `castArgsIfNeeded` / `boxArgsIfNeeded`: `k` on the cast arguments, under the casts.
    fn with_cast_args(
        &mut self,
        m: &mut CompilerM<'_>,
        args: &LArray<Arg>,
        expected: impl Fn(usize) -> Expr,
        k: impl FnOnce(&mut Self, &mut CompilerM<'_>, LArray<Arg>) -> Res<Code>,
    ) -> Res<Code> {
        let (args, decls) = self.cast_args_if_needed_aux(m, args, expected)?;
        let k = k(self, m, args)?;
        Ok(decls.into_iter().rev().fold(k, |k, d| Code::r#let(d, k)))
    }

    /// `Code.explicitBoxing`.
    fn code(&mut self, m: &mut CompilerM<'_>, code: &Code) -> Res<Code> {
        match code.view() {
            CodeView::Let { decl, k } => self.visit_let(m, code, decl, k),
            CodeView::Jp { decl, k } => {
                let value = self.code(m, decl.value())?;
                let rt = self.result_type.clone();
                let decl = crate::compiler::lcnf::impure::lcnf_m::fun_decl_update(
                    m,
                    decl,
                    rt,
                    decl.params().clone(),
                    value,
                );
                let k = self.code(m, k)?;
                Ok(code_update_jp(code, decl, k))
            }
            CodeView::Uset { fvar_id, i, y, k } => {
                let k = self.code(m, k)?;
                let (f, i) = (fvar_id.clone(), i.clone());
                self.cast_var_if_needed(m, y, &ty(USIZE_N.get()), |_, _, y| {
                    Ok(update_uset(code, f, i, y, k))
                })
            }
            CodeView::Sset {
                fvar_id,
                i,
                offset,
                y,
                ty: t,
                k,
            } => {
                let k = self.code(m, k)?;
                let (f, i, o, t2) = (fvar_id.clone(), i.clone(), offset.clone(), t.clone());
                self.cast_var_if_needed(m, y, t, |_, _, y| Ok(update_sset(code, f, i, o, y, t2, k)))
            }
            CodeView::Cases { cases } => {
                let cv = cases.view();
                let mut alts = Vec::with_capacity(cv.alts.len());
                let mut same_alts = true;
                for alt in cv.alts.iter() {
                    let c0 = crate::compiler::lcnf::impure::emit_util::alt_code(alt);
                    let c1 = self.code(m, c0)?;
                    if c1.as_obj().ptr_eq(c0.as_obj()) {
                        alts.push(alt.clone());
                    } else {
                        same_alts = false;
                        alts.push(match alt.view() {
                            AltView::Alt {
                                ctor_name, params, ..
                            } => lean_types::lean::compiler::lcnf::basic::Alt::alt(
                                ctor_name.clone(),
                                params.clone(),
                                c1,
                            ),
                            AltView::CtorAlt { info, .. } => {
                                lean_types::lean::compiler::lcnf::basic::Alt::ctor_alt(
                                    info.clone(),
                                    c1,
                                )
                            }
                            _ => lean_types::lean::compiler::lcnf::basic::Alt::default(c1),
                        });
                    }
                }
                let alts = if same_alts {
                    cv.alts.clone()
                } else {
                    LArray::from_vec(alts)
                };
                let discr_type = Expr::r#const(cv.type_name.clone(), List::nil());
                let rt = self.result_type.clone();
                self.cast_var_if_needed(m, cv.discr, &discr_type, |_, _, discr| {
                    Ok(update_cases(code, cases, rt, discr, alts))
                })
            }
            CodeView::Return { fvar_id } => {
                let rt = self.result_type.clone();
                self.cast_var_if_needed(m, fvar_id, &rt, |_, _, f| Ok(code_update_return(code, f)))
            }
            CodeView::Jmp { fvar_id, args } => {
                let Some(jp) = find_fun_decl(m, Purity::Impure, fvar_id) else {
                    return Ok(unreachable_code(EXPLICIT_BOXING, 284, 44));
                };
                let ps = jp.params().clone();
                let f = fvar_id.clone();
                self.with_cast_args(
                    m,
                    args,
                    |i| {
                        ps.get(i)
                            .map(|p| p.r#type().clone())
                            .unwrap_or_else(|| ty(TOBJ_N.get()))
                    },
                    |_, _, args| Ok(code_update_jmp(code, f, args)),
                )
            }
            CodeView::Unreach { .. } => Ok(code_update_unreach(code, self.result_type.clone())),
            // `.inc .. | .dec .. | .oset .. | .setTag .. | .del .. => unreachable!`
            _ => Ok(unreachable_code(EXPLICIT_BOXING, 287, 59)),
        }
    }

    /// `Code.explicitBoxing.tryCorrectLetDeclType`.
    fn try_correct_let_decl_type(
        &self,
        m: &mut CompilerM<'_>,
        current: &Expr,
        value: &LetValue,
    ) -> Res<Expr> {
        Ok(match value.view() {
            LetValueView::Fap { r#fn, .. } => {
                match crate::compiler::lcnf::phase_ext::get_impure_signature(
                    m.inner_mut(),
                    r#fn.clone(),
                )?
                .get()
                {
                    Some(sig) => sig.r#type().clone(),
                    None => unreachable_expr(301, 45),
                }
            }
            LetValueView::Pap { .. } => ty(OBJ_N.get()),
            LetValueView::Uproj { .. } => ty(USIZE_N.get()),
            LetValueView::Erased => ty(TAGGED_N.get()),
            LetValueView::Lit { value: l } => match l.view() {
                LitValueView::Nat { val } => {
                    // v4.37: `if Nat.isPossibleRef n then currentType else tagged` (a literal
                    // past `2^31 - 1` may be allocated); before, `n ≤ maxSmallNat`.
                    let tagged = if slean_version::TARGET.minor() >= 37 {
                        *val <= Nat::from_u64((1 << 31) - 1)
                    } else {
                        val <= crate::lean_globals::lean::runtime::MAX_SMALL_NAT.get()
                    };
                    if tagged {
                        ty(TAGGED_N.get())
                    } else {
                        current.clone()
                    }
                }
                LitValueView::Str { .. } => ty(OBJ_N.get()),
                _ => current.clone(),
            },
            LetValueView::Ctor { i, .. } => {
                crate::compiler::lcnf::basic_ports::entries::ctor_info_type(i)
            }
            LetValueView::Box { .. }
            | LetValueView::Unbox { .. }
            | LetValueView::IsShared { .. } => unreachable_expr(316, 44),
            _ => current.clone(),
        })
    }

    /// `Code.explicitBoxing.visitLet`.
    fn visit_let(
        &mut self,
        m: &mut CompilerM<'_>,
        code: &Code,
        decl: &LetDecl,
        k: &Code,
    ) -> Res<Code> {
        let t = self.try_correct_let_decl_type(m, decl.r#type(), decl.value())?;
        let decl = let_decl_update(m, decl, t.clone(), decl.value().clone());
        let k = self.code(m, k)?;
        let value = decl.value().clone();
        match value.view() {
            LetValueView::Ctor { i, args } => {
                let iv = i.view();
                let is_scalar = iv.size.is_zero() && iv.usize.is_zero() && iv.ssize.is_zero();
                if is_scalar && expr_is_scalar(&t) {
                    let lit =
                        crate::compiler::lcnf::basic_ports::entries::lit_value_impure_type_scalar_num_lit(
                            &t, iv.cidx,
                        );
                    let decl = let_decl_update(m, &decl, decl.r#type().clone(), LetValue::lit(lit));
                    Ok(code_update_let(code, decl, k))
                } else {
                    self.with_cast_args(
                        m,
                        args,
                        |_| ty(TOBJ_N.get()),
                        |_, m, args| {
                            let decl = let_decl_update(
                                m,
                                &decl,
                                decl.r#type().clone(),
                                let_value_update_args(&value, args),
                            );
                            Ok(code_update_let(code, decl, k))
                        },
                    )
                }
            }
            LetValueView::Reuse { args, .. } => self.with_cast_args(
                m,
                args,
                |_| ty(TOBJ_N.get()),
                |_, m, args| {
                    let decl = let_decl_update(
                        m,
                        &decl,
                        decl.r#type().clone(),
                        let_value_update_args(&value, args),
                    );
                    Ok(code_update_let(code, decl, k))
                },
            ),
            LetValueView::Fap { r#fn, args } => {
                let Some(sig) = crate::compiler::lcnf::phase_ext::get_impure_signature(
                    m.inner_mut(),
                    r#fn.clone(),
                )?
                .get()
                .cloned() else {
                    return Ok(unreachable_code(VISIT_LET, 336, 45));
                };
                let ps = sig.params().clone();
                let st = sig.r#type().clone();
                self.with_cast_args(
                    m,
                    args,
                    |i| {
                        ps.get(i)
                            .map(|p| p.r#type().clone())
                            .unwrap_or_else(|| ty(TOBJ_N.get()))
                    },
                    |b, m, args| {
                        let decl = let_decl_update(
                            m,
                            &decl,
                            decl.r#type().clone(),
                            let_value_update_args(&value, args),
                        );
                        b.cast_result_if_needed(m, code, &decl, &st, k)
                    },
                )
            }
            LetValueView::Pap { r#fn, args } => {
                let Some(sig) = crate::compiler::lcnf::phase_ext::get_impure_signature(
                    m.inner_mut(),
                    r#fn.clone(),
                )?
                .get()
                .cloned() else {
                    return Ok(unreachable_code(VISIT_LET, 341, 45));
                };
                let f = if requires_boxed_version(m, &sig) {
                    mk_boxed_name(r#fn)
                } else {
                    r#fn.clone()
                };
                self.with_cast_args(
                    m,
                    args,
                    |_| ty(TOBJ_N.get()),
                    |_, m, args| {
                        let v = match value.view() {
                            LetValueView::Pap { r#fn: f0, args: a0 }
                                if f0.as_obj().ptr_eq(f.as_obj())
                                    && a0.as_obj().ptr_eq(args.as_obj()) =>
                            {
                                value.clone()
                            }
                            _ => LetValue::pap(f, args),
                        };
                        let decl = let_decl_update(m, &decl, decl.r#type().clone(), v);
                        Ok(code_update_let(code, decl, k))
                    },
                )
            }
            LetValueView::Fvar { args, .. } => self.with_cast_args(
                m,
                args,
                |_| ty(TOBJ_N.get()),
                |b, m, args| {
                    let decl = let_decl_update(
                        m,
                        &decl,
                        decl.r#type().clone(),
                        let_value_update_args(&value, args),
                    );
                    b.unbox_result_if_needed(m, code, &decl, k)
                },
            ),
            LetValueView::Box { .. }
            | LetValueView::Unbox { .. }
            | LetValueView::IsShared { .. } => Ok(unreachable_code(VISIT_LET, 353, 44)),
            _ => {
                let decl = let_decl_update(m, &decl, t, decl.value().clone());
                Ok(code_update_let(code, decl, k))
            }
        }
    }

    /// `unboxResultIfNeeded`.
    fn unbox_result_if_needed(
        &mut self,
        m: &mut CompilerM<'_>,
        code: &Code,
        decl: &LetDecl,
        k: Code,
    ) -> Res<Code> {
        if expr_is_scalar(decl.r#type()) {
            let aux = crate::compiler::lcnf::compiler_m_ports::entries::mk_let_decl(
                m,
                lean_types::lean::compiler::lcnf::basic::Purity::from_repr(IMPURE),
                Name::anonymous(),
                ty(TOBJ_N.get()),
                decl.value().clone(),
            )?;
            let decl = let_decl_update(
                m,
                decl,
                decl.r#type().clone(),
                LetValue::unbox(aux.fvar_id().clone()),
            );
            Ok(Code::r#let(aux, Code::r#let(decl, k)))
        } else {
            Ok(code_update_let(code, decl.clone(), k))
        }
    }

    /// `castResultIfNeeded`.
    fn cast_result_if_needed(
        &mut self,
        m: &mut CompilerM<'_>,
        code: &Code,
        decl: &LetDecl,
        exp: &Expr,
        k: Code,
    ) -> Res<Code> {
        if types_eqv_for_boxing(decl.r#type(), exp) {
            return Ok(code_update_let(code, decl.clone(), k));
        }
        let boxed_ty = boxed(decl.r#type());
        let cast = crate::compiler::lcnf::compiler_m_ports::entries::mk_let_decl(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(IMPURE),
            Name::anonymous(),
            boxed_ty,
            decl.value().clone(),
        )?;
        let v = self.mk_cast(
            m,
            &cast.fvar_id().clone(),
            &cast.r#type().clone(),
            &decl.r#type().clone(),
        )?;
        let decl = let_decl_update(m, decl, decl.r#type().clone(), v);
        Ok(Code::r#let(cast, Code::r#let(decl, k)))
    }
}

fn update_uset(code: &Code, f: FVarId, i: Nat, y: FVarId, k: Code) -> Code {
    match code.view() {
        CodeView::Uset {
            fvar_id,
            i: i0,
            y: y0,
            k: k0,
        } if fvar_id.as_obj().ptr_eq(f.as_obj())
            && i0.as_obj().ptr_eq(i.as_obj())
            && y0.as_obj().ptr_eq(y.as_obj())
            && k0.as_obj().ptr_eq(k.as_obj()) =>
        {
            code.clone()
        }
        _ => Code::uset(f, i, y, k),
    }
}

fn update_sset(code: &Code, f: FVarId, i: Nat, o: Nat, y: FVarId, t: Expr, k: Code) -> Code {
    match code.view() {
        CodeView::Sset {
            fvar_id,
            i: i0,
            offset,
            y: y0,
            ty: t0,
            k: k0,
        } if fvar_id.as_obj().ptr_eq(f.as_obj())
            && i0.as_obj().ptr_eq(i.as_obj())
            && offset.as_obj().ptr_eq(o.as_obj())
            && y0.as_obj().ptr_eq(y.as_obj())
            && t0.as_obj().ptr_eq(t.as_obj())
            && k0.as_obj().ptr_eq(k.as_obj()) =>
        {
            code.clone()
        }
        _ => Code::sset(f, i, o, y, t, k),
    }
}

fn update_cases(
    code: &Code,
    cs: &Cases,
    rt: Expr,
    discr: FVarId,
    alts: LArray<lean_types::lean::compiler::lcnf::basic::Alt>,
) -> Code {
    let cv = cs.view();
    if cv.result_type.as_obj().ptr_eq(rt.as_obj())
        && cv.discr.as_obj().ptr_eq(discr.as_obj())
        && cv.alts.as_obj().ptr_eq(alts.as_obj())
    {
        code.clone()
    } else {
        Code::cases(Cases::mk(cv.type_name.clone(), rt, discr, alts))
    }
}

/// `Lean.Compiler.LCNF.ExplicitBoxing.run`: boxing for each declaration, its auxiliary constants,
/// then the `_boxed` versions.
pub fn run(m: &mut CompilerM<'_>, decls: LArray<Decl>) -> Res<LArray<Decl>> {
    let mut out: Vec<Decl> = Vec::new();
    for decl in decls.iter() {
        match decl.value().view() {
            DeclValueView::Code { code } => {
                let sig = decl.to_signature();
                let mut b = Box {
                    curr_decl: sig.name().clone(),
                    result_type: sig.r#type().clone(),
                    aux_decls: Vec::new(),
                    next_aux_idx: 1,
                };
                let code = b.code(m, code)?;
                out.extend(b.aux_decls);
                let new_decl = decl.clone().with_value(DeclValue::code(code));
                let new_decl = crate::compiler::lcnf::elim_dead::decl_elim_dead_vars(
                    m,
                    lean_types::lean::compiler::lcnf::basic::Purity::from_repr(IMPURE),
                    new_decl,
                )?;
                out.push(new_decl);
            }
            _ => out.push(decl.clone()),
        }
    }
    add_boxed_versions(m, LArray::from_vec(out))
}

#[allow(dead_code)]
fn _unused(n: &Name) -> bool {
    matches!(n.view(), NameView::Anonymous)
}

/// `Lean.Compiler.LCNF.requiresBoxedVersion` (private; owned signature).
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ExplicitBoxing.0.Lean.Compiler.LCNF.requiresBoxedVersion", boxed, red_arg(x0, x4 borrowed, void), red_arg_boxed)]
pub fn requires_boxed_version_entry(m: &mut CompilerM<'_>, sig: Signature) -> Res<bool> {
    Ok(requires_boxed_version(m, &sig))
}

/// `Lean.Compiler.LCNF.mkBoxedVersion` (private; owned signature).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ExplicitBoxing.0.Lean.Compiler.LCNF.mkBoxedVersion",
    boxed
)]
pub fn mk_boxed_version_entry(m: &mut CompilerM<'_>, sig: Signature) -> Res<Decl> {
    mk_boxed_version(m, &sig)
}

/// `Lean.Compiler.LCNF.run` (private, `ExplicitBoxing`; borrowed declarations).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ExplicitBoxing.0.Lean.Compiler.LCNF.run",
    boxed
)]
pub fn run_entry(m: &mut CompilerM<'_>, decls: &LArray<Decl>) -> Res<LArray<Decl>> {
    run(m, decls.clone())
}

crate::static_name! {
    COMPILER_EXPLICIT_BOXING = "Compiler.explicitBoxing";
}

/// `builtin_initialize registerTraceClass `Compiler.explicitBoxing (inherited := true)`: its
/// `initFn` (`ref := decl_name%`, the `initFn`'s own name).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ExplicitBoxing.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.ExplicitBoxing.654907530._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let r = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Compiler", "LCNF", "ExplicitBoxing"],
        &["Lean", "Compiler", "LCNF", "initFn"],
        654907530,
        2,
    );
    crate::data::util::trace::register_trace_class(COMPILER_EXPLICIT_BOXING.get().clone(), true, r)
}

/// `def explicitBoxing : Pass where phase := .impure; phaseOut := .impure; name :=
/// `explicitBoxing; run := run` (own constant, spec 002 FR16).
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.explicitBoxing",
    module = "Lean.Compiler.LCNF.ExplicitBoxing"
)]
pub fn explicit_boxing_pass() -> lean_types::lean::compiler::lcnf::pass_manager::Pass {
    use lean_types::lean::compiler::lcnf::compiler_m::Phase;
    use lean_types::lean::compiler::lcnf::pass_manager::{Pass, PassApi as _};
    static PASS: lean_obj::LeanLazy<Pass> = lean_obj::LeanLazy::new(|| {
        Pass::mk(
            lean_obj::Nat::from_u64(0),
            Phase::Impure,
            Phase::Impure,
            false,
            crate::core::rt::names::name(&["explicitBoxing"]),
            lean_obj::Value::into_obj(explicit_boxing_run()),
        )
    });
    PASS.get().clone()
}

lean_obj::import! {
    pap fn explicit_boxing_run() -> lean_obj::closure::Closure = "l___private_Lean_Compiler_LCNF_ExplicitBoxing_0__Lean_Compiler_LCNF_run___boxed" / 6;
}

const MODULE: &str = "Lean.Compiler.LCNF.ExplicitBoxing";
const EXPLICIT_BOXING: &str =
    "_private.Lean.Compiler.LCNF.ExplicitBoxing.0.Lean.Compiler.LCNF.Code.explicitBoxing";
const TRY_CORRECT_LET_DECL_TYPE: &str = "_private.Lean.Compiler.LCNF.ExplicitBoxing.0.Lean.Compiler.LCNF.Code.explicitBoxing.tryCorrectLetDeclType";
const VISIT_LET: &str =
    "_private.Lean.Compiler.LCNF.ExplicitBoxing.0.Lean.Compiler.LCNF.Code.explicitBoxing.visitLet";

/// `unreachable!` in `BoxM (Code .impure)` at `decl`'s `line:col`: the panic, then `pure default`
/// (`instInhabitedOfMonad`, the code's `Inhabited` default), so the pass goes on as the original
/// does (spec 001 FR11).
fn unreachable_code(decl: &str, line: u32, col: u32) -> Code {
    crate::compiler_ir::panic_at(
        <Code as lean_types::derive::Inhabited>::default_value(),
        decl,
        MODULE,
        line,
        col,
        "unreachable code has been reached",
    )
}

/// `unreachable!` in `tryCorrectLetDeclType`'s `BoxM Expr`: the panic, then `pure default`
/// (`instInhabitedExpr`'s value).
fn unreachable_expr(line: u32, col: u32) -> Expr {
    crate::compiler_ir::panic_at(
        crate::lean_globals::lean::expr::INST_INHABITED_EXPR
            .get()
            .default()
            .clone(),
        TRY_CORRECT_LET_DECL_TYPE,
        MODULE,
        line,
        col,
        "unreachable code has been reached",
    )
}
