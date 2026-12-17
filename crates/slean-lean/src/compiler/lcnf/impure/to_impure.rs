//! Port of `Lean.Compiler.LCNF.ToImpure` (`src/Lean/Compiler/LCNF/ToImpure.lean`): the
//! conversion of mono code to impure code (constructor layouts, projections, boxed calls, spill
//! objects). The builder's substitution and join point masks are Rust data (spec 019 FR3); the
//! attribute and the pass structure stay Lean's.

use crate::compiler::lcnf::impure::lcnf_m::{expr_is_erased, expr_is_scalar, expr_is_void};
use crate::compiler::lcnf::impure::to_impure_type::has_trivial_impure_structure_q;
use crate::compiler::lcnf::impure::to_impure_type::{
    ctor_field_info_spill_depth, get_ctor_layout, name_to_impure_type, num_spill_objs,
    spill_ctor_info, spill_link_idx, to_impure_type,
};
use crate::core::rt::core_m::CoreOps;
use lean_obj::{LArray, Nat, Obj};
use lean_types::init::prelude::{Name, NameApi};
use lean_types::lean::compiler::lcnf::basic::{
    Alt, AltApi, AltView, Arg, ArgApi, ArgView, Cases, CasesApi, Code, CodeApi, CodeView, CtorInfo,
    Decl, DeclApi, DeclValue, DeclValueApi, DeclValueView, FunDecl, FunDeclApi, LetDecl,
    LetDeclApi, LetValue, LetValueApi, LetValueView, LitValue, LitValueView, Param, ParamApi,
    Purity, SignatureApi,
};
use lean_types::lean::compiler::lcnf::irrelevant::TrivialStructureInfoApi;
use lean_types::lean::compiler::lcnf::to_impure_type::{
    CtorFieldInfo, CtorFieldInfoView, CtorLayoutApi,
};
use lean_types::lean::declaration::{ConstantInfoView, ConstructorValApi, InductiveValApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprApi, ExprView, FVarId};
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use lean_types::{List, ListApi, OptionApi};
use std::collections::HashMap;

type Res<T> = Result<T, Exception>;
const IMPURE: u8 = Purity::Impure as u8;

crate::static_name! {
    SPILL = "_spill";
    OVERAP = "overap";
    OBJ_N = "obj";
    TOBJ_N = "tobj";
    TAGGED_N = "tagged";
    UINT8_N = "UInt8";
    UINT16_N = "UInt16";
    UINT32_N = "UInt32";
    UINT64_N = "UInt64";
    USIZE_N = "USize";
    ERASED_N = "lcErased";
    VOID_N = "lcVoid";
}

fn ty(n: &Name) -> Expr {
    Expr::r#const(n.clone(), List::nil())
}

/// `ToImpureM`'s `BuilderState`.
#[derive(Default)]
struct Builder {
    subst: HashMap<FVarId, Arg>,
    jp_param_mask: HashMap<FVarId, Vec<bool>>,
}

/// `NormFVarResult`.
enum Norm {
    Fvar(FVarId),
    Erased,
}

impl Builder {
    /// `normFVar` (a translator's substitution: one step).
    fn norm_fvar(&self, f: &FVarId) -> Norm {
        match self.subst.get(f).map(|a| a.view()) {
            Some(ArgView::Fvar { fvar_id }) => Norm::Fvar(fvar_id.clone()),
            Some(_) => Norm::Erased,
            None => Norm::Fvar(f.clone()),
        }
    }

    /// `normArg` (the type arguments' types are left as they are: `Arg.toImpure` erases them).
    fn norm_arg(&self, a: &Arg) -> Arg {
        match a.view() {
            ArgView::Fvar { fvar_id } => match self.subst.get(fvar_id) {
                Some(b) => b.clone(),
                None => a.clone(),
            },
            _ => a.clone(),
        }
    }

    /// `addSubst`.
    fn add_subst(&mut self, f: &FVarId, a: Arg) {
        self.subst.insert(f.clone(), a);
    }

    /// `Arg.toImpure`.
    fn arg_to_impure(&self, a: &Arg) -> Arg {
        match self.norm_arg(a).view() {
            ArgView::Fvar { fvar_id } => Arg::fvar(fvar_id.clone()),
            _ => Arg::erased(),
        }
    }

    fn args_to_impure(&self, args: &LArray<Arg>) -> LArray<Arg> {
        LArray::from_vec(args.iter().map(|a| self.arg_to_impure(a)).collect())
    }

    /// `normLetValue` (one substitution step, as a translator's).
    fn norm_let_value(&self, v: &LetValue) -> LetValue {
        let norm_args =
            |args: &LArray<Arg>| LArray::from_vec(args.iter().map(|a| self.norm_arg(a)).collect());
        match v.view() {
            LetValueView::Proj {
                type_name,
                idx,
                r#struct,
            } => match self.norm_fvar(r#struct) {
                Norm::Fvar(f) => LetValue::proj(type_name.clone(), idx.clone(), f),
                Norm::Erased => LetValue::erased(),
            },
            LetValueView::Const {
                decl_name,
                us,
                args,
            } => LetValue::r#const(decl_name.clone(), us.clone(), norm_args(args)),
            LetValueView::Fvar { fvar_id, args } => match self.norm_fvar(fvar_id) {
                Norm::Fvar(f) => LetValue::fvar(f, norm_args(args)),
                Norm::Erased => LetValue::erased(),
            },
            _ => v.clone(),
        }
    }
}

fn add_let_decl(m: &mut CompilerM<'_>, d: &LetDecl) {
    crate::compiler::lcnf::lctx_store::add_let_decl(
        m,
        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(IMPURE),
        d.clone(),
    );
}

/// `Lean.Compiler.LCNF.Param.toImpure`.
fn param_to_impure(m: &mut CompilerM<'_>, b: &mut Builder, p: &Param) -> Res<Param> {
    let t = to_impure_type(m.inner_mut(), p.r#type())?;
    if expr_is_void(&t) || expr_is_erased(&t) {
        b.add_subst(p.fvar_id(), Arg::erased());
    }
    let p = p.clone().with_type(t);
    crate::compiler::lcnf::lctx_store::add_param(
        m,
        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(IMPURE),
        p.clone(),
    );
    Ok(p)
}

/// `Lean.Compiler.LCNF.lowerSpillObjs`: the first `depth` spill objects of `base`.
fn lower_spill_objs(m: &mut CompilerM<'_>, base: &FVarId, depth: &Nat) -> Res<Vec<LetDecl>> {
    let mut decls = Vec::new();
    let mut curr = base.clone();
    let n = depth.to_u64().unwrap_or(0);
    for _ in 0..n {
        let name = crate::compiler::lcnf::compiler_m_ports::entries::mk_fresh_binder_name(
            m,
            SPILL.get().clone(),
        )?;
        let d = crate::compiler::lcnf::compiler_m_ports::entries::mk_let_decl(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(IMPURE),
            name,
            ty(OBJ_N.get()),
            LetValue::oproj(spill_link_idx(), curr.clone()),
        )?;
        curr = d.fvar_id().clone();
        decls.push(d);
    }
    Ok(decls)
}

/// `Lean.Compiler.LCNF.mkSpillObjs`: the spill objects of `objArgs` (innermost first) and the
/// constructor object's arguments.
fn mk_spill_objs(
    m: &mut CompilerM<'_>,
    ctor_name: &Name,
    obj_args: Vec<Arg>,
) -> Res<(Vec<LetDecl>, Vec<Arg>)> {
    let mut decls = Vec::new();
    let mut args = obj_args;
    let n = num_spill_objs(&Nat::from_u64(args.len() as u64))
        .to_u64()
        .unwrap_or(0);
    let link = spill_link_idx().to_u64().unwrap_or(u64::MAX) as usize;
    for d in (0..n as usize).rev() {
        let start = ((d + 1) * link).min(args.len());
        let spill_args: Vec<Arg> = args[start..].to_vec();
        let name = crate::compiler::lcnf::compiler_m_ports::entries::mk_fresh_binder_name(
            m,
            SPILL.get().clone(),
        )?;
        let info = spill_ctor_info(ctor_name, Nat::from_u64(spill_args.len() as u64));
        let decl = crate::compiler::lcnf::compiler_m_ports::entries::mk_let_decl(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(IMPURE),
            name,
            ty(OBJ_N.get()),
            LetValue::ctor(info, LArray::from_vec(spill_args)),
        )?;
        args.truncate(start);
        args.push(Arg::fvar(decl.fvar_id().clone()));
        decls.push(decl);
    }
    Ok((decls, args))
}

/// `Lean.Compiler.LCNF.attachLetDecls`.
fn attach_let_decls(decls: &[LetDecl], code: Code) -> Code {
    decls
        .iter()
        .rev()
        .fold(code, |code, d| Code::r#let(d.clone(), code))
}

/// `Lean.Compiler.LCNF.lowerProj`.
fn lower_proj(
    base: &FVarId,
    spills: &[LetDecl],
    ctor_info: &CtorInfo,
    field: &CtorFieldInfo,
) -> (LetValue, Expr) {
    let _ = spills;

    match field.view() {
        CtorFieldInfoView::Object { i, r#type } => {
            (LetValue::oproj(i.clone(), base.clone()), r#type.clone())
        }
        CtorFieldInfoView::Spilled { depth, i, r#type } => {
            let at = depth.to_u64().unwrap_or(0).saturating_sub(1) as usize;
            let f = match spills.get(at) {
                Some(d) => d.fvar_id().clone(),
                None => crate::compiler_ir::array_get_bang_out_of_bounds(LetDecl::mk(
                    FVarId::mk(Name::anonymous()),
                    Name::anonymous(),
                    ty(ERASED_N.get()),
                    LetValue::erased(),
                ))
                .fvar_id()
                .clone(),
            };
            (LetValue::oproj(i.clone(), f), r#type.clone())
        }
        CtorFieldInfoView::Usize { i } => {
            (LetValue::uproj(i.clone(), base.clone()), ty(USIZE_N.get()))
        }
        CtorFieldInfoView::Scalar { offset, r#type, .. } => {
            let v = ctor_info.view();
            (
                LetValue::sproj(v.size.add(v.usize), offset.clone(), base.clone()),
                r#type.clone(),
            )
        }
        CtorFieldInfoView::Erased => (LetValue::erased(), ty(ERASED_N.get())),
        CtorFieldInfoView::Void => (LetValue::erased(), ty(VOID_N.get())),
        CtorFieldInfoView::_Phantom(..) => unreachable!(),
    }
}

/// `Lean.Compiler.LCNF.litValueImpureType`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToImpure.0.Lean.Compiler.LCNF.litValueImpureType",
    boxed
)]
pub fn lit_value_impure_type(v: &LitValue) -> Expr {
    match v.view() {
        LitValueView::Nat { val } => {
            // v4.37: `if Nat.isPossibleRef n then tobject else tagged` (a literal past `2^31 - 1`
            // may be allocated); before, `n < UInt32.size`.
            let bound = if slean_version::TARGET.minor() >= 37 {
                1 << 31
            } else {
                1 << 32
            };
            if *val < Nat::from_u64(bound) {
                ty(TAGGED_N.get())
            } else {
                ty(TOBJ_N.get())
            }
        }
        LitValueView::Str { .. } => ty(OBJ_N.get()),
        LitValueView::Uint8 { .. } => ty(UINT8_N.get()),
        LitValueView::Uint16 { .. } => ty(UINT16_N.get()),
        LitValueView::Uint32 { .. } => ty(UINT32_N.get()),
        LitValueView::Uint64 { .. } => ty(UINT64_N.get()),
        LitValueView::Usize { .. } => ty(USIZE_N.get()),
        LitValueView::_Phantom(..) => unreachable!(),
    }
}

/// `Lean.Compiler.LCNF.lowerResultType`.
pub fn lower_result_type(
    m: &mut lean_types::monad::CoreM<'_>,
    t: &Expr,
    arity: usize,
) -> Res<Expr> {
    // `resultTypeForArity`.
    let mut t = t.clone();
    let mut arity = arity;
    while arity > 0 {
        let next = match t.view() {
            ExprView::ForallE { body, .. } => body.clone(),
            ExprView::Const { decl_name, .. }
                if crate::compiler::to_ir_type::name1(decl_name) == Some("lcErased") =>
            {
                t = ty(ERASED_N.get());
                break;
            }
            _ => {
                t = crate::compiler_ir::panic_at(
                    Expr::bvar(Nat::small(0)),
                    "Lean.Compiler.LCNF.lowerResultType.resultTypeForArity",
                    "Lean.Compiler.LCNF.ToImpure",
                    113,
                    11,
                    "invalid arity",
                );
                break;
            }
        };
        t = next;
        arity -= 1;
    }
    to_impure_type(m, &t)
}

/// An instruction lowered before its continuation (`Code.toImpure`'s results, built back to
/// front once the continuation is lowered).
enum Frame {
    Let(LetDecl),
    Uset(FVarId, Nat, FVarId),
    Sset(FVarId, Nat, Nat, FVarId, Expr),
    /// A join point: its lowered parameters and body, and the source declaration (its type is
    /// lowered, and it is added to the local context, after the continuation).
    Jp(FunDecl, LArray<Param>, usize, Code),
}

/// What one `lowerLet` step leaves: the code continues with `k`, or it ends here.
enum Step {
    Continue,
    Done(Code),
}

/// `fields[i]!` (`CtorFieldInfo`'s default, `erased`, out of bounds).
fn field_at(fields: &LArray<CtorFieldInfo>, i: usize) -> CtorFieldInfo {
    match fields.get(i) {
        Some(f) => f.clone(),
        None => {
            crate::compiler_ir::array_get_bang_out_of_bounds(CtorFieldInfo::from_obj(Obj::boxed(0)))
        }
    }
}

/// `Lean.Compiler.LCNF.lowerLet`: the frames of `decl`, its continuation lowered by the caller.
fn lower_let(
    m: &mut CompilerM<'_>,
    b: &mut Builder,
    decl: &LetDecl,
    frames: &mut Vec<Frame>,
) -> Res<Step> {
    let value = b.norm_let_value(decl.value());
    let fvar = decl.fvar_id().clone();
    let binder = decl.binder_name().clone();
    let continue_let = |m: &mut CompilerM<'_>, frames: &mut Vec<Frame>, d: LetDecl| {
        add_let_decl(m, &d);
        frames.push(Frame::Let(d));
        Ok(Step::Continue)
    };
    match value.view() {
        LetValueView::Lit { value: lit } => {
            let d = LetDecl::mk(
                fvar,
                binder,
                lit_value_impure_type(lit),
                LetValue::lit(lit.clone()),
            );
            continue_let(m, frames, d)
        }
        LetValueView::Proj {
            type_name,
            idx,
            r#struct,
        } => {
            if let Some(info) = has_trivial_impure_structure_q(m.inner_mut(), type_name.clone())?
                .get()
                .cloned()
            {
                if info.field_idx() == idx {
                    b.add_subst(&fvar, Arg::fvar(r#struct.clone()));
                } else {
                    b.add_subst(&fvar, Arg::erased());
                }
                return Ok(Step::Continue);
            }
            match b.norm_fvar(r#struct) {
                Norm::Fvar(base) => {
                    let env = m.inner().env();
                    let ctor_name =
                        match crate::env::environment::find_q(env, type_name.clone(), false)
                            .get()
                            .map(|c| c.view())
                        {
                            Some(ConstantInfoView::InductInfo { val }) => {
                                let cs: Vec<Name> = val.ctors().iter().cloned().collect();
                                if cs.len() == 1 {
                                    Some(cs[0].clone())
                                } else {
                                    None
                                }
                            }
                            _ => None,
                        };
                    let Some(ctor_name) = ctor_name else {
                        crate::compiler_ir::panic_at(
                            Obj::boxed(0),
                            "Lean.Compiler.LCNF.lowerLet",
                            "Lean.Compiler.LCNF.ToImpure",
                            145,
                            12,
                            "projection of non-structure type",
                        );
                        return Ok(Step::Done(Code::unreach(ty(TOBJ_N.get()))));
                    };
                    let layout = get_ctor_layout(m.inner_mut(), &ctor_name)?;
                    let i = idx.to_u64().unwrap_or(u64::MAX) as usize;
                    let field = field_at(layout.field_info(), i);
                    let spills = lower_spill_objs(m, &base, &ctor_field_info_spill_depth(&field))?;
                    let (result, t) = lower_proj(&base, &spills, layout.ctor_info(), &field);
                    if matches!(result.view(), LetValueView::Erased) {
                        b.add_subst(&fvar, Arg::erased());
                        return Ok(Step::Continue);
                    }
                    frames.extend(spills.into_iter().map(Frame::Let));
                    continue_let(m, frames, LetDecl::mk(fvar, binder, t, result))
                }
                Norm::Erased => {
                    b.add_subst(&fvar, Arg::erased());
                    Ok(Step::Continue)
                }
            }
        }
        LetValueView::Const {
            decl_name: name,
            args,
            ..
        } => {
            let ir_args = b.args_to_impure(args);
            if let Some(sig) =
                crate::compiler::lcnf::phase_ext::get_impure_signature(m.inner_mut(), name.clone())?
                    .get()
                    .cloned()
            {
                return mk_application(m, frames, decl, name, sig.params().len(), ir_args);
            }
            if let Some(d) =
                crate::compiler::lcnf::phase_ext::get_mono_decl(m.inner_mut(), name.clone())?
                    .get()
                    .cloned()
            {
                return mk_application(
                    m,
                    frames,
                    decl,
                    name,
                    d.to_signature().params().len(),
                    ir_args,
                );
            }
            let env = m.inner().env();
            match crate::env::environment::find_q(env, name.clone(), false)
                .get()
                .cloned()
            {
                Some(ci) => match ci.view() {
                    ConstantInfoView::CtorInfo { val } => {
                        if let Some(info) =
                            has_trivial_impure_structure_q(m.inner_mut(), val.induct().clone())?
                                .get()
                                .cloned()
                        {
                            let at = info
                                .num_params()
                                .add(info.field_idx())
                                .to_u64()
                                .unwrap_or(u64::MAX) as usize;
                            let arg = match args.get(at) {
                                Some(a) => a.clone(),
                                None => {
                                    crate::compiler_ir::array_get_bang_out_of_bounds(Arg::erased())
                                }
                            };
                            b.add_subst(&fvar, arg);
                            return Ok(Step::Continue);
                        }
                        let t = name_to_impure_type(m.inner_mut(), val.induct())?;
                        if expr_is_scalar(&t) {
                            let lit = crate::compiler::lcnf::basic_ports::entries::lit_value_impure_type_scalar_num_lit(&t, val.cidx());
                            return continue_let(
                                m,
                                frames,
                                LetDecl::mk(fvar, binder, t, LetValue::lit(lit)),
                            );
                        }
                        let layout = get_ctor_layout(m.inner_mut(), name)?;
                        let fields = layout.field_info();
                        let np = val.num_params().to_u64().unwrap_or(0) as usize;
                        let ir_args: Vec<Arg> = ir_args.iter().skip(np).cloned().collect();
                        if ir_args.len() != fields.len() {
                            // An overapplied constructor arises from transformations of unreachable code.
                            return Ok(Step::Done(Code::unreach(ty(TOBJ_N.get()))));
                        }
                        let mut obj_args = Vec::new();
                        for (i, f) in fields.iter().enumerate() {
                            let is_obj_or_spilled = matches!(
                                f.view(),
                                CtorFieldInfoView::Object { .. }
                                    | CtorFieldInfoView::Spilled { .. }
                            );
                            if is_obj_or_spilled {
                                obj_args.push(ir_args.get(i).cloned().unwrap_or_else(|| {
                                    crate::compiler_ir::array_get_bang_out_of_bounds(Arg::erased())
                                }));
                            }
                        }
                        let (spills, obj_args) = mk_spill_objs(m, name, obj_args)?;
                        let ctor_info = layout.ctor_info().clone();
                        let d = LetDecl::mk(
                            fvar.clone(),
                            binder,
                            crate::compiler::lcnf::basic_ports::entries::ctor_info_type(&ctor_info),
                            LetValue::ctor(ctor_info.clone(), LArray::from_vec(obj_args)),
                        );
                        add_let_decl(m, &d);
                        frames.extend(spills.into_iter().map(Frame::Let));
                        frames.push(Frame::Let(d));
                        // `lowerNonObjectFields`.
                        let iv = ctor_info.view();
                        for (i, a) in ir_args.iter().enumerate() {
                            if let ArgView::Fvar { fvar_id } = a.view() {
                                match field_at(fields, i).view() {
                                    CtorFieldInfoView::Usize { i: ui } => frames.push(Frame::Uset(
                                        fvar.clone(),
                                        ui.clone(),
                                        fvar_id.clone(),
                                    )),
                                    CtorFieldInfoView::Scalar { offset, r#type, .. } => frames
                                        .push(Frame::Sset(
                                            fvar.clone(),
                                            iv.size.add(iv.usize),
                                            offset.clone(),
                                            fvar_id.clone(),
                                            r#type.clone(),
                                        )),
                                    _ => {}
                                }
                            }
                        }
                        Ok(Step::Continue)
                    }
                    ConstantInfoView::DefnInfo { .. } | ConstantInfoView::OpaqueInfo { .. } => {
                        mk_fap(m, frames, decl, name, ir_args)
                    }
                    ConstantInfoView::RecInfo { .. } => {
                        let msg = crate::core::rt::message::of_format(
                            lean_types::init::data::format::basic::Format::text(
                                lean_obj::LString::new(&format!(
                                    "code generator does not support recursor `{}` yet, consider using 'match ... with' and/or structural recursion",
                                    crate::compiler_ir::compiler::old::name_to_string(name)
                                )),
                            ),
                        );
                        crate::core::rt::monad_env::throw_error(
                            &mut crate::compiler::lcnf::impure::lcnf_m::CompilerTrace(m),
                            msg,
                        )
                    }
                    _ => {
                        let msg = crate::core::rt::message::of_format(
                            lean_types::init::data::format::basic::Format::text(
                                lean_obj::LString::new(&format!(
                                    "ToImpure: unexpected use of noncomputable declaration `{}`; please report this issue",
                                    crate::compiler_ir::compiler::old::name_to_string(name)
                                )),
                            ),
                        );
                        crate::core::rt::monad_env::throw_error(
                            &mut crate::compiler::lcnf::impure::lcnf_m::CompilerTrace(m),
                            msg,
                        )
                    }
                },
                None => {
                    crate::compiler_ir::panic_at(
                        Obj::boxed(0),
                        "Lean.Compiler.LCNF.lowerLet",
                        "Lean.Compiler.LCNF.ToImpure",
                        220,
                        14,
                        "reference to unbound name",
                    );
                    Ok(Step::Done(Code::unreach(ty(TOBJ_N.get()))))
                }
            }
        }
        LetValueView::Fvar { fvar_id, args } => {
            let ir_args = b.args_to_impure(args);
            let t = crate::compiler::lcnf::types::entries::boxed(&to_impure_type(
                m.inner_mut(),
                decl.r#type(),
            )?);
            continue_let(
                m,
                frames,
                LetDecl::mk(fvar, binder, t, LetValue::fvar(fvar_id.clone(), ir_args)),
            )
        }
        _ => {
            // `.erased`.
            b.add_subst(&fvar, Arg::erased());
            Ok(Step::Continue)
        }
    }
}

/// `lowerLet.mkFap`.
fn mk_fap(
    m: &mut CompilerM<'_>,
    frames: &mut Vec<Frame>,
    decl: &LetDecl,
    name: &Name,
    args: LArray<Arg>,
) -> Res<Step> {
    let t = to_impure_type(m.inner_mut(), decl.r#type())?;
    let d = LetDecl::mk(
        decl.fvar_id().clone(),
        decl.binder_name().clone(),
        t,
        LetValue::fap(name.clone(), args),
    );
    add_let_decl(m, &d);
    frames.push(Frame::Let(d));
    Ok(Step::Continue)
}

/// `lowerLet.mkApplication` (with `mkPap` and `mkOverApplication`).
fn mk_application(
    m: &mut CompilerM<'_>,
    frames: &mut Vec<Frame>,
    decl: &LetDecl,
    name: &Name,
    num_params: usize,
    args: LArray<Arg>,
) -> Res<Step> {
    let num_args = args.len();
    if num_args < num_params {
        let d = LetDecl::mk(
            decl.fvar_id().clone(),
            decl.binder_name().clone(),
            ty(OBJ_N.get()),
            LetValue::pap(name.clone(), args),
        );
        add_let_decl(m, &d);
        frames.push(Frame::Let(d));
        Ok(Step::Continue)
    } else if num_args == num_params {
        mk_fap(m, frames, decl, name, args)
    } else {
        let t = crate::compiler::lcnf::types::entries::boxed(&to_impure_type(
            m.inner_mut(),
            decl.r#type(),
        )?);
        let first: LArray<Arg> = LArray::from_vec(args.iter().take(num_params).cloned().collect());
        let rest: LArray<Arg> = LArray::from_vec(args.iter().skip(num_params).cloned().collect());
        let aux_name = Name::str(decl.binder_name().clone(), lean_obj::LString::new("overap"));
        let aux = crate::compiler::lcnf::compiler_m_ports::entries::mk_let_decl(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(IMPURE),
            aux_name,
            ty(OBJ_N.get()),
            LetValue::fap(name.clone(), first),
        )?;
        let res = LetDecl::mk(
            decl.fvar_id().clone(),
            decl.binder_name().clone(),
            t,
            LetValue::fvar(aux.fvar_id().clone(), rest),
        );
        add_let_decl(m, &res);
        frames.push(Frame::Let(aux));
        frames.push(Frame::Let(res));
        Ok(Step::Continue)
    }
}

/// `withNormFVarResult`: `k x` for a variable, `mkReturnErased` for `◾`.
fn with_norm(
    m: &mut CompilerM<'_>,
    r: Norm,
    k: impl FnOnce(&mut CompilerM<'_>, FVarId) -> Res<Code>,
) -> Res<Code> {
    match r {
        Norm::Fvar(f) => k(m, f),
        Norm::Erased => crate::compiler::lcnf::compiler_m_ports::entries::mk_return_erased(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(IMPURE),
        ),
    }
}

/// `Lean.Compiler.LCNF.Code.toImpure`.
fn code_to_impure(m: &mut CompilerM<'_>, b: &mut Builder, c: &Code) -> Res<Code> {
    let mut frames: Vec<Frame> = Vec::new();
    let mut c = c.clone();
    let term = loop {
        match c.view() {
            CodeView::Let { decl, k } => {
                let k = k.clone();
                match lower_let(m, b, decl, &mut frames)? {
                    Step::Continue => c = k,
                    Step::Done(code) => break code,
                }
            }
            CodeView::Jp { decl, k } => {
                let dv = decl.view();
                let mut params = Vec::with_capacity(dv.params.len());
                for p in dv.params.iter() {
                    params.push(param_to_impure(m, b, p)?);
                }
                let keep: Vec<bool> = params
                    .iter()
                    .map(|p| !(expr_is_void(p.r#type()) || expr_is_erased(p.r#type())))
                    .collect();
                b.jp_param_mask.insert(dv.fvar_id.clone(), keep.clone());
                let filtered: Vec<Param> = params
                    .iter()
                    .zip(keep.iter())
                    .filter(|(_, k)| **k)
                    .map(|(p, _)| p.clone())
                    .collect();
                let value = code_to_impure(m, b, dv.value)?;
                let n = params.len();
                frames.push(Frame::Jp(
                    decl.clone(),
                    LArray::from_vec(filtered),
                    n,
                    value,
                ));
                c = k.clone();
            }
            CodeView::Jmp { fvar_id, args } => {
                let keep = match b.jp_param_mask.get(fvar_id) {
                    Some(k) => k.clone(),
                    None => crate::compiler_ir::hash_map_get_bang_missing(Vec::new()),
                };
                let filtered: Vec<Arg> = args
                    .iter()
                    .zip(keep.iter())
                    .filter(|(_, k)| **k)
                    .map(|(a, _)| b.arg_to_impure(a))
                    .collect();
                break Code::jmp(fvar_id.clone(), LArray::from_vec(filtered));
            }
            CodeView::Cases { cases } => {
                let cv = cases.view();
                if let Some(info) =
                    has_trivial_impure_structure_q(m.inner_mut(), cv.type_name.clone())?
                        .get()
                        .cloned()
                {
                    let Some(AltView::Alt {
                        params: ps,
                        code: k,
                        ..
                    }) = cv.alts.get(0).map(|a| a.view())
                    else {
                        break Code::unreach(ty(TOBJ_N.get()));
                    };
                    let field_idx = info.field_idx().to_u64().unwrap_or(u64::MAX) as usize;
                    for (idx, p) in ps.iter().enumerate() {
                        if idx == field_idx {
                            b.add_subst(p.fvar_id(), Arg::fvar(cv.discr.clone()));
                        } else {
                            b.add_subst(p.fvar_id(), Arg::erased());
                        }
                    }
                    c = k.clone();
                    continue;
                }
                let r = b.norm_fvar(cv.discr);
                let code = with_norm(m, r, |m, discr| {
                    let result_type = to_impure_type(m.inner_mut(), cv.result_type)?;
                    let mut alts = Vec::with_capacity(cv.alts.len());
                    for alt in cv.alts.iter() {
                        alts.push(alt_to_impure(m, b, &discr, alt)?);
                    }
                    let t = name_to_impure_type(m.inner_mut(), cv.type_name)?;
                    let type_name = match crate::data::vocab::expr::get_app_fn(&t).view() {
                        ExprView::Const { decl_name, .. } => decl_name.clone(),
                        _ => crate::compiler_ir::panic_at(
                            Name::anonymous(),
                            "Lean.Expr.constName!",
                            "Lean.Expr",
                            0,
                            0,
                            "constant expected",
                        ),
                    };
                    Ok(Code::cases(Cases::mk(
                        type_name,
                        result_type,
                        discr,
                        LArray::from_vec(alts),
                    )))
                })?;
                break code;
            }
            CodeView::Return { fvar_id } => {
                let r = b.norm_fvar(fvar_id);
                break with_norm(m, r, |_, f| Ok(Code::r#return(f)))?;
            }
            CodeView::Unreach { r#type } => {
                break Code::unreach(to_impure_type(m.inner_mut(), r#type)?);
            }
            _ => {
                crate::compiler_ir::panic_at(
                    Obj::boxed(0),
                    "Lean.Compiler.LCNF.Code.toImpure",
                    "Lean.Compiler.LCNF.ToImpure",
                    302,
                    14,
                    "all local functions should be λ-lifted",
                );
                break Code::unreach(ty(TOBJ_N.get()));
            }
        }
    };
    let mut code = term;
    while let Some(f) = frames.pop() {
        code = match f {
            Frame::Let(d) => Code::r#let(d, code),
            Frame::Uset(x, i, y) => Code::uset(x, i, y, code),
            Frame::Sset(x, i, o, y, t) => Code::sset(x, i, o, y, t, code),
            Frame::Jp(src, params, n, value) => {
                let sv = src.view();
                let t = lower_result_type(m.inner_mut(), sv.r#type, n)?;
                let d = FunDecl::mk(sv.fvar_id.clone(), sv.binder_name.clone(), params, t, value);
                crate::compiler::lcnf::lctx_store::add_fun_decl(
                    m,
                    lean_types::lean::compiler::lcnf::basic::Purity::from_repr(IMPURE),
                    d.clone(),
                );
                Code::jp(d, code)
            }
        };
    }
    Ok(code)
}

/// `Lean.Compiler.LCNF.Alt.toImpure`.
fn alt_to_impure(m: &mut CompilerM<'_>, b: &mut Builder, discr: &FVarId, alt: &Alt) -> Res<Alt> {
    match alt.view() {
        AltView::Alt {
            ctor_name,
            params,
            code,
        } => {
            let layout = get_ctor_layout(m.inner_mut(), ctor_name)?;
            let fields = layout.field_info();
            let depth = fields.iter().fold(Nat::small(0), |acc, f| {
                let d = ctor_field_info_spill_depth(f);
                if acc < d { d } else { acc }
            });
            let spills = lower_spill_objs(m, discr, &depth)?;
            let ctor_info = layout.ctor_info();
            // `lowerParams`.
            let mut decls = Vec::new();
            let mut ok = params.len() == fields.len();
            for (p, f) in params.iter().zip(fields.iter()) {
                let (result, t) = lower_proj(discr, &spills, ctor_info, f);
                if matches!(result.view(), LetValueView::Erased) {
                    b.add_subst(p.fvar_id(), Arg::erased());
                } else {
                    let d = LetDecl::mk(p.fvar_id().clone(), p.binder_name().clone(), t, result);
                    add_let_decl(m, &d);
                    decls.push(d);
                }
            }
            let body = if ok {
                code_to_impure(m, b, code)?
            } else {
                ok = false;
                crate::compiler_ir::panic_at(
                    Obj::boxed(0),
                    "Lean.Compiler.LCNF.Alt.toImpure",
                    "Lean.Compiler.LCNF.ToImpure",
                    324,
                    23,
                    "mismatched fields and params",
                );
                Code::unreach(ty(TOBJ_N.get()))
            };
            let _ = ok;
            let body = attach_let_decls(&decls, body);
            Ok(Alt::ctor_alt(
                ctor_info.clone(),
                attach_let_decls(&spills, body),
            ))
        }
        AltView::Default { code } => Ok(Alt::default(code_to_impure(m, b, code)?)),
        _ => Ok(alt.clone()),
    }
}

crate::static_name! {
    COMPILER_TO_IMPURE = "Compiler.toImpure";
}

/// `Lean.Compiler.LCNF.Decl.toImpure`: the impure declaration, saved in the impure phase.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToImpure.0.Lean.Compiler.LCNF.Decl.toImpure",
    boxed
)]
pub fn decl_to_impure(m: &mut CompilerM<'_>, decl: Decl) -> Res<Decl> {
    let mut b = Builder::default();
    // `lowerDecl`.
    let sig = decl.to_signature().clone();
    let mut params = Vec::with_capacity(sig.params().len());
    for p in sig.params().iter() {
        params.push(param_to_impure(m, &mut b, p)?);
    }
    let mut result_type = lower_result_type(m.inner_mut(), sig.r#type(), sig.params().len())?;
    let name = sig.name().clone();
    let tagged_return = crate::env::attributes::has_tag(
        crate::lean_globals::lean::compiler::lcnf::to_impure::TAGGED_RETURN_ATTR.get(),
        m.inner().env(),
        name.clone(),
    );
    let value = match decl.value().view() {
        DeclValueView::Code { code } => {
            if tagged_return {
                let msg = crate::m!(
                    "Error while compiling function '",
                    name.clone(),
                    "': @[tagged_return] is only valid for extern declarations"
                );
                return crate::core::rt::monad_env::throw_error(
                    &mut crate::compiler::lcnf::impure::lcnf_m::CompilerTrace(m),
                    msg,
                );
            }
            DeclValue::code(code_to_impure(m, &mut b, code)?)
        }
        DeclValueView::Extern { extern_attr_data } => {
            if tagged_return {
                if expr_is_scalar(&result_type) {
                    let msg = crate::m!(
                        "@[tagged_return] on function '",
                        name.clone(),
                        "' with scalar return type ",
                        result_type.clone()
                    );
                    return crate::core::rt::monad_env::throw_error(
                        &mut crate::compiler::lcnf::impure::lcnf_m::CompilerTrace(m),
                        msg,
                    );
                }
                result_type = ty(TAGGED_N.get());
            }
            DeclValue::r#extern(extern_attr_data.clone())
        }
        DeclValueView::_Phantom(..) => unreachable!(),
    };
    let sig = sig
        .with_type(result_type)
        .with_params(LArray::from_vec(params));
    let decl = decl.with_to_signature(sig).with_value(value);
    crate::compiler::lcnf::phase_ext::decl_save_impure(m.inner_mut(), decl.clone())?;
    Ok(decl)
}

/// `Lean.Compiler.LCNF.lowerResultType` (the arity as a `Nat`).
#[lean_obj::lean_export("Lean.Compiler.LCNF.lowerResultType", boxed)]
pub fn lower_result_type_entry(
    m: &mut lean_types::monad::CoreM<'_>,
    t: &Expr,
    arity: Nat,
) -> Res<Expr> {
    lower_result_type(m, t, arity.to_u64().map_or(usize::MAX, |a| a as usize))
}

/// `builtin_initialize registerTraceClass `Compiler.toImpure (inherited := true)`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToImpure.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.ToImpure.6355896._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    crate::core::rt::trace::register_trace_classes(
        &[("Compiler.toImpure", true)],
        crate::core::rt::names::hygienic_private_name(
            &["Lean", "Compiler", "LCNF", "ToImpure"],
            &["Lean", "Compiler", "LCNF", "initFn"],
            6355896,
            2,
        ),
    )
}

crate::static_name! {
    TAGGED_RETURN = "tagged_return";
}

/// `taggedReturnAttr`'s own name, `decl_name%` of a `private` declaration.
fn tagged_return_attr_name() -> Name {
    let n = crate::core::rt::names::name(&["_private", "Lean", "Compiler", "LCNF", "ToImpure"]);
    let n = Name::num(n, Nat::from_u64(0));
    let n = Name::str(n, lean_obj::LString::new("Lean"));
    let n = Name::str(n, lean_obj::LString::new("Compiler"));
    let n = Name::str(n, lean_obj::LString::new("LCNF"));
    Name::str(n, lean_obj::LString::new("taggedReturnAttr"))
}

/// Marks an extern definition to be guaranteed to always return tagged values.
/// This information is used to optimize reference counting in the compiler.
#[lean_obj::builtin_doc(
    decl = "_private.Lean.Compiler.LCNF.ToImpure.0.Lean.Compiler.LCNF.taggedReturnAttr",
    lean_src = "Lean/Compiler/LCNF/ToImpure.lean:18",
    doc,
    range = "18:0-24:93",
    selection = "23:19-23:35"
)]
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToImpure.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.ToImpure.1721792695._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_tagged_return_attr()
-> Result<lean_types::lean::attributes::TagAttribute, lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    use lean_types::lean::attributes::AttributeApplicationTime;
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    crate::env::attributes::register_tag_attribute(
        TAGGED_RETURN.get().clone(),
        crate::compiler_ir::shared(lean_obj::LString::new(
            "mark extern definition to always return tagged values",
        )),
        crate::compiler_ir::shared(tagged_return_attr_validate().into_obj()),
        crate::compiler_ir::shared(tagged_return_attr_name()),
        AttributeApplicationTime::AfterTypeChecking,
        AsyncMode::main_only(),
        false,
    )
}

/// `taggedReturnAttr`'s `validate := fun _ => pure ()`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToImpure.0.Lean.Compiler.LCNF.initFn._lam_0._@.Lean.Compiler.LCNF.ToImpure.1721792695._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn init_fn_tagged_return_attr_lam_0(
    _m: &mut lean_types::monad::CoreM<'_>,
    _decl: &Obj,
) -> Result<Obj, Exception> {
    Ok(Obj::boxed(0))
}

lean_obj::import! {
    pap fn tagged_return_attr_validate() -> lean_obj::closure::Closure = "l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_initFn___lam__0_00___x40_Lean_Compiler_LCNF_ToImpure_1721792695____hygCtx___hyg_2____boxed" / 4;
}

/// `toImpure`'s `run := (·.mapM (·.toImpure))` (`toImpure._lam_0`).
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.toImpure._lam_0",
    via = "Lean.Compiler.LCNF.CompilerM",
    boxed
)]
pub fn to_impure_lam_0(m: &mut CompilerM<'_>, decls: Obj) -> Res<Obj> {
    use lean_obj::Value as _;
    let ds = LArray::<Decl>::from_obj(decls);
    let mut out = Vec::with_capacity(ds.len());
    for d in ds.iter() {
        out.push(decl_to_impure(m, d.clone())?);
    }
    Ok(LArray::from_vec(out).into_obj())
}

/// `instance : MonadFVarSubst ToImpureM .pure true where getSubst := return (← get).subst`: the
/// global (a one-method class: `getSubst` itself), as the compiled initializer builds it:
/// `ReaderT.bind get _lam_0` over `instMonadCompilerM` (`ToImpureM`'s `StateRefT` is a `ReaderT` of
/// the state's reference; the closed term inlines `instMonadCompilerM`'s construction, the global
/// holds the same value), `get` being `StateRefT'.get` through the closed terms' `MonadLiftT (ST
/// IO.RealWorld) CompilerM` chain.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToImpure.0.Lean.Compiler.LCNF.instMonadFVarSubstToImpureMPureTrue",
    module = "Lean.Compiler.LCNF.ToImpure"
)]
pub fn inst_monad_fvar_subst_to_impure_m_pure_true() -> Obj {
    use lean_obj::Value as _;
    let e = || Obj::boxed(0);
    let lift = |inner: lean_obj::closure::Closure, step: lean_obj::closure::Closure| {
        lift_t_of_lift(inner.into_obj(), step.into_obj())
    };
    let l = lift(lift_t_refl(), lift_st_base_io());
    let l = lift(l, lift_base_io_eio());
    let l = lift(l, lift_io_core());
    let l = lift(l, state_ref_t_lift(e(), e(), e()));
    let l = lift(l, reader_t_lift());
    let get = state_ref_t_get(e(), e(), e(), l.into_obj());
    reader_t_bind(
        e(),
        e(),
        crate::compiler::lcnf::impure::infer_borrow::INST_MONAD_COMPILER_M
            .get()
            .clone(),
        e(),
        e(),
        get.into_obj(),
        get_subst_k().into_obj(),
    )
    .into_obj()
}

/// `instMonadFVarSubstToImpureMPureTrue._lam_0 s`: `getSubst`'s continuation, `pure s.subst`
/// (the reference and `CompilerM` arguments after it unused).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToImpure.0.Lean.Compiler.LCNF.instMonadFVarSubstToImpureMPureTrue._lam_0",
    world,
    boxed
)]
pub fn inst_monad_fvar_subst_to_impure_m_pure_true_lam_0(
    s: &Obj,
    _r: &Obj,
    _cc: &Obj,
    _cs: &Obj,
    _c: &Obj,
    _st: &Obj,
) -> Obj {
    use lean_obj::Value as _;
    use lean_types::lean::compiler::lcnf::to_impure::BuilderStateApi as _;
    let subst = lean_types::lean::compiler::lcnf::to_impure::BuilderState::cast_ref(s)
        .subst()
        .clone();
    lean_obj::closure::est_out(Ok(subst.into_obj()))
}

lean_obj::import! {
    pap fn reader_t_bind(rho: Obj, m: Obj, inst: Obj, a: Obj, b: Obj, x: Obj, f: Obj) -> lean_obj::closure::Closure = "l_ReaderT_bind___boxed" / 8;
    pap fn state_ref_t_get(w: Obj, s: Obj, m: Obj, lift: Obj) -> lean_obj::closure::Closure = "l_StateRefT_x27_get___boxed" / 5;
    pap fn state_ref_t_lift(w: Obj, s: Obj, m: Obj) -> lean_obj::closure::Closure = "l_StateRefT_x27_lift___boxed" / 6;
    pap fn lift_t_of_lift(inner: Obj, step: Obj) -> lean_obj::closure::Closure = "l_instMonadLiftTOfMonadLift___redArg___lam__0" / 4;
    pap fn lift_st_base_io() -> lean_obj::closure::Closure = "l_IO_instMonadLiftSTRealWorldBaseIO___lam__0___boxed" / 3;
    pap fn lift_io_core() -> lean_obj::closure::Closure = "l_Lean_Core_liftIOCore___boxed" / 5;
    pap fn get_subst_k() -> lean_obj::closure::Closure = "l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_instMonadFVarSubstToImpureMPureTrue___lam__0___boxed" / 7;
}

lean_obj::import! {
    pap fn lift_t_refl() -> lean_obj::closure::Closure = "l_instMonadLiftT___redArg___lam__0___boxed" / 2;
    pap fn lift_base_io_eio() -> lean_obj::closure::Closure = "l_instMonadLiftBaseIOEIO___redArg___lam__0___boxed" / 3;
    pap fn reader_t_lift() -> lean_obj::closure::Closure = "l_ReaderT_instMonadLift___redArg___lam__0___boxed" / 3;
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        pap fn p_l_lean_compiler_lcnf_toimpure_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_toImpure___lam__0___boxed" / 6;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Compiler.LCNF.toImpure", module = "Lean.Compiler.LCNF.ToImpure")] pub c_l_lean_compiler_lcnf_toimpure "Lean.Compiler.LCNF.toImpure" = {
        let v96_x_1 = obj(p_l_lean_compiler_lcnf_toimpure_lam_0_boxed_0());
        let v95_x_1 = s("toImpure");
        let v96_x_2 = f_l_lean_name_mkstr1(v95_x_1.clone());
        let v96_x_3 = 1u8;
        let v96_x_4 = 2u8;
        let v96_x_5 = 1u8;
        let v96_x_6 = nat(0);
        ctor(0, [v96_x_6.clone(), v96_x_2.clone(), v96_x_1.clone()], 3).u8(0, v96_x_5).u8(1, v96_x_4).u8(2, v96_x_3).finish()
    } }
}
