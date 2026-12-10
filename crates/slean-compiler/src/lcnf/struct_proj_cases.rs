//! Port of `Lean.Compiler.LCNF.StructProjCases` (`src/Lean/Compiler/LCNF/StructProjCases.lean`):
//! turns a projection out of a structure into a `cases` on it that binds every field, shared by
//! the projections of the same value below it.

use crate::lcnf::basic::{
    FKey, alt_code, alt_update_code, arg_update_fvar, code_update_cases, code_update_fun,
    code_update_jmp, code_update_let, code_update_return, let_value_update_args,
    let_value_update_fvar, map_mono_m,
};
use lean_calls::lean::compiler::lcnf::{compiler_m, infer_type, mono_types, struct_proj_cases};
use lean_obj::{LArray, Nat};
use lean_types::lean::compiler::lcnf::basic::{
    Alt, AltView, Arg, ArgView, Cases, Code, CodeView, Decl, DeclValue, DeclValueView, LetValue,
    LetValueView, Purity,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::FVarId;
use lean_types::monad::{CompilerM, StructProjCasesM};
use lean_types::prelude::*;
use rustc_hash::FxHashMap;

type Res<T> = Result<T, Exception>;

const PURE: u8 = Purity::Pure as u8;

/// `StructProjCases.State`: pass-internal (spec 019 FR3), dropped by `M.run`.
#[derive(Default)]
struct State {
    /// `projMap`: for a structure value, the variables bound to its fields.
    proj_map: FxHashMap<FKey, Vec<FVarId>>,
    /// `fvarMap`: the field variable that replaces a projection's variable.
    fvar_map: FxHashMap<FKey, FVarId>,
}

/// `StructProjCases.remapFVar`.
fn remap_fvar(st: &State, fvar_id: &FVarId) -> FVarId {
    match st.fvar_map.get(&FKey(fvar_id.clone())) {
        Some(v) => v.clone(),
        None => fvar_id.clone(),
    }
}

/// `StructProjCases.visitArg`.
fn visit_arg(st: &State, arg: &Arg) -> Arg {
    match arg.view() {
        ArgView::Fvar { fvar_id } => arg_update_fvar(arg, remap_fvar(st, fvar_id)),
        ArgView::Type { .. } | ArgView::Erased => arg.clone(),
    }
}

/// `args.mapM visitArg` (`Array.mapMUnsafe`): the array itself when empty, else a new array (the
/// arguments of a value are shared, so Lean's in-place writes copy it first).
fn visit_args(st: &State, args: &LArray<Arg>) -> LArray<Arg> {
    if args.is_empty() {
        return args.clone();
    }
    args.iter().map(|a| visit_arg(st, a)).collect()
}

/// `StructProjCases.visitLetValue`.
fn visit_let_value(st: &State, v: &LetValue) -> LetValue {
    match v.view() {
        LetValueView::Const { args, .. } => let_value_update_args(v, visit_args(st, args)),
        LetValueView::Fvar { fvar_id, args } => {
            let f = remap_fvar(st, fvar_id);
            let_value_update_fvar(v, f, visit_args(st, args))
        }
        LetValueView::Lit { .. } | LetValueView::Erased => v.clone(),
        // Projections are `visitCode`'s; mono code has no impure values.
        _ => unreachable!("StructProjCases.visitLetValue: a projection or an impure value"),
    }
}

/// `StructProjCases.visitAlt`.
fn visit_alt(m: &mut CompilerM<'_>, st: &mut State, alt: &Alt) -> Res<Alt> {
    let k = visit_code(m, st, alt_code(alt))?;
    Ok(alt_update_code(alt, k))
}

/// `StructProjCases.visitCode`.
fn visit_code(m: &mut CompilerM<'_>, st: &mut State, code: &Code) -> Res<Code> {
    match code.view() {
        CodeView::Let { decl, k } => match decl.value().view() {
            LetValueView::Proj {
                type_name,
                idx,
                r#struct: base,
            } => {
                compiler_m::erase_let_decl(m, PURE, decl)?;
                let base = remap_fvar(st, base);
                let i = idx.to_u64().map_or(usize::MAX, |i| i as usize);
                if let Some(proj_vars) = st.proj_map.get(&FKey(base.clone())) {
                    let v = proj_vars[i].clone();
                    st.fvar_map.insert(FKey(decl.fvar_id().clone()), v);
                    visit_code(m, st, k)
                } else {
                    let Some(ctor_info) = struct_proj_cases::find_struct_ctor_info_q(
                        m.inner_mut(),
                        type_name.clone(),
                    )?
                    .get()
                    .cloned() else {
                        unreachable!("StructProjCases: expected struct constructor")
                    };
                    let params = struct_proj_cases::mk_field_params_for_ctor_type(
                        m,
                        ctor_info.to_constant_val().r#type().clone(),
                        ctor_info.num_params(),
                        ctor_info.num_fields(),
                    )?;
                    let fvars: Vec<FVarId> = params.iter().map(|p| p.fvar_id().clone()).collect();
                    st.fvar_map
                        .insert(FKey(decl.fvar_id().clone()), fvars[i].clone());
                    st.proj_map.insert(FKey(base.clone()), fvars);
                    let k = visit_code(m, st, k)?;
                    st.proj_map.remove(&FKey(base.clone()));
                    let ty = infer_type::code_infer_type(m, PURE, k.clone())?;
                    let result_type = mono_types::to_mono_type(m.inner_mut(), ty)?;
                    let name = ctor_info.to_constant_val().name().clone();
                    let alts = LArray::from_vec(vec![Alt::alt(name, params, k)]);
                    Ok(Code::cases(Cases::mk(
                        type_name.clone(),
                        result_type,
                        base,
                        alts,
                    )))
                }
            }
            _ => {
                let value = visit_let_value(st, decl.value());
                let decl2 = compiler_m::let_decl_update_value(m, PURE, decl.clone(), value)?;
                let k2 = visit_code(m, st, k)?;
                Ok(code_update_let(code, decl2, k2))
            }
        },
        CodeView::Fun { decl, k } | CodeView::Jp { decl, k } => {
            let value = visit_code(m, st, decl.value())?;
            let decl2 = compiler_m::update_fun_decl_imp(
                m,
                PURE,
                decl.clone(),
                decl.r#type().clone(),
                decl.params().clone(),
                value,
            )?;
            let k2 = visit_code(m, st, k)?;
            Ok(code_update_fun(code, decl2, k2))
        }
        CodeView::Jmp { fvar_id, args } => {
            let f = remap_fvar(st, fvar_id);
            Ok(code_update_jmp(code, f, visit_args(st, args)))
        }
        CodeView::Cases { cases } => {
            let discr = remap_fvar(st, cases.discr());
            let single = match cases.alts().iter().collect::<Vec<_>>().as_slice() {
                [alt] => match alt.view() {
                    AltView::Alt {
                        ctor_name,
                        params,
                        code: k,
                    } => Some((ctor_name.clone(), params.clone(), k.clone())),
                    _ => None,
                },
                _ => None,
            };
            if let Some((ctor_name, params, k)) = single {
                if let Some(proj_vars) = st.proj_map.get(&FKey(discr.clone())).cloned() {
                    if proj_vars.len() != params.len() {
                        crate::panic_at(
                            Nat::from_u64(0),
                            "Lean.Compiler.LCNF.StructProjCases.visitCode",
                            "Lean.Compiler.LCNF.StructProjCases",
                            90,
                            8,
                            "assertion violation: projVars.size == params.size\n  ",
                        );
                    }
                    for (param, proj_var) in params.iter().zip(proj_vars) {
                        st.fvar_map.insert(FKey(param.fvar_id().clone()), proj_var);
                        compiler_m::erase_param(m, PURE, param)?;
                    }
                    visit_code(m, st, &k)
                } else {
                    let fvars: Vec<FVarId> = params.iter().map(|p| p.fvar_id().clone()).collect();
                    st.proj_map.insert(FKey(discr.clone()), fvars);
                    let k = visit_code(m, st, &k)?;
                    st.proj_map.remove(&FKey(discr.clone()));
                    let alts = LArray::from_vec(vec![Alt::alt(ctor_name, params, k)]);
                    Ok(code_update_cases(
                        code,
                        cases.result_type().clone(),
                        discr,
                        alts,
                    ))
                }
            } else {
                let alts = map_mono_m(cases.alts(), |alt| visit_alt(m, st, alt))?;
                Ok(code_update_cases(
                    code,
                    cases.result_type().clone(),
                    discr,
                    alts,
                ))
            }
        }
        CodeView::Return { fvar_id } => Ok(code_update_return(code, remap_fvar(st, fvar_id))),
        CodeView::Unreach { .. } => Ok(code.clone()),
        // Mono code has no impure instructions.
        _ => unreachable!("StructProjCases.visitCode: impure code"),
    }
}

/// `StructProjCases.visitDecl`, run by the pass (`structProjCases`) from an empty state. The
/// state is this port's own; Lean's cell in the handle is left as given (spec 019 FR3).
pub fn visit_decl(m: &mut StructProjCasesM<'_>, decl: Decl) -> Res<Decl> {
    visit_decl_from_empty(m.inner_mut(), decl)
}

/// `visitDecl` over an empty `State` (`M.run`).
fn visit_decl_from_empty(m: &mut CompilerM<'_>, decl: Decl) -> Res<Decl> {
    let mut st = State::default();
    let value = match decl.value().view() {
        DeclValueView::Code { code } => DeclValue::code(visit_code(m, &mut st, code)?),
        DeclValueView::Extern { .. } => decl.value().clone(),
    };
    Ok(decl.with_value(value))
}

/// `structProjCases`'s per-declaration function, `(StructProjCases.visitDecl · |>.run)`
/// (`structProjCases._lam_0`).
pub fn struct_proj_cases_lam_0(m: &mut CompilerM<'_>, decl: lean_obj::Obj) -> Res<lean_obj::Obj> {
    Ok(visit_decl_from_empty(m, Decl::from_obj(decl))?.into_obj())
}

lean_obj::import! {
    /// `structProjCases._lam_0` as a closure over its exported entry.
    pub pap fn struct_proj_cases_run_closure() -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_structProjCases___lam__0___boxed" / 6;
}

/// `structProjCases : Pass := .mkPerDeclaration `structProjCases .mono (StructProjCases.visitDecl
/// · |>.run)`.
pub fn struct_proj_cases() -> lean_types::lean::compiler::lcnf::pass_manager::Pass {
    use lean_types::init::prelude::Name;
    lean_calls::lean::compiler::lcnf::pass_manager::mk_per_declaration(
        Name::str(Name::anonymous(), lean_obj::LString::new("structProjCases")),
        lean_types::lean::compiler::lcnf::compiler_m::Phase::Mono as u8,
        lean_obj::Value::into_obj(struct_proj_cases_run_closure()),
        lean_obj::Nat::small(0),
    )
}
