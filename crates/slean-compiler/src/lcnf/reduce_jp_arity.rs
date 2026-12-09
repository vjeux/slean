//! Port of `Lean.Compiler.LCNF.ReduceJpArity` (`src/Lean/Compiler/LCNF/ReduceJpArity.lean`): join
//! points drop the parameters their bodies do not use, and their jumps the matching arguments.
//! `ReduceM`'s reader map (`FVarIdMap (Array Bool)`, only looked up) is a Rust map, scoped as
//! `withReader` scopes it.

use crate::lcnf::basic::{
    FKey, FVarIdHashSet, alt_code, alt_update_code, code_update_alts, code_update_fun,
    code_update_let, code_used, collect_used_at_expr, map_mono_m,
};
use lean_calls::lean::compiler::lcnf::{compiler_m, infer_type};
use lean_containers::hash_set::HashSetExt;
use lean_obj::LArray;
use lean_types::lean::compiler::lcnf::basic::{
    Arg, Code, CodeView, Decl, DeclValue, DeclValueView, LetDecl, Param, Purity,
};
use lean_types::lean::exception::Exception;
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use rustc_hash::FxHashMap;

type Res<T> = Result<T, Exception>;

const PURE: u8 = Purity::Pure as u8;

/// `ReduceJpArity.reduce`: a `let`'s continuation is the rest of the walk.
fn reduce(m: &mut CompilerM<'_>, masks: &mut FxHashMap<FKey, Vec<bool>>, code: &Code) -> Res<Code> {
    let mut lets: Vec<(Code, LetDecl)> = Vec::new();
    let mut c = code.clone();
    let mut k = loop {
        match c.view() {
            CodeView::Let { decl, k } => {
                lets.push((c.clone(), decl.clone()));
                let k = k.clone();
                c = k;
            }
            CodeView::Fun { decl, k } => {
                let value = reduce(m, masks, decl.value())?;
                let ty = decl.r#type().clone();
                let decl2 = compiler_m::update_prime(m, PURE, decl.clone(), ty, value)?;
                let k2 = reduce(m, masks, k)?;
                break code_update_fun(&c, decl2, k2);
            }
            CodeView::Jp { decl, k } => {
                let value = reduce(m, masks, decl.value())?;
                let mut used = code_used(&value, FVarIdHashSet::empty());
                let mut mask = Vec::new();
                let mut params_new: Vec<Param> = Vec::new();
                let params: Vec<Param> = decl.params().iter().cloned().collect();
                for param in params.iter().rev() {
                    if used.contains(param.fvar_id()) {
                        used = collect_used_at_expr(used, param.r#type().clone());
                        mask.push(true);
                        params_new.push(param.clone());
                    } else {
                        compiler_m::erase_param(m, PURE, param)?;
                        mask.push(false);
                    }
                }
                mask.reverse();
                params_new.reverse();
                if params_new.len() != params.len() {
                    let params_new = LArray::from_vec(params_new);
                    let value_type = infer_type::code_infer_type(m, PURE, value.clone())?;
                    let ty =
                        crate::lcnf::reduce_arity::mk_forall_params(m, &params_new, value_type)?;
                    let decl2 = compiler_m::update_fun_decl_imp(
                        m,
                        PURE,
                        decl.clone(),
                        ty,
                        params_new,
                        value,
                    )?;
                    // `withReader (·.insert decl.fvarId mask)`.
                    let key = FKey(decl2.fvar_id().clone());
                    let saved = masks.insert(key.clone(), mask);
                    let k2 = reduce(m, masks, k);
                    match saved {
                        Some(v) => masks.insert(key, v),
                        None => masks.remove(&key),
                    };
                    break Code::jp(decl2, k2?);
                }
                let ty = decl.r#type().clone();
                let decl2 = compiler_m::update_prime(m, PURE, decl.clone(), ty, value)?;
                let k2 = reduce(m, masks, k)?;
                break code_update_fun(&c, decl2, k2);
            }
            CodeView::Cases { cases } => {
                let alts = map_mono_m(cases.alts(), |alt| {
                    Ok(alt_update_code(alt, reduce(m, masks, alt_code(alt))?))
                })?;
                break code_update_alts(&c, alts);
            }
            CodeView::Return { .. } | CodeView::Unreach { .. } => break c.clone(),
            CodeView::Jmp { fvar_id, args } => match masks.get(&FKey(fvar_id.clone())) {
                Some(mask) => {
                    let args_new: Vec<Arg> = mask
                        .iter()
                        .zip(args.iter())
                        .filter(|(keep, _)| **keep)
                        .map(|(_, a)| a.clone())
                        .collect();
                    break Code::jmp(fvar_id.clone(), LArray::from_vec(args_new));
                }
                None => break c.clone(),
            },
            _ => unreachable!("ReduceJpArity.reduce: impure code"),
        }
    };
    while let Some((node, decl)) = lets.pop() {
        k = code_update_let(&node, decl, k);
    }
    Ok(k)
}

/// `Lean.Compiler.LCNF.Decl.reduceJpArity`.
pub fn decl_reduce_jp_arity(m: &mut CompilerM<'_>, decl: Decl) -> Res<Decl> {
    let value = match decl.value().view() {
        DeclValueView::Code { code } => {
            DeclValue::code(reduce(m, &mut FxHashMap::default(), code)?)
        }
        DeclValueView::Extern { .. } => decl.value().clone(),
    };
    Ok(decl.with_value(value))
}
