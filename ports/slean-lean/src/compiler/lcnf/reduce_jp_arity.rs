//! Port of `Lean.Compiler.LCNF.ReduceJpArity` (`src/Lean/Compiler/LCNF/ReduceJpArity.lean`): join
//! points drop the parameters their bodies do not use, and their jumps the matching arguments.
//! `ReduceM`'s reader map (`FVarIdMap (Array Bool)`, only looked up) is a Rust map, scoped as
//! `withReader` scopes it.

use crate::compiler::lcnf::basic::{
    FKey, UsedSink, alt_code, alt_update_code, code_fvars, code_update_alts, code_update_fun,
    code_update_let, map_mono_m, type_fvars,
};
use lean_obj::LArray;
use lean_types::lean::compiler::lcnf::basic::{
    Arg, Code, CodeView, Decl, DeclValue, DeclValueView, LetDecl, Param, Purity,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::FVarId;
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use rustc_hash::FxHashMap;
use slean_rt::containers::key::Key as _;

type Res<T> = Result<T, Exception>;

const PURE: u8 = Purity::Pure as u8;

/// Which of a join point's parameters `collectUsed` meets.
struct ParamsUsed<'a> {
    params: &'a [Param],
    used: Vec<bool>,
}

impl<'a> ParamsUsed<'a> {
    fn new(params: &'a [Param]) -> Self {
        ParamsUsed {
            params,
            used: vec![false; params.len()],
        }
    }
}

impl UsedSink for ParamsUsed<'_> {
    fn add(&mut self, x: &FVarId) {
        if let Some(i) = self.params.iter().position(|p| p.fvar_id().key_eq(x)) {
            self.used[i] = true;
        }
    }
    fn clear(&mut self) {
        self.used.fill(false);
    }
}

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
                let decl2 =
                    crate::compiler::lcnf::compiler_m_ports::entries::fun_decl_update_prime(
                        m,
                        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                        decl.clone(),
                        ty,
                        value,
                    )?;
                let k2 = reduce(m, masks, k)?;
                break code_update_fun(&c, decl2, k2);
            }
            CodeView::Jp { decl, k } => {
                let value = reduce(m, masks, decl.value())?;
                let params: Vec<Param> = decl.params().iter().cloned().collect();
                // `value.collectUsed {}`, asked only of the parameters (and, as each is kept, its
                // type's variables added): which of them are used is all the set answers.
                let mut used = ParamsUsed::new(&params);
                code_fvars(&value, &mut used);
                let mut mask = Vec::new();
                let mut params_new: Vec<Param> = Vec::new();
                for (i, param) in params.iter().enumerate().rev() {
                    if used.used[i] {
                        type_fvars(param.r#type(), &mut used);
                        mask.push(true);
                        params_new.push(param.clone());
                    } else {
                        crate::compiler::lcnf::compiler_m_ports::entries::erase_param(
                            m,
                            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                            param,
                        )?;
                        mask.push(false);
                    }
                }
                mask.reverse();
                params_new.reverse();
                if params_new.len() != params.len() {
                    let params_new = LArray::from_vec(params_new);
                    let value_type = crate::compiler::lcnf::infer_type::entries::code_infer_type(
                        m,
                        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                        value.clone(),
                    )?;
                    let ty = crate::compiler::lcnf::reduce_arity::mk_forall_params(
                        m,
                        &params_new,
                        value_type,
                    )?;
                    let decl2 =
                        crate::compiler::lcnf::compiler_m_ports::entries::update_fun_decl_imp(
                            m,
                            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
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
                let decl2 =
                    crate::compiler::lcnf::compiler_m_ports::entries::fun_decl_update_prime(
                        m,
                        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                        decl.clone(),
                        ty,
                        value,
                    )?;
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
#[lean_obj::lean_export("Lean.Compiler.LCNF.Decl.reduceJpArity", boxed)]
pub fn decl_reduce_jp_arity(m: &mut CompilerM<'_>, decl: Decl) -> Res<Decl> {
    let value = match decl.value().view() {
        DeclValueView::Code { code } => {
            DeclValue::code(reduce(m, &mut FxHashMap::default(), code)?)
        }
        DeclValueView::Extern { .. } => decl.value().clone(),
    };
    Ok(decl.with_value(value))
}

/// `ReduceJpArity.lean`'s pass at Lean's ABI (spec 002 FR3); `reduce` waits for `ReduceM`'s
/// handle.
pub mod entries {
    use super::*;
    use lean_obj::Value as _;
    use lean_types::lean::compiler::lcnf::pass_manager::Pass;

    mod paps {
        lean_obj::import! {
            /// `Decl.reduceJpArity` as a closure over its exported entry.
            pub pap fn decl_reduce_jp_arity() -> lean_obj::closure::Closure =
                "l_Lean_Compiler_LCNF_Decl_reduceJpArity___boxed" / 6;
            /// `reduceJpArity`'s `fun h => .mkPerDeclaration …` (exported below).
            pub pap fn reduce_lam(phase: lean_obj::Obj) -> lean_obj::closure::Closure =
                "l_Lean_Compiler_LCNF_reduceJpArity___lam__0___boxed" / 2;
        }
    }

    /// `reduceJpArity phase`: `phase.withPurityCheck .pure fun h =>
    /// .mkPerDeclaration `reduceJpArity phase (h ▸ Decl.reduceJpArity)`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.reduceJpArity", boxed, repr(x0 = u8))]
    pub fn reduce_jp_arity(phase: lean_types::lean::compiler::lcnf::compiler_m::Phase) -> Pass {
        let k = paps::reduce_lam(lean_obj::Obj::boxed(phase as usize));
        ::lean_obj::retype(
            crate::compiler::lcnf::pass_manager::pass_entries::with_purity_check(
                ::lean_obj::retype_ref(
                    crate::lean_globals::lean::compiler::lcnf::pass_manager::INST_INHABITED_PASS
                        .get(),
                ),
                lean_types::lean::compiler::lcnf::compiler_m::Phase::from_repr(phase as u8),
                lean_types::lean::compiler::lcnf::basic::Purity::Pure,
                k.into_obj(),
            ),
        )
    }

    /// `reduceJpArity._lam_0 phase _`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.reduceJpArity._lam_0", erased = [1], boxed)]
    pub fn reduce_lam_0(phase: u8) -> lean_obj::Obj {
        let name = crate::compiler::closed!(
            lean_types::init::prelude::Name,
            lean_types::init::prelude::Name::str(
                lean_types::init::prelude::Name::anonymous(),
                lean_obj::LString::new("reduceJpArity")
            )
        );
        crate::compiler::lcnf::pass_manager::pass_entries::mk_per_declaration(
            name,
            lean_types::lean::compiler::lcnf::compiler_m::Phase::from_repr(phase),
            crate::compiler::closed!(lean_obj::Obj, paps::decl_reduce_jp_arity().into_obj()),
            lean_obj::Nat::small(0),
        )
        .into_obj()
    }
}

/// `ReduceJpArity.reduce code` at Lean's ABI (`ReduceM`'s handle): the reader's masks copied
/// into the walk's map.
#[lean_obj::lean_export("Lean.Compiler.LCNF.ReduceJpArity.reduce", boxed)]
pub fn reduce_entry(r: &mut lean_types::monad::ReduceJpArityM<'_>, code: Code) -> Res<Code> {
    use slean_rt::containers::tree_map::TreeMapExt;
    let mut masks: FxHashMap<FKey, Vec<bool>> =
        r.ctx().foldl(FxHashMap::default(), |mut acc, k, v| {
            acc.insert(FKey(k.clone()), v.iter().map(|b| b.get()).collect());
            acc
        });
    reduce(r.inner_mut(), &mut masks, &code)
}
