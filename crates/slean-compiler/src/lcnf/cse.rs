//! Port of `Lean.Compiler.LCNF.CSE` (`src/Lean/Compiler/LCNF/CSE.lean`): common subexpression
//! elimination. The map from values to the variables holding them (`PHashMap Expr FVarId`,
//! restored after each scope) is a Rust map keyed by `Expr`'s structural equality, with an
//! undo log for the scopes; the substitution stays a Lean hash map for the normalizers.

use crate::lcnf::basic::{
    alt_update_alt, alt_update_code, code_update_cases, code_update_fun, code_update_jmp,
    code_update_let, code_update_return, map_mono_m,
};
use crate::lcnf::compiler_m::{
    NormFVarResult, mk_return_erased, norm_args_imp, norm_expr_imp, norm_fvar_imp, norm_let_decl,
    norm_params,
};
use lean_calls::lean::compiler::lcnf::compiler_m;
use lean_containers::hash_map::HashMapExt;
use lean_containers::key::Key;
use lean_types::lean::compiler::lcnf::basic::{
    AltView, Arg, Code, CodeView, Decl, DeclValue, DeclValueView, FunDecl, LetDecl, LetValue,
    LetValueView, Purity,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, FVarId};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use rustc_hash::FxHashMap;

type Res<T> = Result<T, Exception>;

const PURE: u8 = Purity::Pure as u8;

/// An `Expr` keyed by Lean's structural equality and cached hash.
#[derive(Clone)]
struct ExprKey(Expr);

impl PartialEq for ExprKey {
    fn eq(&self, o: &Self) -> bool {
        self.0.key_eq(&o.0)
    }
}

impl Eq for ExprKey {}

impl std::hash::Hash for ExprKey {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        self.0.key_hash().hash(h)
    }
}

/// `CSE.State`.
struct Cse {
    should_elim_fun_decls: bool,
    map: FxHashMap<ExprKey, FVarId>,
    /// Each insertion's key and the value it replaced, for `withNewScope`.
    undo: Vec<(ExprKey, Option<FVarId>)>,
    subst: HashMap<FVarId, Arg>,
}

impl Cse {
    /// `addEntry`.
    fn add_entry(&mut self, value: Expr, f: FVarId) {
        let key = ExprKey(value);
        let old = self.map.insert(key.clone(), f);
        self.undo.push((key, old));
    }

    /// `withNewScope`: the map as it was before `x`, also when `x` fails.
    fn with_new_scope<R>(&mut self, x: impl FnOnce(&mut Self) -> R) -> R {
        let mark = self.undo.len();
        let r = x(self);
        while self.undo.len() > mark {
            let (key, old) = self.undo.pop().expect("an undo entry");
            match old {
                Some(v) => self.map.insert(key, v),
                None => self.map.remove(&key),
            };
        }
        r
    }

    /// `addFVarSubst`.
    fn add_fvar_subst(&mut self, f: &FVarId, f2: &FVarId) {
        let s = std::mem::replace(&mut self.subst, HashMapExt::empty());
        self.subst = s.insert(f.clone(), Arg::fvar(f2.clone()));
    }

    /// `goFunDecl`.
    fn fun_decl(&mut self, m: &mut CompilerM<'_>, decl: &FunDecl) -> Res<FunDecl> {
        let ty = norm_expr_imp(&self.subst, decl.r#type(), false);
        let params = norm_params(m, &self.subst, decl.params(), false)?;
        let value = self.with_new_scope(|s| s.go(m, decl.value()))?;
        compiler_m::update_fun_decl_imp(m, PURE, decl.clone(), ty, params, value)
    }

    /// `go`: a declaration is handled before its continuation.
    fn go(&mut self, m: &mut CompilerM<'_>, code: &Code) -> Res<Code> {
        enum Pending {
            Let(Code, LetDecl),
            Fun(Code, FunDecl),
        }
        let mut pending = Vec::new();
        let mut c = code.clone();
        let mut k = loop {
            let next = match c.view() {
                CodeView::Let { decl, k } => {
                    let decl = norm_let_decl(m, &self.subst, decl, false)?;
                    if has_never_extract(m, decl.value()) {
                        pending.push(Pending::Let(c.clone(), decl));
                    } else {
                        let key = lean_calls::lean::compiler::lcnf::basic::let_value_to_expr(
                            PURE,
                            decl.value().clone(),
                        );
                        match self.map.get(&ExprKey(key.clone())).cloned() {
                            Some(f) => {
                                // `replaceLet`.
                                compiler_m::erase_let_decl(m, PURE, &decl)?;
                                self.add_fvar_subst(decl.fvar_id(), &f);
                            }
                            None => {
                                self.add_entry(key, decl.fvar_id().clone());
                                pending.push(Pending::Let(c.clone(), decl));
                            }
                        }
                    }
                    k.clone()
                }
                CodeView::Fun { decl, k } => {
                    let decl = self.fun_decl(m, decl)?;
                    if self.should_elim_fun_decls {
                        let value = lean_calls::lean::compiler::lcnf::to_expr::fun_decl_to_expr(
                            PURE,
                            decl.clone(),
                            &lean_obj::LArray::new(),
                        );
                        match self.map.get(&ExprKey(value.clone())).cloned() {
                            Some(f) => {
                                // `replaceFun`.
                                compiler_m::erase_fun_decl(m, PURE, &decl, true)?;
                                self.add_fvar_subst(decl.fvar_id(), &f);
                            }
                            None => {
                                self.add_entry(value, decl.fvar_id().clone());
                                pending.push(Pending::Fun(c.clone(), decl));
                            }
                        }
                    } else {
                        pending.push(Pending::Fun(c.clone(), decl));
                    }
                    k.clone()
                }
                CodeView::Jp { decl, k } => {
                    // Common join points stay: a jump to an out-of-scope join point would follow.
                    let decl = self.fun_decl(m, decl)?;
                    pending.push(Pending::Fun(c.clone(), decl));
                    k.clone()
                }
                CodeView::Cases { cases } => match norm_fvar_imp(&self.subst, cases.discr(), false)
                {
                    NormFVarResult::Fvar(discr) => {
                        let result_type = norm_expr_imp(&self.subst, cases.result_type(), false);
                        let alts = map_mono_m(cases.alts(), |alt| match alt.view() {
                            AltView::Alt { params, code, .. } => self.with_new_scope(|s| {
                                let params = norm_params(m, &s.subst, params, false)?;
                                Ok(alt_update_alt(alt, params, s.go(m, code)?))
                            }),
                            AltView::Default { code } => {
                                self.with_new_scope(|s| Ok(alt_update_code(alt, s.go(m, code)?)))
                            }
                            _ => unreachable!("CSE: an impure alternative"),
                        })?;
                        break code_update_cases(&c, result_type, discr, alts);
                    }
                    NormFVarResult::Erased => break mk_return_erased(m, Purity::Pure)?,
                },
                CodeView::Return { fvar_id } => match norm_fvar_imp(&self.subst, fvar_id, false) {
                    NormFVarResult::Fvar(f) => break code_update_return(&c, f),
                    NormFVarResult::Erased => break mk_return_erased(m, Purity::Pure)?,
                },
                CodeView::Jmp { fvar_id, args } => match norm_fvar_imp(&self.subst, fvar_id, false)
                {
                    NormFVarResult::Fvar(f) => {
                        break code_update_jmp(&c, f, norm_args_imp(&self.subst, args, false));
                    }
                    NormFVarResult::Erased => break mk_return_erased(m, Purity::Pure)?,
                },
                CodeView::Unreach { .. } => break c.clone(),
                _ => unreachable!("CSE: impure code"),
            };
            c = next;
        };
        while let Some(p) = pending.pop() {
            k = match p {
                Pending::Let(node, decl) => code_update_let(&node, decl, k),
                Pending::Fun(node, decl) => code_update_fun(&node, decl, k),
            };
        }
        Ok(k)
    }
}

/// `hasNeverExtract`.
fn has_never_extract(m: &CompilerM<'_>, v: &LetValue) -> bool {
    match v.view() {
        LetValueView::Const { decl_name, .. } => {
            use slean_core::rt::core_m::CoreOps;
            lean_calls::lean::compiler::never_extract_attr::has_never_extract_attribute(
                m.inner().env(),
                decl_name.clone(),
            )
        }
        _ => false,
    }
}

/// `Lean.Compiler.LCNF.Decl.cse`: each code value from a fresh state.
pub fn decl_cse(m: &mut CompilerM<'_>, should_elim_fun_decls: bool, decl: Decl) -> Res<Decl> {
    let value = match decl.value().view() {
        DeclValueView::Code { code } => {
            DeclValue::code(code_cse(m, should_elim_fun_decls, code.clone())?)
        }
        DeclValueView::Extern { .. } => decl.value().clone(),
    };
    Ok(decl.with_value(value))
}

/// `Lean.Compiler.LCNF.Code.cse shouldElimFunDecls code`: `go code |>.run' {}`.
pub fn code_cse(m: &mut CompilerM<'_>, should_elim_fun_decls: bool, code: Code) -> Res<Code> {
    let mut s = Cse {
        should_elim_fun_decls,
        map: FxHashMap::default(),
        undo: Vec::new(),
        subst: HashMapExt::empty(),
    };
    s.go(m, &code)
}

/// `CSE.hasNeverExtract v`, exported.
pub fn has_never_extract_entry(m: &mut CompilerM<'_>, v: LetValue) -> Res<bool> {
    Ok(has_never_extract(m, &v))
}
