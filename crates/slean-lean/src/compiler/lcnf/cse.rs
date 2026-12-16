//! Port of `Lean.Compiler.LCNF.CSE` (`src/Lean/Compiler/LCNF/CSE.lean`): common subexpression
//! elimination. The map from values to the variables holding them (`PHashMap Expr FVarId`,
//! restored after each scope) is a Rust map keyed by `Expr`'s structural equality, with an
//! undo log for the scopes; the substitution stays a Lean hash map for the normalizers.

use crate::compiler::lcnf::basic::{
    alt_update_alt, alt_update_code, code_update_cases, code_update_fun, code_update_jmp,
    code_update_let, code_update_return, map_mono_m,
};
use crate::compiler::lcnf::compiler_m::{
    NormFVarResult, mk_return_erased, norm_args_imp, norm_expr_imp, norm_fvar_imp, norm_let_decl,
    norm_params,
};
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
    map: CseMap,
    subst: HashMap<FVarId, Arg>,
}

type LMap = lean_types::lean::data::persistent_hash_map::PersistentHashMap<Expr, FVarId>;

/// `State.map`: the port's map with an undo log for `withNewScope` when the pass runs a
/// declaration (spec 019 FR3), or Lean's `PHashMap Expr FVarId` for an exported entry called
/// with its state.
enum CseMap {
    Native {
        map: FxHashMap<ExprKey, FVarId>,
        /// Each insertion's key and the value it replaced.
        undo: Vec<(ExprKey, Option<FVarId>)>,
    },
    Lean(LMap),
}

/// What `withNewScope` restores: the undo log's length, or Lean's map.
enum ScopeMark {
    Native(usize),
    Lean(LMap),
}

impl CseMap {
    /// `map.find? e`.
    fn get(&self, e: &Expr) -> Option<FVarId> {
        use lean_containers::phash_map::PersistentHashMapExt;
        match self {
            CseMap::Native { map, .. } => map.get(&ExprKey(e.clone())).cloned(),
            CseMap::Lean(m) => m.find(e).cloned(),
        }
    }

    /// `map := map.insert e f`.
    fn insert(&mut self, e: Expr, f: FVarId) {
        use lean_containers::phash_map::PersistentHashMapExt;
        match self {
            CseMap::Native { map, undo } => {
                let key = ExprKey(e);
                let old = map.insert(key.clone(), f);
                undo.push((key, old));
            }
            CseMap::Lean(m) => {
                let old = std::mem::replace(m, PersistentHashMapExt::empty());
                *m = old.insert(e, f);
            }
        }
    }

    fn mark(&self) -> ScopeMark {
        match self {
            CseMap::Native { undo, .. } => ScopeMark::Native(undo.len()),
            CseMap::Lean(m) => ScopeMark::Lean(m.clone()),
        }
    }

    fn restore(&mut self, mark: ScopeMark) {
        match (self, mark) {
            (CseMap::Native { map, undo }, ScopeMark::Native(len)) => {
                while undo.len() > len {
                    let (key, old) = undo.pop().expect("an undo entry");
                    match old {
                        Some(v) => map.insert(key, v),
                        None => map.remove(&key),
                    };
                }
            }
            (CseMap::Lean(m), ScopeMark::Lean(saved)) => *m = saved,
            _ => unreachable!("CSE: a scope mark of the other mode"),
        }
    }
}

impl Cse {
    /// `addEntry`.
    fn add_entry(&mut self, value: Expr, f: FVarId) {
        self.map.insert(value, f);
    }

    /// `withNewScope`: the map as it was before `x`, also when `x` fails.
    fn with_new_scope<R>(&mut self, x: impl FnOnce(&mut Self) -> R) -> R {
        let mark = self.map.mark();
        let r = x(self);
        self.map.restore(mark);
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
        crate::compiler::lcnf::compiler_m_ports::entries::update_fun_decl_imp(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
            decl.clone(),
            ty,
            params,
            value,
        )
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
                        let key = crate::compiler::lcnf::basic_ports::entries::let_value_to_expr(
                            lean_types::lean::compiler::lcnf::basic::Purity::Pure,
                            decl.value().clone(),
                        );
                        match self.map.get(&key) {
                            Some(f) => {
                                // `replaceLet`.
                                crate::compiler::lcnf::compiler_m_ports::entries::erase_let_decl(
                                    m,
                                    lean_types::lean::compiler::lcnf::basic::Purity::from_repr(
                                        PURE,
                                    ),
                                    &decl,
                                )?;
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
                        let value = crate::compiler::lcnf::to_expr::entries::fun_decl_to_expr(
                            lean_types::lean::compiler::lcnf::basic::Purity::Pure,
                            decl.clone(),
                            &lean_obj::LArray::new(),
                        );
                        match self.map.get(&value) {
                            Some(f) => {
                                // `replaceFun`.
                                crate::compiler::lcnf::compiler_m_ports::entries::erase_fun_decl(
                                    m,
                                    lean_types::lean::compiler::lcnf::basic::Purity::from_repr(
                                        PURE,
                                    ),
                                    &decl,
                                    true,
                                )?;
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
            use crate::core::rt::core_m::CoreOps;
            crate::compiler_ir::compiler::never_extract_attr::has_never_extract_attribute(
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
        map: CseMap::Native {
            map: FxHashMap::default(),
            undo: Vec::new(),
        },
        subst: HashMapExt::empty(),
    };
    s.go(m, &code)
}

/// `CSE.hasNeverExtract v`, exported.
pub fn has_never_extract_entry(m: &mut CompilerM<'_>, v: LetValue) -> Res<bool> {
    Ok(has_never_extract(m, &v))
}

/// Port entries of the `CSE.M` functions (`StateRefT CSE.State CompilerM`): Lean's `map` (its
/// `PHashMap Expr FVarId`) and `subst` (its `FVarSubst`) through [`CseMap::Lean`], taken out of
/// the handle's cell and put back afterwards, also after an error.
pub mod entries {
    use super::*;
    use lean_obj::{Obj, Value};
    use lean_types::monad::CseM;

    /// Lean's map and substitution, taken out of the cell (so their updates are in place).
    fn take(m: &mut CseM<'_>) -> (LMap, HashMap<FVarId, Arg>) {
        let mut out = None;
        m.state().update(|s| {
            out = Some((s.map().clone(), s.subst().clone()));
            s.with_map(Obj::boxed(0)).with_subst(Obj::boxed(0))
        });
        let (map, subst) = out.expect("CSE: the state");
        (LMap::from_obj(map), HashMap::from_obj(subst))
    }

    /// The map and substitution back in the cell.
    fn put(m: &mut CseM<'_>, map: LMap, subst: HashMap<FVarId, Arg>) {
        m.state()
            .update(|s| s.with_map(map.into_obj()).with_subst(subst.into_obj()));
    }

    /// `f` on a [`Cse`] over Lean's state.
    fn with_cse<T>(
        m: &mut CseM<'_>,
        should_elim_fun_decls: bool,
        f: impl FnOnce(&mut Cse, &mut CompilerM<'_>) -> Res<T>,
    ) -> Res<T> {
        let (map, subst) = take(m);
        let mut cse = Cse {
            should_elim_fun_decls,
            map: CseMap::Lean(map),
            subst,
        };
        let r = f(&mut cse, m.inner_mut());
        let map = match cse.map {
            CseMap::Lean(map) => map,
            CseMap::Native { .. } => unreachable!("CSE: Lean's map"),
        };
        put(m, map, cse.subst);
        r
    }

    /// `CSE.getSubst`: the state's substitution.
    pub fn get_subst(m: &mut CseM<'_>) -> Res<Obj> {
        Ok(m.with_state(|s| s.subst().clone()))
    }

    /// `instMonadFVarSubstStateMPure`'s `modifySubst f` (its `_lam_0`, LCNF/CSE.lean):
    /// `modify fun s => { s with subst := f s.subst }`.
    pub fn modify_subst_lam(m: &mut CseM<'_>, f: Obj) -> Res<Obj> {
        let f = lean_obj::closure::Closure::from_obj(f);
        m.state().update(|s| {
            let subst = f.apply1(s.subst().clone());
            s.with_subst(subst)
        });
        Ok(Obj::boxed(0))
    }

    /// `CSE.addEntry value fvarId`.
    pub fn add_entry(m: &mut CseM<'_>, value: Expr, fvar_id: FVarId) -> Res<()> {
        with_cse(m, false, |cse, _| {
            cse.add_entry(value, fvar_id);
            Ok(())
        })
    }

    /// `CSE.withNewScope x`: `x`, then the map as it was before it (also when `x` fails).
    pub fn with_new_scope(m: &mut CseM<'_>, x: Obj) -> Res<Obj> {
        let saved = m.with_state(|s| s.map().clone());
        let r = lean_obj::closure::Closure::cast_ref(&x)
            .call(m, Vec::new())
            .map_err(Exception::from_obj);
        m.state().update(|s| s.with_map(saved));
        r
    }

    /// `CSE.replaceLet decl fvarId`: `decl` erased, its variable replaced by `fvarId`.
    pub fn replace_let(m: &mut CseM<'_>, decl: LetDecl, fvar_id: FVarId) -> Res<()> {
        crate::compiler::lcnf::compiler_m_ports::entries::erase_let_decl(
            m.inner_mut(),
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
            &decl,
        )?;
        with_cse(m, false, |cse, _| {
            cse.add_fvar_subst(decl.fvar_id(), &fvar_id);
            Ok(())
        })
    }

    /// `CSE.replaceFun decl fvarId`: `decl` erased (with its body), its variable replaced by
    /// `fvarId`.
    pub fn replace_fun(m: &mut CseM<'_>, decl: FunDecl, fvar_id: FVarId) -> Res<()> {
        crate::compiler::lcnf::compiler_m_ports::entries::erase_fun_decl(
            m.inner_mut(),
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
            &decl,
            true,
        )?;
        with_cse(m, false, |cse, _| {
            cse.add_fvar_subst(decl.fvar_id(), &fvar_id);
            Ok(())
        })
    }

    /// `Code.cse.go code` (its `shouldElimFunDecls` captured).
    pub fn code_cse_go(m: &mut CseM<'_>, should_elim_fun_decls: bool, code: Code) -> Res<Code> {
        with_cse(m, should_elim_fun_decls, |cse, m| cse.go(m, &code))
    }

    /// `Code.cse.goFunDecl decl` (its `shouldElimFunDecls` captured).
    pub fn code_cse_go_fun_decl(
        m: &mut CseM<'_>,
        should_elim_fun_decls: bool,
        decl: FunDecl,
    ) -> Res<FunDecl> {
        with_cse(m, should_elim_fun_decls, |cse, m| cse.fun_decl(m, &decl))
    }
}
