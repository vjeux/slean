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
use lean_types::lean::compiler::lcnf::basic::{
    AltView, Arg, Code, CodeView, Decl, DeclValue, DeclValueView, FunDecl, LetDecl, LetValue,
    LetValueView, Purity,
};
use lean_types::lean::compiler::lcnf::cse::StateApi;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, FVarId};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::monad::{CompilerM, CoreM};
use lean_types::prelude::*;
use slean_base::hash::table::FxHashMap;
use slean_rt::containers::hash_map::HashMapExt;
use slean_rt::containers::key::Key;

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
/// declaration (spec 023 FR71), or Lean's `PHashMap Expr FVarId` for an exported entry called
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
        use slean_rt::containers::phash_map::PersistentHashMapExt;
        match self {
            CseMap::Native { map, .. } => map.get(&ExprKey(e.clone())).cloned(),
            CseMap::Lean(m) => m.find(e).cloned(),
        }
    }

    /// `map := map.insert e f`.
    fn insert(&mut self, e: Expr, f: FVarId) {
        use slean_rt::containers::phash_map::PersistentHashMapExt;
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

    /// `map.find? value`, for a variable of the type `ty`. spec 023 FR122: none if the variable that has the value is held in another
    /// form. An expression doesn't say its type, and once types are gone `mk UInt8 x` and `mk (Array Nat) x` are one. In code that never
    /// runs a value can have a wrong type by a hypothesis, and an instance is pulled out of there.
    fn held(&self, m: &mut CompilerM<'_>, value: &Expr, ty: &Expr) -> Res<Option<FVarId>> {
        let Some(f) = self.map.get(value) else {
            return Ok(None);
        };
        // (nobody need have declared it in code that a program made by hand: it stands for the value then, as Lean doesn't ask)
        let Some(of) = crate::compiler::lcnf::compiler_m_ports::find_type(m, &f) else {
            return Ok(Some(f));
        };
        Ok(can_stand_for(m, &of, ty)?.then_some(f))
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
                        match self.held(m, &key, decl.r#type())? {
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
                        match self.held(m, &value, decl.r#type())? {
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

/// Whether a variable of the type `a` can stand for one of the type `b`: they're the same type, or it can hold the values of `b`, whatever
/// the passes to come make of them. A type that was never compiled, a metaprogram's, isn't held in any way: Lean doesn't ask for it here.
fn can_stand_for(m: &mut CompilerM<'_>, a: &Expr, b: &Expr) -> Res<bool> {
    use crate::compiler::lcnf::compiler_m_ports::get_phase;
    use crate::compiler::lcnf::infer_type::eqv_types;
    use crate::compiler::lcnf::types::caught;
    use lean_types::lean::compiler::lcnf::compiler_m::Phase;
    if eqv_types(a, b) {
        return Ok(true);
    }
    let mono = get_phase(m) == Phase::Mono;
    crate::compiler::lcnf::compiler_m::beside_leans(m, |m| {
        let m = m.inner_mut();
        let can = if mono {
            can_hold(m, a, b)
        } else {
            are_one_mono_type(m, a, b)
        };
        match can {
            Err(e) if caught(&e) => Ok(false),
            can => can,
        }
    })
}

/// Whether the types `a` and `b` are constants that are one once types are gone, as `Char` and `UInt32` are. No other types that are: the
/// passes before that ask what a function gives for what it takes, for example, and there can be types that differ in that alone.
fn are_one_mono_type(m: &mut CoreM<'_>, a: &Expr, b: &Expr) -> Res<bool> {
    use crate::compiler::lcnf::infer_type::eqv_types;
    use crate::compiler::lcnf::mono_types::to_mono_type;
    use lean_types::lean::expr::ExprView::Const;
    if !matches!((a.view(), b.view()), (Const { .. }, Const { .. })) {
        return Ok(false);
    }
    Ok(eqv_types(&to_mono_type(m, a)?, &to_mono_type(m, b)?))
}

/// Whether a variable of the mono type `a` can hold the values of the mono type `b`. One that's said to hold an object is counted without
/// a look whether it's a small number in the place of one; of one that can hold either, that's asked each time. A module that puts this
/// code in the place of a call asks what a function takes and gives: so a function of the type `a` has to take and give what one of the
/// type `b` does, and nothing that isn't said to be a function is called one.
fn can_hold(m: &mut CoreM<'_>, a: &Expr, b: &Expr) -> Res<bool> {
    use crate::compiler::lcnf::impure::to_impure_type::to_impure_type;
    use crate::compiler::lcnf::infer_type::eqv_types;
    use crate::compiler::to_ir_type::{ImpureType, impure_type};
    use crate::meta::infer_type::consume_mdata;
    use lean_types::lean::expr::ExprView::ForallE;
    // (a parameter that's only lent says so around its type)
    let (a, b) = (consume_mdata(a), consume_mdata(b));
    if eqv_types(a, b) {
        return Ok(true);
    }
    let (held, asked) = (to_impure_type(m, a)?, to_impure_type(m, b)?);
    let either = impure_type(&held) == Some(ImpureType::Tobject);
    let boxed = matches!(
        impure_type(&asked),
        Some(ImpureType::Object | ImpureType::Tagged)
    );
    if !(eqv_types(&held, &asked) || either && boxed) {
        return Ok(false);
    }
    let ForallE {
        binder_type: takes,
        body: gives,
        ..
    } = a.view()
    else {
        return Ok(true);
    };
    let ForallE {
        binder_type: takes_too,
        body: gives_too,
        ..
    } = b.view()
    else {
        return Ok(false);
    };
    Ok(can_hold(m, takes, takes_too)? && can_hold(m, gives, gives_too)?)
}

/// `hasNeverExtract`.
fn has_never_extract(m: &CompilerM<'_>, v: &LetValue) -> bool {
    match v.view() {
        LetValueView::Const { decl_name, .. } => {
            use crate::core::rt::core_m::CoreOps;
            crate::compiler_ir::compiler::never_extract_attr::has_never_extract_attribute(
                &m.inner().env(),
                &decl_name,
            )
        }
        _ => false,
    }
}

/// `Lean.Compiler.LCNF.Decl.cse`: each code value from a fresh state.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Decl.cse", boxed)]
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

    /// `instMonadFVarSubstStateMPure`'s `modifySubst f` (its `_lam_0`, LCNF/CSE.lean):
    /// `modify fun s => { s with subst := f s.subst }`.
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.CSE.instMonadFVarSubstStateMPure._lam_0",
        via = "Lean.Compiler.LCNF.CSE.M",
        boxed
    )]
    pub fn modify_subst_lam(m: &mut CseM<'_>, f: Obj) -> Res<Obj> {
        let f = lean_obj::closure::Closure::from_obj(f);
        m.state().update(|s| {
            let subst = f.into_apply1(s.subst().clone());
            s.with_subst(subst)
        });
        Ok(Obj::boxed(0))
    }

    /// `Code.cse.go code` (its `shouldElimFunDecls` captured).
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.CSE.0.Lean.Compiler.LCNF.Code.cse.go",
        boxed
    )]
    pub fn code_cse_go(m: &mut CseM<'_>, should_elim_fun_decls: bool, code: Code) -> Res<Code> {
        with_cse(m, should_elim_fun_decls, |cse, m| cse.go(m, &code))
    }

    /// `Code.cse.goFunDecl decl` (its `shouldElimFunDecls` captured).
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.CSE.0.Lean.Compiler.LCNF.Code.cse.goFunDecl",
        boxed
    )]
    pub fn code_cse_go_fun_decl(
        m: &mut CseM<'_>,
        should_elim_fun_decls: bool,
        decl: FunDecl,
    ) -> Res<FunDecl> {
        with_cse(m, should_elim_fun_decls, |cse, m| cse.fun_decl(m, &decl))
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj};
    lean_obj::import! {
        fn f_l_instmonadeio_redarg() -> lean_obj::Obj = "l_instMonadEIO___redArg";
        fn f_l_statereft_x27_instmonad_redarg(a0: lean_obj::Obj) -> lean_obj::Obj = "l_StateRefT_x27_instMonad___redArg";
        pap fn p_l_instmonadliftbaseioeio_redarg_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instMonadLiftBaseIOEIO___redArg___lam__0___boxed" / 3;
        pap fn p_l_instmonadliftt_redarg_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instMonadLiftT___redArg___lam__0___boxed" / 2;
        pap fn p_l_instmonadlifttofmonadlift_redarg_lam_0_2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_instMonadLiftTOfMonadLift___redArg___lam__0" / 4;
        pap fn p_l_io_instmonadliftstrealworldbaseio_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_IO_instMonadLiftSTRealWorldBaseIO___lam__0___boxed" / 3;
        pap fn p_l_lean_compiler_lcnf_cse_instmonadfvarsubstmpurefalse_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___lam__0___boxed" / 7;
        pap fn p_l_lean_compiler_lcnf_cse_instmonadfvarsubststatempure_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstStateMPure___lam__0___boxed" / 7;
        pap fn p_l_lean_compiler_lcnf_instmonadcompilerm_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_instMonadCompilerM___lam__0___boxed" / 7;
        pap fn p_l_lean_compiler_lcnf_instmonadcompilerm_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_instMonadCompilerM___lam__1___boxed" / 9;
        pap fn p_l_lean_core_instmonadcorem_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Core_instMonadCoreM___lam__0___boxed" / 5;
        pap fn p_l_lean_core_instmonadcorem_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Core_instMonadCoreM___lam__1___boxed" / 7;
        pap fn p_l_lean_core_liftiocore_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Core_liftIOCore___boxed" / 5;
        pap fn p_l_readert_bind_boxed_7(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj, a5: lean_obj::Obj, a6: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_bind___boxed" / 8;
        pap fn p_l_readert_instapplicativeofmonad_redarg_lam_1_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__1" / 6;
        pap fn p_l_readert_instapplicativeofmonad_redarg_lam_3_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__3" / 6;
        pap fn p_l_readert_instapplicativeofmonad_redarg_lam_4_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__4" / 6;
        pap fn p_l_readert_instfunctorofmonad_redarg_lam_0_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instFunctorOfMonad___redArg___lam__0" / 6;
        pap fn p_l_readert_instfunctorofmonad_redarg_lam_1_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instFunctorOfMonad___redArg___lam__1" / 6;
        pap fn p_l_readert_instmonadlift_redarg_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_ReaderT_instMonadLift___redArg___lam__0___boxed" / 3;
        pap fn p_l_statereft_x27_get_boxed_4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::closure::Closure = "l_StateRefT_x27_get___boxed" / 5;
        pap fn p_l_statereft_x27_lift_boxed_3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::closure::Closure = "l_StateRefT_x27_lift___boxed" / 6;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Compiler.LCNF.CSE.instMonadFVarSubstMPureFalse", module = "Lean.Compiler.LCNF.CSE")] pub c_l_lean_compiler_lcnf_cse_instmonadfvarsubstmpurefalse "Lean.Compiler.LCNF.CSE.instMonadFVarSubstMPureFalse" = {
        let v7_x_1 = f_l_instmonadeio_redarg();
        let x_1 = f_l_statereft_x27_instmonad_redarg(v7_x_1.clone());
        let x_2 = x_1.ctor().expect("a constructor object").field(0).clone();
        let x_3 = x_2.ctor().expect("a constructor object").field(0).clone();
        let x_4 = x_2.ctor().expect("a constructor object").field(2).clone();
        let x_5 = x_2.ctor().expect("a constructor object").field(3).clone();
        let x_6 = x_2.ctor().expect("a constructor object").field(4).clone();
        let x_7 = obj(p_l_lean_core_instmonadcorem_lam_0_boxed_0());
        let x_8 = obj(p_l_lean_core_instmonadcorem_lam_1_boxed_0());
        let x_9 = obj(p_l_readert_instfunctorofmonad_redarg_lam_0_1(x_3.clone()));
        let x_10 = obj(p_l_readert_instfunctorofmonad_redarg_lam_1_1(x_3.clone()));
        let x_11 = ctor(0, [x_9.clone(), x_10.clone()], 0).finish();
        let x_12 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_1_1(x_6.clone()));
        let x_13 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_3_1(x_5.clone()));
        let x_14 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_4_1(x_4.clone()));
        let x_15 = ctor(0, [x_11.clone(), x_7.clone(), x_14.clone(), x_13.clone(), x_12.clone()], 0).finish();
        let x_16 = ctor(0, [x_15.clone(), x_8.clone()], 0).finish();
        let x_17 = f_l_statereft_x27_instmonad_redarg(x_16.clone());
        let x_18 = x_17.ctor().expect("a constructor object").field(0).clone();
        let _x_19 = boxed(0);
        let x_21 = x_18.ctor().expect("a constructor object").field(0).clone();
        let x_22 = x_18.ctor().expect("a constructor object").field(2).clone();
        let x_23 = x_18.ctor().expect("a constructor object").field(3).clone();
        let x_24 = x_18.ctor().expect("a constructor object").field(4).clone();
        let _x_25 = boxed(0);
        let x_27 = obj(p_l_lean_compiler_lcnf_cse_instmonadfvarsubstmpurefalse_lam_0_boxed_0());
        let x_28 = obj(p_l_lean_compiler_lcnf_instmonadcompilerm_lam_0_boxed_0());
        let x_29 = obj(p_l_lean_compiler_lcnf_instmonadcompilerm_lam_1_boxed_0());
        let x_30 = obj(p_l_readert_instfunctorofmonad_redarg_lam_0_1(x_21.clone()));
        let x_31 = obj(p_l_readert_instfunctorofmonad_redarg_lam_1_1(x_21.clone()));
        let x_32 = ctor(0, [x_30.clone(), x_31.clone()], 0).finish();
        let x_33 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_1_1(x_24.clone()));
        let x_34 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_3_1(x_23.clone()));
        let x_35 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_4_1(x_22.clone()));
        let x_41 = ctor(0, [x_32.clone(), x_28.clone(), x_35.clone(), x_34.clone(), x_33.clone()], 0).finish();
        let x_36 = x_41.clone();
        let x_40 = ctor(0, [x_36.clone(), x_29.clone()], 0).finish();
        let x_37 = x_40.clone();
        let v15_x_1 = obj(p_l_readert_instmonadlift_redarg_lam_0_boxed_0());
        let v14_x_1 = obj(p_l_statereft_x27_lift_boxed_3(boxed(0), boxed(0), boxed(0)));
        let v13_x_1 = obj(p_l_lean_core_liftiocore_boxed_0());
        let v12_x_1 = obj(p_l_instmonadliftbaseioeio_redarg_lam_0_boxed_0());
        let v11_x_1 = obj(p_l_io_instmonadliftstrealworldbaseio_lam_0_boxed_0());
        let v11_x_2 = obj(p_l_instmonadliftt_redarg_lam_0_boxed_0());
        let v12_x_2 = obj(p_l_instmonadlifttofmonadlift_redarg_lam_0_2(v11_x_2.clone(), v11_x_1.clone()));
        let v13_x_2 = obj(p_l_instmonadlifttofmonadlift_redarg_lam_0_2(v12_x_2.clone(), v12_x_1.clone()));
        let v14_x_2 = obj(p_l_instmonadlifttofmonadlift_redarg_lam_0_2(v13_x_2.clone(), v13_x_1.clone()));
        let v15_x_2 = obj(p_l_instmonadlifttofmonadlift_redarg_lam_0_2(v14_x_2.clone(), v14_x_1.clone()));
        let v16_x_1 = obj(p_l_instmonadlifttofmonadlift_redarg_lam_0_2(v15_x_2.clone(), v15_x_1.clone()));
        let x_38 = obj(p_l_statereft_x27_get_boxed_4(boxed(0), boxed(0), boxed(0), v16_x_1.clone()));
        obj(p_l_readert_bind_boxed_7(boxed(0), boxed(0), x_37.clone(), boxed(0), boxed(0), x_38.clone(), x_27.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Compiler.LCNF.CSE.instMonadFVarSubstStateMPure", module = "Lean.Compiler.LCNF.CSE")] pub c_l_lean_compiler_lcnf_cse_instmonadfvarsubststatempure "Lean.Compiler.LCNF.CSE.instMonadFVarSubstStateMPure" = {
        obj(p_l_lean_compiler_lcnf_cse_instmonadfvarsubststatempure_lam_0_boxed_0())
    } }
}
