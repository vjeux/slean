//! Port of `Lean.Compiler.LCNF.Simp` (`src/Lean/Compiler/LCNF/Simp.lean`) and of its modules
//! `Simp/{Config, SimpM, Used, FunDeclInfo, DiscrM, Basic, InlineCandidate, InlineProj,
//! SimpValue, DefaultAlt, Main}.lean`: the LCNF simplifier. Its context and state are a Rust
//! struct (spec 023 FR71) except what reaches Lean code: the substitution (normalization,
//! `Code.internalize`), the binder renaming (`Code.applyRenaming`) and the local-function
//! occurrence map, whose `toList` order a trace shows, stay Lean hash maps. ConstantFold and
//! JpCases are called from Lean.

use crate::compiler::lcnf::basic::{
    FKey, alt_code, alt_update_code, code_update_cases, code_update_fun, code_update_jmp,
    code_update_let, code_update_return, code_update_unreach, map_mono_m, same, size_le,
};
use crate::compiler::lcnf::bind::{
    code_bind, fun_decl_eta_expand, is_eta_expand_candidate, mk_new_params,
};
use crate::compiler::lcnf::compiler_m::{
    CompilerTrace, NormFVarResult, norm_args_imp, norm_expr_imp, norm_fun_decl, norm_fvar_imp,
    norm_let_decl, norm_params, rec_depth, throw_error, with_rec_depth,
};
// This crate's own ports, called in place.
use crate::compiler::lcnf::compiler_m_ports::entries as compiler_m;
use crate::compiler::lcnf::infer_type::entries as infer_type;
use crate::compiler::lcnf::types::entries as types;
use crate::core::rt::core_m::CoreOps;
use lean_obj::{LArray, LString, Nat, Obj};
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::inline_attrs::InlineAttributeKind;
use lean_types::lean::compiler::lcnf::basic::{
    Alt, AltView, Arg, ArgView, Cases, Code, CodeDecl, CodeDeclView, CodeView, Decl, DeclValue,
    DeclValueView, FunDecl, LetDecl, LetValue, LetValueView, LitValue, Param, Purity,
};
use lean_types::lean::compiler::lcnf::simp::fun_decl_info::{
    FunDeclInfo, FunDeclInfoMap, FunDeclInfoMapApi,
};
use lean_types::lean::declaration::{ConstantInfoView, ConstructorVal};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::lean::message::MessageData;
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use lean_types::{Boxed, List};
use rustc_hash::{FxHashMap, FxHashSet};
use slean_rt::containers::hash_map::HashMapExt;
use slean_rt::containers::key::Key;
use slean_rt::containers::tree_map::TreeMapExt;

pub mod default_alt;
pub mod discr_m;
pub mod fun_decl_info;
pub mod inline_candidate;
pub mod inline_proj;
pub(crate) mod jp_cases;
pub(crate) mod lean_api;
mod main;
pub mod simp_m;
pub mod simp_value;
pub mod used;
pub use main::{decl_simp, decl_simp_go};

type Res<T> = Result<T, Exception>;

const PURE: u8 = Purity::Pure as u8;

/// `Simp.Config`.
#[derive(Clone, Copy)]
struct Config {
    eta_poly: bool,
    inline_partial: bool,
    implemented_by: bool,
    inline_defs: bool,
}

/// `Simp.CtorInfo`: a constructor application, or a natural number literal (morally one).
#[derive(Clone)]
enum CtorInfo {
    Ctor {
        val: ConstructorVal,
        args: LArray<Arg>,
    },
    NatVal(Nat),
}

fn nat_name(s: &str) -> Name {
    Name::str(
        Name::str(Name::anonymous(), LString::new("Nat")),
        LString::new(s),
    )
}

impl CtorInfo {
    /// Lean's `CtorInfo` (the exported entries' argument).
    fn from_lean(c: &lean_types::lean::compiler::lcnf::simp::discr_m::CtorInfo) -> CtorInfo {
        use lean_types::lean::compiler::lcnf::simp::discr_m::CtorInfoView;
        match c.view() {
            CtorInfoView::Ctor { val, args } => CtorInfo::Ctor {
                val: val.clone(),
                args: args.clone(),
            },
            CtorInfoView::NatVal { n } => CtorInfo::NatVal(n.clone()),
            _ => unreachable!(),
        }
    }

    /// `CtorInfo.getName`.
    fn name(&self) -> Name {
        match self {
            CtorInfo::Ctor { val, .. } => val.to_constant_val().name().clone(),
            CtorInfo::NatVal(n) if n.to_u64() == Some(0) => nat_name("zero"),
            CtorInfo::NatVal(_) => nat_name("succ"),
        }
    }

    /// `CtorInfo.getNumParams`.
    fn num_params(&self) -> Nat {
        match self {
            CtorInfo::Ctor { val, .. } => val.num_params().clone(),
            CtorInfo::NatVal(_) => Nat::small(0),
        }
    }

    /// `CtorInfo.getNumFields`.
    fn num_fields(&self) -> Nat {
        match self {
            CtorInfo::Ctor { val, .. } => val.num_fields().clone(),
            CtorInfo::NatVal(n) if n.to_u64() == Some(0) => Nat::small(0),
            CtorInfo::NatVal(_) => Nat::small(1),
        }
    }
}

/// A `Name` keyed by Lean's equality.
#[derive(Clone)]
pub(crate) struct NameKey(pub(crate) Name);

impl PartialEq for NameKey {
    fn eq(&self, o: &Self) -> bool {
        self.0.key_eq(&o.0)
    }
}

impl Eq for NameKey {}

impl std::hash::Hash for NameKey {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        self.0.key_hash().hash(h)
    }
}

/// An `Expr` keyed by Lean's structural equality and cached hash (`PersistentExprMap`).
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

/// `InlineCandidateInfo`.
struct InlineCandidateInfo {
    params: LArray<Param>,
    value: Code,
    f_type: Expr,
    args: LArray<Arg>,
    recursive: bool,
}

/// The simplifier: `Simp.Context`, `Simp.State` and `DiscrM.Context`.
struct Simp {
    config: Config,
    /// `inlineStack`, the innermost last.
    inline_stack: Vec<Name>,
    inline_stack_occs: FxHashMap<NameKey, usize>,
    discr: Discr,
    subst: HashMap<FVarId, Arg>,
    used: FxHashSet<FKey>,
    /// `Renaming` (`FVarIdMap Name`: a `Std.TreeMap` ordered by `Name.quickCmp` on the names).
    binder_renaming: TreeMap<FVarId, Name>,
    fun_decl_info: crate::compiler::lcnf::overlay::OverlayMap<Boxed<FunDeclInfo>>,
    simplified: bool,
    visited: usize,
    inline: usize,
    inline_local: usize,
    /// `getFolders`, read once per run: the folders are an attribute's, which no step of the
    /// simplifier adds.
    folders: Option<Obj>,
    /// The inlined declarations' parameters, code and type instantiated at the universe levels of
    /// a call (`instantiateParamsLevelParams` & co.), by declaration (kept alive: recorded by
    /// address): a declaration inlined at each step of a `do` block is instantiated once.
    insts: FxHashMap<usize, Vec<Inst>>,
}

/// A declaration's instantiation at universe levels: [`Simp::insts`].
struct Inst {
    decl: Decl,
    us: List<lean_types::lean::level::Level>,
    params: LArray<Param>,
    value: Code,
    f_type: Expr,
}

/// The trace class (or any name) of `parts`.
pub(crate) fn trace_class(parts: &[&str]) -> Name {
    cls(parts)
}

pub(crate) fn cls(parts: &[&str]) -> Name {
    crate::data::names::name(parts)
}

pub(crate) fn tracing(m: &CompilerM<'_>, c: &Name) -> bool {
    crate::core::rt::trace::is_tracing_enabled_for(m.inner(), c)
}

pub(crate) fn add_trace(m: &mut CompilerM<'_>, c: &Name, msg: MessageData) -> Res<()> {
    crate::core::rt::trace::add_trace(&mut CompilerTrace(m), c, msg)
}

/// `Decl.inlineAttr?` matches `some k`.
pub(crate) fn has_inline_attr(decl: &Decl, k: InlineAttributeKind) -> bool {
    decl.inline_attr_q()
        .get()
        .is_some_and(|b| b.get() as u8 == k as u8)
}

// The local context's lookups are read in place (compiler_m_ports.rs), not through Lean's ABI
// (`findLetDecl?` & co. as exported entries): no Option boxed per lookup.
pub(crate) fn find_let_decl(m: &mut CompilerM<'_>, f: &FVarId) -> Res<Option<LetDecl>> {
    Ok(crate::compiler::lcnf::compiler_m_ports::find_let_decl(
        m,
        Purity::Pure,
        f,
    ))
}

fn find_fun_decl(m: &mut CompilerM<'_>, f: &FVarId) -> Res<Option<FunDecl>> {
    Ok(crate::compiler::lcnf::compiler_m_ports::find_fun_decl(
        m,
        Purity::Pure,
        f,
    ))
}

/// `Simp.findFunDecl'?`: `findFunDecl?`, following aliases `let _x.i := _x.j`.
pub(crate) fn find_fun_decl_follow(m: &mut CompilerM<'_>, f: &FVarId) -> Res<Option<FunDecl>> {
    find_fun_decl_follow_pu(m, PURE, f)
}

/// `findFunDecl'? fvarId` (Simp/Basic.lean): `findFunDecl?`, following `let _x.i := _x.j` aliases.
fn find_fun_decl_follow_pu(m: &mut CompilerM<'_>, pu: u8, f: &FVarId) -> Res<Option<FunDecl>> {
    let pu = if pu == PURE {
        Purity::Pure
    } else {
        Purity::Impure
    };
    Ok(crate::compiler::lcnf::lctx_store::follow_fun_decl(m, pu, f))
}

/// `env.find? n` as a constructor.
pub(crate) fn find_ctor_val(m: &CompilerM<'_>, n: &Name) -> Option<ConstructorVal> {
    let env = m.inner().env();
    let c = crate::env::environment::find_q(env, n.clone(), false);
    match c.get()?.view() {
        ConstantInfoView::CtorInfo { val } => Some(val.clone()),
        _ => None,
    }
}

pub(crate) fn nat(n: &Nat) -> usize {
    n.to_u64().map_or(usize::MAX, |x| x as usize)
}

/// `getConfig`'s field, from CompilerM's context.
pub(crate) fn config_options(
    m: &CompilerM<'_>,
) -> lean_types::lean::compiler::lcnf::config_options::ConfigOptions {
    m.ctx().config().clone()
}

/// `Code.isReturnOf`.
fn code_is_return_of(c: &Code, f: &FVarId) -> bool {
    matches!(c.view(), CodeView::Return { fvar_id } if fvar_id.key_eq(f))
}

/// `LetDecl`'s derived `BEq`: field by field (the same object is equal to itself).
fn let_decl_beq(a: &LetDecl, b: &LetDecl) -> bool {
    same(a, b)
        || (a.fvar_id().key_eq(b.fvar_id())
            && a.binder_name().key_eq(b.binder_name())
            && a.r#type().key_eq(b.r#type())
            && let_value_beq(a.value(), b.value()))
}

/// `Arg`'s derived `BEq`.
fn arg_beq(a: &Arg, b: &Arg) -> bool {
    match (a.view(), b.view()) {
        (ArgView::Erased, ArgView::Erased) => true,
        (ArgView::Fvar { fvar_id: x }, ArgView::Fvar { fvar_id: y }) => x.key_eq(y),
        (ArgView::Type { expr: x }, ArgView::Type { expr: y }) => x.key_eq(y),
        _ => false,
    }
}

fn args_beq(a: &LArray<Arg>, b: &LArray<Arg>) -> bool {
    a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| arg_beq(x, y))
}

/// `List Level`'s `BEq`: element by element (`Level.beq`).
fn levels_beq(
    a: &List<lean_types::lean::level::Level>,
    b: &List<lean_types::lean::level::Level>,
) -> bool {
    a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| x.key_eq(y))
}

/// `LetValue`'s derived `BEq` on pure values.
fn let_value_beq(a: &LetValue, b: &LetValue) -> bool {
    if same(a, b) {
        return true;
    }
    match (a.view(), b.view()) {
        (LetValueView::Erased, LetValueView::Erased) => true,
        (LetValueView::Lit { value: x }, LetValueView::Lit { value: y }) => {
            ::lean_types::lean::compiler::lcnf::basic::lean_compiler_lcnf_inst_beq_lit_value_beq::<
                crate::data::derive_rt::Rt,
            >(x, y)
        }
        (
            LetValueView::Proj {
                type_name: t1,
                idx: i1,
                r#struct: s1,
            },
            LetValueView::Proj {
                type_name: t2,
                idx: i2,
                r#struct: s2,
            },
        ) => t1.key_eq(t2) && i1 == i2 && s1.key_eq(s2),
        (
            LetValueView::Const {
                decl_name: n1,
                us: u1,
                args: a1,
            },
            LetValueView::Const {
                decl_name: n2,
                us: u2,
                args: a2,
            },
        ) => n1.key_eq(n2) && levels_beq(u1, u2) && args_beq(a1, a2),
        (
            LetValueView::Fvar {
                fvar_id: f1,
                args: a1,
            },
            LetValueView::Fvar {
                fvar_id: f2,
                args: a2,
            },
        ) => f1.key_eq(f2) && args_beq(a1, a2),
        _ => false,
    }
}

impl Simp {
    fn new(config: Config) -> Simp {
        Simp {
            config,
            inline_stack: Vec::new(),
            inline_stack_occs: FxHashMap::default(),
            discr: Discr::default(),
            subst: HashMapExt::empty(),
            used: FxHashSet::default(),
            binder_renaming: TreeMapExt::empty(),
            fun_decl_info: HashMapExt::empty(),
            simplified: false,
            visited: 0,
            inline: 0,
            inline_local: 0,
            folders: None,
            insts: FxHashMap::default(),
        }
    }

    // --- `MonadFVarSubst SimpM .pure false`: the normalizations read the state's substitution.

    fn norm_fvar(&self, f: &FVarId) -> NormFVarResult {
        norm_fvar_imp(&self.subst, f, false)
    }

    fn norm_expr(&self, e: &Expr) -> Expr {
        norm_expr_imp(&self.subst, e, false)
    }

    fn norm_args(&self, args: &LArray<Arg>) -> LArray<Arg> {
        norm_args_imp(&self.subst, args, false)
    }

    /// `addSubst` (`modifySubst`): in place.
    fn add_subst(&mut self, f: &FVarId, arg: Arg) {
        let s = std::mem::replace(&mut self.subst, HashMapExt::empty());
        self.subst = s.insert(f.clone(), arg);
    }

    // --- SimpM.lean

    fn mark_simplified(&mut self) {
        self.simplified = true;
    }

    /// `FunDeclInfoMap`'s entry of `f`.
    fn fun_decl_info_of(&self, f: &FVarId) -> Option<FunDeclInfo> {
        self.fun_decl_info.find(f).map(|b| b.get())
    }

    fn set_fun_decl_info(&mut self, f: &FVarId, info: FunDeclInfo) {
        self.fun_decl_info.add(f.clone(), Boxed::new(info));
    }

    /// `FunDeclInfoMap.add`.
    fn add_fun_occ(&mut self, f: &FVarId) {
        match self.fun_decl_info_of(f) {
            Some(FunDeclInfo::Once) => self.set_fun_decl_info(f, FunDeclInfo::Many),
            None => self.set_fun_decl_info(f, FunDeclInfo::Once),
            _ => {}
        }
    }

    /// `FunDeclInfoMap.addHo`.
    fn add_fun_ho_occ(&mut self, f: &FVarId) {
        match self.fun_decl_info_of(f) {
            Some(FunDeclInfo::Once) | None => self.set_fun_decl_info(f, FunDeclInfo::Many),
            _ => {}
        }
    }

    /// `FunDeclInfoMap.update`: counts the local functions' occurrences in `code`.
    fn update_fun_decl_info(
        &mut self,
        m: &mut CompilerM<'_>,
        code: &Code,
        must_inline: bool,
    ) -> Res<()> {
        let mut c = code;
        loop {
            match c.view() {
                CodeView::Let { decl, k } => {
                    match decl.value().view() {
                        LetValueView::Const { args, .. } => {
                            for a in args.iter() {
                                self.add_arg_occ(m, a)?;
                            }
                        }
                        LetValueView::Fvar { fvar_id, args } => {
                            if let Some(fd) = find_fun_decl_follow(m, fvar_id)? {
                                self.add_fun_occ(fd.fvar_id());
                                for a in args.iter() {
                                    self.add_arg_occ(m, a)?;
                                }
                            }
                        }
                        _ => {}
                    }
                    c = k;
                }
                CodeView::Fun { decl, k } => {
                    if must_inline {
                        self.set_fun_decl_info(decl.fvar_id(), FunDeclInfo::MustInline);
                    }
                    self.update_fun_decl_info(m, decl.value(), must_inline)?;
                    c = k;
                }
                CodeView::Jp { decl, k } => {
                    self.update_fun_decl_info(m, decl.value(), must_inline)?;
                    c = k;
                }
                CodeView::Cases { cases } => {
                    for alt in cases.alts().iter() {
                        self.update_fun_decl_info(m, alt_code(alt), must_inline)?;
                    }
                    return Ok(());
                }
                CodeView::Jmp { fvar_id, args } => {
                    let fd = crate::compiler::lcnf::compiler_m_ports::get_fun_decl(
                        m,
                        Purity::Pure,
                        fvar_id,
                    )?;
                    self.add_fun_occ(fd.fvar_id());
                    for a in args.iter() {
                        self.add_arg_occ(m, a)?;
                    }
                    return Ok(());
                }
                _ => return Ok(()),
            }
        }
    }

    /// `FunDeclInfoMap.update.addArgOcc`.
    fn add_arg_occ(&mut self, m: &mut CompilerM<'_>, a: &Arg) -> Res<()> {
        if let ArgView::Fvar { fvar_id } = a.view()
            && let Some(fd) = find_fun_decl_follow(m, fvar_id)?
        {
            self.add_fun_ho_occ(fd.fvar_id());
        }
        Ok(())
    }

    /// `isOnceOrMustInline`.
    fn is_once_or_must_inline(&self, f: &FVarId) -> bool {
        matches!(
            self.fun_decl_info_of(f),
            Some(FunDeclInfo::Once | FunDeclInfo::MustInline)
        )
    }

    /// `isSmall`.
    fn is_small(m: &CompilerM<'_>, code: &Code) -> bool {
        size_le(Purity::Pure, code, config_options(m).small_threshold())
    }

    /// `shouldInlineLocal`.
    fn should_inline_local(&self, m: &CompilerM<'_>, decl: &FunDecl) -> bool {
        self.is_once_or_must_inline(decl.fvar_id()) || Self::is_small(m, decl.value())
    }

    /// `betaReduce`: `(fun params => code) args`, the code internalized under the substitution.
    fn beta_reduce(
        &mut self,
        m: &mut CompilerM<'_>,
        params: &LArray<Param>,
        code: &Code,
        args: &[Arg],
        must_inline: bool,
    ) -> Res<Code> {
        // `code.internalize subst` (`run'`: the substitution is dropped), on a Rust substitution.
        let mut subst =
            <crate::compiler::lcnf::internalize::Subst as HashMapExt<FVarId, Arg>>::empty();
        for (param, arg) in params.iter().zip(args.iter()) {
            subst = subst.insert(param.fvar_id().clone(), arg.clone());
        }
        let code = crate::compiler::lcnf::internalize::Internalize {
            m: &mut *m,
            pu: Purity::Pure,
            subst,
            unique_idents: false,
        }
        .internalize_code(code)?;
        self.update_fun_decl_info(m, &code, must_inline)?;
        Ok(code)
    }

    /// `Simp.eraseLetDecl`.
    fn erase_let_decl(&mut self, m: &mut CompilerM<'_>, decl: &LetDecl) -> Res<()> {
        compiler_m::erase_let_decl(m, Purity::Pure, decl)?;
        self.mark_simplified();
        Ok(())
    }

    /// `Simp.eraseFunDecl`.
    fn erase_fun_decl(&mut self, m: &mut CompilerM<'_>, decl: &FunDecl) -> Res<()> {
        compiler_m::erase_fun_decl(m, Purity::Pure, decl, true)?;
        self.mark_simplified();
        Ok(())
    }

    /// `Simp.addFVarSubst`: also keeps a user-facing binder name for the replacement.
    fn add_fvar_subst(&mut self, m: &mut CompilerM<'_>, f: &FVarId, f2: &FVarId) -> Res<()> {
        self.add_subst(f, Arg::fvar(f2.clone()));
        let binder_name = compiler_m::get_binder_name(m, f.clone())?;
        if !crate::data::data::name::is_internal(&binder_name) {
            let binder_name2 = compiler_m::get_binder_name(m, f2.clone())?;
            if crate::data::data::name::is_internal(&binder_name2) {
                let r = std::mem::replace(&mut self.binder_renaming, TreeMapExt::empty());
                self.binder_renaming = r.insert(
                    |a: &FVarId, b: &FVarId| {
                        slean_rt::containers::name::quick_cmp(a.name(), b.name())
                    },
                    f2.clone(),
                    binder_name,
                );
            }
        }
        Ok(())
    }

    /// `withInlining`: `x` with `declName` pushed on the inline stack (for a `const` value).
    fn with_inlining<R>(
        &mut self,
        m: &mut CompilerM<'_>,
        value: &LetValue,
        recursive: bool,
        x: impl FnOnce(&mut Self, &mut CompilerM<'_>) -> Res<R>,
    ) -> Res<R> {
        let LetValueView::Const { decl_name, .. } = value.view() else {
            return x(self, m);
        };
        // `check`.
        let c = cls(&["Compiler", "simp", "inline"]);
        if tracing(m, &c) {
            let msg =
                crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false);
            add_trace(m, &c, crate::m!(msg))?;
        }
        let key = NameKey(decl_name.clone());
        let num_occs = self.inline_stack_occs.get(&key).copied().unwrap_or(0) + 1;
        let inline_if_reduce =
            match crate::compiler::lcnf::phase_ext::get_decl_q(m, decl_name.clone())?.get() {
                Some(sig) => has_inline_attr(
                    <Decl as lean_obj::Value>::cast_ref(sig.snd()),
                    InlineAttributeKind::InlineIfReduce,
                ),
                None => false,
            };
        let max = nat(config_options(m).max_rec_inline_if_reduce());
        if recursive && inline_if_reduce && num_occs > max {
            let msg = crate::m!(
                "function `",
                crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false),
                "` has been recursively inlined more than #",
                max,
                ", consider removing the attribute `[inline_if_reduce]` from this declaration or increasing the limit using `set_option compiler.maxRecInlineIfReduce <num>`"
            );
            return throw_error(m, msg);
        }
        // `withReader`: restored afterwards.
        self.inline_stack.push(decl_name.clone());
        let saved = self.inline_stack_occs.insert(key.clone(), num_occs);
        let r = x(self, m);
        self.inline_stack.pop();
        match saved {
            Some(v) => self.inline_stack_occs.insert(key, v),
            None => self.inline_stack_occs.remove(&key),
        };
        r
    }

    /// `withIncRecDepth.throwMaxRecDepth`.
    fn throw_max_rec_depth<T>(&self, m: &mut CompilerM<'_>) -> Res<T> {
        let Some((decl_name, stack)) = self.inline_stack.split_last() else {
            let msg = slean_init::lean_globals::init::prelude::MAX_REC_DEPTH_ERROR_MESSAGE
                .get()
                .clone();
            return throw_error(m, msg.as_str());
        };
        let of_const =
            |n: &Name| crate::data::vocab::message_format::of_const_name_port(n.clone(), false);
        let mut fmt = crate::m!(of_const(decl_name), "\n");
        let mut prev = decl_name.clone();
        let mut ellipsis = false;
        for d in stack.iter().rev() {
            if prev.key_eq(d) {
                if !ellipsis {
                    ellipsis = true;
                    fmt = crate::m!(fmt, "...\n");
                }
            } else {
                fmt = crate::m!(fmt, crate::m!(of_const(d), "\n"));
                prev = d.clone();
                ellipsis = false;
            }
        }
        let msg = crate::m!(
            "maximum recursion depth reached in the code generator\nfunction inline stack:\n",
            fmt
        );
        throw_error(m, msg)
    }

    // --- Used.lean

    fn mark_used_fvar(&mut self, f: &FVarId) {
        self.used.insert(FKey(f.clone()));
    }

    fn mark_used_arg(&mut self, a: &Arg) {
        if let ArgView::Fvar { fvar_id } = a.view() {
            self.mark_used_fvar(fvar_id);
        }
    }

    fn mark_used_let_value(&mut self, e: &LetValue) {
        match e.view() {
            LetValueView::Proj { r#struct, .. } => self.mark_used_fvar(r#struct),
            LetValueView::Const { args, .. } => {
                for a in args.iter() {
                    self.mark_used_arg(a);
                }
            }
            LetValueView::Fvar { fvar_id, args } => {
                self.mark_used_fvar(fvar_id);
                for a in args.iter() {
                    self.mark_used_arg(a);
                }
            }
            _ => {}
        }
    }

    fn mark_used_let_decl(&mut self, d: &LetDecl) {
        self.mark_used_let_value(d.value());
    }

    fn mark_used_code(&mut self, mut c: &Code) {
        loop {
            match c.view() {
                CodeView::Let { decl, k } => {
                    self.mark_used_let_decl(decl);
                    c = k;
                }
                CodeView::Jp { decl, k } | CodeView::Fun { decl, k } => {
                    self.mark_used_fun_decl(decl);
                    c = k;
                }
                CodeView::Return { fvar_id } => return self.mark_used_fvar(fvar_id),
                CodeView::Jmp { fvar_id, args } => {
                    self.mark_used_fvar(fvar_id);
                    for a in args.iter() {
                        self.mark_used_arg(a);
                    }
                    return;
                }
                CodeView::Cases { cases } => {
                    self.mark_used_fvar(cases.discr());
                    for alt in cases.alts().iter() {
                        self.mark_used_code(alt_code(alt));
                    }
                    return;
                }
                _ => return,
            }
        }
    }

    fn mark_used_fun_decl(&mut self, d: &FunDecl) {
        self.mark_used_code(d.value());
    }

    fn is_used(&self, f: &FVarId) -> bool {
        self.used.contains(&FKey(f.clone()))
    }

    /// `Simp.attachCodeDecls`: the used declarations, last innermost; the others are erased.
    fn attach_code_decls(
        &mut self,
        m: &mut CompilerM<'_>,
        decls: &[CodeDecl],
        code: Code,
    ) -> Res<Code> {
        let mut code = code;
        for decl in decls.iter().rev() {
            let fvar = code_decl_fvar_id(decl);
            if self.is_used(&fvar) {
                code = match decl.view() {
                    CodeDeclView::Let { decl } => {
                        self.mark_used_let_decl(decl);
                        Code::r#let(decl.clone(), code)
                    }
                    CodeDeclView::Fun { decl } => {
                        self.mark_used_fun_decl(decl);
                        Code::fun(decl.clone(), code)
                    }
                    CodeDeclView::Jp { decl } => {
                        self.mark_used_fun_decl(decl);
                        Code::jp(decl.clone(), code)
                    }
                    _ => unreachable!("attachCodeDecls: an impure declaration"),
                };
            } else {
                compiler_m::erase_code_decl(m, Purity::Pure, decl)?;
            }
        }
        Ok(code)
    }

    // --- DiscrM.lean

    /// `findCtor?`.
    fn find_ctor(&self, m: &mut CompilerM<'_>, f: &FVarId) -> Res<Option<CtorInfo>> {
        self.discr.find_ctor(m, f)
    }

    /// `withDiscrCtor`: `x` knowing `discr = ctorName fields` (restored afterwards).
    fn with_discr_ctor<R>(
        &mut self,
        m: &mut CompilerM<'_>,
        discr: &FVarId,
        ctor_name: &Name,
        fields: &LArray<Param>,
        x: impl FnOnce(&mut Self, &mut CompilerM<'_>) -> Res<R>,
    ) -> Res<R> {
        let saved = self.discr.enter(m, discr, ctor_name, fields)?;
        let r = x(self, m);
        self.discr.exit(saved);
        r
    }

    /// `simpCtorDiscrCore?`.
    fn simp_ctor_discr_core(&self, m: &mut CompilerM<'_>, e: &Expr) -> Res<Option<FVarId>> {
        let Some(discr) = self.discr.ctor_discr_map.get(&ExprKey(e.clone())).cloned() else {
            return Ok(None);
        };
        let discr_type = compiler_m::get_type(m, discr.clone())?;
        let e_type = infer_type::infer_type(m, e.clone())?;
        if !infer_type::eqv_types(discr_type, e_type) {
            return Ok(None);
        }
        Ok(Some(discr))
    }
}

/// `DiscrM`'s context (`Simp/DiscrM.lean`): what each discriminant is known to be in the current
/// alternative, and the discriminant each such constructor application stands for. Both maps are
/// scoped as `withReader` scopes them.
#[derive(Default)]
struct Discr {
    discr_ctor_map: FxHashMap<FKey, CtorInfo>,
    ctor_discr_map: FxHashMap<ExprKey, FVarId>,
    /// How many of `ctor_discr_map`'s keys apply each constructor: an application of one none
    /// does is no key, found without building it as an `Expr` (`simpCtorDiscr?`).
    ctor_heads: FxHashMap<NameKey, u32>,
}

/// The entries `Discr::enter` replaced, for `Discr::exit`.
struct DiscrSaved {
    dkey: FKey,
    saved_info: Option<CtorInfo>,
    /// The constructor application's key, with its constructor.
    ekey: Option<(ExprKey, Name)>,
    saved_discr: Option<FVarId>,
}

impl Discr {
    /// `findCtor?`.
    fn find_ctor(&self, m: &mut CompilerM<'_>, f: &FVarId) -> Res<Option<CtorInfo>> {
        if let Some(info) = self.discr_ctor_map.get(&FKey(f.clone())) {
            return Ok(Some(info.clone()));
        }

        if let Some(decl) = find_let_decl(m, f)? {
            match decl.value().view() {
                LetValueView::Lit { value } => match value.view() {
                    lean_types::lean::compiler::lcnf::basic::LitValueView::Nat { val } => {
                        return Ok(Some(CtorInfo::NatVal(val.clone())));
                    }
                    _ => {}
                },
                LetValueView::Const {
                    decl_name, args, ..
                } => {
                    return Ok(find_ctor_val(m, decl_name).map(|val| CtorInfo::Ctor {
                        val,
                        args: args.clone(),
                    }));
                }
                _ => {}
            }
        }

        Ok(None)
    }

    /// `withDiscrCtor`'s `updateCtx`: the maps knowing `discr = ctorName fields`, until `exit`.
    fn enter(
        &mut self,
        m: &mut CompilerM<'_>,
        discr: &FVarId,
        ctor_name: &Name,
        fields: &LArray<Param>,
    ) -> Res<DiscrSaved> {
        // `getConstInfoCtor`: `isCtor?` or "is not a constructor".
        let Some(ctor_val) = find_ctor_val(m, ctor_name) else {
            let msg = crate::m!(
                "`",
                crate::data::vocab::message_format::of_const_name_port(ctor_name.clone(), false),
                "` is not a constructor"
            );
            return throw_error(m, msg);
        };
        let field_args: Vec<Arg> = fields
            .iter()
            .map(|p| Arg::fvar(p.fvar_id().clone()))
            .collect();
        let discr_type = compiler_m::get_type(m, discr.clone())?;
        let ind_info = get_ind_info(m.inner_mut(), &discr_type, ctor_val.induct())?;
        let dkey = FKey(discr.clone());
        Ok(match ind_info {
            Some((us, params)) => {
                let ctor_args: LArray<Arg> = params.into_iter().chain(field_args).collect();
                let ctor = LetValue::r#const(
                    ctor_val.to_constant_val().name().clone(),
                    us,
                    ctor_args.clone(),
                );
                let info = CtorInfo::Ctor {
                    val: ctor_val.clone(),
                    args: ctor_args,
                };
                let saved_info = self.discr_ctor_map.insert(dkey.clone(), info);
                let ekey = ExprKey(
                    crate::compiler::lcnf::basic_ports::entries::let_value_to_expr(
                        Purity::Pure,
                        ctor,
                    ),
                );
                let saved_discr = self.ctor_discr_map.insert(ekey.clone(), discr.clone());
                let head = ctor_val.to_constant_val().name().clone();
                if saved_discr.is_none() {
                    *self.ctor_heads.entry(NameKey(head.clone())).or_insert(0) += 1;
                }
                DiscrSaved {
                    dkey,
                    saved_info,
                    ekey: Some((ekey, head)),
                    saved_discr,
                }
            }
            None => {
                let args: LArray<Arg> =
                    std::iter::repeat_n(Arg::erased(), nat(ctor_val.num_params()))
                        .chain(field_args)
                        .collect();
                let info = CtorInfo::Ctor {
                    val: ctor_val.clone(),
                    args,
                };
                let saved_info = self.discr_ctor_map.insert(dkey.clone(), info);
                DiscrSaved {
                    dkey,
                    saved_info,
                    ekey: None,
                    saved_discr: None,
                }
            }
        })
    }

    /// The maps as they were before the matching `enter`.
    fn exit(&mut self, s: DiscrSaved) {
        match s.saved_info {
            Some(v) => self.discr_ctor_map.insert(s.dkey, v),
            None => self.discr_ctor_map.remove(&s.dkey),
        };
        if let Some((ekey, head)) = s.ekey {
            match s.saved_discr {
                Some(v) => {
                    self.ctor_discr_map.insert(ekey, v);
                }
                None => {
                    self.ctor_discr_map.remove(&ekey);
                    self.uncount_head(head);
                }
            }
        }
    }

    /// A key applying `head` left `ctor_discr_map`.
    fn uncount_head(&mut self, head: Name) {
        let k = NameKey(head);
        if let Some(n) = self.ctor_heads.get_mut(&k) {
            *n -= 1;
            if *n == 0 {
                self.ctor_heads.remove(&k);
            }
        }
    }

    /// Whether some key of `ctor_discr_map` applies the constructor `c`.
    fn may_hold(&self, c: &Name) -> bool {
        !self.ctor_heads.is_empty() && self.ctor_heads.contains_key(&NameKey(c.clone()))
    }
}

/// `CodeDecl.fvarId`.
fn code_decl_fvar_id(d: &CodeDecl) -> FVarId {
    match d.view() {
        CodeDeclView::Let { decl } => decl.fvar_id().clone(),
        CodeDeclView::Fun { decl } | CodeDeclView::Jp { decl } => decl.fvar_id().clone(),
        CodeDeclView::Uset { fvar_id, .. }
        | CodeDeclView::Oset { fvar_id, .. }
        | CodeDeclView::Sset { fvar_id, .. }
        | CodeDeclView::Inc { fvar_id, .. }
        | CodeDeclView::Dec { fvar_id, .. }
        | CodeDeclView::Del { fvar_id }
        | CodeDeclView::SetTag { fvar_id, .. } => fvar_id.clone(),
    }
}

/// `getIndInfo?`: the universe levels and parameters of `type`, an application of `ind`.
pub(crate) fn get_ind_info(
    m: &mut lean_types::monad::CoreM<'_>,
    ty: &Expr,
    ind: &Name,
) -> Res<Option<(List<lean_types::lean::level::Level>, Vec<Arg>)>> {
    let ty = crate::data::vocab::expr2::head_beta(ty.clone());
    let f = crate::data::vocab::expr::get_app_fn(&ty);
    let ExprView::Const { decl_name, us } = f.view() else {
        return Ok(None);
    };
    if !decl_name.key_eq(ind) {
        return Ok(None);
    }
    let info = crate::core::rt::monad_env::get_const_info(m, decl_name.clone())?;
    let ConstantInfoView::InductInfo { val } = info.view() else {
        return Ok(None);
    };
    let num_params = nat(val.num_params());
    let args = crate::data::vocab::expr::get_app_args(ty.clone());
    if args.len() < num_params {
        return Ok(None);
    }
    let params = args
        .iter()
        .take(num_params)
        .map(|e| match e.view() {
            ExprView::Fvar { fvar_id } => Arg::fvar(fvar_id.clone()),
            _ if types::is_erased(e) => Arg::erased(),
            _ => Arg::r#type(e.clone()),
        })
        .collect();
    Ok(Some((us.clone(), params)))
}

/// Entries for the generated exports of Simp/Basic.lean, Simp/DiscrM.lean and
/// Simp/InlineCandidate.lean's plain functions (`ports.txt`, tactic-do's section).
pub mod tdo_entries {
    use super::*;
    use lean_types::lean::compiler::lcnf::basic::Purity;
    use lean_types::lean::compiler::lcnf::simp::discr_m::CtorInfo as LeanCtorInfo;

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.findFunDecl'?", boxed, red_arg(x0, x1, x3 borrowed, void), red_arg_boxed, repr(x0 = u8))]
    pub fn find_fun_decl_follow(
        m: &mut CompilerM<'_>,
        pu: Purity,
        f: FVarId,
    ) -> Res<lean_types::Option<FunDecl>> {
        Ok(lean_types::Option::from_option(
            super::find_fun_decl_follow_pu(m, pu as u8, &f)?,
        ))
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.CtorInfo.getName", boxed)]
    pub fn ctor_info_get_name(c: &LeanCtorInfo) -> Name {
        CtorInfo::from_lean(c).name()
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.CtorInfo.getNumParams", boxed)]
    pub fn ctor_info_get_num_params(c: &LeanCtorInfo) -> Nat {
        CtorInfo::from_lean(c).num_params()
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.CtorInfo.getNumFields", boxed)]
    pub fn ctor_info_get_num_fields(c: &LeanCtorInfo) -> Nat {
        CtorInfo::from_lean(c).num_fields()
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.getIndInfo?", boxed)]
    pub fn get_ind_info_q(
        m: &mut lean_types::monad::CoreM<'_>,
        ty: Expr,
        ind: &Name,
    ) -> Res<lean_types::Option<lean_types::Prod<List<lean_types::lean::level::Level>, LArray<Arg>>>>
    {
        Ok(lean_types::Option::from_option(
            super::get_ind_info(m, &ty, ind)?
                .map(|(us, args)| lean_types::Prod::new(us, LArray::from_vec(args))),
        ))
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.InlineCandidateInfo.arity", boxed)]
    pub fn inline_candidate_info_arity(
        info: &lean_types::lean::compiler::lcnf::simp::inline_candidate::InlineCandidateInfo,
    ) -> Nat {
        use lean_types::lean::compiler::lcnf::simp::inline_candidate::InlineCandidateInfoApi;
        Nat::from_u64(info.params().len() as u64)
    }
}
