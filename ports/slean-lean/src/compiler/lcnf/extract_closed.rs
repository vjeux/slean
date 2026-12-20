//! Port of `Lean.Compiler.LCNF.ExtractClosed` (`src/Lean/Compiler/LCNF/ExtractClosed.lean`): closed
//! terms move to auxiliary `_closed` declarations, shared through the closed term cache. The
//! decision cache is a Rust map; a closed term's dependencies are collected in Lean's order,
//! duplicates included, and internalized in one run.

use crate::compiler::lcnf::basic::{
    FKey, alt_code, alt_update_code, attach_code_decls, code_update_alts, code_update_fun,
    code_update_let, map_mono_m,
};
use crate::compiler::lcnf::depends_on::{FVarSet, code_depends_on};
use crate::compiler::lcnf::internalize::Internalize;
use crate::core::rt::core_m::CoreOps;
use lean_obj::{LArray, LString, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::inline_attrs::InlineAttributeKind;
use lean_types::lean::compiler::lcnf::basic::{
    Arg, ArgView, Code, CodeDecl, CodeDeclView, CodeView, Decl, DeclValue, DeclValueView, LetDecl,
    LetValue, LetValueView, LitValueView, Param, Purity, Signature,
};
use lean_types::lean::declaration::ConstantInfoView;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{ExprView, FVarId};
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use lean_types::{Boxed, List};
use rustc_hash::{FxHashMap, FxHashSet};
use slean_rt::containers::hash_map::HashMapExt;
use slean_rt::containers::key::Key;

type Res<T> = Result<T, Exception>;

const PURE: u8 = Purity::Pure as u8;

/// The `#[]` of `.const name [] #[]`, one closed term of the module.
fn empty_args() -> LArray<Arg> {
    crate::compiler::closed!(LArray<Arg>, LArray::new())
}

/// The variables a value's extraction visits, in order (`extractLetValue`).
fn value_fvars(v: &LetValue) -> Vec<FVarId> {
    let arg_fvar = |a: &Arg| match a.view() {
        ArgView::Fvar { fvar_id } => Some(fvar_id.clone()),
        _ => None,
    };
    match v.view() {
        LetValueView::Const { args, .. } => args.iter().filter_map(arg_fvar).collect(),
        LetValueView::Fvar { fvar_id, args } => {
            let mut out = vec![fvar_id.clone()];
            out.extend(args.iter().filter_map(arg_fvar));
            out
        }
        LetValueView::Proj { r#struct, .. } => vec![r#struct.clone()],
        LetValueView::Lit { .. } | LetValueView::Erased => Vec::new(),
        _ => unreachable!("ExtractClosed: an impure value"),
    }
}

/// `extractLetValue v |>.run {}`: the `let` declarations `v` depends on, each pushed before its
/// own dependencies (a pre-order walk, without a visited set).
fn extract_let_value(m: &mut CompilerM<'_>, v: &LetValue) -> Res<Vec<CodeDecl>> {
    extract_from(m, value_fvars(v))
}

/// The pre-order walk from `fvars` (each one `extractFVar`'s).
fn extract_from(m: &mut CompilerM<'_>, fvars: Vec<FVarId>) -> Res<Vec<CodeDecl>> {
    let mut out = Vec::new();
    let mut stack: Vec<FVarId> = fvars.into_iter().rev().collect();
    while let Some(f) = stack.pop() {
        if let Some(ld) = crate::compiler::lcnf::compiler_m_ports::entries::find_let_decl_q(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
            &f,
        )?
        .get()
        .cloned()
        {
            stack.extend(value_fvars(ld.value()).into_iter().rev());
            out.push(CodeDecl::r#let(ld));
        }
    }
    Ok(out)
}

/// Port entries of the `ExtractM` functions, which push onto Lean's array state, and of
/// `isIrrelevantArg`.
pub mod entries {
    use super::*;
    use lean_types::monad::{ExtractClosedM, ExtractM};
    use slean_rt::containers::hash_map::HashMapExt;

    /// The walk's declarations pushed onto the state, in order.
    fn push_all(m: &mut ExtractM<'_>, decls: Vec<CodeDecl>) {
        if decls.is_empty() {
            return;
        }
        m.state().update(|s| {
            let mut s = s;
            for d in decls {
                s = s.push(d);
            }
            s
        });
    }

    /// `ExtractClosed.extractLetValue v`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.ExtractClosed.extractLetValue", boxed)]
    pub fn extract_let_value_entry(m: &mut ExtractM<'_>, v: &LetValue) -> Res<()> {
        let decls = extract_let_value(m.inner_mut(), v)?;
        push_all(m, decls);
        Ok(())
    }

    /// `ExtractClosed.extractArg arg`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.ExtractClosed.extractArg", boxed)]
    pub fn extract_arg(m: &mut ExtractM<'_>, arg: &Arg) -> Res<()> {
        if let ArgView::Fvar { fvar_id } = arg.view() {
            extract_fvar(m, fvar_id)?;
        }
        Ok(())
    }

    /// `ExtractClosed.extractFVar fvarId`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.ExtractClosed.extractFVar", boxed)]
    pub fn extract_fvar(m: &mut ExtractM<'_>, fvar_id: &FVarId) -> Res<()> {
        let decls = extract_from(m.inner_mut(), vec![fvar_id.clone()])?;
        push_all(m, decls);
        Ok(())
    }

    /// `ExtractClosed.isIrrelevantArg arg`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.ExtractClosed.isIrrelevantArg", boxed)]
    pub fn is_irrelevant_arg_entry(arg: &Arg) -> bool {
        is_irrelevant_arg(arg)
    }

    /// `f` on an [`Extract`] over the handle's context and Lean's state, taken out of the cell
    /// and put back afterwards, also after an error.
    fn with_extract<T>(
        m: &mut ExtractClosedM<'_>,
        f: impl FnOnce(&mut Extract<'_>, &mut CompilerM<'_>) -> Res<T>,
    ) -> Res<T> {
        let (base_name, scc_decls) = {
            let ctx = m.ctx();
            (ctx.base_name().clone(), ctx.scc_decls().clone())
        };
        let mut taken = None;
        m.state().update(|s| {
            taken = Some((s.decls().clone(), s.fvar_decision_cache().clone()));
            s.with_decls(LArray::new())
                .with_fvar_decision_cache(HashMapExt::empty())
        });
        let (decls, cache) = taken.expect("ExtractClosed: the state");
        let mut ex = Extract {
            base_name,
            scc_decls: &scc_decls,
            decls: Decls::Lean(decls),
            fvar_decision_cache: DecisionCache::Lean(cache),
        };
        let r = f(&mut ex, m.inner_mut());
        let decls = match std::mem::replace(&mut ex.decls, Decls::Native(Vec::new())) {
            Decls::Lean(a) => a,
            Decls::Native(v) => LArray::from_vec(v),
        };
        let cache = match std::mem::replace(
            &mut ex.fvar_decision_cache,
            DecisionCache::Native(FxHashMap::default()),
        ) {
            DecisionCache::Lean(c) => c,
            DecisionCache::Native(_) => unreachable!("ExtractClosed: Lean's cache"),
        };
        m.state()
            .update(|s| s.with_decls(decls).with_fvar_decision_cache(cache));
        r
    }

    /// `ExtractClosed.shouldExtractLetValue isRoot v`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.ExtractClosed.shouldExtractLetValue", boxed)]
    pub fn should_extract_let_value_entry(
        m: &mut ExtractClosedM<'_>,
        is_root: bool,
        v: LetValue,
    ) -> Res<bool> {
        with_extract(m, |ex, m| ex.should_extract_let_value(m, is_root, &v))
    }

    /// `ExtractClosed.shouldExtractArg arg`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.ExtractClosed.shouldExtractArg", boxed)]
    pub fn should_extract_arg_entry(m: &mut ExtractClosedM<'_>, arg: Arg) -> Res<bool> {
        with_extract(m, |ex, m| ex.should_extract_arg(m, &arg))
    }

    /// `ExtractClosed.shouldExtractFVar fvarId`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.ExtractClosed.shouldExtractFVar", boxed)]
    pub fn should_extract_fvar_entry(m: &mut ExtractClosedM<'_>, fvar_id: FVarId) -> Res<bool> {
        with_extract(m, |ex, m| ex.should_extract_fvar(m, &fvar_id))
    }

    /// `shouldExtractFVar.go` (its `fvarId` captured).
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.ExtractClosed.0.Lean.Compiler.LCNF.ExtractClosed.shouldExtractFVar.go",
        boxed
    )]
    pub fn should_extract_fvar_go(m: &mut ExtractClosedM<'_>, fvar_id: &FVarId) -> Res<bool> {
        with_extract(m, |ex, m| ex.should_extract_fvar_go(m, fvar_id))
    }

    fn pair(r: Option<(LetDecl, Code)>) -> lean_types::Option<lean_types::Prod<LetDecl, Code>> {
        match r {
            Some((d, k)) => lean_types::Option::some(lean_types::Prod::new(d, k)),
            None => lean_types::Option::none(),
        }
    }

    /// `ExtractClosed.searchArrayLiteral decl k`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.ExtractClosed.searchArrayLiteral", boxed)]
    pub fn search_array_literal_entry(
        m: &mut ExtractClosedM<'_>,
        decl: LetDecl,
        k: Code,
    ) -> Res<lean_types::Option<lean_types::Prod<LetDecl, Code>>> {
        with_extract(m, |ex, m| ex.search_array_literal(m, &decl, &k)).map(pair)
    }

    /// `searchArrayLiteral.identifyChain prevArrayId decl k illegalSet size`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.ExtractClosed.0.Lean.Compiler.LCNF.ExtractClosed.searchArrayLiteral.identifyChain",
        boxed
    )]
    pub fn identify_chain_entry(
        m: &mut ExtractClosedM<'_>,
        prev_array_id: FVarId,
        decl: LetDecl,
        k: Code,
        illegal_set: lean_types::lean_std::data::tree_set::basic::TreeSet<FVarId>,
        size: Nat,
    ) -> Res<lean_types::Option<lean_types::Prod<LetDecl, Code>>> {
        use slean_rt::containers::tree_set::TreeSetExt;
        let illegal: FVarSet = illegal_set.foldl(FxHashSet::default(), |mut s, f| {
            s.insert(FKey(f.clone()));
            s
        });
        let size = size.to_u64().unwrap_or(u64::MAX);
        with_extract(m, |ex, m| {
            ex.identify_chain(m, prev_array_id, decl, k, illegal, size)
        })
        .map(pair)
    }

    /// `ExtractClosed.visitCode code`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.ExtractClosed.visitCode", boxed)]
    pub fn visit_code_entry(m: &mut ExtractClosedM<'_>, code: Code) -> Res<Code> {
        with_extract(m, |ex, m| ex.visit_code(m, &code))
    }

    /// `visitCode.performExtraction decl`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.ExtractClosed.0.Lean.Compiler.LCNF.ExtractClosed.visitCode.performExtraction",
        boxed
    )]
    pub fn perform_extraction_entry(m: &mut ExtractClosedM<'_>, decl: LetDecl) -> Res<Name> {
        with_extract(m, |ex, m| ex.perform_extraction(m, &decl))
    }

    /// `ExtractClosed.visitDecl decl`: `decl.value.mapCodeM visitCode`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.ExtractClosed.visitDecl", boxed)]
    pub fn visit_decl_entry(m: &mut ExtractClosedM<'_>, decl: Decl) -> Res<Decl> {
        let value = match decl.value().view() {
            DeclValueView::Code { code } => {
                let code = code.clone();
                DeclValue::code(with_extract(m, |ex, m| ex.visit_code(m, &code))?)
            }
            DeclValueView::Extern { .. } => decl.value().clone(),
        };
        Ok(decl.with_value(value))
    }
}

/// `isIrrelevantArg`.
fn is_irrelevant_arg(a: &Arg) -> bool {
    !matches!(a.view(), ArgView::Fvar { .. })
}

fn code_decl_fvar_id(d: &CodeDecl) -> FVarId {
    match d.view() {
        CodeDeclView::Let { decl } => decl.fvar_id().clone(),
        CodeDeclView::Fun { decl } | CodeDeclView::Jp { decl } => decl.fvar_id().clone(),
        _ => unreachable!("ExtractClosed: an impure declaration"),
    }
}

/// `ExtractClosed.Context` and `State`.
struct Extract<'d> {
    base_name: Name,
    scc_decls: &'d LArray<Decl>,
    decls: Decls,
    fvar_decision_cache: DecisionCache,
}

/// `State.decls`: the port's own array when the pass runs a declaration (spec 023 FR71), or
/// Lean's for an exported entry called with its state.
enum Decls {
    Native(Vec<Decl>),
    Lean(LArray<Decl>),
}

impl Decls {
    fn len(&self) -> usize {
        match self {
            Decls::Native(v) => v.len(),
            Decls::Lean(a) => a.len(),
        }
    }

    fn push(&mut self, d: Decl) {
        match self {
            Decls::Native(v) => v.push(d),
            Decls::Lean(a) => {
                let old = std::mem::replace(a, LArray::new());
                *a = old.push(d);
            }
        }
    }
}

/// `State.fvarDecisionCache`, the port's map or Lean's `Std.HashMap FVarId Bool`.
enum DecisionCache {
    Native(FxHashMap<FKey, bool>),
    Lean(lean_types::lean_std::data::hash_map::basic::HashMap<FVarId, Boxed<bool>>),
}

impl DecisionCache {
    fn get(&self, f: &FVarId) -> Option<bool> {
        use slean_rt::containers::hash_map::HashMapExt;
        match self {
            DecisionCache::Native(c) => c.get(&FKey(f.clone())).copied(),
            DecisionCache::Lean(c) => c.get(f).map(|b| b.get()),
        }
    }

    fn insert(&mut self, f: FVarId, b: bool) {
        use slean_rt::containers::hash_map::HashMapExt;
        match self {
            DecisionCache::Native(c) => {
                c.insert(FKey(f), b);
            }
            DecisionCache::Lean(c) => {
                let old = std::mem::replace(c, HashMapExt::empty());
                *c = old.insert(f, Boxed::new(b));
            }
        }
    }
}

impl Extract<'_> {
    /// `shouldExtractLetValue`.
    fn should_extract_let_value(
        &mut self,
        m: &mut CompilerM<'_>,
        is_root: bool,
        v: &LetValue,
    ) -> Res<bool> {
        match v.view() {
            LetValueView::Lit { value } => Ok(match value.view() {
                LitValueView::Str { .. } | LitValueView::ByteArray { .. } => true,
                LitValueView::Nat { val: n } => !is_root || *n >= Nat::from_u64(1u64 << 63),
                _ => !is_root,
            }),
            LetValueView::Erased => Ok(!is_root),
            LetValueView::Const {
                decl_name, args, ..
            } => {
                if self
                    .scc_decls
                    .iter()
                    .any(|d| d.to_signature().name().key_eq(decl_name))
                {
                    return Ok(false);
                }
                if crate::compiler_ir::compiler::never_extract_attr::has_never_extract_attribute(
                    m.inner().env().clone(),
                    decl_name.clone(),
                ) {
                    return Ok(false);
                }
                if is_root {
                    let info =
                        crate::env::environment::find_q(m.inner().env(), decl_name.clone(), false);
                    if let Some(info) = info.get() {
                        let should_extract = match info.view() {
                            ConstantInfoView::DefnInfo { val } => {
                                matches!(
                                    val.to_constant_val().r#type().view(),
                                    ExprView::ForallE { .. }
                                )
                            }
                            ConstantInfoView::CtorInfo { .. } => {
                                !args.iter().all(is_irrelevant_arg)
                            }
                            _ => true,
                        };
                        if !should_extract {
                            return Ok(false);
                        }
                    }
                    if let Some(d) = crate::compiler::lcnf::phase_ext::get_mono_decl(
                        m.inner_mut(),
                        decl_name.clone(),
                    )?
                    .get()
                    {
                        if d.to_signature().params().is_empty() {
                            return Ok(false);
                        }
                    }
                }
                for a in args.iter() {
                    if !self.should_extract_arg(m, a)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            LetValueView::Fvar { fvar_id, args } => {
                // `(← shouldExtractFVar fnVar) && (← args.allM shouldExtractArg)`: both run.
                let f = self.should_extract_fvar(m, fvar_id)?;
                let mut all = true;
                for a in args.iter() {
                    if !self.should_extract_arg(m, a)? {
                        all = false;
                        break;
                    }
                }
                Ok(f && all)
            }
            LetValueView::Proj { r#struct, .. } => self.should_extract_fvar(m, r#struct),
            _ => unreachable!("ExtractClosed: an impure value"),
        }
    }

    /// `shouldExtractArg`.
    fn should_extract_arg(&mut self, m: &mut CompilerM<'_>, a: &Arg) -> Res<bool> {
        match a.view() {
            ArgView::Fvar { fvar_id } => self.should_extract_fvar(m, fvar_id),
            ArgView::Type { .. } | ArgView::Erased => Ok(true),
        }
    }

    /// `shouldExtractFVar`, cached.
    fn should_extract_fvar(&mut self, m: &mut CompilerM<'_>, f: &FVarId) -> Res<bool> {
        if let Some(r) = self.fvar_decision_cache.get(f) {
            return Ok(r);
        }
        let result = self.should_extract_fvar_go(m, f)?;
        self.fvar_decision_cache.insert(f.clone(), result);
        Ok(result)
    }

    /// `shouldExtractFVar.go`: the variable's `let` value, not a root.
    fn should_extract_fvar_go(&mut self, m: &mut CompilerM<'_>, f: &FVarId) -> Res<bool> {
        match crate::compiler::lcnf::compiler_m_ports::entries::find_let_decl_q(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
            f,
        )?
        .get()
        .cloned()
        {
            Some(ld) => self.should_extract_let_value(m, false, ld.value()),
            None => Ok(false),
        }
    }

    /// `searchArrayLiteral`: an `Array.push` chain from an initializer of its exact size, whose
    /// intermediate arrays the continuation does not use.
    fn search_array_literal(
        &mut self,
        m: &mut CompilerM<'_>,
        decl: &LetDecl,
        k: &Code,
    ) -> Res<Option<(LetDecl, Code)>> {
        let LetValueView::Const {
            decl_name, args, ..
        } = decl.value().view()
        else {
            return Ok(None);
        };
        if !is_const_name(decl_name, &["Array", "push"]) || args.len() != 3 {
            return Ok(None);
        }
        let ArgView::Fvar { fvar_id: parent_id } = args_at(args, 1).view() else {
            return Ok(None);
        };
        let Some(parent) = crate::compiler::lcnf::compiler_m_ports::entries::find_let_decl_q(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
            parent_id,
        )?
        .get()
        .cloned() else {
            return Ok(None);
        };
        let LetValueView::Const {
            decl_name: pname,
            args: pargs,
            ..
        } = parent.value().view()
        else {
            return Ok(None);
        };
        if !(is_const_name(pname, &["Array", "mkEmpty"])
            || is_const_name(pname, &["Array", "emptyWithCapacity"]))
            || pargs.len() != 2
        {
            return Ok(None);
        }
        let ArgView::Fvar { fvar_id: size_fvar } = args_at(pargs, 1).view() else {
            return Ok(None);
        };
        let Some(size) = nat_lit(m, size_fvar)? else {
            return Ok(None);
        };
        self.identify_chain(
            m,
            parent.fvar_id().clone(),
            decl.clone(),
            k.clone(),
            FxHashSet::default(),
            size.to_u64().unwrap_or(u64::MAX),
        )
    }

    /// `searchArrayLiteral.identifyChain` (a tail call: a loop). A size beyond `u64` cannot match
    /// a chain, so it counts as `u64::MAX`.
    fn identify_chain(
        &mut self,
        m: &mut CompilerM<'_>,
        mut prev_array_id: FVarId,
        mut decl: LetDecl,
        mut k: Code,
        illegal: FVarSet,
        mut size: u64,
    ) -> Res<Option<(LetDecl, Code)>> {
        let mut illegal = illegal;
        loop {
            if size == 0 {
                return Ok(None);
            }
            let next_size = size - 1;
            let LetValueView::Const {
                decl_name, args, ..
            } = decl.value().view()
            else {
                return Ok(None);
            };
            if !is_const_name(decl_name, &["Array", "push"]) || args.len() != 3 {
                return Ok(None);
            }
            let ArgView::Fvar { fvar_id: arr_id } = args_at(args, 1).view() else {
                return Ok(None);
            };
            if !arr_id.key_eq(&prev_array_id) {
                return Ok(None);
            }
            let elem = args_at(args, 2).clone();
            if !self.should_extract_arg(m, &elem)? {
                return Ok(None);
            }
            if next_size != 0 {
                illegal.insert(FKey(decl.fvar_id().clone()));
                let CodeView::Let {
                    decl: next_decl,
                    k: next_k,
                } = k.view()
                else {
                    return Ok(None);
                };
                let (next_decl, next_k) = (next_decl.clone(), next_k.clone());
                prev_array_id = decl.fvar_id().clone();
                decl = next_decl;
                k = next_k;
                size = next_size;
                continue;
            }
            let occurs_check = |d: LetDecl, k: Code, illegal: &FVarSet| {
                if code_depends_on(illegal, &k) {
                    None
                } else {
                    Some((d, k))
                }
            };
            if let CodeView::Let {
                decl: next_decl,
                k: next_k,
            } = k.view()
            {
                if let LetValueView::Const {
                    decl_name: n,
                    args: margs,
                    ..
                } = next_decl.value().view()
                {
                    if (is_const_name(n, &["ByteArray", "mk"])
                        || is_const_name(n, &["FloatArray", "mk"]))
                        && margs.len() == 1
                    {
                        if let ArgView::Fvar { fvar_id: array_id } = args_at(margs, 0).view() {
                            if !array_id.key_eq(decl.fvar_id()) {
                                return Ok(occurs_check(decl, k.clone(), &illegal));
                            }
                            illegal.insert(FKey(decl.fvar_id().clone()));
                            return Ok(occurs_check(next_decl.clone(), next_k.clone(), &illegal));
                        }
                    }
                }
            }
            return Ok(occurs_check(decl, k, &illegal));
        }
    }

    /// `visitCode.performExtraction`.
    fn perform_extraction(&mut self, m: &mut CompilerM<'_>, decl: &LetDecl) -> Res<Name> {
        let mut decls = extract_let_value(m, decl.value())?;
        decls.reverse();
        decls.push(CodeDecl::r#let(decl.clone()));
        let decls: Vec<CodeDecl> = {
            let mut i = Internalize {
                m: &mut *m,
                pu: Purity::Pure,
                subst: HashMapExt::empty(),
                unique_idents: false,
            };
            decls
                .iter()
                .map(|d| i.internalize_code_decl(d))
                .collect::<Res<_>>()?
        };
        let last = code_decl_fvar_id(decls.last().expect("the extracted declaration"));
        let closed_code =
            attach_code_decls(Purity::Pure, &LArray::from_vec(decls), Code::r#return(last));
        let closed_expr = crate::compiler::lcnf::to_expr::entries::code_to_expr(
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
            closed_code.clone(),
            &LArray::new(),
        );
        let env = m.inner().env().clone();
        if let Some(n) = crate::compiler_ir::compiler::closed_term_cache::get_closed_term_name_q(
            env.clone(),
            &closed_expr,
        )
        .get()
        .cloned()
        {
            crate::compiler::lcnf::compiler_m_ports::entries::erase_code(
                m,
                lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                &closed_code,
            )?;
            return Ok(n);
        }
        let closed =
            crate::compiler::closed!(Name, Name::str(Name::anonymous(), LString::new("_closed")));
        let idx = Nat::small(self.decls.len());
        let name = slean_init::core_data::init::prelude::name_append(
            self.base_name.clone(),
            slean_init::core_data::init::meta::defs::name_append_index_after(closed, idx),
        );
        let env = crate::compiler_ir::compiler::closed_term_cache::cache_closed_term_name(
            env,
            closed_expr,
            name.clone(),
        );
        m.inner_mut().modify_env(|_| env);
        let params = crate::compiler::closed!(LArray<Param>, LArray::new());
        let noinline = crate::compiler::closed!(
            lean_types::Option<Boxed<InlineAttributeKind>>,
            lean_types::Option::some(Boxed::new(InlineAttributeKind::Noinline))
        );
        let sig = Signature::mk(
            name.clone(),
            List::nil(),
            decl.r#type().clone(),
            params,
            true,
        );
        let d = Decl::mk(sig, DeclValue::code(closed_code), false, noinline);
        crate::compiler::lcnf::phase_ext::decl_save_mono(m.inner_mut(), d.clone())?;
        self.decls.push(d);
        Ok(name)
    }

    /// `decl.updateValue (.const name [] #[])`.
    fn replace_with_const(m: &mut CompilerM<'_>, decl: LetDecl, name: Name) -> Res<LetDecl> {
        let ty = decl.r#type().clone();
        crate::compiler::lcnf::compiler_m_ports::entries::update_let_decl_imp(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
            decl,
            ty,
            LetValue::r#const(name, List::nil(), empty_args()),
        )
    }

    /// `visitCode`'s `let` case: the declaration to keep and the code to continue with.
    fn visit_let(
        &mut self,
        m: &mut CompilerM<'_>,
        decl: &LetDecl,
        k: &Code,
    ) -> Res<(LetDecl, Code)> {
        if let LetValueView::Const {
            decl_name, args, ..
        } = decl.value().view()
        {
            if (is_const_name(decl_name, &["Array", "mkEmpty"])
                || is_const_name(decl_name, &["Array", "emptyWithCapacity"]))
                && args.len() == 2
            {
                if let ArgView::Fvar { fvar_id: size_id } = args_at(args, 1).view() {
                    if let Some(n) = nat_lit(m, size_id)? {
                        if n.is_zero() {
                            let name = self.perform_extraction(m, decl)?;
                            return Ok((
                                Self::replace_with_const(m, decl.clone(), name)?,
                                k.clone(),
                            ));
                        }
                        // A non-empty initializer is not extracted on its own.
                        return Ok((decl.clone(), k.clone()));
                    }
                }
            }
        }
        // `visitLetDefault`.
        if let Some((d, k2)) = self.search_array_literal(m, decl, k)? {
            let name = self.perform_extraction(m, &d)?;
            return Ok((Self::replace_with_const(m, d, name)?, k2));
        }
        if self.should_extract_let_value(m, true, decl.value())? {
            let name = self.perform_extraction(m, decl)?;
            return Ok((Self::replace_with_const(m, decl.clone(), name)?, k.clone()));
        }
        Ok((decl.clone(), k.clone()))
    }

    /// `visitCode`: a `let` is decided before its continuation is visited.
    fn visit_code(&mut self, m: &mut CompilerM<'_>, code: &Code) -> Res<Code> {
        enum Pending {
            Let(Code, LetDecl),
            Fun(Code, lean_types::lean::compiler::lcnf::basic::FunDecl),
        }
        let mut pending = Vec::new();
        let mut c = code.clone();
        let mut k = loop {
            match c.view() {
                CodeView::Let { decl, k } => {
                    let (d, k2) = self.visit_let(m, decl, k)?;
                    pending.push(Pending::Let(c.clone(), d));
                    c = k2;
                }
                CodeView::Fun { decl, k } | CodeView::Jp { decl, k } => {
                    let value = self.visit_code(m, decl.value())?;
                    let (ty, params) = (decl.r#type().clone(), decl.params().clone());
                    let d = crate::compiler::lcnf::compiler_m_ports::entries::update_fun_decl_imp(
                        m,
                        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                        decl.clone(),
                        ty,
                        params,
                        value,
                    )?;
                    pending.push(Pending::Fun(c.clone(), d));
                    let k = k.clone();
                    c = k;
                }
                CodeView::Cases { cases } => {
                    let alts = map_mono_m(cases.alts(), |alt| {
                        Ok(alt_update_code(alt, self.visit_code(m, alt_code(alt))?))
                    })?;
                    break code_update_alts(&c, alts);
                }
                CodeView::Jmp { .. } | CodeView::Return { .. } | CodeView::Unreach { .. } => {
                    break c.clone();
                }
                _ => unreachable!("ExtractClosed: impure code"),
            }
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

/// The `i`th argument of an application whose length was checked.
fn args_at(args: &LArray<Arg>, i: usize) -> &Arg {
    args.get(i).expect("an argument within the checked length")
}

/// Whether `n` is the name `parts` (`` `Array.push `` is `["Array", "push"]`).
fn is_const_name(n: &Name, parts: &[&str]) -> bool {
    use lean_types::init::prelude::NameView;
    let mut n = n;
    for part in parts.iter().rev() {
        match n.view() {
            NameView::Str { pre, str } if str.as_str() == *part => n = pre,
            _ => return false,
        }
    }
    matches!(n.view(), NameView::Anonymous)
}

/// `findLetValue?` as a `Nat` literal.
fn nat_lit(m: &mut CompilerM<'_>, f: &FVarId) -> Res<Option<Nat>> {
    let Some(ld) = crate::compiler::lcnf::compiler_m_ports::entries::find_let_decl_q(
        m,
        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
        f,
    )?
    .get()
    .cloned() else {
        return Ok(None);
    };
    if let LetValueView::Lit { value } = ld.value().view() {
        if let LitValueView::Nat { val: n } = value.view() {
            return Ok(Some(n.clone()));
        }
    }
    Ok(None)
}

/// `Lean.Compiler.LCNF.Decl.extractClosed`: the closed terms' declarations, then `decl`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Decl.extractClosed", boxed)]
pub fn decl_extract_closed(
    m: &mut CompilerM<'_>,
    decl: Decl,
    scc_decls: LArray<Decl>,
) -> Res<LArray<Decl>> {
    let mut s = Extract {
        base_name: decl.to_signature().name().clone(),
        scc_decls: &scc_decls,
        decls: Decls::Native(Vec::new()),
        fvar_decision_cache: DecisionCache::Native(FxHashMap::default()),
    };
    let value = match decl.value().view() {
        DeclValueView::Code { code } => DeclValue::code(s.visit_code(m, code)?),
        DeclValueView::Extern { .. } => decl.value().clone(),
    };
    let mut decl = decl.clone().with_value(value);
    let mut decls = match std::mem::replace(&mut s.decls, Decls::Native(Vec::new())) {
        Decls::Native(v) => v,
        Decls::Lean(a) => a.iter().cloned().collect(),
    };
    if !decls.is_empty() {
        decl = crate::compiler::lcnf::elim_dead::decl_elim_dead_vars(m, Purity::Pure, decl)?;
    }
    decls.push(decl);
    Ok(LArray::from_vec(decls))
}

/// `extractClosed.run` (`extractClosed._lam_0`): with the `extractClosed` option, `decls.foldlM
/// (init := #[]) fun newDecls decl => return newDecls ++ (← decl.extractClosed decls)`, else
/// `decls`. Its first argument is the fold's initial capacity (`0`), which the compiled closure
/// fixes.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.extractClosed._lam_0",
    via = "Lean.Compiler.LCNF.CompilerM",
    boxed
)]
pub fn extract_closed_lam_0(
    m: &mut CompilerM<'_>,
    capacity: &lean_obj::Obj,
    decls: lean_obj::Obj,
) -> Res<lean_obj::Obj> {
    use lean_obj::Value;
    use lean_types::lean::compiler::lcnf::config_options::ConfigOptionsApi;
    if !crate::compiler::lcnf::compiler_m_ports::entries::get_config(m)?.extract_closed() {
        return Ok(decls);
    }
    let capacity = Nat::cast_ref(capacity).to_u64().map_or(0, |n| n as usize);
    let scc = LArray::<Decl>::from_obj(decls);
    let mut out: Vec<Decl> = Vec::with_capacity(capacity);
    for d in scc.iter() {
        let more = decl_extract_closed(m, d.clone(), scc.clone())?;
        out.extend(more.iter().cloned());
    }
    Ok(LArray::from_vec(out).into_obj())
}

lean_obj::import! {
    /// `extractClosed._lam_0` as a closure over its exported entry, its capacity argument fixed
    /// (`extractClosed.run`).
    pub pap fn extract_closed_run_closure(capacity: Nat) -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_extractClosed___lam__0___boxed" / 7;
}

/// `extractClosed : Pass`: in the mono phase.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.extractClosed",
    module = "Lean.Compiler.LCNF.ExtractClosed"
)]
pub fn extract_closed() -> lean_types::lean::compiler::lcnf::pass_manager::Pass {
    use lean_types::lean::compiler::lcnf::compiler_m::Phase;
    use lean_types::lean::compiler::lcnf::pass_manager::{Pass, PassApi};
    Pass::mk(
        Nat::small(0),
        Phase::Mono,
        Phase::Mono,
        false,
        Name::str(Name::anonymous(), LString::new("extractClosed")),
        lean_obj::Value::into_obj(extract_closed_run_closure(Nat::small(0))),
    )
}
