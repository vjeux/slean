//! Port of `Lean.Compiler.LCNF.PullLetDecls` (`src/Lean/Compiler/LCNF/PullLetDecls.lean`, Copyright
//! Lean FRO, Apache 2.0) on lean-obj's safe API: pulling candidate `let`s (instances, and their
//! projections) out of local functions and `cases` alternatives, as `pullInstances` does.

use crate::compiler::lcnf::basic::{
    FKey, alt_update_code, code_update_alts, code_update_cont, code_update_fun, map_mono_m,
};
use crate::compiler::lcnf::casts;
use crate::compiler::lcnf::computing::Early;
use crate::compiler::lcnf::depends_on::{FVarSet, code_decl_depends_on};
use lean_obj::{LArray, LString};
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::basic::{
    Alt, AltView, ArgView, CasesApi as _, Code, CodeDecl, CodeView, Decl, DeclApi as _, DeclValue,
    DeclValueView, FunDecl, FunDeclApi as _, LetDecl, LetDeclApi as _, LetValueView, Param,
    ParamApi as _, Purity, SignatureApi as _,
};
use lean_types::lean::exception::Exception;
use lean_types::monad::CompilerM;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

fn decidable() -> Name {
    Name::str(Name::anonymous(), LString::new("Decidable"))
}

/// `LetDecl.dependsOn s`, or it has its type by a hypothesis of `s` (spec 023 FR126).
fn let_depends_on(d: &LetDecl, s: &FVarSet) -> bool {
    code_decl_depends_on(s, &CodeDecl::r#let(d.clone())) || casts::depend_on(d.fvar_id(), s)
}

/// `PullM`'s context and state.
struct Pull<'f> {
    is_candidate: &'f dyn Fn(&mut CompilerM<'_>, &LetDecl, &FVarSet) -> Res<bool>,
    included: FVarSet,
    to_pull: Vec<LetDecl>,
}

impl Pull<'_> {
    fn with_included<T>(&mut self, included: FVarSet, f: impl FnOnce(&mut Self) -> T) -> T {
        let saved = std::mem::replace(&mut self.included, included);
        let r = f(self);
        self.included = saved;
        r
    }

    /// `withFVar fvarId x`: `fvarId` joins `included` for `x`, then leaves it (an undo trail: Lean's
    /// set is persistent, and a copy of this one per binder made a chain of N `let`s quadratic in
    /// time and memory, every enclosing binder's copy alive at once).
    fn with_fvar<T>(
        &mut self,
        fvar: &lean_types::lean::expr::FVarId,
        f: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let k = FKey(fvar.clone());
        let added = self.included.insert(k.clone());
        let r = f(self);
        if added {
            self.included.remove(&k);
        }
        r
    }

    /// `withParams ps x`: as [`Self::with_fvar`], for each parameter.
    fn with_params<T>(&mut self, ps: &LArray<Param>, f: impl FnOnce(&mut Self) -> T) -> T {
        let added: Vec<FKey> = ps
            .iter()
            .map(|p| FKey(p.fvar_id().clone()))
            .filter(|k| self.included.insert(k.clone()))
            .collect();
        let r = f(self);
        for k in &added {
            self.included.remove(k);
        }
        r
    }

    /// `withNewScope x`.
    fn with_new_scope<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        self.with_included(FVarSet::default(), f)
    }

    /// `withCheckpoint x`.
    fn with_checkpoint(
        &mut self,
        m: &mut CompilerM<'_>,
        x: impl FnOnce(&mut Self, &mut CompilerM<'_>) -> Res<Code>,
    ) -> Res<Code> {
        let saved = self.to_pull.len();
        let c = self.with_new_scope(|s| x(s, m))?;
        let pulled: Vec<LetDecl> = self.to_pull[saved..].to_vec();
        // `go toPullSizeSaved (← read).included`: the pulled declarations depending on the scope's
        // variables are attached here, in order; the rest stay pulled. Each attached one joins
        // `included` for the ones after it, and leaves it after the loop (no copy of the set).
        let mut added: Vec<FKey> = Vec::new();
        let mut attached: Vec<LetDecl> = Vec::new();
        let mut keep: Vec<LetDecl> = Vec::new();
        for d in pulled {
            if let_depends_on(&d, &self.included) {
                let k = FKey(d.fvar_id().clone());
                if self.included.insert(k.clone()) {
                    added.push(k);
                }
                attached.push(d);
            } else {
                keep.push(d);
            }
        }
        for k in &added {
            self.included.remove(k);
        }
        let c = attached.into_iter().rev().fold(c, |c, d| Code::r#let(d, c));
        self.to_pull.truncate(saved);
        self.to_pull.extend(keep);
        Ok(c)
    }

    /// `shouldPull decl`.
    fn should_pull(&mut self, m: &mut CompilerM<'_>, decl: &LetDecl) -> Res<bool> {
        // (spec 023 FR126: nobody knows how far one may go that has its type by a proof without a name)
        if !let_depends_on(decl, &self.included)
            && !casts::are_unknown(decl.fvar_id())
            && (self.is_candidate)(m, decl, &self.included)?
        {
            self.to_pull.push(decl.clone());
            return Ok(true);
        }
        Ok(false)
    }

    /// `pullAlt alt`.
    fn pull_alt(&mut self, m: &mut CompilerM<'_>, alt: &Alt) -> Res<Alt> {
        match alt.view() {
            AltView::Default { code } => {
                let code = code.clone();
                let k = self.with_new_scope(|s| s.pull_decls(m, &code))?;
                Ok(alt_update_code(alt, k))
            }
            AltView::Alt { params, code, .. } => {
                let (params, code) = (params.clone(), code.clone());
                let k =
                    self.with_new_scope(|s| s.with_params(&params, |s| s.pull_decls(m, &code)))?;
                Ok(alt_update_code(alt, k))
            }
            _ => unreachable!("`ctorAlt` in pure code"),
        }
    }

    /// `pullDecls code`.
    fn pull_decls(&mut self, m: &mut CompilerM<'_>, code: &Code) -> Res<Code> {
        match code.view() {
            CodeView::Cases { cases } => {
                // v4.34.1: nothing is pulled out of a `cases` on `Decidable`.
                if *cases.type_name() == decidable() {
                    return Ok(code.clone());
                }
                let alts = cases.alts().clone();
                let code = code.clone();
                self.with_checkpoint(m, move |s, m| {
                    let alts = map_mono_m(&alts, |a| s.pull_alt(m, a))?;
                    Ok(code_update_alts(&code, alts))
                })
            }
            CodeView::Let { decl, k } => {
                if self.should_pull(m, decl)? {
                    let k = k.clone();
                    return self.pull_decls(m, &k);
                }
                let k = k.clone();
                let fv = decl.fvar_id().clone();
                let k2 = self.with_fvar(&fv, |s| s.pull_decls(m, &k))?;
                Ok(code_update_cont(code, k2))
            }
            CodeView::Fun { decl, k } | CodeView::Jp { decl, k } => {
                let (decl, k, code) = (decl.clone(), k.clone(), code.clone());
                self.with_checkpoint(m, move |s, m| {
                    let params = decl.params().clone();
                    let body = decl.value().clone();
                    let value = s.with_params(&params, |s| s.pull_decls(m, &body))?;
                    let decl = fun_decl_update_value(m, &decl, value)?;
                    let fv = decl.fvar_id().clone();
                    let k2 = s.with_fvar(&fv, |s| s.pull_decls(m, &k))?;
                    Ok(code_update_fun(&code, decl, k2))
                })
            }
            _ => Ok(code.clone()),
        }
    }

    /// `attachToPull c`.
    fn attach_to_pull(&self, c: Code) -> Code {
        self.to_pull
            .iter()
            .rev()
            .fold(c, |c, d| Code::r#let(d.clone(), c))
    }
}

/// `FunDecl.updateValue decl value` (pure).
fn fun_decl_update_value(m: &mut CompilerM<'_>, decl: &FunDecl, value: Code) -> Res<FunDecl> {
    crate::compiler::lcnf::compiler_m_ports::entries::fun_decl_update_value(
        m,
        lean_types::lean::compiler::lcnf::basic::Purity::Pure,
        decl.clone(),
        value,
    )
}

/// `Decl.pullLetDecls decl isCandidateFn`.
pub(crate) fn decl_pull_let_decls(
    m: &mut CompilerM<'_>,
    decl: Decl,
    is_candidate: &dyn Fn(&mut CompilerM<'_>, &LetDecl, &FVarSet) -> Res<bool>,
) -> Res<Decl> {
    let mut p = Pull {
        is_candidate,
        included: FVarSet::default(),
        to_pull: Vec::new(),
    };
    let params = decl.to_signature().params().clone();
    let value = decl.value().clone();
    let value = p.with_params(&params, |p| -> Res<DeclValue> {
        // `decl.value.mapCodeM pullDecls`, then `mapCodeM attachToPull`.
        match value.view() {
            DeclValueView::Code { code } => {
                let code = p.pull_decls(m, code)?;
                Ok(DeclValue::code(p.attach_to_pull(code)))
            }
            DeclValueView::Extern { .. } => Ok(value.clone()),
        }
    })?;
    Ok(decl.with_value(value))
}

/// `Decl.pullInstances decl`.
pub fn decl_pull_instances(m: &mut CompilerM<'_>, decl: Decl) -> Res<Decl> {
    let early = Early::of(m, &decl);
    decl_pull_let_decls(m, decl, &|m, let_decl, candidates| {
        let erased_arg = |args: &LArray<lean_types::lean::compiler::lcnf::basic::Arg>| {
            args.iter().any(|a| matches!(a.view(), ArgView::Erased))
        };
        match let_decl.value().view() {
            LetValueView::Const { args, .. } if erased_arg(args) => return Ok(false),
            LetValueView::Fvar { args, .. } if erased_arg(args) => return Ok(false),
            _ => {}
        }
        let class = crate::compiler::lcnf::types::is_class_q(m.inner_mut(), let_decl.r#type());
        if let Some(class) = class {
            // spec 023 FR127. (A decision goes where Lean takes it: up to v4.34.1 out of its branch, whatever computing it does.)
            return Ok(class == decidable() || early.may_be(m, let_decl.value())?);
        }
        if let LetValueView::Proj { r#struct, .. } = let_decl.value().view() {
            return Ok(candidates.contains(&FKey(r#struct.clone())));
        }
        Ok(false)
    })
}

/// `pullInstances : Pass`: `.mkPerDeclaration `pullInstances .base Decl.pullInstances` (a
/// closed term).
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.pullInstances",
    module = "Lean.Compiler.LCNF.PullLetDecls"
)]
pub fn pull_instances() -> lean_types::lean::compiler::lcnf::pass_manager::Pass {
    mod paps {
        lean_obj::import! {
            /// `Decl.pullInstances` (exported), the pass's function.
            pub pap fn decl_pull_instances() -> lean_obj::closure::Closure =
                "l_Lean_Compiler_LCNF_Decl_pullInstances___boxed" / 6;
        }
    }
    crate::compiler::closed!(
        lean_types::lean::compiler::lcnf::pass_manager::Pass,
        crate::compiler::lcnf::pass_manager::pass_entries::mk_per_declaration(
            slean_init::core_data::init::prelude::name_mk_str1(LString::new("pullInstances")),
            lean_types::lean::compiler::lcnf::compiler_m::Phase::Base,
            lean_obj::Value::into_obj(paps::decl_pull_instances()),
            lean_obj::Nat::from_u64(0),
        )
    )
}

/// Port entries of `Lean.Compiler.LCNF.PullLetDecls`.
pub mod entries {
    use super::*;

    /// `Decl.pullInstances`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Decl.pullInstances", boxed)]
    pub fn decl_pull_instances(m: &mut CompilerM<'_>, decl: Decl) -> Res<Decl> {
        super::decl_pull_instances(m, decl)
    }

    fn fcmp(
        a: &lean_types::lean::expr::FVarId,
        b: &lean_types::lean::expr::FVarId,
    ) -> std::cmp::Ordering {
        use lean_types::lean::expr::FVarIdApi;
        slean_rt::containers::name::quick_cmp(a.name(), b.name())
    }

    /// `withCheckpoint.go c toPull i included` run from `keep`: the declarations from `i` on that
    /// depend on `included` (growing as they are added) wrap `c`; the others are kept in order.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.PullLetDecls.0.Lean.Compiler.LCNF.PullLetDecls.withCheckpoint.go",
        boxed
    )]
    pub fn with_checkpoint_go(
        c: Code,
        to_pull: &LArray<LetDecl>,
        i: lean_obj::Nat,
        included: lean_types::lean_std::data::tree_set::basic::TreeSet<
            lean_types::lean::expr::FVarId,
        >,
        keep: LArray<LetDecl>,
    ) -> lean_obj::Obj {
        use slean_rt::containers::tree_set::TreeSetExt;

        let start = i.to_u64().map(|n| n as usize).unwrap_or(usize::MAX);
        let mut included = included;
        let mut keep: Vec<LetDecl> = keep.iter().cloned().collect();
        let mut wrap: Vec<LetDecl> = Vec::new();
        for d in to_pull.iter().skip(start) {
            if crate::compiler::lcnf::depends_on::entries::let_decl_depends_on(
                Purity::Pure,
                d,
                &included,
            ) {
                included = included.insert(fcmp, d.fvar_id().clone());
                wrap.push(d.clone());
            } else {
                keep.push(d.clone());
            }
        }
        let code = wrap.into_iter().rev().fold(c, |k, d| Code::r#let(d, k));
        lean_types::Prod::<Code, LArray<LetDecl>>::new(code, LArray::from_vec(keep)).into_obj()
    }
}
