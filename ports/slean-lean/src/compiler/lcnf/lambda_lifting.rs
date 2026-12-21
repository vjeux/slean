//! Port of `Lean.Compiler.LCNF.LambdaLifting` (`src/Lean/Compiler/LCNF/LambdaLifting.lean`): local
//! function declarations become auxiliary declarations applied to their closures. `LiftM`'s
//! scope (`ScopeT`, a reader of the variables in scope) is a Rust set restored after each scope;
//! the new declarations and the name counter are Rust state.

use crate::compiler::lcnf::basic::{
    FKey, alt_update_code, code_size, code_update_alts, code_update_fun, code_update_let,
    map_mono_m,
};

use crate::compiler::lcnf::internalize::Internalize;
use lean_obj::{LArray, Nat};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::basic::{
    AltView, Arg, ArgView, Code, CodeView, Decl, DeclValue, DeclValueView, FunDecl, LetDecl,
    LetValue, LetValueView, Param, Purity, Signature,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::level::Level;
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use rustc_hash::FxHashSet;
use slean_rt::containers::hash_map::HashMapExt;
use slean_rt::containers::key::Key;

type Res<T> = Result<T, Exception>;

const PURE: u8 = Purity::Pure as u8;

/// `LambdaLifting.Context` and `State`, with `ScopeT`'s scope.
struct Lift<'d> {
    lift_inst_param_only: bool,
    suffix: Name,
    main_decl: &'d Decl,
    inherit_inline_attrs: bool,
    min_size: Nat,
    allow_eta_contraction: bool,
    decls: Vec<Decl>,
    next_idx: u64,
    scope: FxHashSet<FKey>,
}

impl Lift<'_> {
    /// `withScope`: `x` with `fvars` added to the scope, restored afterwards.
    fn with_scope<R>(
        &mut self,
        fvars: impl IntoIterator<Item = FKey>,
        x: impl FnOnce(&mut Self) -> R,
    ) -> R {
        let added: Vec<FKey> = fvars
            .into_iter()
            .filter(|f| self.scope.insert(f.clone()))
            .collect();
        let r = x(self);
        for f in added {
            self.scope.remove(&f);
        }
        r
    }

    fn with_params<R>(&mut self, ps: &LArray<Param>, x: impl FnOnce(&mut Self) -> R) -> R {
        let fvars: Vec<FKey> = ps.iter().map(|p| FKey(p.fvar_id().clone())).collect();
        self.with_scope(fvars, x)
    }

    fn with_fvar<R>(
        &mut self,
        f: &lean_types::lean::expr::FVarId,
        x: impl FnOnce(&mut Self) -> R,
    ) -> R {
        self.with_scope([FKey(f.clone())], x)
    }

    /// `hasInstParam`.
    fn has_inst_param(m: &mut CompilerM<'_>, decl: &FunDecl) -> Res<bool> {
        for p in decl.params().iter() {
            if crate::compiler::lcnf::types::entries::is_arrow_class_q(
                m.inner_mut(),
                p.r#type().clone(),
            )?
            .get()
            .is_some()
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// `shouldLift`.
    fn should_lift(&self, m: &mut CompilerM<'_>, decl: &FunDecl) -> Res<bool> {
        if code_size(Purity::Pure, decl.value()) < self.min_size {
            Ok(false)
        } else if self.lift_inst_param_only {
            Self::has_inst_param(m, decl)
        } else {
            Ok(true)
        }
    }

    /// `mkAuxDeclName`: the next free `mainDecl.name ++ suffix_<idx>`.
    fn mk_aux_decl_name(&mut self, m: &mut CompilerM<'_>) -> Res<Name> {
        loop {
            let idx = self.next_idx;
            self.next_idx += 1;
            let suffix = slean_init::core_data::init::meta::defs::name_append_index_after(
                self.suffix.clone(),
                Nat::from_u64(idx),
            );
            let name_new = slean_init::core_data::init::prelude::name_append(
                self.main_decl.to_signature().name().clone(),
                suffix,
            );
            if crate::compiler::lcnf::phase_ext::get_decl_q(m, name_new.clone())?
                .get()
                .is_none()
            {
                return Ok(name_new);
            }
        }
    }

    /// `replaceFunDecl`: a `let` reusing `decl`'s variable, so no substitution is needed.
    fn replace_fun_decl(m: &mut CompilerM<'_>, decl: &FunDecl, value: LetValue) -> Res<LetDecl> {
        let decl_new = LetDecl::mk(
            decl.fvar_id().clone(),
            decl.binder_name().clone(),
            decl.r#type().clone(),
            value,
        );
        let d2 = decl_new.clone();
        crate::compiler::lcnf::lctx_store::add_let_decl(m, Purity::Pure, d2);
        crate::compiler::lcnf::compiler_m_ports::entries::erase_fun_decl(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
            decl,
            true,
        )?;
        Ok(decl_new)
    }

    /// `mkAuxDecl`.
    fn mk_aux_decl(
        &mut self,
        m: &mut CompilerM<'_>,
        closure: &[Param],
        decl: &FunDecl,
    ) -> Res<LetDecl> {
        let name_new = self.mk_aux_decl_name(m)?;
        let inline_attr = if self.inherit_inline_attrs {
            self.main_decl.inline_attr_q().clone()
        } else {
            lean_types::Option::none()
        };
        let safe = self.main_decl.to_signature().safe();
        // `go nameNew safe inlineAttr? |>.run' {}`: the internalizer's state is dropped before the
        // type is inferred (which does not read it).
        let (params, code) = {
            let mut i = Internalize {
                m: &mut *m,
                pu: Purity::Pure,
                subst: HashMapExt::empty(),
                unique_idents: false,
                renumber: None,
            };
            let mut params: Vec<Param> = closure.iter().map(|p| i.internalize_param(p)).collect();
            params.extend(decl.params().iter().map(|p| i.internalize_param(p)));
            let code = i.internalize_code(decl.value())?;
            (LArray::from_vec(params), code)
        };
        let aux_decl = {
            let ty = crate::compiler::lcnf::infer_type::entries::code_infer_type(
                m,
                lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                code.clone(),
            )?;
            let ty = crate::compiler::lcnf::reduce_arity::mk_forall_params(m, &params, ty)?;
            let sig = Signature::mk(name_new, List::nil(), ty, params, safe);
            crate::compiler::lcnf::level::entries::decl_set_level_params(Decl::mk(
                sig,
                DeclValue::code(code),
                false,
                inline_attr,
            ))
        };
        // `auxDecl.levelParams.map mkLevelParam`.
        let level_params: Vec<Level> = aux_decl
            .to_signature()
            .level_params()
            .iter()
            .map(|n| Level::param(n.clone()))
            .collect();
        let us: List<Level> = level_params
            .into_iter()
            .rev()
            .fold(List::nil(), |t, h| List::cons(h, t));
        let aux_decl_name = match crate::compiler::lcnf::aux_decl_cache::cache_aux_decl(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
            &aux_decl,
        )? {
            crate::compiler::lcnf::aux_decl_cache::CacheAuxDeclResult::New => {
                crate::compiler::lcnf::phase_ext::decl_save(
                    m,
                    lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                    aux_decl.clone(),
                )?;
                let name = aux_decl.to_signature().name().clone();
                self.decls.push(aux_decl);
                // `modify fun { decls, .. } => { decls := decls.push auxDecl }` rebuilds the state
                // with `nextIdx` at its default: the next name search starts from 0 again.
                self.next_idx = 0;
                name
            }
            crate::compiler::lcnf::aux_decl_cache::CacheAuxDeclResult::AlreadyCached(decl_name) => {
                crate::compiler::lcnf::compiler_m_ports::entries::erase_decl(
                    m,
                    lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                    aux_decl,
                )?;
                decl_name
            }
        };
        let args: Vec<Arg> = closure
            .iter()
            .map(|p| Arg::fvar(p.fvar_id().clone()))
            .collect();
        let value = LetValue::r#const(aux_decl_name, us, LArray::from_vec(args));
        Self::replace_fun_decl(m, decl, value)
    }

    /// `etaContractibleDecl?`: `fun xs => f xs` for a declaration `f`, as `f` itself.
    fn eta_contractible_decl(&self, m: &mut CompilerM<'_>, decl: &FunDecl) -> Res<Option<LetDecl>> {
        if !self.allow_eta_contraction {
            return Ok(None);
        }
        let CodeView::Let { decl: let_decl, k } = decl.value().view() else {
            return Ok(None);
        };
        let LetValueView::Const {
            decl_name,
            us,
            args,
        } = let_decl.value().view()
        else {
            return Ok(None);
        };
        let CodeView::Return { fvar_id: ret_var } = k.view() else {
            return Ok(None);
        };
        if !let_decl.fvar_id().key_eq(ret_var) {
            return Ok(None);
        }
        if args.len() != decl.params().len() {
            return Ok(None);
        }
        if crate::compiler::lcnf::phase_ext::get_decl_q(m, decl_name.clone())?
            .get()
            .is_none()
        {
            return Ok(None);
        }
        for (arg, param) in args.iter().zip(decl.params().iter()) {
            let ArgView::Fvar { fvar_id: arg_var } = arg.view() else {
                return Ok(None);
            };
            if !arg_var.key_eq(param.fvar_id()) {
                return Ok(None);
            }
        }
        let empty = crate::compiler::closed!(LArray<Arg>, LArray::new());
        let value = LetValue::r#const(decl_name.clone(), us.clone(), empty);
        Ok(Some(Self::replace_fun_decl(m, decl, value)?))
    }

    /// `visitFunDecl`.
    fn visit_fun_decl(&mut self, m: &mut CompilerM<'_>, decl: &FunDecl) -> Res<FunDecl> {
        let value = self.with_params(decl.params(), |s| s.visit_code(m, decl.value()))?;
        let ty = decl.r#type().clone();
        crate::compiler::lcnf::compiler_m_ports::entries::fun_decl_update_prime(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
            decl.clone(),
            ty,
            value,
        )
    }

    /// `visitCode`.
    fn visit_code(&mut self, m: &mut CompilerM<'_>, code: &Code) -> Res<Code> {
        match code.view() {
            CodeView::Let { decl, k } => {
                let k2 = self.with_fvar(decl.fvar_id(), |s| s.visit_code(m, k))?;
                Ok(code_update_let(code, decl.clone(), k2))
            }
            CodeView::Fun { decl, k } => {
                let decl = self.visit_fun_decl(m, decl)?;
                if self.should_lift(m, &decl)? {
                    let decl_new = match self.eta_contractible_decl(m, &decl)? {
                        Some(d) => d,
                        None => {
                            let scope = &self.scope;
                            let in_scope = |f: &lean_types::lean::expr::FVarId| {
                                scope.contains(&FKey(f.clone()))
                            };
                            let (params, _) = crate::compiler::lcnf::closure::run(
                                m,
                                &in_scope,
                                &|_| true,
                                |c, m| c.collect_fun_decl(m, &decl),
                            )?;
                            self.mk_aux_decl(m, &params, &decl)?
                        }
                    };
                    let k2 = self.with_fvar(decl_new.fvar_id(), |s| s.visit_code(m, k))?;
                    Ok(Code::r#let(decl_new, k2))
                } else {
                    let k2 = self.with_fvar(decl.fvar_id(), |s| s.visit_code(m, k))?;
                    Ok(code_update_fun(code, decl, k2))
                }
            }
            CodeView::Jp { decl, k } => {
                let decl = self.visit_fun_decl(m, decl)?;
                let k2 = self.with_fvar(decl.fvar_id(), |s| s.visit_code(m, k))?;
                Ok(code_update_fun(code, decl, k2))
            }
            CodeView::Cases { cases } => {
                let alts = map_mono_m(cases.alts(), |alt| match alt.view() {
                    AltView::Default { code: k } => {
                        Ok(alt_update_code(alt, self.visit_code(m, k)?))
                    }
                    AltView::Alt {
                        params, code: k, ..
                    } => {
                        self.with_params(params, |s| Ok(alt_update_code(alt, s.visit_code(m, k)?)))
                    }
                    _ => unreachable!("LambdaLifting: an impure alternative"),
                })?;
                Ok(code_update_alts(code, alts))
            }
            CodeView::Unreach { .. } | CodeView::Jmp { .. } | CodeView::Return { .. } => {
                Ok(code.clone())
            }
            _ => unreachable!("LambdaLifting: impure code"),
        }
    }
}

/// `Lean.Compiler.LCNF.Decl.lambdaLifting`: the auxiliary declarations, then `decl` lifted.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Decl.lambdaLifting", boxed)]
pub fn decl_lambda_lifting(
    m: &mut CompilerM<'_>,
    decl: Decl,
    lift_inst_param_only: bool,
    allow_eta_contraction: bool,
    suffix: Name,
    inherit_inline_attrs: bool,
    min_size: Nat,
) -> Res<LArray<Decl>> {
    let mut s = Lift {
        lift_inst_param_only,
        suffix,
        main_decl: &decl,
        inherit_inline_attrs,
        min_size,
        allow_eta_contraction,
        decls: Vec::new(),
        next_idx: 0,
        scope: FxHashSet::default(),
    };
    let value = s.with_params(decl.to_signature().params(), |s| {
        match decl.value().view() {
            DeclValueView::Code { code } => Ok(DeclValue::code(s.visit_code(m, code)?)),
            DeclValueView::Extern { .. } => Ok(decl.value().clone()),
        }
    })?;
    let mut decls = std::mem::take(&mut s.decls);
    decls.push(decl.clone().with_value(value));
    Ok(LArray::from_vec(decls))
}

/// The fold of `lambdaLifting.run` and `eagerLambdaLifting.run`: `decls.foldlM (init := #[])
/// fun decls decl => …`, each declaration's result appended (`capacity`: the fold's initial
/// capacity, which the compiled closures fix).
fn lift_each(
    m: &mut CompilerM<'_>,
    capacity: &lean_obj::Obj,
    decls: &LArray<Decl>,
    mut each: impl FnMut(&mut CompilerM<'_>, &Decl) -> Res<LArray<Decl>>,
) -> Res<lean_obj::Obj> {
    use lean_obj::Value;
    let capacity = Nat::cast_ref(capacity).to_u64().map_or(0, |n| n as usize);
    let mut out: Vec<Decl> = Vec::with_capacity(capacity);
    for d in decls.iter() {
        out.extend(each(m, d)?.iter().cloned());
    }
    Ok(LArray::from_vec(out).into_obj())
}

/// `lambdaLifting.run` (`lambdaLifting._lam_0`): `decls.foldlM (init := #[]) fun decls decl =>
/// return decls ++ (← decl.lambdaLifting false true (suffix := `_lam))`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.lambdaLifting._lam_0",
    via = "Lean.Compiler.LCNF.CompilerM",
    boxed
)]
pub fn lambda_lifting_lam_0(
    m: &mut CompilerM<'_>,
    capacity: &lean_obj::Obj,
    decls: &lean_obj::Obj,
) -> Res<lean_obj::Obj> {
    use lean_obj::Value;
    let suffix = Name::str(Name::anonymous(), lean_obj::LString::new("_lam"));
    lift_each(m, capacity, LArray::<Decl>::cast_ref(decls), |m, d| {
        decl_lambda_lifting(
            m,
            d.clone(),
            false,
            true,
            suffix.clone(),
            false,
            Nat::small(0),
        )
    })
}

/// `eagerLambdaLifting.run` (`eagerLambdaLifting._lam_0`): an inlineable or instance-reducible
/// declaration kept as it is, the others' local functions taking local instances lifted
/// (`liftInstParamOnly := true`, `allowEtaContraction := false`, suffix `_elam`).
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.eagerLambdaLifting._lam_0",
    via = "Lean.Compiler.LCNF.CompilerM",
    boxed
)]
pub fn eager_lambda_lifting_lam_0(
    m: &mut CompilerM<'_>,
    capacity: &lean_obj::Obj,
    decls: &lean_obj::Obj,
) -> Res<lean_obj::Obj> {
    use lean_obj::Value;
    let suffix = Name::str(Name::anonymous(), lean_obj::LString::new("_elam"));
    lift_each(m, capacity, LArray::<Decl>::cast_ref(decls), |m, d| {
        // `isInstanceReducible` in CompilerM: `isInstanceReducibleCore (← getEnv) decl.name`.
        let env = crate::core::rt::core_m::CoreOps::env(m.inner());
        let keep = crate::compiler::lcnf::basic_ports::entries::decl_inlineable(
            lean_types::lean::compiler::lcnf::basic::Purity::Pure,
            d,
        ) || crate::env::reducibility_attrs::is_instance_reducible_core(
            env,
            d.to_signature().name().clone(),
        );
        if keep {
            Ok(LArray::from_vec(vec![d.clone()]))
        } else {
            decl_lambda_lifting(
                m,
                d.clone(),
                true,
                false,
                suffix.clone(),
                false,
                Nat::small(0),
            )
        }
    })
}

lean_obj::import! {
    /// `lambdaLifting._lam_0` as a closure over its exported entry, its capacity argument fixed.
    pub pap fn lambda_lifting_run_closure(capacity: Nat) -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_lambdaLifting___lam__0___boxed" / 7;
    /// `eagerLambdaLifting._lam_0` as a closure over its exported entry, its capacity argument
    /// fixed.
    pub pap fn eager_lambda_lifting_run_closure(capacity: Nat) -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_eagerLambdaLifting___lam__0___boxed" / 7;
}

/// `lambdaLifting : Pass`: from and to the mono phase.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.lambdaLifting",
    module = "Lean.Compiler.LCNF.LambdaLifting"
)]
pub fn lambda_lifting() -> lean_types::lean::compiler::lcnf::pass_manager::Pass {
    use lean_types::lean::compiler::lcnf::compiler_m::Phase;
    use lean_types::lean::compiler::lcnf::pass_manager::{Pass, PassApi};
    Pass::mk(
        Nat::small(0),
        Phase::Mono,
        Phase::Mono,
        false,
        Name::str(Name::anonymous(), lean_obj::LString::new("lambdaLifting")),
        lean_obj::Value::into_obj(lambda_lifting_run_closure(Nat::small(0))),
    )
}

/// `eagerLambdaLifting : Pass`: from and to the base phase.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.eagerLambdaLifting",
    module = "Lean.Compiler.LCNF.LambdaLifting"
)]
pub fn eager_lambda_lifting() -> lean_types::lean::compiler::lcnf::pass_manager::Pass {
    use lean_types::lean::compiler::lcnf::compiler_m::Phase;
    use lean_types::lean::compiler::lcnf::pass_manager::{Pass, PassApi};
    Pass::mk(
        Nat::small(0),
        Phase::Base,
        Phase::Base,
        false,
        Name::str(
            Name::anonymous(),
            lean_obj::LString::new("eagerLambdaLifting"),
        ),
        lean_obj::Value::into_obj(eager_lambda_lifting_run_closure(Nat::small(0))),
    )
}

/// The `LiftM` definitions at their compiled signatures (spec 016's `LambdaLiftM`): the
/// handle's context, state and scope read into a [`Lift`], the step run, the state written back
/// (the scope is restored by every step).
pub mod entries {
    use super::*;
    use lean_types::lean::compiler::lcnf::lambda_lifting::{ContextApi, State, StateApi};
    use lean_types::monad::LambdaLiftM;
    use slean_rt::containers::tree_set::TreeSetExt;

    fn with_lift<T>(
        m: &mut LambdaLiftM<'_>,
        f: impl FnOnce(&mut Lift<'_>, &mut CompilerM<'_>) -> Res<T>,
    ) -> Res<T> {
        let c = m.ctx().clone();
        let main_decl = c.main_decl().clone();
        let st = m.get_state();
        let scope: FxHashSet<FKey> =
            m.inner_mut()
                .get_state()
                .foldl(FxHashSet::default(), |mut s, f| {
                    s.insert(FKey(f.clone()));
                    s
                });
        let mut s = Lift {
            lift_inst_param_only: c.lift_inst_param_only(),
            suffix: c.suffix().clone(),
            main_decl: &main_decl,
            inherit_inline_attrs: c.inherit_inline_attrs(),
            min_size: c.min_size().clone(),
            allow_eta_contraction: c.allow_eta_contraction(),
            decls: st.decls().iter().cloned().collect(),
            next_idx: st.next_idx().to_u64().unwrap_or(u64::MAX),
            scope,
        };
        let r = f(&mut s, m.inner_mut().inner_mut());
        m.state().set(State::mk(
            LArray::from_vec(std::mem::take(&mut s.decls)),
            Nat::from_u64(s.next_idx),
        ));
        r
    }

    /// `LambdaLifting.hasInstParam decl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.LambdaLifting.hasInstParam", boxed)]
    pub fn has_inst_param(m: &mut CompilerM<'_>, decl: &FunDecl) -> Res<bool> {
        Lift::has_inst_param(m, decl)
    }
    /// `LambdaLifting.shouldLift decl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.LambdaLifting.shouldLift", boxed, red_arg(x0 borrowed, x1 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn should_lift(m: &mut LambdaLiftM<'_>, decl: &FunDecl) -> Res<bool> {
        with_lift(m, |s, m| s.should_lift(m, decl))
    }
    /// `LambdaLifting.mkAuxDeclName`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.LambdaLifting.mkAuxDeclName", boxed, red_arg(x0 borrowed, x1 borrowed, x3 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn mk_aux_decl_name(m: &mut LambdaLiftM<'_>) -> Res<Name> {
        with_lift(m, |s, m| s.mk_aux_decl_name(m))
    }
    /// `LambdaLifting.replaceFunDecl decl value`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.LambdaLifting.replaceFunDecl", boxed, red_arg(x0 borrowed, x1, x6 borrowed, void), red_arg_boxed)]
    pub fn replace_fun_decl(
        m: &mut LambdaLiftM<'_>,
        decl: &FunDecl,
        value: LetValue,
    ) -> Res<LetDecl> {
        Lift::replace_fun_decl(m.inner_mut().inner_mut(), decl, value)
    }
    /// `LambdaLifting.mkAuxDecl closure decl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.LambdaLifting.mkAuxDecl", boxed, red_arg(x0, x1, x2 borrowed, x3 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn mk_aux_decl(
        m: &mut LambdaLiftM<'_>,
        closure: LArray<Param>,
        decl: FunDecl,
    ) -> Res<LetDecl> {
        let closure: Vec<Param> = closure.iter().cloned().collect();
        with_lift(m, |s, m| s.mk_aux_decl(m, &closure, &decl))
    }
    /// `LambdaLifting.etaContractibleDecl? decl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.LambdaLifting.etaContractibleDecl?", boxed)]
    pub fn eta_contractible_decl_q(
        m: &mut LambdaLiftM<'_>,
        decl: FunDecl,
    ) -> Res<lean_types::Option<LetDecl>> {
        with_lift(m, |s, m| {
            Ok(lean_types::Option::from_option(
                s.eta_contractible_decl(m, &decl)?,
            ))
        })
    }
    /// `LambdaLifting.visitFunDecl decl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.LambdaLifting.visitFunDecl", boxed)]
    pub fn visit_fun_decl(m: &mut LambdaLiftM<'_>, decl: FunDecl) -> Res<FunDecl> {
        with_lift(m, |s, m| s.visit_fun_decl(m, &decl))
    }
    /// `LambdaLifting.visitCode code`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.LambdaLifting.visitCode", boxed)]
    pub fn visit_code(m: &mut LambdaLiftM<'_>, code: Code) -> Res<Code> {
        with_lift(m, |s, m| s.visit_code(m, &code))
    }
    /// `LambdaLifting.main decl`: `decl`'s value lifted, its parameters in scope.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.LambdaLifting.main", boxed)]
    pub fn main(m: &mut LambdaLiftM<'_>, decl: Decl) -> Res<Decl> {
        with_lift(m, |s, m| {
            let value = s.with_params(decl.to_signature().params(), |s| {
                match decl.value().view() {
                    DeclValueView::Code { code } => Ok(DeclValue::code(s.visit_code(m, code)?)),
                    DeclValueView::Extern { .. } => Ok(decl.value().clone()),
                }
            })?;
            Ok(decl.clone().with_value(value))
        })
    }
}
