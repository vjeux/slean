//! Port of `Lean.Compiler.LCNF.StructProjCases` (`src/Lean/Compiler/LCNF/StructProjCases.lean`):
//! turns a projection out of a structure into a `cases` on it that binds every field, shared by
//! the projections of the same value below it.

use crate::compiler::lcnf::basic::{
    FKey, alt_code, alt_update_code, arg_update_fvar, code_update_cases, code_update_fun,
    code_update_jmp, code_update_let, code_update_return, let_value_update_args,
    let_value_update_fvar, map_mono_m,
};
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

type LMap<K, V> = lean_types::lean_std::data::hash_map::basic::HashMap<K, V>;

/// `StructProjCases.State`: `projMap`, for a structure value the variables bound to its fields,
/// and `fvarMap`, the field variable that replaces a projection's variable. The pass runs each
/// declaration from an empty state on the port's own maps (spec 023 FR71, dropped by `M.run`); an
/// exported entry called with Lean's state works on Lean's maps, which go back to its cell.
enum State {
    Native {
        proj_map: FxHashMap<FKey, Vec<FVarId>>,
        fvar_map: FxHashMap<FKey, FVarId>,
    },
    Lean {
        proj_map: LMap<FVarId, LArray<FVarId>>,
        fvar_map: LMap<FVarId, FVarId>,
    },
}

impl Default for State {
    fn default() -> Self {
        State::Native {
            proj_map: FxHashMap::default(),
            fvar_map: FxHashMap::default(),
        }
    }
}

impl State {
    /// `fvarMap[f]?`.
    fn fvar_get(&self, f: &FVarId) -> Option<FVarId> {
        use slean_rt::containers::hash_map::HashMapExt;
        match self {
            State::Native { fvar_map, .. } => fvar_map.get(&FKey(f.clone())).cloned(),
            State::Lean { fvar_map, .. } => fvar_map.get(f).cloned(),
        }
    }

    /// `fvarMap := fvarMap.insert f v`.
    fn fvar_insert(&mut self, f: FVarId, v: FVarId) {
        use slean_rt::containers::hash_map::HashMapExt;
        match self {
            State::Native { fvar_map, .. } => {
                fvar_map.insert(FKey(f), v);
            }
            State::Lean { fvar_map, .. } => {
                let old = std::mem::replace(fvar_map, LMap::empty());
                *fvar_map = old.insert(f, v);
            }
        }
    }

    /// `projMap[base]?`.
    fn proj_get(&self, base: &FVarId) -> Option<Vec<FVarId>> {
        use slean_rt::containers::hash_map::HashMapExt;
        match self {
            State::Native { proj_map, .. } => proj_map.get(&FKey(base.clone())).cloned(),
            State::Lean { proj_map, .. } => proj_map.get(base).map(|a| a.iter().cloned().collect()),
        }
    }

    /// `projMap := projMap.insert base fvars`.
    fn proj_insert(&mut self, base: FVarId, fvars: Vec<FVarId>) {
        use slean_rt::containers::hash_map::HashMapExt;
        match self {
            State::Native { proj_map, .. } => {
                proj_map.insert(FKey(base), fvars);
            }
            State::Lean { proj_map, .. } => {
                let old = std::mem::replace(proj_map, LMap::empty());
                *proj_map = old.insert(base, LArray::from_vec(fvars));
            }
        }
    }

    /// `projMap := projMap.erase base`.
    fn proj_erase(&mut self, base: &FVarId) {
        use slean_rt::containers::hash_map::HashMapExt;
        match self {
            State::Native { proj_map, .. } => {
                proj_map.remove(&FKey(base.clone()));
            }
            State::Lean { proj_map, .. } => {
                let old = std::mem::replace(proj_map, LMap::empty());
                *proj_map = old.erase(base);
            }
        }
    }
}

/// `StructProjCases.remapFVar`.
fn remap_fvar(st: &State, fvar_id: &FVarId) -> FVarId {
    st.fvar_get(fvar_id).unwrap_or_else(|| fvar_id.clone())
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
                crate::compiler::lcnf::compiler_m_ports::entries::erase_let_decl(
                    m,
                    lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                    decl,
                )?;
                let base = remap_fvar(st, base);
                let i = idx.to_u64().map_or(usize::MAX, |i| i as usize);
                if let Some(proj_vars) = st.proj_get(&base) {
                    let v = proj_vars[i].clone();
                    st.fvar_insert(decl.fvar_id().clone(), v);
                    visit_code(m, st, k)
                } else {
                    let Some(ctor_info) =
                        entries::find_struct_ctor_info_q(m.inner_mut(), type_name.clone())?
                            .get()
                            .cloned()
                    else {
                        unreachable!("StructProjCases: expected struct constructor")
                    };
                    let params = entries::mk_field_params_for_ctor_type(
                        m,
                        ctor_info.to_constant_val().r#type().clone(),
                        ctor_info.num_params(),
                        ctor_info.num_fields(),
                    )?;
                    let fvars: Vec<FVarId> = params.iter().map(|p| p.fvar_id().clone()).collect();
                    st.fvar_insert(decl.fvar_id().clone(), fvars[i].clone());
                    st.proj_insert(base.clone(), fvars);
                    let k = visit_code(m, st, k)?;
                    st.proj_erase(&base);
                    let ty = crate::compiler::lcnf::infer_type::entries::code_infer_type(
                        m,
                        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                        k.clone(),
                    )?;
                    let result_type =
                        crate::compiler::lcnf::mono_types::to_mono_type_entry(m.inner_mut(), ty)?;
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
                let decl2 =
                    crate::compiler::lcnf::compiler_m_ports::entries::let_decl_update_value(
                        m,
                        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                        decl.clone(),
                        value,
                    )?;
                let k2 = visit_code(m, st, k)?;
                Ok(code_update_let(code, decl2, k2))
            }
        },
        CodeView::Fun { decl, k } | CodeView::Jp { decl, k } => {
            let value = visit_code(m, st, decl.value())?;
            let decl2 = crate::compiler::lcnf::compiler_m_ports::entries::update_fun_decl_imp(
                m,
                lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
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
                if let Some(proj_vars) = st.proj_get(&discr) {
                    if proj_vars.len() != params.len() {
                        crate::compiler::panic_at(
                            Nat::from_u64(0),
                            "Lean.Compiler.LCNF.StructProjCases.visitCode",
                            "Lean.Compiler.LCNF.StructProjCases",
                            90,
                            8,
                            "assertion violation: projVars.size == params.size\n  ",
                        );
                    }
                    for (param, proj_var) in params.iter().zip(proj_vars) {
                        st.fvar_insert(param.fvar_id().clone(), proj_var);
                        crate::compiler::lcnf::compiler_m_ports::entries::erase_param(
                            m,
                            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                            param,
                        )?;
                    }
                    visit_code(m, st, &k)
                } else {
                    let fvars: Vec<FVarId> = params.iter().map(|p| p.fvar_id().clone()).collect();
                    st.proj_insert(discr.clone(), fvars);
                    let k = visit_code(m, st, &k)?;
                    st.proj_erase(&discr);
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
/// state is this port's own; Lean's cell in the handle is left as given (spec 023 FR71).
#[lean_obj::lean_export("Lean.Compiler.LCNF.StructProjCases.visitDecl", boxed)]
pub fn visit_decl(m: &mut StructProjCasesM<'_>, decl: Decl) -> Res<Decl> {
    visit_decl_from_empty(m.inner_mut(), decl)
}

/// `visitDecl` over an empty `State` (`M.run`).
fn visit_decl_from_empty(m: &mut CompilerM<'_>, decl: Decl) -> Res<Decl> {
    if std::env::var_os("PASS_TIMES").is_some() {
        eprintln!("SPCD");
    }
    let mut st = State::default();
    let value = match decl.value().view() {
        DeclValueView::Code { code } => DeclValue::code(visit_code(m, &mut st, code)?),
        DeclValueView::Extern { .. } => decl.value().clone(),
    };
    Ok(decl.with_value(value))
}

/// `structProjCases`'s per-declaration function, `(StructProjCases.visitDecl · |>.run)`
/// (`structProjCases._lam_0`).
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.structProjCases._lam_0",
    via = "Lean.Compiler.LCNF.CompilerM",
    boxed
)]
pub fn struct_proj_cases_lam_0(m: &mut CompilerM<'_>, decl: lean_obj::Obj) -> Res<lean_obj::Obj> {
    Ok(visit_decl_from_empty(m, Decl::from_obj(decl))?.into_obj())
}

lean_obj::import! {
    /// `structProjCases._lam_0` as a closure over its exported entry.
    pub pap fn struct_proj_cases_run_closure() -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_structProjCases___lam__0___boxed" / 6;
}

/// `structProjCases : Pass := .mkPerDeclaration `structProjCases .mono (StructProjCases.visitDecl
/// · |>.run)`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.structProjCases",
    module = "Lean.Compiler.LCNF.StructProjCases"
)]
pub fn struct_proj_cases() -> lean_types::lean::compiler::lcnf::pass_manager::Pass {
    use lean_types::init::prelude::Name;
    crate::compiler::lcnf::pass_manager::pass_entries::mk_per_declaration(
        Name::str(Name::anonymous(), lean_obj::LString::new("structProjCases")),
        lean_types::lean::compiler::lcnf::compiler_m::Phase::from_repr(
            lean_types::lean::compiler::lcnf::compiler_m::Phase::Mono as u8,
        ),
        lean_obj::Value::into_obj(struct_proj_cases_run_closure()),
        lean_obj::Nat::small(0),
    )
}

/// Port entries of StructProjCases' functions. Those over `StructProjCasesM` work on Lean's
/// state through [`State::Lean`]; the visitors that update it write its maps back to the
/// handle's cell, also after an error. The others work on Lean's values.
pub mod entries {
    use super::*;
    use lean_types::init::prelude::Name;
    use lean_types::lean::compiler::lcnf::basic::Param;
    use lean_types::lean::declaration::{ConstantInfoView, ConstructorVal};
    use lean_types::lean::expr::Expr;
    use lean_types::monad::CoreM;
    use slean_rt::containers::hash_map::HashMapExt;

    /// Lean's state, read: the visitors that only look up.
    fn peek(m: &StructProjCasesM<'_>) -> State {
        m.with_state(|s| State::Lean {
            proj_map: s.proj_map().clone(),
            fvar_map: s.fvar_map().clone(),
        })
    }

    /// Lean's state, taken out of the cell (so the maps' updates are in place).
    fn take(m: &mut StructProjCasesM<'_>) -> State {
        let mut out = None;
        m.state().update(|s| {
            out = Some((s.proj_map().clone(), s.fvar_map().clone()));
            s.with_proj_map(LMap::empty()).with_fvar_map(LMap::empty())
        });
        let (proj_map, fvar_map) = out.expect("StructProjCases: the state");
        State::Lean { proj_map, fvar_map }
    }

    /// The maps back in the cell.
    fn put(m: &mut StructProjCasesM<'_>, st: State) {
        if let State::Lean { proj_map, fvar_map } = st {
            m.state()
                .update(|s| s.with_proj_map(proj_map).with_fvar_map(fvar_map));
        }
    }

    /// `StructProjCases.remapFVar fvarId`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.StructProjCases.remapFVar", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
    pub fn remap_fvar_entry(m: &mut StructProjCasesM<'_>, fvar_id: FVarId) -> Res<FVarId> {
        Ok(remap_fvar(&peek(m), &fvar_id))
    }

    /// `StructProjCases.visitArg arg`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.StructProjCases.visitArg", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
    pub fn visit_arg_entry(m: &mut StructProjCasesM<'_>, arg: Arg) -> Res<Arg> {
        Ok(visit_arg(&peek(m), &arg))
    }

    /// `StructProjCases.visitLetValue v`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.StructProjCases.visitLetValue", boxed)]
    pub fn visit_let_value_entry(m: &mut StructProjCasesM<'_>, v: LetValue) -> Res<LetValue> {
        Ok(visit_let_value(&peek(m), &v))
    }

    /// `StructProjCases.visitAlt alt`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.StructProjCases.visitAlt", boxed)]
    pub fn visit_alt_entry(m: &mut StructProjCasesM<'_>, alt: Alt) -> Res<Alt> {
        let mut st = take(m);
        let r = visit_alt(m.inner_mut(), &mut st, &alt);
        put(m, st);
        r
    }

    /// `StructProjCases.visitDecl decl` from Lean's state is `visit_decl`; `visitCode code`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.StructProjCases.visitCode", boxed)]
    pub fn visit_code_entry(m: &mut StructProjCasesM<'_>, code: Code) -> Res<Code> {
        let mut st = take(m);
        let r = visit_code(m.inner_mut(), &mut st, &code);
        put(m, st);
        r
    }

    /// `StructProjCases.M.run x`: `x |>.run' {}`, the Lean action from an empty state.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.StructProjCases.M.run", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
    pub fn m_run(m: &mut CompilerM<'_>, x: lean_obj::Obj) -> Res<lean_obj::Obj> {
        use lean_obj::Value as _;
        use lean_obj::monad::MonadHandle as _;
        use lean_types::lean::compiler::lcnf::struct_proj_cases::State as LState;
        let st = LState::mk(LMap::empty(), LMap::empty());
        let (r, _) = lean_obj::monad::StateLayer::run(st, m.reborrow(), |l| {
            lean_obj::closure::Closure::cast_ref(&x)
                .call(l, Vec::new())
                .map_err(Exception::from_obj)
        });
        r
    }

    /// `StructProjCases.findStructCtorInfo? typeName`: the constructor of an inductive type with
    /// exactly one (`getConstInfo`'s unknown-constant error otherwise).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.StructProjCases.findStructCtorInfo?", boxed)]
    pub fn find_struct_ctor_info_q(
        m: &mut CoreM<'_>,
        type_name: Name,
    ) -> Res<lean_types::Option<ConstructorVal>> {
        use crate::core::rt::core_m::CoreOps;
        let env = m.env().clone();
        let found = crate::env::environment::find_q(env.clone(), type_name.clone(), false);
        let info = match found.get() {
            Some(info) => info.clone(),
            // `getConstInfo`'s unknown-constant error
            None => crate::core::rt::monad_env::get_const_info(m, type_name.clone())?,
        };
        let ConstantInfoView::InductInfo { val } = info.view() else {
            return Ok(lean_types::Option::none());
        };
        let ctors: Vec<Name> = val.ctors().iter().cloned().collect();
        let [ctor_name] = ctors.as_slice() else {
            return Ok(lean_types::Option::none());
        };
        let ctor = crate::env::environment::find_q(env, ctor_name.clone(), false);
        Ok(match ctor.get().map(|c| c.view()) {
            Some(ConstantInfoView::CtorInfo { val }) => lean_types::Option::some(val.clone()),
            _ => lean_types::Option::none(),
        })
    }

    /// `StructProjCases.mkFieldParamsForCtorType ctorType numParams numFields`: the constructor's
    /// field parameters, from its LCNF type (`Meta.MetaM.run'` from Lean's default context and
    /// state) made mono.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.StructProjCases.mkFieldParamsForCtorType", boxed)]
    pub fn mk_field_params_for_ctor_type(
        m: &mut CompilerM<'_>,
        ctor_type: Expr,
        num_params: &Nat,
        num_fields: &Nat,
    ) -> Res<LArray<Param>> {
        use lean_obj::monad::MonadHandle as _;
        use lean_types::lean::expr::ExprView;
        let ctx = crate::lean_globals::lean::meta::basic::INST_INHABITED_CONTEXT_DEFAULT
            .get()
            .clone();
        let st = crate::lean_globals::lean::meta::basic::INST_INHABITED_STATE_DEFAULT
            .get()
            .clone();
        let __t = std::time::Instant::now();
        let core = m.inner_mut();
        let (r, _) = lean_obj::monad::Layer::run(&ctx, st, core.reborrow(), |m2| {
            let mut m3 = m2.reborrow();
            crate::compiler::lcnf::types::meta_entries::to_lcnf_type(&mut m3, ctor_type.clone())
        });
        let mut ty = crate::compiler::lcnf::mono_types::to_mono_type_entry(m.inner_mut(), r?)?;
        if std::env::var_os("PASS_TIMES").is_some() {
            use lean_types::lean::expr::ExprApi as _;
            eprintln!("SPCT\t{:x}\t{}", ctor_type.data(), __t.elapsed().as_nanos());
        }
        let count = |n: &Nat| n.to_u64().map_or(usize::MAX, |n| n as usize);
        for _ in 0..count(num_params) {
            let ExprView::ForallE { body, .. } = ty.view() else {
                unreachable!("mkFieldParamsForCtorType: a parameter binder");
            };
            ty = body.clone();
        }
        let mut fields = Vec::new();
        for _ in 0..count(num_fields) {
            let ExprView::ForallE {
                binder_name,
                binder_type,
                body,
                ..
            } = ty.view()
            else {
                unreachable!("mkFieldParamsForCtorType: a field binder");
            };
            let (name, field_ty, body) = (binder_name.clone(), binder_type.clone(), body.clone());
            fields.push(crate::compiler::lcnf::compiler_m_ports::mk_param(
                m,
                Purity::Pure,
                name,
                field_ty,
                false,
            ));
            ty = body;
        }
        Ok(LArray::from_vec(fields))
    }
}
