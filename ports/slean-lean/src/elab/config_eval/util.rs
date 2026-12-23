//! Port of Lean v4.37.0's `src/Lean/Elab/ConfigEval/Util.lean` (Copyright Lean FRO, LLC,
//! Apache 2.0) on lean-obj's safe API: `makeStringMatcher`, the string decision tree of derived
//! evaluators.

#![forbid(unsafe_code)]

use crate::elab::quot::{Quot, name};
use lean_obj::LString;
use lean_types::init::prelude::Syntax;
use lean_types::lean::exception::Exception;
use lean_types::monad::TermM;
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;

/// `if c then t else e` in a quotation.
fn ite(q: &Quot, c: Syntax, t: Syntax, e: Syntax) -> Syntax {
    q.node(
        name(&["termIfThenElse"]),
        vec![q.atom("if"), c, q.atom("then"), t, q.atom("else"), e],
    )
}

/// `$discr <op> $(quote s)` (`term_==_`, `term_<_`).
fn cmp(q: &Quot, kind: &str, op: &str, discr: &Syntax, s: &LString) -> Syntax {
    let lit = slean_init::core_data::init::meta::defs::syntax_mk_str_lit(
        s.clone(),
        lean_types::init::prelude::SourceInfo::none(),
    )
    .raw()
    .clone();
    q.node(name(&[kind]), vec![discr.clone(), q.atom(op), lit])
}

fn build(
    m: &mut TermM<'_>,
    discr: &Syntax,
    on_fail: &Syntax,
    start: usize,
    stop: usize,
    cases: &[(LString, Syntax)],
) -> R<Syntax> {
    if stop - start <= 5 {
        let mut res = on_fail.clone();
        for (s, body) in cases[start..stop].iter().rev() {
            let q = crate::elab::syntax::term_quot(m);
            res = ite(&q, cmp(&q, "term_==_", "==", discr, s), body.clone(), res);
        }
        return Ok(res);
    }
    let mid = (start + stop) / 2;
    let s = cases[mid].0.clone();
    let low = build(m, discr, on_fail, start, mid, cases)?;
    let high = build(m, discr, on_fail, mid, stop, cases)?;
    let q = crate::elab::syntax::term_quot(m);
    Ok(ite(&q, cmp(&q, "term_<_", "<", discr, &s), low, high))
}

/// `makeStringMatcher discr cases onFail`: `match discr with | s => body … | _ => onFail` as a
/// decision tree on the sorted strings.
pub fn make_string_matcher(
    m: &mut TermM<'_>,
    discr: &Syntax,
    cases: Vec<(LString, Syntax)>,
    on_fail: &Syntax,
) -> R<Syntax> {
    let mut cases = cases;
    slean_base::sort::qsort(&mut cases, |a, b| a.0.as_str() < b.0.as_str());
    let n = cases.len();
    build(m, discr, on_fail, 0, n, &cases)
}

/// Port entry of `makeStringMatcher`.
pub mod entries {
    use super::*;
    use lean_types::Prod;
    use lean_types::init::prelude::TSyntax;

    /// `makeStringMatcher`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.makeStringMatcher", boxed)]
    pub fn make_string_matcher(
        m: &mut TermM<'_>,
        discr: TSyntax,
        cases: lean_obj::LArray<Prod<LString, TSyntax>>,
        on_fail: TSyntax,
    ) -> R<TSyntax> {
        let cs: Vec<(LString, Syntax)> = cases
            .iter()
            .map(|p| (p.fst().clone(), p.snd().raw().clone()))
            .collect();
        let r = super::make_string_matcher(m, discr.raw(), cs, on_fail.raw())?;
        Ok(TSyntax::from_obj(r.into_obj()))
    }
}

// ---------------------------------------------------------------------------------------------
// `planDerivation` and `withClassInstDeps` (tactic-meta track, module handed over by runtime).

use crate::m;
use crate::meta::basic::MetaOps as _;
use lean_obj::{LArray, Obj, Value as _};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, MVarId};
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::monad::CommandM;
use slean_rt::containers::hash_set::HashSetExt as _;

fn trace_cls() -> Name {
    name(&["Elab", "ConfigEval"])
}

/// `toMessageData (xs : Array Expr)`: `[x₁, x₂]`.
fn exprs_msg(xs: &[Expr]) -> lean_types::lean::message::MessageData {
    crate::data::vocab::message::message_of_array(LArray::from_vec(
        xs.iter()
            .map(|e| crate::data::vocab::message_format::of_expr_port(e.clone()))
            .collect(),
    ))
}

/// `processing.toList`: the set's keys as `HashSet.toList` lists them.
fn set_list(s: &HashSet<Expr>) -> Vec<Expr> {
    let mut v = s.fold(Vec::new(), |mut acc, k| {
        acc.push(k.clone());
        acc
    });
    v.reverse();
    v
}

fn contains(plan: &[Expr], e: &Expr) -> bool {
    plan.iter().any(|x| slean_leanobj::expr_eq::expr_eqv(x, e))
}

/// `failure` in `TermElabM`.
fn failure<T>(m: &mut TermM<'_>) -> R<T> {
    crate::elab::port_util::throw_error(m, crate::core::rt::message::of_str("failed"))
}

/// `planDerivation className type extraDeps`: the types whose `className` instances, implemented,
/// give one for `type` through the existing conditional instances.
pub fn plan_derivation(
    m: &mut TermM<'_>,
    class_name: &Name,
    ty: &Expr,
    extra_deps: &Obj,
) -> R<Vec<Expr>> {
    let (cn, t) = (class_name.clone(), ty.clone());
    crate::core::rt::trace::with_trace_node(
        m,
        &trace_cls(),
        crate::core::rt::trace::default_trace_result,
        move |_, r: &Result<Vec<Expr>, Exception>| {
            let head = m!(
                "derivation plan `",
                crate::data::vocab::message_format::of_const_name_port(cn, false),
                "` for `",
                t,
                "`: "
            );
            let tail = match r {
                Ok(types) => exprs_msg(types),
                Err(ex) => crate::core::rt::imports::exception_to_message_data(ex.clone()),
            };
            Ok(m!(head, tail))
        },
        |m| {
            let processing = HashSet::<Expr>::empty().insert(ty.clone());
            go(m, class_name, extra_deps, Vec::new(), processing, ty)
        },
        true,
        "",
    )
}

/// `planDerivation.go plan processing type`.
fn go(
    m: &mut TermM<'_>,
    class_name: &Name,
    extra_deps: &Obj,
    plan: Vec<Expr>,
    processing: HashSet<Expr>,
    ty: &Expr,
) -> R<Vec<Expr>> {
    crate::elab::term::term_elab_m::with_inc_rec_depth(m, |m| {
        {
            let (p, s, t) = (plan.clone(), set_list(&processing), ty.clone());
            crate::core::rt::trace::trace(m, &trace_cls(), || {
                m!(
                    "plan: ",
                    exprs_msg(&p),
                    ", processing: ",
                    exprs_msg(&s),
                    ", type: ",
                    t
                )
            })?;
        }
        if contains(&plan, ty) {
            return Ok(plan);
        }
        let cls = crate::meta::app_builder::exports::mk_app_m(
            m.inner_mut(),
            class_name.clone(),
            LArray::from_vec(vec![ty.clone()]),
        )?;
        let insts =
            crate::meta::synth_instance::exports::get_instances(m.inner_mut(), cls.clone())?;
        {
            let (c, n) = (cls.clone(), insts.len());
            crate::core::rt::trace::trace(m, &trace_cls(), || m!("num insts for `", c, "`: ", n))?;
        }
        for inst in insts.iter() {
            let r = lean_obj::except::try_catch(
                m,
                |m| {
                    try_inst(
                        m,
                        class_name,
                        extra_deps,
                        plan.clone(),
                        processing.clone(),
                        &cls,
                        inst,
                    )
                    .map(Some)
                },
                |_, _| Ok(None),
            )?;
            if let Some(p) = r {
                return Ok(p);
            }
        }
        let dep_types: Vec<Expr> = LArray::<Expr>::from_obj(
            lean_obj::closure::Closure::cast_ref(extra_deps)
                .call(m, vec![ty.clone().into_obj()])
                .map_err(Exception::from_obj)?,
        )
        .iter()
        .cloned()
        .collect();
        {
            let (t, d) = (ty.clone(), dep_types.clone());
            crate::core::rt::trace::trace(m, &trace_cls(), || {
                m!("extra deps for `", t, "`: ", exprs_msg(&d))
            })?;
        }
        let mut plan = use_dep_types(m, class_name, extra_deps, plan, processing, dep_types)?;
        plan.push(ty.clone());
        Ok(plan)
    })
}

/// `planDerivation.tryInst plan processing cls inst`: the plan through instance `inst`, whose
/// arguments of the class become dependencies and whose others must be synthesized.
fn try_inst(
    m: &mut TermM<'_>,
    class_name: &Name,
    extra_deps: &Obj,
    plan: Vec<Expr>,
    processing: HashSet<Expr>,
    cls: &Expr,
    inst: &lean_types::lean::meta::synth_instance::Instance,
) -> R<Vec<Expr>> {
    use lean_types::lean::meta::synth_instance::InstanceApi as _;
    {
        let c = cls.clone();
        crate::core::rt::trace::trace(m, &trace_cls(), || m!("tryInst ", c))?;
    }
    let inst_ty = m.inner_mut().infer_type(inst.val().clone())?;
    let (xs, _bis, cls2) = crate::meta::meta_telescope::forall_meta_telescope_reducing_aux(
        m.inner_mut(),
        inst_ty,
        true,
        None,
        lean_types::lean::metavar_context::MetavarKind::Natural,
    )?;
    {
        let (x, c) = (xs.clone(), cls2.clone());
        crate::core::rt::trace::trace(m, &trace_cls(), || m!("inst: ", exprs_msg(&x), ", ", c))?;
    }
    if !m.inner_mut().is_def_eq(cls.clone(), cls2)? {
        return failure(m);
    }
    let order: Vec<usize> = inst
        .synth_order()
        .iter()
        .map(|n| n.to_small().unwrap_or(usize::MAX))
        .collect();
    let mut dep_types = Vec::new();
    for &i in &order {
        let x = xs
            .get(i)
            .cloned()
            .expect("a synthOrder index within the telescope");
        let xty = m.inner_mut().infer_type(x.clone())?;
        let xty = m.inner_mut().whnf(xty)?;
        let dep_cls = m.inner_mut().instantiate_mvars(xty);
        if crate::data::vocab::expr::is_app_of_arity(&dep_cls, class_name, lean_obj::Nat::small(1))
        {
            dep_types.push(crate::data::vocab::expr::app_arg_bang(&dep_cls));
        } else {
            let id = MVarId::from_obj(crate::data::vocab::expr::mvar_id_bang(&x).into_obj());
            let ok = crate::elab::term::term_elab_m::synthesize_inst_mvar_core(
                m,
                id,
                lean_types::Option::none(),
                &lean_types::Option::none(),
            )?;
            if !ok {
                return failure(m);
            }
        }
    }
    for (i, x) in xs.iter().enumerate() {
        if !order.contains(&i) {
            let x = m.inner_mut().instantiate_mvars(x.clone());
            if crate::data::vocab::expr::has_mvar(&x) {
                return failure(m);
            }
        }
    }
    {
        let (c, d) = (cls.clone(), dep_types.clone());
        crate::core::rt::trace::trace(m, &trace_cls(), || {
            m!("inst for `", c, "` deps: ", exprs_msg(&d))
        })?;
    }
    use_dep_types(m, class_name, extra_deps, plan, processing, dep_types)
}

/// `planDerivation.useDepTypes plan processing depTypes`.
fn use_dep_types(
    m: &mut TermM<'_>,
    class_name: &Name,
    extra_deps: &Obj,
    plan: Vec<Expr>,
    processing: HashSet<Expr>,
    dep_types: Vec<Expr>,
) -> R<Vec<Expr>> {
    let dep_types: Vec<Expr> = dep_types
        .into_iter()
        .map(|e| m.inner_mut().instantiate_mvars(e))
        .collect();
    if let Some(d) = dep_types
        .iter()
        .find(|e| crate::data::vocab::expr::has_mvar(e))
    {
        let d = d.clone();
        return crate::elab::port_util::throw_error(m, m!("dependency has metavariables: ", d));
    }
    let dep_types: Vec<Expr> = dep_types
        .into_iter()
        .filter(|e| !contains(&plan, e))
        .collect();
    if let Some(d) = dep_types.iter().find(|e| processing.contains(e)) {
        let d = d.clone();
        return crate::elab::port_util::throw_error(m, m!("cyclic dependency on ", d));
    }
    let mut plan = plan;
    for d in &dep_types {
        plan = go(
            m,
            class_name,
            extra_deps,
            plan,
            processing.clone().insert(d.clone()),
            d,
        )?;
    }
    Ok(plan)
}

/// `withClassInstDeps className type extraDeps mkCmd`: elaborates `mkCmd type'` for every type
/// of the derivation plan, one command at a time.
pub fn with_class_inst_deps(
    m: &mut CommandM<'_>,
    class_name: &Name,
    ty: &Expr,
    extra_deps: &Obj,
    mk_cmd: &Obj,
) -> R<()> {
    {
        use lean_obj::closure::Closure;
        use lean_types::monad::TermFamily;
        let caps = vec![
            class_name.clone().into_obj(),
            ty.clone().into_obj(),
            extra_deps.clone(),
        ];
        let plan = Closure::from_monadic_fn_with::<TermFamily>(caps, 0, |t, caps, _| {
            plan_derivation(
                t,
                Name::cast_ref(&caps[0]),
                Expr::cast_ref(&caps[1]),
                &caps[2],
            )
            .map(|v| LArray::from_vec(v).into_obj())
            .map_err(Exception::into_obj)
        });
        let types: LArray<Expr> =
            ::lean_obj::retype(crate::elab::command::lift_term_elab_m(m, plan.into_obj())?);
        let env = {
            use lean_types::lean::elab::command::StateApi as _;
            m.with_state(|s| s.env().clone())
        };
        for ty2 in types.iter() {
            let caps = vec![
                mk_cmd.clone(),
                ty2.clone().into_obj(),
                env.clone().into_obj(),
            ];
            let cmd = Closure::from_monadic_fn_with::<TermFamily>(caps, 0, |t, caps, _| {
                lean_obj::except::try_catch(
                    t,
                    |t| {
                        crate::elab::term::term_elab_m::with_fresh_macro_scope_r(t, |t| {
                            Closure::cast_ref(&caps[0])
                                .call(t, vec![caps[1].clone()])
                                .map_err(Exception::from_obj)
                        })
                    },
                    |t, ex| {
                        let (ty2, msg) = (
                            Expr::cast_ref(&caps[1]).clone(),
                            crate::core::rt::imports::exception_to_message_data(ex.clone()),
                        );
                        crate::core::rt::trace::trace(t, &trace_cls(), || {
                            m!("failure deriving instance for `", ty2, "`: ", msg)
                        })?;
                        {
                            let env =
                                lean_types::lean::environment::LeanEnvironment::cast_ref(&caps[2])
                                    .clone();
                            // `setEnv env` in TermElabM: MetaM's `modifyEnv fun _ => env`, the meta
                            // cache reset too.
                            crate::elab::port_util::meta_modify_env(t.inner_mut(), |_| env);
                        }
                        Err(ex)
                    },
                )
                .map_err(Exception::into_obj)
            });
            let cmd: lean_types::init::prelude::Syntax =
                ::lean_obj::retype(crate::elab::command::lift_term_elab_m(m, cmd.into_obj())?);
            // The generated code may refer to deprecated fields and constructors.
            crate::elab::command::without_check_deprecated(m, |m| {
                crate::elab::command::elab_command(m, cmd)
            })?;
            let (cn, t2) = (class_name.clone(), ty2.clone());
            crate::elab::syntax::cmd_trace(m, &trace_cls(), || {
                m!(
                    "added instance of ",
                    crate::data::vocab::message_format::of_const_name_port(cn, false),
                    " for  `",
                    t2,
                    "`"
                )
            })?;
        }
        Ok(())
    }
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod derivation_entries {
    use super::*;

    /// `planDerivation className type extraDeps`.
    #[lean_obj::lean_export(
        "_private.Lean.Elab.ConfigEval.Util.0.Lean.Elab.ConfigEval.planDerivation",
        boxed
    )]
    pub fn plan_derivation(
        m: &mut TermM<'_>,
        class_name: Name,
        ty: Expr,
        extra_deps: Obj,
    ) -> R<LArray<Expr>> {
        super::plan_derivation(m, &class_name, &ty, &extra_deps).map(LArray::from_vec)
    }

    /// `planDerivation.go className extraDeps plan processing type`.
    #[lean_obj::lean_export(
        "_private.Lean.Elab.ConfigEval.Util.0.Lean.Elab.ConfigEval.planDerivation.go",
        boxed
    )]
    pub fn plan_derivation_go(
        m: &mut TermM<'_>,
        class_name: Name,
        extra_deps: Obj,
        plan: LArray<Expr>,
        processing: HashSet<Expr>,
        ty: Expr,
    ) -> R<LArray<Expr>> {
        let plan = plan.iter().cloned().collect();
        super::go(m, &class_name, &extra_deps, plan, processing, &ty).map(LArray::from_vec)
    }

    /// `planDerivation.tryInst className extraDeps plan processing cls inst`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.ConfigEval.Util.0.Lean.Elab.ConfigEval.planDerivation.tryInst",
        boxed
    )]
    pub fn plan_derivation_try_inst(
        m: &mut TermM<'_>,
        class_name: Name,
        extra_deps: Obj,
        plan: LArray<Expr>,
        processing: HashSet<Expr>,
        cls: Expr,
        inst: lean_types::lean::meta::synth_instance::Instance,
    ) -> R<LArray<Expr>> {
        let plan = plan.iter().cloned().collect();
        super::try_inst(m, &class_name, &extra_deps, plan, processing, &cls, &inst)
            .map(LArray::from_vec)
    }

    /// `planDerivation.useDepTypes className extraDeps plan processing depTypes`.
    #[lean_obj::lean_export(
        "_private.Lean.Elab.ConfigEval.Util.0.Lean.Elab.ConfigEval.planDerivation.useDepTypes",
        boxed
    )]
    pub fn plan_derivation_use_dep_types(
        m: &mut TermM<'_>,
        class_name: Name,
        extra_deps: Obj,
        plan: LArray<Expr>,
        processing: HashSet<Expr>,
        dep_types: LArray<Expr>,
    ) -> R<LArray<Expr>> {
        let plan = plan.iter().cloned().collect();
        let deps = dep_types.iter().cloned().collect();
        super::use_dep_types(m, &class_name, &extra_deps, plan, processing, deps)
            .map(LArray::from_vec)
    }

    /// `withClassInstDeps className type extraDeps mkCmd`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.withClassInstDeps", boxed)]
    pub fn with_class_inst_deps(
        m: &mut CommandM<'_>,
        class_name: Name,
        ty: Expr,
        extra_deps: Obj,
        mk_cmd: Obj,
    ) -> R<()> {
        super::with_class_inst_deps(m, &class_name, &ty, &extra_deps, &mk_cmd)
    }
}
