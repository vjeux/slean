//! Port of `partialFixpoint` from Lean v4.37.0's
//! `src/Lean/Elab/PreDefinition/PartialFixpoint/Main.lean` (Copyright (c) 2024 Lean FRO, LLC,
//! Apache 2.0): the driver of `partial_fixpoint`, `inductive_fixpoint` and
//! `coinductive_fixpoint` definitions. Its helpers `replaceRecApps`, `unReplaceRecApps` and
//! `mkMonoPProd` are main.rs's ports (called through their exports), `Lean.Meta.Order`'s
//! constructions and `mkInhabitantFor` are called as their exports.

use crate::meta::basic::MetaOps;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::elab::pre_definition::basic::{PreDefinition, PreDefinitionApi};
use lean_types::lean::elab::pre_definition::fixed_params::{FixedParamPerms, FixedParamPermsApi};
use lean_types::lean::elab::pre_definition::termination_hint::{
    PartialFixpoint, PartialFixpointApi, PartialFixpointType, TerminationHintsApi,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprApi};
use lean_types::lean::message::MessageData;
use lean_types::monad::{MetaM, TermM};
use lean_types::prelude::*;
use lean_types::{Option as LOption, Prod};

type R<T> = Result<T, Exception>;

lean_obj::import! {
    /// `Lean.Meta.mkInstPiOfInstsForall xs inst` (Lean.Meta.Order).
    fn mk_inst_pi_of_insts_forall(m: &mut MetaM<'_>, xs: LArray<Expr>, inst: Expr) -> R<Expr> = "l_Lean_Meta_mkInstPiOfInstsForall"(xs, inst, m..4);
    /// `Lean.Meta.mkPackedPPRodInstance insts`.
    fn mk_packed_pp_rod_instance(m: &mut MetaM<'_>, insts: LArray<Expr>) -> R<Expr> = "l_Lean_Meta_mkPackedPPRodInstance"(insts, m..4);
    /// `Lean.Meta.toPartialOrder packedInst type?`.
    fn to_partial_order(m: &mut MetaM<'_>, packed_inst: Expr, ty: LOption<Expr>) -> R<Expr> = "l_Lean_Meta_toPartialOrder"(packed_inst, ty, m..4);
    /// `Lean.Elab.mkInhabitantFor failedToMessage xs type`.
    fn mk_inhabitant_for(m: &mut MetaM<'_>, msg: MessageData, xs: LArray<Expr>, ty: Expr) -> R<Expr> = "l_Lean_Elab_mkInhabitantFor"(msg, xs, ty, m..4);
    /// `replaceRecApps recFnNames fixedParamPerms f e`.
    fn replace_rec_apps(m: &mut MetaM<'_>, rec_fn_names: LArray<Name>, perms: FixedParamPerms, f: Expr, e: Expr) -> R<Expr> = "l___private_Lean_Elab_PreDefinition_PartialFixpoint_Main_0__Lean_Elab_replaceRecApps"(rec_fn_names, perms, f, e, m..4);
    /// `unReplaceRecApps preDefs fixedParamPerms fixedArgs e k` (its erased type argument first).
    fn un_replace_rec_apps(m: &mut MetaM<'_>, alpha: Obj, pre_defs: LArray<PreDefinition>, perms: FixedParamPerms, fixed_args: LArray<Expr>, e: Expr, k: Obj) -> R<Obj> = "l___private_Lean_Elab_PreDefinition_PartialFixpoint_Main_0__Lean_Elab_unReplaceRecApps"(alpha, pre_defs, perms, fixed_args, e, k, m..4);
    /// `PartialFixpoint.registerEqnsInfo preDefs declNameNonRec fixedParamPerms fixpointTypes`.
    fn register_eqns_info(m: &mut MetaM<'_>, pre_defs: LArray<PreDefinition>, decl_name_non_rec: Name, perms: FixedParamPerms, fixpoint_types: LArray<Obj>) -> R<Obj> = "l_Lean_Elab_PartialFixpoint_registerEqnsInfo"(pre_defs, decl_name_non_rec, perms, fixpoint_types, m..4);
    /// `mkMonoPProd` (the ported entry's boxed form), as `PProdN.genMk`'s constructor.
    pap fn mk_mono_pprod_pap() -> lean_obj::closure::Closure =
        "l___private_Lean_Elab_PreDefinition_PartialFixpoint_Main_0__Lean_Elab_mkMonoPProd___boxed" / 7;
}

fn nm(s: &str) -> Name {
    crate::sym::names::make(s)
}

/// An `m!` literal chunk: `stringToMessageData s`.
fn text(s: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(s))
}

fn msg_cat(parts: Vec<MessageData>) -> MessageData {
    let mut it = parts.into_iter();
    let first = it.next().unwrap_or_else(|| text(""));
    it.fold(first, MessageData::compose)
}

/// MetaM's `setEnv`/`modifyEnv` (the Meta cache reset with it).
fn meta_set_env(
    m: &mut MetaM<'_>,
    f: impl FnOnce(
        lean_types::lean::environment::LeanEnvironment,
    ) -> lean_types::lean::environment::LeanEnvironment,
) {
    crate::meta::imports::meta_modify_env(m, f)
}

/// `withoutModifyingEnv x` in `TermElabM`: `x` on the unlocked environment, the saved one
/// restored afterwards, also on error.
fn without_modifying_env<T>(m: &mut TermM<'_>, x: impl FnOnce(&mut TermM<'_>) -> R<T>) -> R<T> {
    use crate::core::rt::core_m::CoreOps;
    let saved = m.inner().inner().env();
    let unlocked = crate::env::environment::unlock_async(saved.clone());
    meta_set_env(m.inner_mut(), |_| unlocked);
    let r = x(m);
    meta_set_env(m.inner_mut(), |_| saved);
    r
}

/// `withoutExporting x` in `TermElabM` (`withExporting (isExporting := false) x`: nothing to do
/// outside a module or when not exporting).
fn without_exporting<T>(m: &mut TermM<'_>, x: impl FnOnce(&mut TermM<'_>) -> R<T>) -> R<T> {
    use crate::core::rt::core_m::CoreOps;
    use lean_types::lean::environment::{EnvironmentHeaderApi, LeanEnvironmentApi};
    let env = m.inner().inner().env();
    let old = env.is_exporting();
    if !crate::env::environment::header(&env).is_module() || !old {
        return x(m);
    }
    meta_set_env(m.inner_mut(), |env| {
        crate::env::environment::set_exporting(env, false)
    });
    let r = x(m);
    meta_set_env(m.inner_mut(), |env| {
        crate::env::environment::set_exporting(env, old)
    });
    r
}

/// `lambdaTelescope e k` in `MetaM`.
fn lambda_telescope_meta<T>(
    m: &mut MetaM<'_>,
    e: Expr,
    k: impl FnOnce(&mut MetaM<'_>, &[Expr], Expr) -> R<T>,
) -> R<T> {
    crate::meta::imports::lambda_telescope_imp(m, e, true, false, true, false, None, false, k)
}

/// `mkLambdaFVars xs e` (the default flags).
fn mk_lambda_fvars_default(m: &mut MetaM<'_>, xs: &LArray<Expr>, e: Expr) -> R<Expr> {
    crate::meta::binding::exports::mk_lambda_fvars(
        m,
        xs,
        e,
        false,
        true,
        false,
        true,
        lean_types::lean::expr::BinderInfo::Implicit,
    )
}

/// `mkForallFVars xs e` (the default flags).
fn mk_forall_fvars_default(m: &mut MetaM<'_>, xs: &LArray<Expr>, e: Expr) -> R<Expr> {
    crate::meta::binding::exports::mk_forall_fvars(
        m,
        xs,
        e,
        false,
        true,
        true,
        lean_types::lean::expr::BinderInfo::Implicit,
    )
}

static TRACE_PF: lean_obj::statics::LeanLazy<Name> =
    lean_obj::statics::LeanLazy::new(|| nm("Elab.definition.partialFixpoint"));

/// `trace[Elab.definition.partialFixpoint] msg`.
fn trace_pf<'a, M: crate::core::rt::trace::TraceM<'a>>(
    m: &mut M,
    msg: impl FnOnce() -> MessageData,
) -> R<()> {
    crate::core::rt::trace::trace(m, TRACE_PF.get(), msg)
}

fn of_expr(e: Expr) -> MessageData {
    crate::data::vocab::message_format::of_expr_port(e)
}

fn of_name(n: Name) -> MessageData {
    crate::data::vocab::message::message_of_name(n)
}

fn exprs_msg(xs: &[Expr]) -> MessageData {
    crate::data::vocab::message::message_of_list(lean_types::List::from_vec(
        xs.iter().cloned().map(of_expr).collect(),
    ))
}

/// `isLatticeTheoretic p`.
fn is_lattice_theoretic(p: PartialFixpointType) -> bool {
    matches!(
        p,
        PartialFixpointType::InductiveFixpoint | PartialFixpointType::CoinductiveFixpoint
    )
}

/// `xs[i]!` (with the inhabitant `d` past the end, after the panic).
fn get_bang<T: Clone>(xs: &[T], i: usize, d: impl FnOnce() -> T) -> T {
    match xs.get(i) {
        Some(x) => x.clone(),
        None => {
            let none = lean_types::init::prelude::Inhabited::mk(Obj::boxed(0));
            let _ = slean_init::core_data::init::prelude::panic(
                &none,
                lean_obj::LString::new("index out of bounds"),
            );
            d()
        }
    }
}

/// `panic! msg` at `line:col` of `partialFixpoint`, in `TermElabM` (whose default throws).
fn panic_term<T>(line: u64, col: u64, msg: &str) -> R<T> {
    let msg = slean_init::system::init::util::mk_panic_message_with_decl(
        &lean_obj::LString::new("Lean.Elab.PreDefinition.PartialFixpoint.Main"),
        &lean_obj::LString::new("Lean.Elab.partialFixpoint"),
        Nat::from_u64(line),
        Nat::from_u64(col),
        &lean_obj::LString::new(msg),
    );
    let none = lean_types::init::prelude::Inhabited::mk(Obj::boxed(0));
    let _ = slean_init::core_data::init::prelude::panic(&none, msg);
    use lean_types::init::prelude::InhabitedApi;
    Err(
        crate::lean_globals::lean::exception::INST_INHABITED_EXCEPTION
            .get()
            .default()
            .clone(),
    )
}

/// `withRef ref x` in `MetaM`.
fn with_ref_meta<T>(m: &mut MetaM<'_>, r: &Syntax, f: impl FnOnce(&mut MetaM<'_>) -> T) -> T {
    use lean_types::lean::core_m::ContextApi as _;
    let core_ctx = m.inner().ctx().clone();
    let new_ref = slean_init::core_data::init::prelude::replace_ref(r, core_ctx.r#ref());
    let core_ctx = core_ctx.with_ref(new_ref);
    m.with_inner(|core| core.rebind(&core_ctx), f)
}

/// `throwError msg` in `MetaM`.
fn throw_meta<T>(m: &mut MetaM<'_>, msg: MessageData) -> R<T> {
    crate::sym::elab::pre_definition::util::throw(m, msg)
}

/// `try x catch _ => h` (interrupts and runtime exceptions passing through).
fn caught(ex: &Exception) -> bool {
    use lean_obj::except::LeanException;
    !(ex.is_interrupt() || ex.is_runtime())
}

/// One function's lattice instance: `∀ x y, CCPO (r x y)` (or `CompleteLattice`), built with
/// `instCCPOPi` (`mkInstPiOfInstsForall`), the inhabitation fallback for `partial_fixpoint`.
fn fixpoint_inst(m: &mut MetaM<'_>, pre_def: &PreDefinition, hint: &PartialFixpoint) -> R<Expr> {
    let value = pre_def.value().clone();
    lambda_telescope_meta(m, value.clone(), |m, xs, body| {
        let (v, xs_v, b) = (value.clone(), xs.to_vec(), body.clone());
        trace_pf(m, || {
            msg_cat(vec![
                text("preDef.value: "),
                of_expr(v),
                text(", xs: "),
                exprs_msg(&xs_v),
                text(", _body: "),
                of_expr(b),
            ])
        })?;
        let xs_arr = LArray::from_vec(xs.to_vec());
        let ty = crate::meta::basic_misc::exports::instantiate_forall(
            m,
            pre_def.r#type().clone(),
            &xs_arr,
        )?;
        let lattice = |m: &mut MetaM<'_>, which: &str, inst: &str| -> R<Expr> {
            let which = which.to_string();
            let inst = nm(inst);
            m.forall_telescope_reducing(ty.clone(), false, false, |m, xs, e| {
                if !crate::data::vocab::expr::is_prop(&e) {
                    return throw_meta(
                        m,
                        text(&format!("`{which}` can only be used to define predicates")),
                    );
                }
                mk_inst_pi_of_insts_forall(
                    m,
                    LArray::from_vec(xs.to_vec()),
                    Expr::r#const(inst, lean_types::List::nil()),
                )
            })
        };
        let inst = match hint.fixpoint_type() {
            PartialFixpointType::CoinductiveFixpoint => lattice(
                m,
                "coinductive_fixpoint",
                "Lean.Order.ReverseImplicationOrder.instCompleteLattice",
            )?,
            PartialFixpointType::InductiveFixpoint => lattice(
                m,
                "inductive_fixpoint",
                "Lean.Order.ImplicationOrder.instCompleteLattice",
            )?,
            PartialFixpointType::PartialFixpoint => {
                let ccpo = (|| -> R<Expr> {
                    let c = crate::meta::app_builder::exports::mk_app_m(
                        m,
                        nm("Lean.Order.CCPO"),
                        LArray::from_vec(vec![ty.clone()]),
                    )?;
                    crate::meta::synth_instance::synth_instance(m, c, None)
                })();
                match ccpo {
                    Ok(i) => i,
                    Err(ex) if caught(&ex) => {
                        let dn = pre_def.decl_name().clone();
                        let d2 = dn.clone();
                        trace_pf(m, || {
                            msg_cat(vec![
                                text("No CCPO instance found for "),
                                of_name(d2),
                                text(", trying inhabitation"),
                            ])
                        })?;
                        let msg = msg_cat(vec![
                            text("failed to compile definition '"),
                            of_name(dn),
                            text("' using `partial_fixpoint`"),
                        ]);
                        let w = mk_inhabitant_for(m, msg, LArray::new(), pre_def.r#type().clone())?;
                        let inst_nonempty = crate::meta::app_builder::exports::mk_app_m(
                            m,
                            nm("Nonempty.intro"),
                            LArray::from_vec(vec![crate::data::vocab::expr::mk_app_n(w, &xs_arr)]),
                        )?;
                        let classical_witness = crate::meta::app_builder::exports::mk_app_opt_m(
                            m,
                            nm("Classical.ofNonempty"),
                            LArray::from_vec(vec![LOption::none(), LOption::some(inst_nonempty)]),
                        )?;
                        crate::meta::app_builder::exports::mk_app_opt_m(
                            m,
                            nm("Lean.Order.FlatOrder.instCCPO"),
                            LArray::from_vec(vec![
                                LOption::none(),
                                LOption::some(classical_witness),
                            ]),
                        )?
                    }
                    Err(ex) => return Err(ex),
                }
            }
        };
        mk_lambda_fvars_default(m, &xs_arr, inst)
    })
}

/// The `failK` hook of `solveMono`: a monotonicity error presented in terms of the recursive
/// functions (`unReplaceRecApps` back from the packed function `f`). Its Lean values are the
/// closure's captures (spec 003 FR13); the erased type argument comes first.
fn fail_k(
    pre_defs: &LArray<PreDefinition>,
    perms: &FixedParamPerms,
    fixed_args: &LArray<Expr>,
) -> Obj {
    let caps = vec![
        pre_defs.clone().into_obj(),
        perms.clone().into_obj(),
        fixed_args.clone().into_obj(),
    ];
    lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
        caps,
        3,
        |m, caps, args| {
            let pre_defs = LArray::<PreDefinition>::cast_ref(&caps[0]).clone();
            let perms = FixedParamPerms::cast_ref(&caps[1]).clone();
            let fixed_args = LArray::<Expr>::cast_ref(&caps[2]).clone();
            let mut it = args.into_iter();
            let alpha = it.next().expect("the erased type");
            let f = Expr::from_obj(it.next().expect("the function"));
            let mono_thms = LArray::<Name>::from_obj(it.next().expect("the monotonicity theorems"));
            let k = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
                vec![mono_thms.into_obj()],
                1,
                |m, caps, args| {
                    let mono_thms = LArray::<Name>::cast_ref(&caps[0]);
                    let t = Expr::from_obj(args.into_iter().next().expect("the term"));
                    fail_k_body(m, mono_thms, t).map_err(|e| e.into_obj())
                },
            );
            un_replace_rec_apps(m, alpha, pre_defs, perms, fixed_args, f, k.into_obj())
                .map_err(|e| e.into_obj())
        },
    )
    .into_obj()
}

/// `failK`'s continuation: the error, at the recursive call's syntax when it has one.
fn fail_k_body(m: &mut MetaM<'_>, mono_thms: &LArray<Name>, t: Expr) -> R<Obj> {
    let extra_msg = if mono_thms.is_empty() {
        text("")
    } else {
        let thms: Vec<MessageData> = mono_thms
            .iter()
            .map(|c| {
                msg_cat(vec![
                    text("'"),
                    crate::data::vocab::message_format::of_const_name_port(c.clone(), false),
                    text("'"),
                ])
            })
            .collect();
        msg_cat(vec![
            text("Tried to apply "),
            crate::data::vocab::message::message_and_list(lean_types::List::from_vec(thms)),
            text(", but failed.\nPossible cause: A missing `"),
            crate::data::vocab::message_format::of_const_name_port(
                nm("Lean.Order.MonoBind"),
                false,
            ),
            text("` instance.\nUse `set_option trace.Elab.Tactic.monotonicity true` to debug."),
        ])
    };
    let p = lean_obj::closure::Closure::from_fn_with(Vec::new(), 1, |_caps, args| {
        Obj::boxed(
            crate::elab::rec_app_syntax::has_rec_app_syntax(Expr::cast_ref(&args[0])) as usize,
        )
    });
    match crate::data::util::find_expr::find_q(p.as_obj(), &t)
        .get()
        .cloned()
    {
        Some(rec_app) => {
            let Some(syn) = crate::elab::rec_app_syntax::get_rec_app_syntax_entry(&rec_app)
                .get()
                .cloned()
            else {
                let none = lean_types::init::prelude::Inhabited::mk(Obj::boxed(0));
                let msg = slean_init::system::init::util::mk_panic_message_with_decl(
                    &lean_obj::LString::new("Lean.Elab.PreDefinition.PartialFixpoint.Main"),
                    &lean_obj::LString::new("Lean.Elab.partialFixpoint"),
                    Nat::from_u64(147),
                    Nat::from_u64(52),
                    &lean_obj::LString::new("getRecAppSyntax? failed"),
                );
                let _ = slean_init::core_data::init::prelude::panic(&none, msg);
                use lean_types::init::prelude::InhabitedApi;
                return Err(
                    crate::lean_globals::lean::exception::INST_INHABITED_EXCEPTION
                        .get()
                        .default()
                        .clone(),
                );
            };
            let msg = msg_cat(vec![
                text("Cannot eliminate recursive call `"),
                crate::data::vocab::message_format::of_syntax(syn.clone()),
                text("` enclosed in"),
                crate::data::vocab::message_format::indent_expr_port(t),
                text("\n"),
                extra_msg,
            ]);
            with_ref_meta(m, &syn, |m| throw_meta(m, msg))
        }
        None => {
            let msg = msg_cat(vec![
                text("Cannot eliminate recursive call in"),
                crate::data::vocab::message_format::indent_expr_port(t),
                text("\n"),
                extra_msg,
            ]);
            throw_meta(m, msg)
        }
    }
}

/// `partialFixpoint docCtx preDefs`: the clique defined by the fixpoint of its packed functional
/// (`fix` of a CCPO, or the least/greatest fixpoint of a complete lattice), its monotonicity
/// proved by the hints or `solveMono`, then the non-recursive definitions, the equations info
/// and the attributes.
#[lean_obj::lean_export("Lean.Elab.partialFixpoint", boxed)]
pub fn partial_fixpoint(
    m: &mut TermM<'_>,
    doc_ctx: Prod<
        lean_types::lean::local_context::LocalContext,
        LArray<lean_types::lean::metavar_context::LocalInstance>,
    >,
    pre_defs: LArray<PreDefinition>,
) -> R<()> {
    let hints: Vec<PartialFixpoint> = pre_defs
        .iter()
        .filter_map(|p| p.termination().partial_fixpoint_q().get().cloned())
        .collect();
    if pre_defs.len() != hints.len() {
        return panic_term(
            79,
            2,
            "assertion violation: preDefs.size = hints.size\n  -- We check if any fixpoints were defined lattice-theoretically\n  ",
        );
    }
    if hints
        .iter()
        .any(|h| is_lattice_theoretic(h.fixpoint_type()))
        && !hints
            .iter()
            .all(|h| is_lattice_theoretic(h.fixpoint_type()))
    {
        return panic_term(
            83,
            4,
            "assertion violation: hints.all fun x => isLatticeTheoretic x.fixpointType\n\n  -- For every function of type `∀ x y, r x y`, an CCPO instance\n  -- ∀ x y, CCPO (r x y), but crucially constructed using `instCCPOPi`\n  ",
        );
    }
    let mut insts: Vec<Expr> = Vec::with_capacity(pre_defs.len());
    for (i, pre_def) in pre_defs.iter().enumerate() {
        let hint = hints[i].clone();
        let r = hint.r#ref().clone();
        let inst = with_ref_meta(m.inner_mut(), &r, |m| fixpoint_inst(m, pre_def, &hint))?;
        insts.push(inst);
    }
    let decl_names = LArray::from_vec(pre_defs.iter().map(|p| p.decl_name().clone()).collect());
    let fixed_param_perms = without_modifying_env(m, |m| {
        for p in pre_defs.iter() {
            crate::elab::pre_definition::basic::add_as_axiom(m.inner_mut(), p)?;
        }
        crate::meta::fixed_params::get_fixed_param_perms(m.inner_mut(), pre_defs.clone())
    })?;
    let perms: Vec<LArray<LOption<Nat>>> = fixed_param_perms.perms().iter().cloned().collect();
    let perm0 = get_bang(&perms, 0, LArray::new);
    let pre_def0 = get_bang(&pre_defs.iter().cloned().collect::<Vec<_>>(), 0, || {
        crate::lean_globals::lean::elab::pre_definition::basic::DEFAULT
            .get()
            .clone()
    });
    // `fixedParamPerms.perms[0]!.forallTelescope preDefs[0]!.type fun fixedArgs => ...`: the
    // telescope's context, then the rest in it
    let (ctx, fixed_args) = {
        let k = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
            Vec::new(),
            1,
            |mm, _caps, args| {
                let xs = args.into_iter().next().expect("the fixed arguments");
                Ok(Prod::new(mm.ctx().clone(), LArray::<Expr>::from_obj(xs)).into_obj())
            },
        );
        let r = crate::meta::fixed_params::perm_forall_telescope_impl(
            m.inner_mut(),
            perm0,
            pre_def0.r#type().clone(),
            k.into_obj(),
        )?;
        let p = Prod::<lean_types::lean::meta::basic::Context, LArray<Expr>>::from_obj(r);
        (p.fst().clone(), p.snd().clone())
    };
    m.with_inner(
        |meta| meta.rebind(&ctx),
        |m| {
            partial_fixpoint_body(
                m,
                doc_ctx,
                pre_defs,
                hints,
                insts,
                decl_names,
                fixed_param_perms,
                perms,
                fixed_args,
            )
        },
    )
}

/// `partialFixpoint` inside the fixed parameters' telescope.
#[allow(clippy::too_many_arguments)]
fn partial_fixpoint_body(
    m: &mut TermM<'_>,
    doc_ctx: Prod<
        lean_types::lean::local_context::LocalContext,
        LArray<lean_types::lean::metavar_context::LocalInstance>,
    >,
    pre_defs: LArray<PreDefinition>,
    hints: Vec<PartialFixpoint>,
    insts: Vec<Expr>,
    decl_names: LArray<Name>,
    fixed_param_perms: FixedParamPerms,
    perms: Vec<LArray<LOption<Nat>>>,
    fixed_args: LArray<Expr>,
) -> R<()> {
    let perm = |i: usize| get_bang(&perms, i, LArray::new);
    let mut insts2 = Vec::with_capacity(insts.len());
    for (i, inst) in insts.iter().enumerate() {
        insts2.push(crate::meta::fixed_params::perm_instantiate_lambda(
            m.inner_mut(),
            perm(i),
            inst.clone(),
            fixed_args.clone(),
        )?);
    }
    let mut types = Vec::with_capacity(pre_defs.len());
    for (i, p) in pre_defs.iter().enumerate() {
        types.push(crate::meta::fixed_params::perm_instantiate_forall(
            m.inner_mut(),
            perm(i),
            p.r#type().clone(),
            fixed_args.clone(),
        )?);
    }
    let packed_type = crate::meta::prod_n::exports::pack(
        m.inner_mut(),
        lean_types::lean::level::Level::zero(),
        LArray::from_vec(types.clone()),
    )?;
    let mut insts_p: Vec<Expr> = Vec::with_capacity(insts2.len());
    for inst in insts2.iter() {
        let i = lambda_telescope_meta(m.inner_mut(), inst.clone(), |m, xs, inst| {
            mk_inst_pi_of_insts_forall(m, LArray::from_vec(xs.to_vec()), inst)
        })?;
        insts_p.push(i);
    }
    let packed_inst = mk_packed_pp_rod_instance(m.inner_mut(), LArray::from_vec(insts_p.clone()))?;
    let packed_partial_order_inst =
        to_partial_order(m.inner_mut(), packed_inst.clone(), LOption::none())?;
    // each function's body over the packed functions `f`
    let mut fs: Vec<Expr> = Vec::with_capacity(pre_defs.len());
    without_exporting(m, |m| {
        for (fun_idx, pre_def) in pre_defs.iter().enumerate() {
            let body = crate::meta::fixed_params::perm_instantiate_lambda(
                m.inner_mut(),
                perm(fun_idx),
                pre_def.value().clone(),
                fixed_args.clone(),
            )?;
            let f_name =
                crate::env::core_m_ops::mk_fresh_user_name(m.inner_mut().inner_mut(), nm("f"))?;
            let mm = m.inner_mut();
            let fv = mm.with_local_decl(
                f_name,
                lean_types::lean::expr::BinderInfo::Default,
                packed_type.clone(),
                |mm, f| {
                    use crate::core::rt::core_m::CoreOps;
                    let saved = mm.inner().env();
                    let unlocked = crate::env::environment::unlock_async(saved.clone());
                    meta_set_env(mm, |_| unlocked);
                    let r = (|| -> R<Expr> {
                        for p in pre_defs.iter() {
                            crate::elab::pre_definition::basic::add_as_axiom(mm, p)?;
                        }
                        replace_rec_apps(
                            mm,
                            decl_names.clone(),
                            fixed_param_perms.clone(),
                            f.clone(),
                            body.clone(),
                        )
                    })();
                    meta_set_env(mm, |_| saved);
                    let body2 = r?;
                    mk_lambda_fvars_default(
                        mm,
                        &LArray::from_vec(vec![f]),
                        crate::data::vocab::expr2::head_beta(body2),
                    )
                },
            )?;
            fs.push(fv);
        }
        Ok(())
    })?;
    // the monotonicity goals, one per function
    let mut hmonos: Vec<Prod<Expr, Expr>> = Vec::with_capacity(pre_defs.len());
    without_exporting(m, |m| {
        for (i, pre_def) in pre_defs.iter().enumerate() {
            let ty = get_bang(&types, i, || {
                Expr::sort(lean_types::lean::level::Level::zero())
            });
            let f = get_bang(
                &fs,
                i,
                || Expr::sort(lean_types::lean::level::Level::zero()),
            );
            let inst_i = get_bang(&insts_p, i, || {
                Expr::sort(lean_types::lean::level::Level::zero())
            });
            let inst = to_partial_order(m.inner_mut(), inst_i, LOption::some(ty.clone()))?;
            let goal = crate::meta::app_builder::exports::mk_app_opt_m(
                m.inner_mut(),
                nm("Lean.Order.monotone"),
                LArray::from_vec(vec![
                    LOption::some(packed_type.clone()),
                    LOption::some(packed_partial_order_inst.clone()),
                    LOption::some(ty),
                    LOption::some(inst),
                    LOption::some(f),
                ]),
            )?;
            if let Some(term) = hints[i].term_q().get().cloned() {
                // `Term.withSynthesize <| Term.elabTermEnsuringType term goal`: run by
                // `withSynthesizeImp`, its Lean values are the closure's captures (spec 003 FR13)
                let k = lean_obj::closure::Closure::from_monadic_fn_with::<
                    lean_types::monad::TermFamily,
                >(
                    vec![term.into_obj(), goal.clone().into_obj()],
                    0,
                    |m, caps, _| {
                        let stx = Syntax::from_obj(caps[0].clone());
                        let g = Expr::from_obj(caps[1].clone());
                        crate::elab::term::term_elab_m::elab_term_ensuring_type(
                            m,
                            stx,
                            LOption::some(g),
                            false,
                            true,
                            LOption::none(),
                        )
                        .map(|e| e.into_obj())
                        .map_err(|e| e.into_obj())
                    },
                );
                let hmono: Expr =
                    ::lean_obj::retype(crate::elab::synthetic_m_vars::with_synthesize_imp(
                        m,
                        k.into_obj(),
                        lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::No,
                    )?);
                let hmono = m.inner_mut().instantiate_mvars(hmono);
                let mvars =
                    crate::meta::collect_mvars::exports::get_mvars(m.inner_mut(), hmono.clone())?;
                if mvars.is_empty() {
                    hmonos.push(Prod::new(goal, hmono));
                } else {
                    crate::elab::term::term_elab_m::log_unassigned_using_error_infos(
                        m,
                        &mvars,
                        LOption::none(),
                    )?;
                    let s =
                        crate::meta::sorry::exports::mk_sorry(m.inner_mut(), goal.clone(), true)?;
                    hmonos.push(Prod::new(goal, s));
                }
            } else {
                let hmono = crate::meta::tactic_util::exports::mk_fresh_expr_synthetic_opaque_mvar(
                    m.inner_mut(),
                    goal.clone(),
                    Name::anonymous(),
                )?;
                let dn = pre_def.decl_name().clone();
                let msg = msg_cat(vec![
                    text("Could not prove '"),
                    of_name(dn.clone()),
                    text("' to be monotone in its recursive calls:"),
                ]);
                let fk = fail_k(&pre_defs, &fixed_param_perms, &fixed_args);
                if let Err(ex) = crate::tactic::elab::tactic::monotonicity::exports::solve_mono(
                    m.inner_mut(),
                    fk,
                    crate::data::vocab::expr::mvar_id_bang(&hmono),
                ) {
                    return Err(prepend_error(ex, msg));
                }
                let h2 = hmono.clone();
                trace_pf(m, || {
                    msg_cat(vec![
                        text("monotonicity proof for "),
                        of_name(dn),
                        text(": "),
                        of_expr(h2),
                    ])
                })?;
                let hmono = m.inner_mut().instantiate_mvars(hmono);
                hmonos.push(Prod::new(goal, hmono));
            }
        }
        Ok(())
    })?;
    let inst_prod = lean_types::init::prelude::Inhabited::mk(Prod::new(
        Expr::sort(lean_types::lean::level::Level::zero()),
        Expr::sort(lean_types::lean::level::Level::zero()),
    ));
    let packed: lean_types::Prod<Expr, Expr> =
        ::lean_obj::retype(crate::meta::prod_n::exports::gen_mk(
            m.inner_mut(),
            ::lean_obj::retype_ref(&inst_prod),
            mk_mono_pprod_pap().into_obj(),
            ::lean_obj::retype(LArray::from_vec(hmonos)),
        )?);
    let pre_def0 = get_bang(&pre_defs.iter().cloned().collect::<Vec<_>>(), 0, || {
        crate::lean_globals::lean::elab::pre_definition::basic::DEFAULT
            .get()
            .clone()
    });
    let hmono_type = packed.fst().clone();
    let hmono = packed.snd().clone();
    let hmono = crate::elab::pre_definition::basic::erase_rec_app_syntax_expr(
        m.inner_mut().inner_mut(),
        hmono,
    )?;
    let hmono_type = crate::elab::pre_definition::basic::erase_rec_app_syntax_expr(
        m.inner_mut().inner_mut(),
        hmono_type,
    )?;
    // Lean v4.38 (`PartialFixpoint/Main.lean`, lean4#17078): abstract `hmono` as an aux theorem
    // directly and pass `hmonoType.appArg!` as `f` to `mkFixOfMonFun`.
    let hmono = if !crate::data::util::sorry::has_sorry(&hmono) {
        let aux_name = pre_def0.decl_name().clone();
        let ht = hmono_type.clone();
        let hv = hmono.clone();
        crate::elab::pre_definition::basic::with_decl_name_for_aux_naming_meta(
            m.inner_mut(),
            aux_name,
            |mm| {
                crate::meta::closure::mk_aux_theorem(
                    mm,
                    &ht,
                    &hv,
                    true,
                    lean_types::Option::none(),
                    true,
                )
            },
        )?
    } else {
        hmono
    };
    let f_arg = crate::data::vocab::expr::app_arg_bang(&hmono_type);
    let packed_value = crate::meta::order::mk_fix_of_mon_fun(
        m.inner_mut(),
        &packed_type,
        &packed_inst,
        Some(&f_arg),
        &hmono,
    )?;
    let pv = packed_value.clone();
    trace_pf(m, || msg_cat(vec![text("packedValue: "), of_expr(pv)]))?;
    let decl_name = if pre_defs.len() == 1
        && crate::meta::fixed_params::perms_fixed_are_prefix(fixed_param_perms.clone())
    {
        pre_def0.decl_name().clone()
    } else {
        slean_init::core_data::init::prelude::name_append(
            pre_def0.decl_name().clone(),
            nm("mutual"),
        )
    };
    let packed_type2 = mk_forall_fvars_default(m.inner_mut(), &fixed_args, packed_type.clone())?;
    let packed_value2 = mk_lambda_fvars_default(m.inner_mut(), &fixed_args, packed_value)?;
    let pre_def_non_rec = pre_def0
        .clone()
        .with_decl_name(decl_name)
        .with_type(packed_type2)
        .with_value(packed_value2);
    let mut pre_defs_nonrec: Vec<PreDefinition> = Vec::with_capacity(pre_defs.len());
    for (fidx, pre_def) in pre_defs.iter().enumerate() {
        let p = perm(fidx);
        let n = p.len();
        let v = m.inner_mut().forall_telescope_reducing_aux(
            pre_def.r#type().clone(),
            Some(n),
            false,
            false,
            |mm, params, _| {
                let params_arr = LArray::from_vec(
                    params
                        .iter()
                        .cloned()
                        .map(|e| e.into_obj())
                        .collect::<Vec<Obj>>(),
                );
                let fixed: Vec<Expr> = crate::meta::fixed_params::perm_pick_fixed(&p, &params_arr)
                    .iter()
                    .map(|o| Expr::from_obj(o.clone()))
                    .collect();
                let varying: Vec<Expr> =
                    crate::meta::fixed_params::perm_pick_varying(&p, &params_arr)
                        .iter()
                        .map(|o| Expr::from_obj(o.clone()))
                        .collect();
                let us = lean_types::List::from_vec(
                    pre_def_non_rec
                        .level_params()
                        .iter()
                        .map(|n| lean_types::lean::level::Level::param(n.clone()))
                        .collect(),
                );
                let value = Expr::r#const(pre_def_non_rec.decl_name().clone(), us);
                let value = crate::data::vocab::expr::mk_app_n(value, &LArray::from_vec(fixed));
                let value = crate::meta::prod_n::exports::proj(
                    &Nat::from_u64(pre_defs.len() as u64),
                    &Nat::from_u64(fidx as u64),
                    packed_type.clone(),
                    value,
                );
                let value = crate::data::vocab::expr::mk_app_n(value, &LArray::from_vec(varying));
                crate::meta::binding::exports::mk_lambda_fvars(
                    mm,
                    &LArray::from_vec(params.to_vec()),
                    value,
                    false,
                    true,
                    true,
                    true,
                    lean_types::lean::expr::BinderInfo::Implicit,
                )
            },
        )?;
        pre_defs_nonrec.push(pre_def.clone().with_value(v));
    }
    crate::elab::pre_definition::mutual::add_pre_defs_from_unary(
        m,
        doc_ctx.clone(),
        pre_defs.clone(),
        &LArray::from_vec(pre_defs_nonrec),
        pre_def_non_rec.clone(),
        true,
    )?;
    crate::elab::pre_definition::basic::add_and_compile_partial_rec(m, doc_ctx, pre_defs.clone())?;
    let mut cleaned = Vec::with_capacity(pre_defs.len());
    for p in pre_defs.iter() {
        cleaned.push(crate::elab::pre_definition::mutual::clean_pre_def(
            m.inner_mut(),
            p.clone(),
            true,
        )?);
    }
    let cleaned = LArray::from_vec(cleaned);
    let fixpoint_types: Vec<Obj> = hints
        .iter()
        .map(|h| Obj::boxed(h.fixpoint_type() as usize))
        .collect();
    register_eqns_info(
        m.inner_mut(),
        cleaned.clone(),
        pre_def_non_rec.decl_name().clone(),
        fixed_param_perms,
        LArray::from_vec(fixpoint_types),
    )?;
    crate::elab::pre_definition::mutual::add_pre_def_attributes(m, cleaned)?;
    Ok(())
}

/// `prependError msg x`'s handler: an error's message becomes `m!"{msg}{indentD e}"`; internal,
/// interrupt and runtime exceptions pass through.
fn prepend_error(ex: Exception, msg: MessageData) -> Exception {
    use lean_types::lean::exception::{ExceptionApi, ExceptionView};
    if !caught(&ex) {
        return ex;
    }
    match ex.view() {
        ExceptionView::Error { r#ref, msg: e } => Exception::error(
            r#ref.clone(),
            MessageData::compose(msg, crate::data::vocab::message::indent_d(e.clone())),
        ),
        _ => ex,
    }
}
