//! Port of Lean v4.36.0's `src/Lean/Elab/PreDefinition/WF/Main.lean` (Copyright Lean FRO, LLC,
//! Apache 2.0): `wfRecursion`, a clique defined by well-founded recursion: packed into one
//! unary function, its relation elaborated or guessed, the fixpoint built with `WF.fix`, then
//! the user's functions defined from it with their unfolding equations.

use crate::core::rt::CoreOps;
use crate::elab::options::name_of;
use crate::elab::pre_definition::basic::DocCtx;
use crate::elab::term::term_elab_m::with_meta_ctx;
use lean_obj::{LArray, LString, Nat, Value};
use lean_types::init::prelude::{InhabitedApi, Name, Syntax};
use lean_types::lean::elab::attributes::AttributeView;
use lean_types::lean::elab::decl_modifiers::ModifiersApi;
use lean_types::lean::elab::def_view::DefKind;
use lean_types::lean::elab::pre_definition::basic::{PreDefinition, PreDefinitionApi};
use lean_types::lean::elab::pre_definition::fixed_params::FixedParamPermsApi;
use lean_types::lean::elab::pre_definition::termination_hint::{DecreasingBy, TerminationHintsApi};
use lean_types::lean::elab::pre_definition::termination_measure::TerminationMeasure;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::lean::meta::args_packer::basic::{ArgsPacker, ArgsPackerApi};
use lean_types::monad::{MetaM, TermFamily, TermM};
use lean_types::{Option as LOption, OptionApi};

type R<T> = Result<T, Exception>;

lean_obj::import! {
    /// `WF.mkFix preDef prefixArgs argsPacker wfRel funNames decrTactics`.
    fn mk_fix(m: &mut TermM<'_>, pre_def: PreDefinition, prefix_args: LArray<Expr>, args_packer: ArgsPacker, wf_rel: Expr, fun_names: LArray<Name>, decr_tactics: LArray<LOption<DecreasingBy>>) -> R<Expr> = "l_Lean_Elab_WF_mkFix"(pre_def, prefix_args, args_packer, wf_rel, fun_names, decr_tactics, m..6);
    /// `WF.isNatLtWF wfRel`.
    fn is_nat_lt_wf(m: &mut MetaM<'_>, wf_rel: Expr) -> R<LOption<Expr>> = "l_Lean_Elab_WF_isNatLtWF"(wf_rel, m..4);
    /// `toString (n : Name)` (`Name.toString n (escape := true)`), as compiled code specializes it.
    fn name_to_string(n: Name, escape: bool) -> LString = "l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0";
}

/// An `m!` literal chunk: `stringToMessageData s`.
fn text(s: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(s))
}

fn msg_cat(parts: Vec<MessageData>) -> MessageData {
    let mut it = parts.into_iter();
    let first = it.next().unwrap_or_else(|| text(""));
    it.fold(first, MessageData::compose)
}

/// `trace[Elab.definition.wf] msg`.
fn trace_wf(m: &mut TermM<'_>, msg: impl FnOnce() -> MessageData) -> R<()> {
    crate::core::rt::trace::trace(m, &name_of(&["Elab", "definition", "wf"]), msg)
}

/// `throwError msg` in `TermElabM` (message context and macro stack).
fn throw_error<T>(m: &mut TermM<'_>, msg: MessageData) -> R<T> {
    crate::elab::term::term_elab_m::throw_error_spec(m, msg)?;
    unreachable!("throwError returned")
}

/// `withoutModifyingEnv x` in `TermElabM`: `x` runs on the environment with its asynchronous
/// prefix unlocked, the environment restored afterwards whatever happens.
fn without_modifying_env<T>(m: &mut TermM<'_>, x: impl FnOnce(&mut TermM<'_>) -> R<T>) -> R<T> {
    let saved = m.inner().inner().env().clone();
    let unlocked = crate::env::environment::unlock_async(saved.clone());
    crate::elab::port_util::meta_modify_env(m.inner_mut(), |_| unlocked);
    let r = x(m);
    crate::elab::port_util::meta_modify_env(m.inner_mut(), |_| saved);
    r
}

/// `withoutModifyingEnv' x` in `TermElabM`: also the environment `x` left.
fn without_modifying_env_prime<T>(
    m: &mut TermM<'_>,
    x: impl FnOnce(&mut TermM<'_>) -> R<T>,
) -> R<(T, lean_types::lean::environment::LeanEnvironment)> {
    let env = m.inner().inner().env().clone();
    let r = x(m).map(|a| (a, m.inner().inner().env().clone()));
    crate::elab::port_util::meta_modify_env(m.inner_mut(), |_| env);
    r
}

/// `withoutExporting x` in `TermElabM`.
fn without_exporting<T>(m: &mut TermM<'_>, x: impl FnOnce(&mut TermM<'_>) -> R<T>) -> R<T> {
    use lean_types::lean::environment::{EnvironmentHeaderApi, LeanEnvironmentApi};
    let env = m.inner().inner().env().clone();
    let old = env.is_exporting();
    if !crate::env::environment::header(&env).is_module() || !old {
        return x(m);
    }
    crate::elab::port_util::meta_modify_env(m.inner_mut(), |env| {
        crate::env::environment::set_exporting(env, false)
    });
    let r = x(m);
    crate::elab::port_util::meta_modify_env(m.inner_mut(), |env| {
        crate::env::environment::set_exporting(env, old)
    });
    r
}

fn decl_names(pre_defs: &LArray<PreDefinition>) -> LArray<Name> {
    LArray::from_vec(pre_defs.iter().map(|p| p.decl_name().clone()).collect())
}

/// `preDefs[0]!`.
fn first_pre_def(pre_defs: &LArray<PreDefinition>) -> PreDefinition {
    match pre_defs.get(0) {
        Some(p) => p.clone(),
        None => lean_types::externs::init::prelude::panic_core(
            &lean_types::init::prelude::Inhabited::mk(
                crate::lean_globals::lean::elab::pre_definition::basic::DEFAULT
                    .get()
                    .clone(),
            ),
            LString::new("Error: index out of bounds"),
        ),
    }
}

/// `wfRecursion docCtx preDefs termMeasure?s`.
#[lean_obj::lean_export("Lean.Elab.wfRecursion", boxed)]
pub fn wf_recursion(
    m: &mut TermM<'_>,
    doc_ctx: DocCtx,
    pre_defs: LArray<PreDefinition>,
    term_measure_qs: LArray<LOption<TerminationMeasure>>,
) -> R<()> {
    // `termMeasure?s.mapM id`: all or none, as `elabTerminationByHints` checked
    let term_measures_q: Option<LArray<TerminationMeasure>> = term_measure_qs
        .iter()
        .map(|t| t.get().cloned())
        .collect::<Option<Vec<_>>>()
        .map(LArray::from_vec);
    let mut floated = Vec::with_capacity(pre_defs.len());
    for p in pre_defs.iter() {
        let value = crate::elab::pre_definition::wf::float_rec_app::float_rec_app(
            m.inner_mut().inner_mut(),
            p.value().clone(),
        )?;
        floated.push(p.clone().with_value(value));
    }
    let pre_defs = LArray::from_vec(floated);
    let (fixed_param_perms, args_packer, unary_pre_def) = without_modifying_env(m, |m| {
        for p in pre_defs.iter() {
            crate::elab::pre_definition::basic::add_as_axiom(m.inner_mut(), p)?;
        }
        let fixed_param_perms = crate::elab::pre_definition::fixed_params::get_fixed_param_perms(
            m.inner_mut(),
            pre_defs.clone(),
        )?;
        let mut var_namess = Vec::with_capacity(pre_defs.len());
        for (i, p) in pre_defs.iter().enumerate() {
            var_namess.push(
                crate::sym::elab::pre_definition::wf::pack_mutual::entry_varying_var_names(
                    m.inner_mut(),
                    fixed_param_perms.clone(),
                    Nat::from_u64(i as u64),
                    p.clone(),
                )?,
            );
        }
        for (var_names, p) in var_namess.iter().zip(pre_defs.iter()) {
            if var_names.is_empty() {
                let msg = msg_cat(vec![
                    text("well-founded recursion cannot be used, `"),
                    crate::data::vocab::message::message_of_name(p.decl_name().clone()),
                    text("` does not take any (non-fixed) arguments"),
                ]);
                return throw_error(m, msg);
            }
        }
        let args_packer = ArgsPacker::mk(LArray::from_vec(var_namess));
        let num_section_vars = first_pre_def(&pre_defs).num_section_vars().clone();
        let names = decl_names(&pre_defs);
        let mut unfolded = Vec::with_capacity(pre_defs.len());
        for p in pre_defs.iter() {
            let value = crate::meta::transform::exports::unfold_if_arg_is_app_of(
                m.inner_mut().inner_mut(),
                names.clone(),
                num_section_vars.clone(),
                p.value().clone(),
            )?;
            unfolded.push(p.clone().with_value(value));
        }
        let unary_pre_def = crate::sym::elab::pre_definition::wf::pack_mutual::entry_pack_mutual(
            m.inner_mut(),
            fixed_param_perms.clone(),
            args_packer.clone(),
            LArray::from_vec(unfolded),
        )?;
        Ok((fixed_param_perms, args_packer, unary_pre_def))
    })?;
    trace_wf(m, || {
        msg_cat(vec![
            text("unaryPreDef:"),
            crate::data::vocab::message::indent_d(
                crate::data::vocab::message_format::of_expr_port(unary_pre_def.value().clone()),
            ),
        ])
    })?;
    let (unary_pre_def_processed, wf_preprocess_proof) = without_modifying_env(m, |m| {
        crate::elab::pre_definition::basic::add_as_axiom(m.inner_mut(), &unary_pre_def)?;
        let result = crate::sym::elab::pre_definition::wf::preprocess::preprocess(
            m.inner_mut(),
            unary_pre_def.value().clone(),
        )?;
        use lean_types::lean::meta::tactic::simp::types::ResultApi;
        let processed = unary_pre_def.clone().with_value(result.expr().clone());
        Ok((processed, result))
    })?;
    // (Lean traces `unaryPreDef.value` here, not the processed one.)
    trace_wf(m, || {
        msg_cat(vec![
            text("unaryPreDefProcessed:"),
            crate::data::vocab::message::indent_d(
                crate::data::vocab::message_format::of_expr_port(unary_pre_def.value().clone()),
            ),
        ])
    })?;
    let wf = match term_measures_q {
        Some(tms) => tms,
        None => without_exporting(m, |m| {
            crate::sym::elab::pre_definition::wf::guess_lex::guess_lex(
                m.inner_mut(),
                pre_defs.clone(),
                unary_pre_def_processed.clone(),
                fixed_param_perms.clone(),
                args_packer.clone(),
            )
        })?,
    };
    let num_fixed = fixed_param_perms.num_fixed().to_u64().unwrap_or(u64::MAX) as usize;
    let (ctx, fixed_args, ty) = crate::elab::port_util::forall_bounded_telescope_ctx(
        m.inner_mut(),
        unary_pre_def.r#type().clone(),
        Some(num_fixed),
        false,
        false,
    )?;
    let pre_def_non_rec = with_meta_ctx(m, &ctx, |m| -> R<PreDefinition> {
        let ty = crate::meta::meta_basic::exports::whnf_forall(m.inner_mut(), ty)?;
        let ExprView::ForallE { binder_type, .. } = ty.view() else {
            let msg = msg_cat(vec![
                text("wfRecursion: expected unary function type: "),
                crate::data::vocab::message_format::of_expr_port(ty.clone()),
            ]);
            return throw_error(m, msg);
        };
        let packed_arg_type = binder_type.clone();
        // run by `elabWFRel` before it returns (a scoped closure, spec 003 FR13)
        let (k, _scope_k) = {
            let pre_defs = pre_defs.clone();
            let unary_pre_def = unary_pre_def.clone();
            let unary_pre_def_processed = unary_pre_def_processed.clone();
            let fixed_args = fixed_args.clone();
            let args_packer = args_packer.clone();
            crate::elab::scoped::scoped_monadic_fn::<TermFamily>(1, move |m, args| {
                let wf_rel = Expr::cast_ref(&args[0]).clone();
                wf_rel_k(
                    m,
                    &pre_defs,
                    &unary_pre_def,
                    &unary_pre_def_processed,
                    &fixed_args,
                    &args_packer,
                    wf_rel,
                )
                .map(Value::into_obj)
                .map_err(Value::into_obj)
            })
        };
        ::lean_obj::retype_result(crate::sym::elab::pre_definition::wf::rel::elab_wf_rel(
            m,
            decl_names(&pre_defs),
            unary_pre_def.decl_name().clone(),
            fixed_param_perms.clone(),
            fixed_args.clone(),
            args_packer.clone(),
            packed_arg_type,
            wf,
            k.into_obj(),
        ))
    })?;
    trace_wf(m, || {
        msg_cat(vec![
            text(">> "),
            crate::data::vocab::message::message_of_name(pre_def_non_rec.decl_name().clone()),
            text(" :=\n"),
            crate::data::vocab::message_format::of_expr_port(pre_def_non_rec.value().clone()),
        ])
    })?;
    let pre_defs_nonrec =
        crate::sym::elab::pre_definition::wf::pack_mutual::entry_pre_defs_from_unary_non_rec(
            m.inner_mut(),
            fixed_param_perms.clone(),
            args_packer.clone(),
            pre_defs.clone(),
            pre_def_non_rec.clone(),
        )?;
    crate::elab::pre_definition::mutual::add_pre_defs_from_unary(
        m,
        doc_ctx.clone(),
        pre_defs.clone(),
        &pre_defs_nonrec,
        pre_def_non_rec.clone(),
        false,
    )?;
    crate::elab::pre_definition::basic::add_and_compile_partial_rec(m, doc_ctx, pre_defs.clone())?;
    let unary_pre_def =
        crate::elab::pre_definition::mutual::clean_pre_def(m.inner_mut(), unary_pre_def, false)?;
    let mut cleaned = Vec::with_capacity(pre_defs.len());
    for p in pre_defs.iter() {
        cleaned.push(crate::elab::pre_definition::mutual::clean_pre_def(
            m.inner_mut(),
            p.clone(),
            false,
        )?);
    }
    let pre_defs = LArray::from_vec(cleaned);
    let non_rec_name = pre_def_non_rec.decl_name().clone();
    crate::sym::elab::pre_definition::wf::eqns::entry_register_eqns_info(
        m.inner_mut(),
        pre_defs.clone(),
        non_rec_name.clone(),
        fixed_param_perms,
        args_packer,
    )?;
    crate::meta::completion_name::exports::mark_as_recursive(
        m.inner_mut().inner_mut(),
        unary_pre_def.decl_name().clone(),
    )?;
    if !crate::meta::infer_type::exports::is_prop(m.inner_mut(), unary_pre_def.r#type().clone())? {
        crate::sym::elab::pre_definition::wf::unfold::mk_unfold_eq(
            m.inner_mut(),
            unary_pre_def.clone(),
            non_rec_name.clone(),
            wf_preprocess_proof,
        )?;
    }
    for p in pre_defs.iter() {
        if lean_types::externs::init::prelude::name_beq(p.decl_name(), &non_rec_name) {
            continue;
        }
        if p.kind() == DefKind::Theorem {
            continue;
        }
        if crate::meta::infer_type::exports::is_prop(m.inner_mut(), p.r#type().clone())? {
            continue;
        }
        crate::sym::elab::pre_definition::wf::unfold::mk_binary_unfold_eq(
            m.inner_mut(),
            p.clone(),
            non_rec_name.clone(),
        )?;
    }
    // before `addPreDefAttributes` enables realizations for the top-level functions, which may
    // use realizations on `preDefNonRec`
    crate::env::core_m_ops::core_enable_realizations_for_const(
        m.inner_mut().inner_mut(),
        non_rec_name,
    )?;
    crate::elab::pre_definition::mutual::add_pre_def_attributes(m, pre_defs)
}

/// `elabWFRel`'s continuation in `wfRecursion`: the fixpoint over the elaborated relation.
fn wf_rel_k(
    m: &mut TermM<'_>,
    pre_defs: &LArray<PreDefinition>,
    unary_pre_def: &PreDefinition,
    unary_pre_def_processed: &PreDefinition,
    fixed_args: &LArray<Expr>,
    args_packer: &ArgsPacker,
    wf_rel: Expr,
) -> R<PreDefinition> {
    trace_wf(m, || {
        msg_cat(vec![
            text("wfRel: "),
            crate::data::vocab::message_format::of_expr_port(wf_rel.clone()),
        ])
    })?;
    let use_nat_rec = is_nat_lt_wf(m.inner_mut(), wf_rel.clone())?.get().is_some();
    // likely unwanted reducibility attributes
    if !use_nat_rec {
        for p in pre_defs.iter() {
            for a in p.modifiers().attrs().iter() {
                let AttributeView { name, stx, .. } = a.view();
                let reducible = name_of(&["reducible"]);
                let semireducible = name_of(&["semireducible"]);
                if lean_types::externs::init::prelude::name_beq(name, &reducible)
                    || lean_types::externs::init::prelude::name_beq(name, &semireducible)
                {
                    let s = format!(
                        "marking functions defined by well-founded recursion as `{}` is not effective",
                        name_to_string(name.clone(), true).as_str()
                    );
                    let stx: Syntax = stx.clone();
                    crate::core::rt::log::log_warning_at(
                        m,
                        &stx,
                        crate::data::vocab::message_format::string_to_message_data_port(
                            LString::new(&s),
                        ),
                    )?;
                }
            }
        }
    }
    let (value, env_new) = without_modifying_env_prime(m, |m| {
        crate::elab::pre_definition::basic::add_as_axiom(m.inner_mut(), unary_pre_def)?;
        let decr: Vec<LOption<DecreasingBy>> = pre_defs
            .iter()
            .map(|p| p.termination().decreasing_by_q().clone())
            .collect();
        let value = mk_fix(
            m,
            unary_pre_def_processed.clone(),
            fixed_args.clone(),
            args_packer.clone(),
            wf_rel.clone(),
            decl_names(pre_defs),
            LArray::from_vec(decr),
        )?;
        crate::elab::pre_definition::basic::erase_rec_app_syntax_expr(
            m.inner_mut().inner_mut(),
            value,
        )
    })?;
    // `mkFix` runs `decreasing_tactic`, which may add auxiliary theorems
    let value = crate::meta::transform::exports::unfold_decls_from(
        m.inner_mut().inner_mut(),
        env_new.clone(),
        value,
    )?;
    // remember the tactics it invoked
    crate::elab::port_util::meta_modify_env(m.inner_mut(), |env| {
        crate::env::extra_mod_uses::copy_extra_mod_uses(env_new, env)
    });
    Ok(unary_pre_def_processed.clone().with_value(value))
}
