//! Port of Lean v4.36.0's `src/Lean/Elab/Tactic/Grind/RegisterSymSimp.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): the `register_sym_simp` command.
//!
//! Safe code over lean-types handles; entries from export!.

use crate::m;
use crate::tactic::syntax::{arg, args, get_id};
use crate::tactic_meta::grind_elab::runtime::{Res, stx_is_of_kind};
use lean_obj::{Nat, Obj};
use lean_types::init::prelude::Syntax;
use lean_types::lean::elab::command::StateApi as CommandStateApi;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::message::MessageData;
use lean_types::monad::CommandM;
use lean_types::prelude::*;

crate::name! {
    F_MAX_STEPS = "Lean.Parser.Command.symSimpFieldMaxSteps",
    F_MAX_DISCHARGE_DEPTH = "Lean.Parser.Command.symSimpFieldMaxDischargeDepth",
    F_PRE = "Lean.Parser.Command.symSimpFieldPre",
    F_POST = "Lean.Parser.Command.symSimpFieldPost",
    F_DISCHARGER = "Lean.Parser.Command.symSimpFieldDischarger",
    K_NUM = "num",
}

pub(crate) fn command_env(c: &mut CommandM<'_>) -> LeanEnvironment {
    c.with_state(|s| s.env().clone())
}

/// `modifyEnv f` at `CommandElabM`.
pub(crate) fn command_modify_env(
    c: &mut CommandM<'_>,
    f: impl FnOnce(LeanEnvironment) -> LeanEnvironment,
) {
    c.state().update(|s| {
        let env = s.env().clone();
        s.with_env(f(env))
    });
}

fn throw_error_at<T>(c: &mut CommandM<'_>, r: &Syntax, msg: MessageData) -> Res<T> {
    crate::elab::syntax::throw_error_at_cmd(c, r, msg)
}

/// `validateOptionSimprocSyntax proc?`: the simproc elaborated (and discarded) to check it.
pub fn validate_option_simproc_syntax(c: &mut CommandM<'_>, proc: Option<Syntax>) -> Res<()> {
    let Some(proc) = proc else { return Ok(()) };
    crate::tactic_meta::grind_elab::with_grind_tactic_m::with_grind_tactic_m(
        c,
        vec![proc.into_obj()],
        |t, caps| {
            crate::tactic_meta::grind_elab::simproc_dsl::elab_sym_simproc(
                t,
                Syntax::from_obj(caps[0].clone()),
            )
        },
    )
    .map(drop)
}

/// `validateOptionDischargerSyntax d?`.
pub fn validate_option_discharger_syntax(c: &mut CommandM<'_>, d: Option<Syntax>) -> Res<()> {
    let Some(d) = d else { return Ok(()) };
    crate::tactic_meta::grind_elab::with_grind_tactic_m::with_grind_tactic_m(
        c,
        vec![d.into_obj()],
        |t, caps| {
            crate::tactic_meta::grind_elab::simproc_dsl::elab_sym_discharger(
                t,
                Syntax::from_obj(caps[0].clone()),
            )
        },
    )
    .map(drop)
}

/// `elabRegisterSymSimp`: `register_sym_simp name where fields*`, a `Sym.simp` variant.
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.registerSymSimp",
    decl = "_private.Lean.Elab.Tactic.Grind.RegisterSymSimp.0.Lean.Elab.Command.elabRegisterSymSimp",
    lean_src = "Lean/Elab/Tactic/Grind/RegisterSymSimp.lean:23"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.RegisterSymSimp.0.Lean.Elab.Command.elabRegisterSymSimp",
    boxed
)]
pub fn elab_register_sym_simp(c: &mut CommandM<'_>, stx: &Syntax) -> Res<()> {
    use lean_types::lean::meta::sym::simp::simp_m::{Config, ConfigApi};
    use lean_types::lean::meta::sym::simp::variant::{
        SymSimpVariant, SymSimpVariantApi, SymSimpVariantEntry, SymSimpVariantEntryApi,
    };
    let id = arg(stx, 1);
    let name = get_id(&id);
    if crate::sym::simp::variant::get_sym_simp_variant_q(command_env(c), &name)
        .get()
        .is_some()
    {
        return throw_error_at(
            c,
            &id,
            m!(
                "Sym.simp variant `",
                crate::core::rt::message::of_name(&name),
                "` is already registered"
            ),
        );
    }
    let mut pre: Option<Syntax> = None;
    let mut post: Option<Syntax> = None;
    let mut discharger: Option<Syntax> = None;
    let mut max_steps: Option<Nat> = None;
    let mut max_discharge_depth: Option<Nat> = None;
    for field in args(&arg(stx, 3)).iter() {
        let val = arg(field, 2);
        if stx_is_of_kind(field, F_MAX_STEPS.get()) && stx_is_of_kind(&val, K_NUM.get()) {
            if max_steps.is_some() {
                return throw_error_at(c, field, m!("duplicate `maxSteps` field"));
            }
            max_steps = Some(slean_init::core_data::init::meta::defs::tsyntax_get_nat(
                &lean_types::init::prelude::TSyntax::from_obj(val.clone().into_obj()),
            ));
        } else if stx_is_of_kind(field, F_MAX_DISCHARGE_DEPTH.get())
            && stx_is_of_kind(&val, K_NUM.get())
        {
            if max_discharge_depth.is_some() {
                return throw_error_at(c, field, m!("duplicate `maxDischargeDepth` field"));
            }
            max_discharge_depth = Some(slean_init::core_data::init::meta::defs::tsyntax_get_nat(
                &lean_types::init::prelude::TSyntax::from_obj(val.clone().into_obj()),
            ));
        } else if stx_is_of_kind(field, F_PRE.get()) {
            if pre.is_some() {
                return throw_error_at(c, field, m!("duplicate `pre` field"));
            }
            pre = Some(val);
        } else if stx_is_of_kind(field, F_POST.get()) {
            if post.is_some() {
                return throw_error_at(c, field, m!("duplicate `post` field"));
            }
            post = Some(val);
        } else if stx_is_of_kind(field, F_DISCHARGER.get()) {
            if discharger.is_some() {
                return throw_error_at(c, field, m!("duplicate `discharger` field"));
            }
            discharger = Some(val);
        } else {
            return throw_error_at(c, field, m!("unexpected field"));
        }
    }
    validate_option_simproc_syntax(c, pre.clone())?;
    validate_option_simproc_syntax(c, post.clone())?;
    validate_option_discharger_syntax(c, discharger.clone())?;
    let config = Config::mk(
        max_steps.unwrap_or_else(|| Nat::small(100_000)),
        max_discharge_depth.unwrap_or_else(|| Nat::small(2)),
    );
    let variant = SymSimpVariant::mk(
        lean_types::Option::from_option(pre),
        lean_types::Option::from_option(post),
        lean_types::Option::from_option(discharger),
        config,
    );
    let entry = SymSimpVariantEntry::mk(name, variant);
    let ext = lean_types::lean::scoped_env_extension::ScopedEnvExtension::<
        Obj,
        SymSimpVariantEntry,
        Obj,
    >::from_obj(
        crate::lean_globals::lean::meta::sym::simp::variant::SYM_SIMP_VARIANT_EXTENSION
            .get()
            .clone(),
    );
    command_modify_env(c, |env| {
        crate::env::scoped_env_extension::add_entry(ext, env, entry)
    });
    Ok(())
}

/// The export of `validateOptionSimprocSyntax`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.RegisterSymSimp.0.Lean.Elab.Command.validateOptionSimprocSyntax",
    boxed
)]
pub fn entry_validate_option_simproc_syntax(
    c: &mut CommandM<'_>,
    proc: lean_types::Option<Syntax>,
) -> Res<()> {
    validate_option_simproc_syntax(c, proc.get().cloned())
}

/// The export of `validateOptionDischargerSyntax`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.RegisterSymSimp.0.Lean.Elab.Command.validateOptionDischargerSyntax",
    boxed
)]
pub fn entry_validate_option_discharger_syntax(
    c: &mut CommandM<'_>,
    d: lean_types::Option<Syntax>,
) -> Res<()> {
    validate_option_discharger_syntax(c, d.get().cloned())
}
