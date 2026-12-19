//! Port of Lean v4.36.0's `src/Lean/Elab/Tactic/Grind/RegisterSymDSimp.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): the `register_sym_dsimp` command.
//!
//! Safe code over lean-types handles; entries from export!.

use crate::m;
use crate::tactic::syntax::{arg, args, get_id};
use crate::tactic_meta::grind_elab::register_sym_simp::{command_env, command_modify_env};
use crate::tactic_meta::grind_elab::runtime::{Res, stx_is_of_kind};
use lean_obj::{Nat, Obj};
use lean_types::init::prelude::Syntax;
use lean_types::lean::message::MessageData;
use lean_types::monad::CommandM;
use lean_types::prelude::*;

crate::name! {
    F_MAX_STEPS = "Lean.Parser.Command.symDSimpFieldMaxSteps",
    F_PRE = "Lean.Parser.Command.symDSimpFieldPre",
    F_POST = "Lean.Parser.Command.symDSimpFieldPost",
    K_NUM = "num",
}

fn throw_error_at<T>(c: &mut CommandM<'_>, r: &Syntax, msg: MessageData) -> Res<T> {
    crate::elab::syntax::throw_error_at_cmd(c, r, msg)
}

/// `validateOptionDSimprocSyntax proc?`: the dsimproc elaborated (and discarded) to check it.
pub fn validate_option_d_simproc_syntax(c: &mut CommandM<'_>, proc: Option<Syntax>) -> Res<()> {
    let Some(proc) = proc else { return Ok(()) };
    crate::tactic_meta::grind_elab::with_grind_tactic_m::with_grind_tactic_m(
        c,
        vec![proc.into_obj()],
        |t, caps| {
            crate::tactic_meta::grind_elab::simproc_dsl::elab_sym_d_simproc(
                t,
                Syntax::from_obj(caps[0].clone()),
            )
        },
    )
    .map(drop)
}

/// `elabRegisterSymDSimp`: `register_sym_dsimp name where fields*`, a `Sym.dsimp` variant.
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.registerSymDSimp",
    decl = "_private.Lean.Elab.Tactic.Grind.RegisterSymDSimp.0.Lean.Elab.Command.elabRegisterSymDSimp",
    lean_src = "Lean/Elab/Tactic/Grind/RegisterSymDSimp.lean:19"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.RegisterSymDSimp.0.Lean.Elab.Command.elabRegisterSymDSimp",
    boxed
)]
pub fn elab_register_sym_d_simp(c: &mut CommandM<'_>, stx: &Syntax) -> Res<()> {
    use lean_types::lean::meta::sym::d_simp::d_simp_m::{Config, ConfigApi};
    use lean_types::lean::meta::sym::d_simp::variant::{
        SymDSimpVariant, SymDSimpVariantApi, SymDSimpVariantEntry, SymDSimpVariantEntryApi,
    };
    let id = arg(stx, 1);
    let name = get_id(&id);
    if crate::sym::d_simp::variant::get_sym_d_simp_variant_q(command_env(c), &name)
        .get()
        .is_some()
    {
        return throw_error_at(
            c,
            &id,
            m!(
                "Sym.dsimp variant `",
                crate::core::rt::message::of_name(&name),
                "` is already registered"
            ),
        );
    }
    let mut pre: Option<Syntax> = None;
    let mut post: Option<Syntax> = None;
    let mut max_steps: Option<Nat> = None;
    for field in args(&arg(stx, 3)).iter() {
        let val = arg(field, 2);
        if stx_is_of_kind(field, F_MAX_STEPS.get()) && stx_is_of_kind(&val, K_NUM.get()) {
            if max_steps.is_some() {
                return throw_error_at(c, field, m!("duplicate `maxSteps` field"));
            }
            max_steps = Some(slean_init::core_data::init::meta::defs::tsyntax_get_nat(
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
        } else {
            return throw_error_at(c, field, m!("unexpected field"));
        }
    }
    validate_option_d_simproc_syntax(c, pre.clone())?;
    validate_option_d_simproc_syntax(c, post.clone())?;
    // `{ maxSteps := maxSteps?.getD 100_000 }` (`instances := false`)
    let config = Config::mk(max_steps.unwrap_or_else(|| Nat::small(100_000)), false);
    let variant = SymDSimpVariant::mk(
        lean_types::Option::from_option(pre),
        lean_types::Option::from_option(post),
        config,
    );
    let entry = SymDSimpVariantEntry::mk(name, variant);
    let ext = lean_types::lean::scoped_env_extension::ScopedEnvExtension::<
        Obj,
        SymDSimpVariantEntry,
        Obj,
    >::from_obj(
        crate::lean_globals::lean::meta::sym::d_simp::variant::SYM_D_SIMP_VARIANT_EXTENSION
            .get()
            .clone(),
    );
    command_modify_env(c, |env| {
        crate::env::scoped_env_extension::add_entry(ext, env, entry)
    });
    Ok(())
}

/// The export of `validateOptionDSimprocSyntax`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.RegisterSymDSimp.0.Lean.Elab.Command.validateOptionDSimprocSyntax",
    boxed
)]
pub fn entry_validate_option_d_simproc_syntax(
    c: &mut CommandM<'_>,
    proc: lean_types::Option<Syntax>,
) -> Res<()> {
    validate_option_d_simproc_syntax(c, proc.get().cloned())
}
