//! Port of Lean v4.36.0's `src/Lean/Linter/Extra/DupNamespace.lean` (Copyright Lean FRO,
//! Apache 2.0) on lean-obj's safe API: the off-by-default `linter.extra.dupNamespace`, which flags
//! declarations whose names repeat a namespace component (`Nat.Nat.foo`).

#![forbid(unsafe_code)]

use crate::core::rt::names::name;
use lean_obj::{LArray, LString, Obj};
use lean_types::init::prelude::{Name, NameView, Syntax};
use lean_types::lean::exception::Exception;
use lean_types::lean::linter::init::LinterOptions;
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::monad::CommandM;
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;

lean_obj::import! {
    /// `PersistentEnvExtension.getState` (its type arguments erased).
    fn get_state(inst: Obj, ext: &Obj, env: lean_types::lean::environment::LeanEnvironment, async_mode: &Obj, level: Obj, b: u8) -> Obj =
        "l_Lean_PersistentEnvExtension_getState___redArg";
    /// `MessageData.andList xs`.
    fn and_list(xs: lean_types::List<MessageData>) -> MessageData = "l_Lean_MessageData_andList";
}

/// A generic `CommandElabM` action (built over CommandElabM's instances) run on the handle.
fn run_command_action<T: lean_obj::Value>(m: &mut CommandM<'_>, act: Obj) -> R<T> {
    <lean_obj::closure::Closure as lean_obj::Value>::from_obj(act)
        .call(m, Vec::new())
        .map(lean_obj::Value::from_obj)
        .map_err(lean_obj::Value::from_obj)
}

/// `getLinterOptions` at `CommandElabM` (the generic function over CommandElabM's instances).
fn get_linter_options(m: &mut CommandM<'_>) -> R<LinterOptions> {
    let act = crate::elab::linter::init::get_linter_options_generic(
        crate::lean_globals::lean::elab::command::INST_MONAD_COMMAND_ELAB_M.get(),
        crate::lean_globals::lean::elab::command::INST_MONAD_OPTIONS_COMMAND_ELAB_M.get(),
        crate::lean_globals::lean::elab::command::INST_MONAD_ENV_COMMAND_ELAB_M.get(),
    );
    run_command_action(m, act)
}

/// `logLint linterOption stx msg` at `CommandElabM` (the generic function over CommandElabM's
/// instances).
fn log_lint(m: &mut CommandM<'_>, opt: Obj, stx: Syntax, msg: MessageData) -> R<Obj> {
    let act = crate::elab::linter::init::log_lint_generic(
        crate::lean_globals::lean::elab::command::INST_MONAD_COMMAND_ELAB_M.get().clone(),
        crate::lean_globals::lean::elab::command::INST_MONAD_LOG_COMMAND_ELAB_M.get().clone(),
        crate::lean_globals::lean::elab::command::INST_ADD_MESSAGE_CONTEXT_COMMAND_ELAB_M.get().clone(),
        crate::lean_globals::lean::elab::command::INST_MONAD_OPTIONS_COMMAND_ELAB_M.get().clone(),
        <lean_types::lean::data::options::Option<lean_types::Boxed<bool>> as lean_obj::Value>::cast_ref(&opt),
        stx,
        msg,
    );
    run_command_action(m, act)
}

lean_obj::global! {
    /// `linter.extra.dupNamespace : Lean.Option Bool`.
    pub static LINTER_DUP_NAMESPACE: Obj = "l_Lean_Linter_Extra_linter_extra_dupNamespace";
    /// `declRangeExt : MapDeclarationExtension DeclarationRanges`.
    pub static DECL_RANGE_EXT: Obj = "l_Lean_declRangeExt";
}

fn s(t: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(t))
}

fn cat(parts: Vec<MessageData>) -> MessageData {
    parts.into_iter().reduce(MessageData::compose).unwrap()
}

/// `getNamesFrom pos` (at `CommandElabM`): identifiers for the declarations whose syntax starts at
/// or after `pos`, positioned at their selection ranges.
pub fn get_names_from(
    m: &mut CommandM<'_>,
    pos: &lean_types::init::prelude::PosRaw,
) -> Vec<Syntax> {
    use lean_types::init::prelude::PosRawApi as _;
    use lean_types::lean::data::declaration_range::{
        DeclarationRangeApi as _, DeclarationRanges, DeclarationRangesApi as _,
    };
    use lean_types::lean::elab::command::{ContextApi as _, StateApi as _};
    use lean_types::lean::syntax::{Range, RangeApi as _};
    let env = m.with_state(|st| st.env().clone());
    let fm = m.ctx().file_map().clone();
    let drs = get_state(
        Obj::boxed(1),
        DECL_RANGE_EXT.get(),
        env,
        &Obj::boxed(1),
        Obj::boxed(0),
        0,
    );
    slean_rt::containers::tree_map::raw::foldl(&drs, Vec::new(), |mut nms, k, v| {
        let nm = Name::from_obj(k.clone());
        let rgs = DeclarationRanges::from_obj(v.clone());
        let start = crate::data::data::position::of_position(&fm, rgs.range().pos().clone());
        if pos.byte_idx() <= start.byte_idx() {
            let p1 =
                crate::data::data::position::of_position(&fm, rgs.selection_range().pos().clone());
            let p2 = crate::data::data::position::of_position(
                &fm,
                rgs.selection_range().end_pos().clone(),
            );
            let r = crate::data::vocab::syntax::of_range(Range::mk(p1, p2), true);
            nms.push(
                slean_init::core_data::init::meta::defs::mk_ident_from(&r, nm, false)
                    .raw()
                    .clone(),
            );
        }
        nms
    })
}

/// `getAliasSyntax stx` (at `CommandElabM`): for an `export ns (ids*)` command, identifiers for the
/// exported names in the current namespace.
pub fn get_alias_syntax(m: &mut CommandM<'_>, stx: &Syntax) -> R<Vec<Syntax>> {
    use lean_types::lean::elab::command::scope::ScopeApi as _;
    let mut aliases = Vec::new();
    if slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx.clone(),
        &name(&["Lean", "Parser", "Command", "export"]),
    ) {
        let ids = slean_init::core_data::init::prelude::syntax_get_args(
            &slean_init::core_data::init::prelude::syntax_get_arg(stx, &lean_obj::Nat::small(3)),
        );
        let ns = scope(m).curr_namespace().clone();
        for id in ids.iter() {
            let n = slean_init::core_data::init::meta::defs::tsyntax_get_id(
                &lean_types::init::prelude::TSyntax::from_obj(id.clone().into_obj()),
            );
            let range = crate::data::vocab::syntax::get_range_q(id, false)
                .get()
                .cloned()
                .unwrap_or_else(|| {
                    use lean_types::init::prelude::{PosRaw, PosRawApi as _};
                    use lean_types::lean::syntax::{Range, RangeApi as _};
                    Range::mk(
                        PosRaw::mk(lean_obj::Nat::small(0)),
                        PosRaw::mk(lean_obj::Nat::small(0)),
                    )
                });
            let r = crate::data::vocab::syntax::of_range(range, true);
            aliases.push(
                slean_init::core_data::init::meta::defs::mk_ident_from(
                    &r,
                    slean_init::core_data::init::prelude::name_append(ns.clone(), n),
                    false,
                )
                .raw()
                .clone(),
            );
        }
    }
    Ok(aliases)
}

fn components(n: &Name) -> Vec<Name> {
    crate::data::data::name::components(n.clone())
        .iter()
        .cloned()
        .collect()
}

/// `dupNamespace.run`'s body (`dupNamespace._lam_1`, under `withSetOptionIn`).
pub fn run(m: &mut CommandM<'_>, stx: &Syntax) -> R<()> {
    use lean_types::lean::elab::command::scope::ScopeApi as _;
    let lo = get_linter_options(m)?;
    if !crate::elab::linter::init::get_linter_value(
        &name(&["linter", "extra", "dupNamespace"]),
        false,
        &lo,
    ) {
        return Ok(());
    }
    let mut aliases = Vec::new();
    let export = name(&["Lean", "Parser", "Command", "export"]);
    if let Some(exp) = crate::elab::linter::info_util::syntax_find(stx, &|s: &Syntax| {
        slean_init::core_data::init::prelude::syntax_is_of_kind(s.clone(), &export)
    }) {
        aliases = get_alias_syntax(m, &exp)?;
    }
    let pos = slean_init::core_data::init::prelude::syntax_get_pos_q(stx, false)
        .get()
        .cloned()
        .unwrap_or_else(|| {
            use lean_types::init::prelude::{PosRaw, PosRawApi as _};
            PosRaw::mk(lean_obj::Nat::small(0))
        });
    let mut ids = get_names_from(m, &pos);
    ids.extend(aliases);
    for id in ids {
        let decl_name = slean_init::core_data::init::meta::defs::tsyntax_get_id(
            &lean_types::init::prelude::TSyntax::from_obj(id.clone().into_obj()),
        );
        if slean_init::core_data::init::prelude::name_has_macro_scopes(&decl_name)
            || crate::core::private_name::is_private_name(&decl_name)
        {
            continue;
        }
        let nm = components(&decl_name);
        let opts = scope(m).opts().clone();
        let consecutive = crate::elab::linter::init::get_bool(
            &opts,
            &name(&["linter", "extra", "dupNamespace", "consecutiveOnly"]),
            true,
        );
        let duplicated: Vec<Name> = if consecutive {
            nm.iter()
                .zip(nm.iter().skip(1))
                .filter(|(x, y)| x == y)
                .map(|(x, _)| x.clone())
                .collect()
        } else {
            let mut out: Vec<Name> = Vec::new();
            for c in nm
                .iter()
                .filter(|c| nm.iter().filter(|d| d == c).count() > 1)
            {
                if !out.contains(c) {
                    out.push(c.clone());
                }
            }
            out
        };
        let full = crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), true);
        match duplicated.as_slice() {
            [] => continue,
            [ns] => {
                let msg = cat(vec![
                    s("The namespace `"),
                    crate::data::vocab::message::message_of_name(ns.clone()),
                    s("` is duplicated in the declaration `"),
                    full,
                    s("`."),
                ]);
                log_lint(m, LINTER_DUP_NAMESPACE.get().clone(), id.clone(), msg)?;
            }
            _ => {
                let items: Vec<MessageData> = duplicated
                    .iter()
                    .map(|d| {
                        cat(vec![
                            s("`"),
                            crate::data::vocab::message::message_of_name(d.clone()),
                            s("`"),
                        ])
                    })
                    .collect();
                let ns = and_list(lean_types::List::from_vec(items));
                let msg = cat(vec![
                    s("The namespaces "),
                    ns,
                    s(" are duplicated in the declaration `"),
                    full,
                    s("`."),
                ]);
                log_lint(m, LINTER_DUP_NAMESPACE.get().clone(), id.clone(), msg)?;
            }
        }
    }
    Ok(())
}

/// Port entries of the duplicated-namespace linter.
pub mod entries {
    use super::*;

    /// `dupNamespace._lam_0`: the `export` predicate of `Syntax.find?`.
    #[lean_obj::lean_export("Lean.Linter.Extra.DupNamespaceLinter.dupNamespace._lam_0", boxed)]
    pub fn lam_0(x: Obj) -> u8 {
        slean_init::core_data::init::prelude::syntax_is_of_kind(
            Syntax::from_obj(x),
            &name(&["Lean", "Parser", "Command", "export"]),
        ) as u8
    }
    /// `dupNamespace._lam_1` (the linter body under `withSetOptionIn`).
    #[lean_obj::lean_export(
        "Lean.Linter.Extra.DupNamespaceLinter.dupNamespace._lam_1",
        via = "Lean.Elab.Command.CommandElabM",
        boxed
    )]
    pub fn lam_1(m: &mut CommandM<'_>, _f: Obj, stx: Obj) -> R<Obj> {
        super::run(m, &Syntax::from_obj(stx)).map(|()| Obj::boxed(0))
    }
    #[allow(dead_code)]
    fn _a(a: LArray<Obj>, n: NameView<'_>) -> LArray<Obj> {
        let _ = n;
        a
    }
}

/// `getScope` at `CommandElabM`: the innermost scope.
fn scope(m: &CommandM<'_>) -> lean_types::lean::elab::command::scope::Scope {
    use lean_types::lean::elab::command::StateApi as _;
    m.with_state(|st| st.scopes().iter().next().cloned())
        .expect("Command.State.scopes is never empty")
}
