//! Port of Lean v4.35.0's `src/Lean/Linter/UnusedSimpArgs.lean` (Copyright Lean FRO, Apache 2.0)
//! on lean-obj's safe API: the linter's `run` (`unusedSimpArgs._lam_0`), which every command runs:
//! the `simp` arguments no run of their `simp` used (the masks of the `UnusedSimpArgsInfo` custom
//! infos, or-ed per range). `warnUnused` stays compiled, run through `liftCoreM`.

#![forbid(unsafe_code)]

use crate::elab::linter::rt_helpers::get_linter_options;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::Syntax;
use lean_types::lean::exception::Exception;
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::monad::CommandM;
use lean_types::prelude::*;

use crate::core::rt::names::name;

lean_obj::import! {
    /// `liftCoreM x` at `CommandElabM`.
    fn lift_core_m(m: &mut CommandM<'_>, x: Obj) -> Result<Obj, Exception> =
        "l_Lean_Elab_Command_liftCoreM___redArg"(x, m..2);
    /// `warnUnused stx i` (private), as a `CoreM` closure.
    pap fn warn_unused_m(stx: Syntax, i: Nat) -> lean_obj::closure::Closure =
        "l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___boxed" / 5;
}

fn nat_msg(n: usize) -> MessageData {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    crate::data::vocab::message::message_of_format(Format::text(LString::new(&n.to_string())))
}

fn s(text: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(text))
}

/// `unusedSimpArgs.run cmdStx`.
pub fn run(m: &mut CommandM<'_>, cmd_stx: &Syntax) -> Result<(), Exception> {
    use lean_types::init::prelude::PosRawApi as _;
    use lean_types::lean::elab::command::StateApi as _;
    use lean_types::lean::elab::info_tree::types::InfoStateApi as _;
    use lean_types::lean::syntax::RangeApi as _;
    let lo = get_linter_options(m)?;
    if !crate::elab::linter::init::get_linter_value(
        crate::lean_globals::lean::elab::tactic::simp::UNUSED_SIMP_ARGS.get(),
        &lo,
    ) {
        return Ok(());
    }
    if crate::data::vocab::syntax::get_range_q(cmd_stx, false)
        .get()
        .is_none()
    {
        return Ok(());
    }
    let pa_trees = m.with_state(|st| st.info_state().trees().clone());
    // spec 023 FR8: read `UnusedSimpArgsInfo` entries from the shared single-pass command summary.
    let summary = crate::elab::linter::info_summary::get_or_build(&pa_trees);
    if summary.unused_simp_infos.is_empty() {
        return Ok(());
    }
    let simp_kinds = [
        name(&["Lean", "Parser", "Tactic", "simpAll"]),
        name(&["Lean", "Parser", "Tactic", "simp"]),
    ];
    // `masksMap`: the masks by range, in insertion order
    let mut masks: Vec<((usize, usize), Syntax, Vec<bool>)> = Vec::new();
    for (info_stx, v) in &summary.unused_simp_infos {
        let info_stx = info_stx.clone();
        let mask: Vec<bool> = LArray::<Obj>::from_obj(v.clone())
            .iter()
            .map(|b| b.unbox().unwrap_or(0) != 0)
            .collect();
        let Some(r) = crate::data::vocab::syntax::get_range_q(&info_stx, true)
            .get()
            .cloned()
        else {
            continue;
        };
        let key = (
            r.start().byte_idx().to_small().unwrap_or(usize::MAX),
            r.stop().byte_idx().to_small().unwrap_or(usize::MAX),
        );
        let k = slean_init::core_data::init::prelude::syntax_get_kind(info_stx.clone());
        if !simp_kinds.contains(&k) {
            continue;
        }
        let acc = match masks.iter().find(|e| e.0 == key) {
            Some((_, _, prev)) => {
                if mask.len() != prev.len() {
                    let msg = [
                        s("Simp argument mask size mismatch}: "),
                        nat_msg(prev.len()),
                        s(" vs. "),
                        nat_msg(mask.len()),
                    ]
                    .into_iter()
                    .reduce(MessageData::compose)
                    .unwrap();
                    crate::elab::log::throw_error_at::<_, ()>(m, &info_stx, msg)?;
                    continue;
                }
                mask.iter()
                    .zip(prev.iter())
                    .map(|(a, b)| *a || *b)
                    .collect()
            }
            None => mask,
        };
        match masks.iter_mut().find(|e| e.0 == key) {
            Some(e) => *e = (key, info_stx, acc),
            None => masks.push((key, info_stx, acc)),
        }
    }
    // `qsort (·.1.start < ·.1.start)`
    slean_base::sort::qsort(&mut masks, |a, b| a.0.0 < b.0.0);
    for (_, tactic_stx, mask) in masks {
        for (i, used) in mask.iter().enumerate() {
            if !used {
                lift_core_m(
                    m,
                    warn_unused_m(tactic_stx.clone(), Nat::small(i)).into_obj(),
                )?;
            }
        }
    }
    Ok(())
}

/// Port entries of the `unusedSimpArgs` linter.
pub mod entries {
    use super::*;

    /// `unusedSimpArgs._lam_0` (`run`).
    #[lean_obj::lean_export(
        "Lean.Linter.unusedSimpArgs._lam_0",
        via = "Lean.Elab.Command.CommandElabM",
        boxed
    )]
    pub fn lam_0(m: &mut CommandM<'_>, cmd_stx: &Obj) -> Result<Obj, Exception> {
        let cmd_stx = cmd_stx.clone();
        run(m, &Syntax::from_obj(cmd_stx))?;
        Ok(Obj::boxed(0))
    }
}

/// `warnUnused stx i` (private, src/Lean/Linter/UnusedSimpArgs.lean:20): the lint on the `i`th simp
/// argument of `stx`, with a hint whose suggestion omits it (and, for a `←` argument, a note that
/// the arrow still removes the other direction).
#[lean_obj::lean_export("_private.Lean.Linter.UnusedSimpArgs.0.Lean.Linter.warnUnused", boxed)]
pub fn warn_unused(
    m: &mut lean_types::monad::CoreM<'_>,
    stx: Syntax,
    i: Nat,
) -> Result<(), Exception> {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    use lean_types::init::prelude::TSyntax;
    use lean_types::lean::meta::hint::{DiffGranularity, SuggestionApi as _};
    use lean_types::lean::meta::try_this::{SuggestionText, SuggestionTextApi as _};
    let tstx = TSyntax::from_obj(stx.clone().into_obj());
    let simp_args = crate::tactic::elab::tactic::simp::exports::get_simp_params(&tstx);
    let n = simp_args.len();
    let Some(idx) = i.to_u64().map(|v| v as usize).filter(|&v| v < n) else {
        let msg = MessageData::compose(
            MessageData::compose(
                MessageData::compose(
                    s("Index "),
                    crate::data::vocab::message::message_of_format(Format::text(LString::new(
                        &i.to_string(),
                    ))),
                ),
                s(" out of bounds for simp arguments of "),
            ),
            crate::data::vocab::message_format::of_syntax(stx),
        );
        return crate::core::rt::monad_env::throw_error(m, msg);
    };
    let arg_stx = simp_args
        .iter()
        .nth(idx)
        .cloned()
        .expect("an index below the size");
    let msg = MessageData::compose(
        s("This simp argument is unused:"),
        crate::data::vocab::message::indent_d(crate::data::vocab::message_format::of_syntax(
            arg_stx.clone(),
        )),
    );
    let others: Vec<Syntax> = simp_args
        .iter()
        .enumerate()
        .filter(|(j, _)| *j != idx)
        .map(|(_, a)| a.clone())
        .collect();
    let stx2 = crate::tactic::elab::tactic::simp::exports::set_simp_params(
        tstx,
        &LArray::from_vec(others),
    );
    let suggestion = <lean_types::lean::meta::try_this::Suggestion as lean_types::lean::meta::try_this::SuggestionApi>::mk(
        SuggestionText::tsyntax(name(&["tactic"]), stx2),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
    );
    let suggestion = lean_types::lean::meta::hint::Suggestion::mk(
        suggestion,
        lean_types::Option::some(stx),
        lean_types::Option::none(),
        DiffGranularity::None,
    );
    let mut hint = crate::meta::hint::exports::message_data_hint(
        m,
        crate::data::vocab::message::message_of_format(Format::text(LString::new(
            "Omit it from the simp argument list.",
        ))),
        &LArray::from_vec(vec![suggestion]),
        lean_types::Option::none(),
        lean_types::Option::none(),
        false,
    )?;
    let is_inv = slean_init::core_data::init::prelude::syntax_get_kind(arg_stx.clone())
        == name(&["Lean", "Parser", "Tactic", "simpLemma"])
        && !slean_init::core_data::init::meta::defs::syntax_is_none(
            &slean_init::core_data::init::prelude::syntax_get_arg(&arg_stx, &Nat::small(1)),
        );
    if is_inv {
        hint = MessageData::compose(
            hint,
            crate::data::vocab::message::message_note(s(
                "Simp arguments with `←` have the additional effect of removing the other direction from the simp set, even if the simp argument itself is unused. If the hint above does not work, try replacing `←` with `-` to only get that effect and silence this warning.",
            )),
        );
    }
    crate::core::rt::log::log_lint(
        m,
        &name(&["linter", "unusedSimpArgs"]),
        &arg_stx,
        MessageData::compose(msg, hint),
    )
}
