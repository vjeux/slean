//! Port of Lean v4.36.0's `src/Lean/Linter/UnusedSimpArgs.lean` (Copyright Lean FRO, Apache 2.0)
//! on lean-obj's safe API: the linter's `run` (`unusedSimpArgs._lam_0`), which every command runs:
//! the `simp` arguments no run of their `simp` used (the masks of the `UnusedSimpArgsInfo` custom
//! infos, or-ed per range). `warnUnused` stays compiled, run through `liftCoreM`.

#![forbid(unsafe_code)]

use crate::rt_helpers::get_linter_options;
use lean_containers::persistent_array::PersistentArrayExt;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::Syntax;
use lean_types::lean::elab::info_tree::types::{InfoTree, InfoView};
use lean_types::lean::exception::Exception;
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::monad::CommandM;
use lean_types::prelude::*;

use slean_core::rt::names::name;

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
    slean_data::vocab::message::message_of_format(Format::text(LString::new(&n.to_string())))
}

fn s(text: &str) -> MessageData {
    slean_data::vocab::message_format::string_to_message_data_port(LString::new(text))
}

/// `unusedSimpArgs.run cmdStx`.
pub fn run(m: &mut CommandM<'_>, cmd_stx: &Syntax) -> Result<(), Exception> {
    use lean_types::init::prelude::PosRawApi as _;
    use lean_types::lean::elab::command::StateApi as _;
    use lean_types::lean::elab::info_tree::types::{CustomInfoApi as _, InfoStateApi as _};
    use lean_types::lean::syntax::RangeApi as _;
    let lo = get_linter_options(m)?;
    if !crate::init::get_linter_value(&name(&["linter", "unusedSimpArgs"]), true, &lo) {
        return Ok(());
    }
    if slean_data::vocab::syntax::get_range_q(cmd_stx, false)
        .get()
        .is_none()
    {
        return Ok(());
    }
    let trees: Vec<InfoTree> = m.with_state(|st| {
        st.info_state().trees().foldl(Vec::new(), |mut v, t| {
            v.push(t.clone());
            v
        })
    });
    let info_ty = name(&["Lean", "Elab", "Tactic", "UnusedSimpArgsInfo"]);
    let simp_kinds = [
        name(&["Lean", "Parser", "Tactic", "simpAll"]),
        name(&["Lean", "Parser", "Tactic", "simp"]),
    ];
    // `masksMap`: the masks by range, in insertion order
    let mut masks: Vec<((usize, usize), Syntax, Vec<bool>)> = Vec::new();
    for tree in &trees {
        crate::info_util::visit_m_post(tree, None, &mut |_, info, _| -> Result<(), Exception> {
            let InfoView::OfCustomInfo { i: ci } = info.view() else {
                return Ok(());
            };
            let Some(v) = crate::info_util::dynamic_get(ci.value(), &info_ty) else {
                return Ok(());
            };
            let mask: Vec<bool> = LArray::<Obj>::from_obj(v)
                .iter()
                .map(|b| b.unbox().unwrap_or(0) != 0)
                .collect();
            let info_stx = ci.stx().clone();
            let Some(r) = slean_data::vocab::syntax::get_range_q(&info_stx, true)
                .get()
                .cloned()
            else {
                return Ok(());
            };
            let key = (
                r.start().byte_idx().to_small().unwrap_or(usize::MAX),
                r.stop().byte_idx().to_small().unwrap_or(usize::MAX),
            );
            let k = slean_init::core_data::init::prelude::syntax_get_kind(info_stx.clone());
            if !simp_kinds.contains(&k) {
                return Ok(());
            }
            let acc = match masks.iter().find(|e| e.0 == key) {
                Some((_, _, prev)) => {
                    if mask.len() != prev.len() {
                        let msg = [
                            s("Simp argument mask size mismatch: "),
                            nat_msg(prev.len()),
                            s(" vs. "),
                            nat_msg(mask.len()),
                        ]
                        .into_iter()
                        .reduce(MessageData::compose)
                        .unwrap();
                        slean_elab::log::throw_error_at::<()>(m, &info_stx, msg)?;
                        return Ok(());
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
            Ok(())
        })?;
    }
    // `qsort (·.1.start < ·.1.start)`: one `simp` per start position
    masks.sort_by_key(|e| e.0.0);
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
    pub fn lam_0(m: &mut CommandM<'_>, cmd_stx: &Obj) -> Result<Obj, Exception> {
        let cmd_stx = cmd_stx.clone();
        run(m, &Syntax::from_obj(cmd_stx))?;
        Ok(Obj::boxed(0))
    }
}

/// `warnUnused stx i` (private, src/Lean/Linter/UnusedSimpArgs.lean:20): the lint on the `i`th simp
/// argument of `stx`, with a hint whose suggestion omits it (and, for a `←` argument, a note that
/// the arrow still removes the other direction).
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
    let simp_args = lean_calls::lean::elab::tactic::simp::get_simp_params(&tstx);
    let n = simp_args.len();
    let Some(idx) = i.to_u64().map(|v| v as usize).filter(|&v| v < n) else {
        let msg = MessageData::compose(
            MessageData::compose(
                MessageData::compose(
                    s("Index "),
                    slean_data::vocab::message::message_of_format(Format::text(LString::new(
                        &i.to_string(),
                    ))),
                ),
                s(" out of bounds for simp arguments of "),
            ),
            slean_data::vocab::message_format::of_syntax(stx),
        );
        return slean_core::rt::monad_env::throw_error(m, msg);
    };
    let arg_stx = simp_args
        .iter()
        .nth(idx)
        .cloned()
        .expect("an index below the size");
    let msg = MessageData::compose(
        s("This simp argument is unused:"),
        slean_data::vocab::message::indent_d(slean_data::vocab::message_format::of_syntax(
            arg_stx.clone(),
        )),
    );
    let others: Vec<Syntax> = simp_args
        .iter()
        .enumerate()
        .filter(|(j, _)| *j != idx)
        .map(|(_, a)| a.clone())
        .collect();
    let stx2 =
        lean_calls::lean::elab::tactic::simp::set_simp_params(tstx, &LArray::from_vec(others));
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
    let mut hint = slean_meta::hint::exports::message_data_hint(
        m,
        slean_data::vocab::message::message_of_format(Format::text(LString::new(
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
            slean_data::vocab::message::message_note(s(
                "Simp arguments with `←` have the additional effect of removing the other direction from the simp set, even if the simp argument itself is unused. If the hint above does not work, try replacing `←` with `-` to only get that effect and silence this warning.",
            )),
        );
    }
    slean_core::rt::log::log_lint(
        m,
        &name(&["linter", "unusedSimpArgs"]),
        &arg_stx,
        MessageData::compose(msg, hint),
    )
}
