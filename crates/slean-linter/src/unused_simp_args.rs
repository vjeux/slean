//! Port of Lean v4.36.0's `src/Lean/Linter/UnusedSimpArgs.lean` (Copyright Lean FRO, Apache 2.0)
//! on lean-obj's safe API: the linter's `run` (`unusedSimpArgs._lam_0`), which every command runs:
//! the `simp` arguments no run of their `simp` used (the masks of the `UnusedSimpArgsInfo` custom
//! infos, or-ed per range). `warnUnused` stays compiled, run through `liftCoreM`.

#![forbid(unsafe_code)]

use lean_containers::persistent_array::PersistentArrayExt;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, NameApi, Syntax};
use lean_types::lean::elab::info_tree::types::{InfoTree, InfoView};
use lean_types::lean::exception::Exception;
use lean_types::lean::linter::init::LinterOptions;
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::monad::CommandM;
use lean_types::prelude::*;

fn name(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}

lean_obj::import! {
    /// `getLinterOptions` at `CommandElabM`, as compiled `unusedSimpArgs` specializes it.
    fn get_linter_options(m: &mut CommandM<'_>) -> Result<LinterOptions, Exception> =
        "l_Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0"(m..2);
    /// `throwErrorAt ref msg` at `CommandElabM`, as compiled `unusedSimpArgs` specializes it.
    fn throw_error_at(m: &mut CommandM<'_>, r#ref: Syntax, msg: MessageData) -> Result<Obj, Exception> =
        "l_Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4___redArg"(r#ref, msg, m..2);
    /// `liftCoreM x` at `CommandElabM`.
    fn lift_core_m(m: &mut CommandM<'_>, x: Obj) -> Result<Obj, Exception> =
        "l_Lean_Elab_Command_liftCoreM___redArg"(x, m..2);
    /// `warnUnused stx i` (private), as a `CoreM` closure.
    pap fn warn_unused_m(stx: Syntax, i: Nat) -> lean_obj::closure::Closure =
        "l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___boxed" / 5;
}

fn nat_msg(n: usize) -> MessageData {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    lean_calls::lean::message::of_format(Format::text(LString::new(&n.to_string())))
}

fn s(text: &str) -> MessageData {
    lean_calls::lean::message::string_to_message_data(LString::new(text))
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
    if lean_calls::lean::syntax::syntax_get_range_q(cmd_stx, false)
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
            let Some(r) = lean_calls::lean::syntax::syntax_get_range_q(&info_stx, true)
                .get()
                .cloned()
            else {
                return Ok(());
            };
            let key = (
                r.start().byte_idx().to_small().unwrap_or(usize::MAX),
                r.stop().byte_idx().to_small().unwrap_or(usize::MAX),
            );
            let k = lean_calls::init::prelude::get_kind(info_stx.clone());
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
                        throw_error_at(m, info_stx.clone(), msg)?;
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
