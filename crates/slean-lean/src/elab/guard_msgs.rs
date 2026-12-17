//! Port of `Lean/Elab/GuardMsgs.lean`: the message rendering and whitespace handling of
//! `#guard_msgs`, its specification parsing and the `#guard_msgs`/`#guard_panic` commands (the
//! code action stays compiled).

use lean_obj::{LString, Nat};
use lean_types::lean::data::position::PositionApi;
use lean_types::lean::elab::guard_msgs::{MessageOrdering, WhitespaceMode};
use lean_types::lean::message::{BaseMessage, BaseMessageApi, MessageData, MessageSeverity};
use lean_types::{List, ListApi, Option as LOption, OptionApi};

/// `messageToString msg reportPos?`: `severity: text`, prefixed by the range relative to line
/// `reportPos?` when given, ending in a newline.
#[lean_obj::lean_export(
    "_private.Lean.Elab.GuardMsgs.0.Lean.Elab.Tactic.GuardMsgs.messageToString",
    world,
    boxed
)]
pub fn message_to_string(msg: BaseMessage<MessageData>, report_pos_q: &LOption<Nat>) -> LString {
    let mut s = crate::data::vocab::message_format::message_to_string(msg.data().clone())
        .as_str()
        .to_string();
    if !msg.caption().as_str().is_empty() {
        s = format!("{}:\n{}", msg.caption().as_str(), s);
    }
    if !s.starts_with('\n') {
        s = format!(" {s}");
    }
    if crate::data::vocab::message::message_is_trace(&msg) {
        s = format!("trace:{s}");
    } else {
        let prefix = match msg.severity() {
            MessageSeverity::Information => "info:",
            MessageSeverity::Warning => "warning:",
            MessageSeverity::Error => "error:",
        };
        s = format!("{prefix}{s}");
    }
    if let Some(line) = report_pos_q.get() {
        let show_rel_pos = |line: &Nat, pos: &lean_types::lean::data::position::Position| {
            format!("+{}:{}", pos.line().sub(line), pos.column())
        };
        let show_end_pos = match msg.end_pos().get() {
            None => "*".to_string(),
            Some(end_pos) => {
                if end_pos.line() == msg.pos().line() {
                    format!("{}", end_pos.column())
                } else {
                    show_rel_pos(line, end_pos)
                }
            }
        };
        s = format!(
            "@ {}...{}\n{}",
            show_rel_pos(line, msg.pos()),
            show_end_pos,
            s
        );
    }
    if s.is_empty() || !s.ends_with('\n') {
        s.push('\n');
    }
    LString::new(&s)
}

/// `revealTrailingWhitespace s`: `⏎` marks trailing whitespace (and an existing trailing `⏎`).
#[lean_obj::lean_export("Lean.Elab.Tactic.GuardMsgs.revealTrailingWhitespace")]
pub fn reveal_trailing_whitespace(s: LString) -> LString {
    let r = s
        .as_str()
        .replace("⏎\n", "⏎⏎\n")
        .replace("\t\n", "\t⏎\n")
        .replace(" \n", " ⏎\n");
    LString::new(&r)
}

/// `removeTrailingWhitespaceMarker s`: the inverse of `revealTrailingWhitespace`.
#[lean_obj::lean_export("Lean.Elab.Tactic.GuardMsgs.removeTrailingWhitespaceMarker")]
pub fn remove_trailing_whitespace_marker(s: LString) -> LString {
    LString::new(&s.as_str().replace("⏎\n", "\n"))
}

/// `Char.isWhitespace`.
fn is_whitespace(c: char) -> bool {
    c == ' ' || c == '\t' || c == '\r' || c == '\n'
}

/// `WhitespaceMode.apply mode s`: exact, newlines as spaces, or whitespace runs collapsed.
#[lean_obj::lean_export("Lean.Elab.Tactic.GuardMsgs.WhitespaceMode.apply", boxed, repr(x0 = u8))]
pub fn whitespace_mode_apply(mode: WhitespaceMode, s: LString) -> LString {
    match mode {
        WhitespaceMode::Exact => s,
        WhitespaceMode::Normalized => LString::new(&s.as_str().replace('\n', " ")),
        WhitespaceMode::Lax => {
            let parts: Vec<&str> = s
                .as_str()
                .split(is_whitespace)
                .filter(|p| !p.is_empty())
                .collect();
            LString::new(&parts.join(" "))
        }
    }
}

/// `MessageOrdering.apply mode msgs`: as produced, or sorted.
#[lean_obj::lean_export("Lean.Elab.Tactic.GuardMsgs.MessageOrdering.apply", boxed, repr(x0 = u8))]
pub fn message_ordering_apply(mode: MessageOrdering, msgs: List<LString>) -> List<LString> {
    match mode {
        MessageOrdering::Exact => msgs,
        MessageOrdering::Sorted => {
            let mut v: Vec<LString> = msgs.iter().cloned().collect();
            v.sort_by(|a, b| a.as_str().cmp(b.as_str()));
            List::from_vec(v)
        }
    }
}

type GResult<T> = core::result::Result<T, lean_types::lean::exception::Exception>;

fn kind(parts: &[&str]) -> lean_types::init::prelude::Name {
    crate::elab::options::name_of(parts)
}

/// `throwUnsupportedSyntax` in `CommandElabM`.
fn unsupported<T>() -> GResult<T> {
    Err(crate::elab::exception::unsupported_syntax_exception())
}

/// `parseGuardMsgsFilterAction action?`: `check` (the default), `drop` or `pass`.
#[lean_obj::lean_export("Lean.Elab.Tactic.GuardMsgs.parseGuardMsgsFilterAction", boxed, ret_repr = u8)]
pub fn parse_guard_msgs_filter_action(
    _m: &mut lean_types::monad::CommandM<'_>,
    action_q: LOption<lean_types::init::prelude::TSyntax>,
) -> GResult<lean_types::lean::elab::guard_msgs::FilterSpec> {
    let action_q: Option<lean_types::init::prelude::Syntax> = action_q
        .get()
        .map(|a| lean_types::init::prelude::Syntax::from_obj(a.clone().into_obj()));
    use crate::elab::port_util::{arg, is_of_kind};
    use lean_types::lean::elab::guard_msgs::FilterSpec;
    let Some(action) = action_q else {
        return Ok(FilterSpec::Check);
    };
    if !is_of_kind(&action, &kind(&["Lean", "guardMsgsFilterAction"])) {
        return unsupported();
    }
    let a = arg(&action, 0);
    if is_of_kind(&a, &kind(&["token", "check"])) {
        Ok(FilterSpec::Check)
    } else if is_of_kind(&a, &kind(&["token", "drop"])) {
        Ok(FilterSpec::Drop)
    } else if is_of_kind(&a, &kind(&["token", "pass"])) {
        Ok(FilterSpec::Pass)
    } else {
        unsupported()
    }
}

/// A `Message → Bool` closure (kept in the `#guard_msgs` spec: it captures no Lean value, spec 003
/// FR13).
fn message_pred(
    f: impl Fn(&BaseMessage<MessageData>) -> bool + Send + Sync + 'static,
) -> lean_obj::Obj {
    use lean_obj::Value;
    lean_obj::closure::Closure::from_fn_with(Vec::new(), 1, move |_caps, args| {
        let msg = BaseMessage::<MessageData>::from_obj(args.into_iter().next().expect("a message"));
        lean_obj::Obj::boxed(f(&msg) as usize)
    })
    .into_obj()
}

/// `parseGuardMsgsFilterSeverity sev`: the messages a severity filter selects (`trace`, `info`,
/// `warning`, `error` or `all`).
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.GuardMsgs.parseGuardMsgsFilterSeverity",
    boxed,
    red_arg(x0, void),
    red_arg_boxed
)]
pub fn parse_guard_msgs_filter_severity(
    _m: &mut lean_types::monad::CommandM<'_>,
    sev: lean_types::init::prelude::TSyntax,
) -> GResult<lean_obj::Obj> {
    let sev = lean_types::init::prelude::Syntax::from_obj(sev.into_obj());
    use crate::elab::port_util::{arg, is_of_kind};
    if !is_of_kind(&sev, &kind(&["Lean", "guardMsgsFilterSeverity"])) {
        return unsupported();
    }
    let a = arg(&sev, 0);
    let is_trace =
        |msg: &BaseMessage<MessageData>| crate::data::vocab::message::message_is_trace(msg);
    if is_of_kind(&a, &kind(&["token", "trace"])) {
        Ok(message_pred(move |msg| is_trace(msg)))
    } else if is_of_kind(&a, &kind(&["token", "info"])) {
        Ok(message_pred(move |msg| {
            !is_trace(msg) && msg.severity() == MessageSeverity::Information
        }))
    } else if is_of_kind(&a, &kind(&["token", "warning"])) {
        Ok(message_pred(move |msg| {
            !is_trace(msg) && msg.severity() == MessageSeverity::Warning
        }))
    } else if is_of_kind(&a, &kind(&["token", "error"])) {
        Ok(message_pred(move |msg| {
            !is_trace(msg) && msg.severity() == MessageSeverity::Error
        }))
    } else if is_of_kind(&a, &kind(&["token", "all"])) {
        Ok(message_pred(|_| true))
    } else {
        unsupported()
    }
}

/// `parseGuardMsgsSpec spec?`: the filter (the first matching severity filter decides; with
/// filters, an unmatched message passes through), whitespace mode, ordering, positions and
/// substring options of a `#guard_msgs` specification.
#[lean_obj::lean_export("Lean.Elab.Tactic.GuardMsgs.parseGuardMsgsSpec", boxed)]
pub fn parse_guard_msgs_spec(
    m: &mut lean_types::monad::CommandM<'_>,
    spec_q: LOption<lean_types::init::prelude::TSyntax>,
) -> GResult<lean_types::lean::elab::guard_msgs::GuardMsgsSpec> {
    use crate::elab::port_util::{arg, is_of_kind};
    use lean_obj::Value;
    use lean_types::lean::elab::guard_msgs::{FilterSpec, GuardMsgsSpec, GuardMsgsSpecApi};
    let default_filter = || {
        lean_obj::closure::Closure::from_fn(1, |_| lean_obj::Obj::boxed(FilterSpec::Check as usize))
            .into_obj()
    };
    let Some(spec) = spec_q
        .get()
        .map(|s| lean_types::init::prelude::Syntax::from_obj(s.clone().into_obj()))
    else {
        return Ok(GuardMsgsSpec::mk(
            default_filter(),
            WhitespaceMode::Normalized,
            MessageOrdering::Exact,
            false,
            false,
        ));
    };
    if !is_of_kind(&spec, &kind(&["Lean", "guardMsgsSpec"])) {
        return unsupported();
    }
    // `$[$elts:guardMsgsSpecElt],*`: every other argument
    let elts: Vec<lean_types::init::prelude::Syntax> =
        slean_init::core_data::init::prelude::syntax_get_args(&arg(&spec, 1))
            .iter()
            .step_by(2)
            .cloned()
            .collect();
    let (mut whitespace, mut ordering, mut report_positions, mut substring) = (
        WhitespaceMode::Normalized,
        MessageOrdering::Exact,
        false,
        false,
    );
    // `p?`, innermost first: `(action, msgP)` in reverse source order
    let mut filters: Vec<(FilterSpec, lean_obj::Obj)> = Vec::new();
    for elt in elts.iter().rev() {
        if !is_of_kind(elt, &kind(&["Lean", "guardMsgsSpecElt"])) {
            return unsupported();
        }
        let e = arg(elt, 0);
        if is_of_kind(&e, &kind(&["Lean", "guardMsgsFilter"])) {
            let a = arg(&e, 0);
            let action_q = if crate::elab::port_util::is_none(&a) {
                LOption::none()
            } else if slean_init::core_data::init::prelude::syntax_matches_null(
                a.clone(),
                &lean_obj::Nat::from_u64(1),
            ) {
                LOption::some(lean_types::init::prelude::TSyntax::from_obj(
                    arg(&a, 0).into_obj(),
                ))
            } else {
                return unsupported();
            };
            let sev = arg(&e, 1);
            let action = parse_guard_msgs_filter_action(m, action_q)?;
            let pred = parse_guard_msgs_filter_severity(
                m,
                lean_types::init::prelude::TSyntax::from_obj(sev.into_obj()),
            )?;
            filters.push((action, pred));
        } else if is_of_kind(&e, &kind(&["Lean", "guardMsgsWhitespace"])) {
            let w = arg(&e, 2);
            if !is_of_kind(&w, &kind(&["Lean", "guardMsgsWhitespaceArg"])) {
                return unsupported();
            }
            let a = arg(&w, 0);
            whitespace = if is_of_kind(&a, &kind(&["token", "exact"])) {
                WhitespaceMode::Exact
            } else if is_of_kind(&a, &kind(&["token", "normalized"])) {
                WhitespaceMode::Normalized
            } else if is_of_kind(&a, &kind(&["token", "lax"])) {
                WhitespaceMode::Lax
            } else {
                return unsupported();
            };
        } else if is_of_kind(&e, &kind(&["Lean", "guardMsgsOrdering"])) {
            let o = arg(&e, 2);
            if !is_of_kind(&o, &kind(&["Lean", "guardMsgsOrderingArg"])) {
                return unsupported();
            }
            let a = arg(&o, 0);
            ordering = if is_of_kind(&a, &kind(&["token", "exact"])) {
                MessageOrdering::Exact
            } else if is_of_kind(&a, &kind(&["token", "sorted"])) {
                MessageOrdering::Sorted
            } else {
                return unsupported();
            };
        } else if is_of_kind(&e, &kind(&["Lean", "guardMsgsPositions"])) {
            let p = arg(&e, 2);
            if !is_of_kind(&p, &kind(&["Lean", "guardMsgsPositionsArg"])) {
                return unsupported();
            }
            let a = arg(&p, 0);
            report_positions = if is_of_kind(&a, &kind(&["token", "true"])) {
                true
            } else if is_of_kind(&a, &kind(&["token", "false"])) {
                false
            } else {
                return unsupported();
            };
        } else if is_of_kind(&e, &kind(&["Lean", "guardMsgsSubstring"])) {
            let a = arg(&e, 2);
            substring = if is_of_kind(&a, &kind(&["token", "true"])) {
                true
            } else if is_of_kind(&a, &kind(&["token", "false"])) {
                false
            } else {
                return unsupported();
            };
        } else {
            return unsupported();
        }
    }
    let filter_fn = if filters.is_empty() {
        default_filter()
    } else {
        // `pushP`: the filter pushed last (the first in the source) is tried first; the predicates
        // are the closure's captures (it is kept in the spec, spec 003 FR13)
        let actions: Vec<usize> = filters.iter().map(|(a, _)| *a as usize).collect();
        let preds = lean_obj::LArray::<lean_obj::Obj>::from_vec(
            filters.iter().map(|(_, p)| p.clone()).collect(),
        );
        lean_obj::closure::Closure::from_fn_with(vec![preds.into_obj()], 1, move |caps, args| {
            let preds = lean_obj::LArray::<lean_obj::Obj>::cast_ref(&caps[0]);
            let msg = args.into_iter().next().expect("a message");
            let preds: Vec<lean_obj::Obj> = preds.iter().cloned().collect();
            for (action, pred) in actions.iter().zip(preds.iter()).rev() {
                let p = lean_obj::closure::Closure::cast_ref(pred).apply1(msg.clone());
                if p.unbox().unwrap_or(0) != 0 {
                    return lean_obj::Obj::boxed(*action);
                }
            }
            lean_obj::Obj::boxed(FilterSpec::Pass as usize)
        })
        .into_obj()
    };
    Ok(GuardMsgsSpec::mk(
        filter_fn,
        whitespace,
        ordering,
        report_positions,
        substring,
    ))
}

/// `runAndCollectMessages cmd`: the messages of `cmd` (elaborated without a snapshot), including
/// those of its snapshot tasks, which are cleared.
#[lean_obj::lean_export("Lean.Elab.Tactic.GuardMsgs.runAndCollectMessages", boxed)]
pub fn run_and_collect_messages(
    m: &mut lean_types::monad::CommandM<'_>,
    cmd: lean_types::init::prelude::Syntax,
) -> GResult<lean_types::lean::message::MessageLog> {
    // version-diff 4.35..4.36 (V4_36): `elabCommandTopLevel` loses its commands argument in
    // v4.36 (`if_ge_4_36!` and `if_lt_4_36!` below).
    use lean_types::lean::elab::command::{ContextApi, StateApi};
    use lean_types::lean::language::basic::{DiagnosticsApi, SnapshotApi};
    let ctx = m.ctx().clone().with_snap_q(LOption::none());
    m.with_ctx(&ctx, move |m| {
        crate::elab::command::elab_command_top_level(m, cmd).map(|_| ())
    })?;
    let (messages, tasks) = m.with_state(|s| (s.messages().clone(), s.snapshot_tasks().clone()));
    let mut snaps = crate::lean_globals::lean::message::EMPTY.get().clone();
    for t in tasks.iter() {
        let tree = lean_types::lean::language::basic::SnapshotTree::from_obj(
            crate::elab::language::basic::get(lean_types::lean::language::basic::SnapshotTask::<
                lean_obj::Obj,
            >::from_obj(lean_obj::Value::into_obj(
                t.clone(),
            ))),
        );
        let mut log = crate::lean_globals::lean::message::EMPTY.get().clone();
        for s in crate::elab::language::basic::get_all(tree).iter() {
            log = crate::data::vocab::message::message_log_append(
                log,
                s.diagnostics().msg_log().clone(),
            );
        }
        snaps = crate::data::vocab::message::message_log_append(snaps, log);
    }
    let msgs = crate::data::vocab::message::message_log_append(messages, snaps);
    m.state()
        .update(|s| s.with_snapshot_tasks(lean_obj::LArray::new()));
    Ok(msgs)
}

/// `String.trimAscii`, copied: `s` without leading and trailing `Char.isWhitespace` characters.
fn trim_ascii(s: &str) -> String {
    s.trim_matches(|c| c == ' ' || c == '\t' || c == '\r' || c == '\n')
        .to_string()
}

/// Whether the messages `res` match the docstring `expected` (both whitespace-normalized): equal,
/// or holding it in substring mode, up to a consistent renaming of the generated IDs (`?m.<N>`,
/// `?u.<N>`, `_uniq.<N>`, `_fvar.<N>`), whose numbers slean's native engines need not reproduce
/// (spec 001 DEC-9): a docstring stock Lean wrote reads the same against slean's numbering, while
/// two IDs merged or one split still fail.
fn docstring_matches(expected: &str, res: &str, substring: bool) -> bool {
    if substring {
        slean_olean::equiv::contains_up_to_ids(res, expected)
    } else {
        slean_olean::equiv::same_up_to_ids(expected, res)
    }
}

/// `elabGuardMsgs` (`@[builtin_command_elab guardMsgsCmd]`): `/-- expected -/ #guard_msgs (spec)? in
/// cmd` checks the messages of `cmd` against the docstring.
#[lean_obj::builtin_command_elab(
    "Lean.guardMsgsCmd",
    decl = "Lean.Elab.Tactic.GuardMsgs.elabGuardMsgs",
    lean_src = "Lean/Elab/GuardMsgs.lean:137",
    range = "137:42-168:31",
    selection = "137:46-137:59"
)]
#[lean_obj::lean_export("Lean.Elab.Tactic.GuardMsgs.elabGuardMsgs", boxed)]
pub fn elab_guard_msgs(
    m: &mut lean_types::monad::CommandM<'_>,
    stx: lean_types::init::prelude::Syntax,
) -> GResult<()> {
    use crate::elab::port_util::{arg, is_of_kind};
    use lean_obj::Value;
    use lean_types::lean::elab::command::{ContextApi, StateApi};
    use lean_types::lean::elab::guard_msgs::{FilterSpec, GuardMsgsSpecApi};
    use lean_types::lean::elab::info_tree::types::{CustomInfo, CustomInfoApi, Info, InfoApi};
    if !is_of_kind(&stx, &kind(&["Lean", "guardMsgsCmd"])) {
        return unsupported();
    }
    // spec 023 FR8: `#guard_msgs` may wrap `#info_trees`, `set_option ... in`, `try?`, or custom
    // `elab` commands that inspect `InfoTree`; force full info recording for its dynamic extent.
    let _full = crate::elab::info_tree::batch::enter_full_info();
    let dc = arg(&stx, 0);
    let dc_q = if crate::elab::port_util::is_none(&dc) {
        None
    } else if slean_init::core_data::init::prelude::syntax_matches_null(
        dc.clone(),
        &lean_obj::Nat::from_u64(1),
    ) {
        let d = arg(&dc, 0);
        if !is_of_kind(&d, &kind(&["Lean", "Parser", "Command", "docComment"])) {
            return unsupported();
        }
        Some(d)
    } else {
        return unsupported();
    };
    let tk = arg(&stx, 1);
    let spec_q =
        match slean_init::core_data::init::prelude::syntax_get_optional_q(&arg(&stx, 2)).get() {
            Some(s) => LOption::some(lean_types::init::prelude::TSyntax::from_obj(
                s.clone().into_obj(),
            )),
            None => LOption::none(),
        };
    let cmd = arg(&stx, 4);
    let expected = match dc_q {
        Some(d) => get_doc_string_text_cmd(m, &d)?.as_str().to_string(),
        None => String::new(),
    };
    let expected = remove_trailing_whitespace_marker(LString::new(&trim_ascii(&expected)))
        .as_str()
        .to_string();
    let spec = parse_guard_msgs_spec(m, spec_q)?;
    let (whitespace, ordering, filter_fn, report_positions, substring) = (
        spec.whitespace(),
        spec.ordering(),
        spec.filter_fn().clone(),
        spec.report_positions(),
        spec.substring(),
    );
    let msgs = run_and_collect_messages(m, cmd)?;
    let mut to_check = crate::lean_globals::lean::message::EMPTY.get().clone();
    let mut to_passthrough = crate::lean_globals::lean::message::EMPTY.get().clone();
    for msg in crate::data::vocab::message::to_list(&msgs).iter() {
        if msg.is_silent() {
            continue;
        }
        let r = lean_obj::closure::Closure::cast_ref(&filter_fn).apply1(msg.clone().into_obj());
        match r.unbox().unwrap_or(0) {
            x if x == FilterSpec::Check as usize => {
                to_check = crate::data::vocab::message::add(msg.clone(), to_check);
            }
            x if x == FilterSpec::Drop as usize => {}
            _ => {
                to_passthrough = crate::data::vocab::message::add(msg.clone(), to_passthrough);
            }
        }
    }
    let map = m.ctx().file_map().clone();
    let report_pos_q = if report_positions {
        match slean_init::core_data::init::prelude::syntax_get_pos_q(&tk, false).get() {
            Some(pos) => {
                let p = crate::data::data::position::to_position(map, pos);
                LOption::some(p.line().clone())
            }
            None => LOption::none(),
        }
    } else {
        LOption::none()
    };
    let strings: Vec<LString> = crate::data::vocab::message::to_list(&to_check)
        .iter()
        .map(|msg| message_to_string(msg.clone(), &report_pos_q))
        .collect();
    let strings = message_ordering_apply(ordering, List::from_vec(strings));
    let joined = strings
        .iter()
        .map(|s| s.as_str().to_string())
        .collect::<Vec<_>>()
        .join("---\n");
    let res = trim_ascii(&joined);
    let ws = |s: &str| {
        whitespace_mode_apply(whitespace, LString::new(s))
            .as_str()
            .to_string()
    };
    let passed = docstring_matches(&ws(&expected), &ws(&res), substring);
    if passed {
        m.state().update(|s| s.with_messages(to_passthrough));
        return Ok(());
    }
    m.state().update(|s| s.with_messages(msgs));
    // `getOptions`: the current scope's options
    let opts = {
        use lean_types::lean::elab::command::scope::ScopeApi;
        crate::elab::command::get_scope(m)?.opts().clone()
    };
    let feedback =
        if crate::elab::options::get_bool_option(&opts, &kind(&["guard_msgs", "diff"]), true) {
            let lines = |s: &str| -> lean_obj::LArray<LString> {
                lean_obj::LArray::from_vec(s.split('\n').map(LString::new).collect())
            };
            diff_lines(lines(&expected), lines(&res))
                .as_str()
                .to_string()
        } else {
            res.clone()
        };
    let msg = crate::m!(
        "❌️ Docstring on `#guard_msgs` does not match generated message:\n\n",
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(&feedback))
    );
    crate::core::rt::log::log_at(m, &tk, msg, MessageSeverity::Error, false)?;
    let r = crate::elab::command::get_ref(m)?;
    use lean_types::init::dynamic::TypeNameApi;
    let type_name = lean_types::init::dynamic::TypeName::<lean_obj::Obj>::mk(
        kind(&["Lean", "Elab", "Tactic", "GuardMsgs", "GuardMsgFailure"]).into_obj(),
    );
    let value =
        slean_init::system::init::dynamic::mk_impl(type_name, LString::new(&res).into_obj());
    let info = Info::of_custom_info(CustomInfo::mk(r, value));
    crate::elab::info_tree::main::push_info_leaf(m, info);
    Ok(())
}

/// `elabGuardPanic` (`@[builtin_command_elab guardPanicCmd]`): `#guard_panic in cmd` expects a
/// `PANIC` message from `cmd`.
#[lean_obj::builtin_command_elab(
    "Lean.guardPanicCmd",
    decl = "Lean.Elab.Tactic.GuardMsgs.elabGuardPanic",
    lean_src = "Lean/Elab/GuardMsgs.lean:287"
)]
#[lean_obj::lean_export("Lean.Elab.Tactic.GuardMsgs.elabGuardPanic", boxed)]
pub fn elab_guard_panic(
    m: &mut lean_types::monad::CommandM<'_>,
    stx: lean_types::init::prelude::Syntax,
) -> GResult<()> {
    use crate::elab::port_util::{arg, is_of_kind};
    use lean_types::lean::elab::command::StateApi;
    if !is_of_kind(&stx, &kind(&["Lean", "guardPanicCmd"])) {
        return unsupported();
    }
    let msgs = run_and_collect_messages(m, arg(&stx, 2))?;
    let mut found_panic = false;
    for msg in crate::data::vocab::message::to_list(&msgs).iter() {
        if msg.is_silent() {
            continue;
        }
        let s = crate::data::vocab::message_format::message_to_string(msg.data().clone());
        if s.as_str().contains("PANIC") {
            found_panic = true;
            break;
        }
    }
    if found_panic {
        let empty = crate::lean_globals::lean::message::EMPTY.get().clone();
        m.state().update(|s| s.with_messages(empty));
    } else {
        m.state().update(|s| s.with_messages(msgs));
        let r = crate::elab::command::get_ref(m)?;
        let msg = crate::elab::port_util::coerced_text("Expected a PANIC but none was found");
        crate::core::rt::log::log_at(m, &r, msg, MessageSeverity::Error, false)?;
    }
    Ok(())
}

/// The type name `deriving TypeName` gives `GuardMsgFailure` (its declaration's full name).
fn guard_msg_failure_type_name() -> lean_types::init::dynamic::TypeName<LString> {
    use lean_types::init::dynamic::TypeNameApi;
    lean_types::init::dynamic::TypeName::<LString>::mk(
        kind(&["Lean", "Elab", "Tactic", "GuardMsgs", "GuardMsgFailure"]).into_obj(),
    )
}

/// `guardMsgsCodeAction` (`@[builtin_command_code_action guardMsgsCmd]`): on a failed
/// `#guard_msgs`, a quick fix replacing its doc comment with the messages the command produced.
#[lean_obj::lean_export("Lean.Elab.Tactic.GuardMsgs.guardMsgsCodeAction", io, boxed, red_arg(x3 borrowed, x4 borrowed, void), red_arg_boxed)]
pub fn guard_msgs_code_action(
    _params: &lean_types::lean::data::lsp::code_actions::CodeActionParams,
    _snap: &lean_types::lean::server::snapshots::Snapshot,
    _ctx: &lean_types::lean::elab::info_tree::types::ContextInfo,
    node: &lean_types::lean::elab::info_tree::types::InfoTree,
    rc: &lean_types::lean::server::requests::RequestContext,
) -> core::result::Result<
    lean_obj::LArray<lean_types::lean::server::code_actions::basic::LazyCodeAction>,
    lean_types::lean::server::requests::RequestError,
> {
    use lean_containers::persistent_array::PersistentArrayExt;
    use lean_obj::Value;
    use lean_types::BoxedApi;
    use lean_types::lean::data::lsp::basic::{
        PartialResultParams, PartialResultParamsApi, TextEdit, TextEditApi, WorkDoneProgressParams,
        WorkDoneProgressParamsApi,
    };
    use lean_types::lean::data::lsp::code_actions::{CodeAction, CodeActionApi};
    use lean_types::lean::elab::info_tree::types::{CustomInfoApi, InfoTreeView, InfoView};
    use lean_types::lean::server::code_actions::basic::{LazyCodeAction, LazyCodeActionApi};
    use lean_types::lean::server::file_worker::utils::{
        EditableDocumentApi, EditableDocumentCoreApi,
    };
    use lean_types::lean::server::requests::RequestContextApi;
    use lean_types::lean::server::utils::DocumentMetaApi;
    let InfoTreeView::Node { children, .. } = node.view() else {
        return Ok(lean_obj::LArray::new());
    };
    // the first child `.node (.ofCustomInfo { stx, value }) _` holding a `GuardMsgFailure`
    let tn = guard_msg_failure_type_name();
    let mut found: Option<(lean_types::init::prelude::Syntax, LString)> = None;
    for k in 0..children.size() {
        let t = children.get(k).expect("a child");
        if let InfoTreeView::Node { i: info, .. } = t.view() {
            if let InfoView::OfCustomInfo { i } = info.view() {
                if let Some(res) = lean_calls::init::dynamic::get_q_impl(i.value(), &tn).get() {
                    found = Some((i.stx().clone(), res.clone()));
                    break;
                }
            }
        }
    }
    let Some((stx, res)) = found else {
        return Ok(lean_obj::LArray::new());
    };
    let doc = rc.doc().clone();
    let eager = CodeAction::mk(
        WorkDoneProgressParams::mk(LOption::none()),
        PartialResultParams::mk(LOption::none()),
        LString::new("Update #guard_msgs with generated message"),
        LOption::some(LString::new("quickfix")),
        LOption::none(),
        LOption::some(lean_types::Boxed::new(true)),
        LOption::none(),
        LOption::none(),
        LOption::none(),
        LOption::none(),
    );
    // an `IO CodeAction`: the edit computed when the client asks for it, possibly on another
    // thread (what it captures is shared)
    let (e_sh, stx_sh, res_sh, doc_sh) = (
        lean_obj::Shared::new(eager.clone()),
        lean_obj::Shared::new(stx),
        lean_obj::Shared::new(res),
        lean_obj::Shared::new(doc),
    );
    let lazy = lean_obj::closure::Closure::from_fn(1, move |_| {
        let (e2, stx, res, doc) = (
            e_sh.get().clone(),
            stx_sh.get().clone(),
            res_sh.get().clone(),
            doc_sh.get().clone(),
        );
        let ca = (|| {
            let Some(start) = slean_init::core_data::init::prelude::syntax_get_pos_q(&stx, true)
                .get()
                .cloned()
            else {
                return e2.clone();
            };
            let head_less = slean_init::core_data::init::syntax::syntax_set_arg(
                stx.clone(),
                &Nat::from_u64(0),
                slean_init::core_data::init::prelude::mk_null_node(lean_obj::LArray::new()),
            );
            let Some(tail) =
                slean_init::core_data::init::prelude::syntax_get_pos_q(&head_less, true)
                    .get()
                    .cloned()
            else {
                return e2.clone();
            };
            let res = reveal_trailing_whitespace(res.clone());
            let s = res.as_str();
            let new_text = if s.is_empty() {
                String::new()
            } else if s.chars().count() <= 100 - 7 && !s.contains('\n') {
                format!("/-- {s} -/\n")
            } else {
                format!("/--\n{s}\n-/\n")
            };
            let range = crate::data::data::lsp_utf16::utf8_range_to_lsp_range(
                doc.to_editable_document_core().meta().text().clone(),
                <lean_types::lean::syntax::Range as lean_types::lean::syntax::RangeApi>::mk(
                    start, tail,
                ),
            );
            let edit = crate::data::data::lsp::workspace_edit_of_text_edit(
                crate::server::server::file_worker::utils::editable_document_versioned_identifier(
                    doc.clone(),
                ),
                TextEdit::mk(
                    range,
                    LString::new(&new_text),
                    LOption::none(),
                    LOption::none(),
                ),
            );
            e2.clone().with_edit_q(LOption::some(edit))
        })();
        lean_obj::closure::est_out(Ok(ca.into_obj()))
    });
    let action = LazyCodeAction::mk(eager, LOption::some(lazy.into_obj()));
    Ok(lean_obj::LArray::from_vec(vec![action]))
}

// ---------------------------------------------------------------------------------------------
// The generic helpers elabGuardMsgs calls (in place of their compiled specializations): String's
// instances for `Diff.diff`/`linesToString`, and `getDocStringText` at `CommandElabM`.

lean_obj::global! {
    pub static TO_STRING_STRING: lean_types::init::data::to_string::basic::ToString<LString> =
        "l_instToStringString";
    pub static INHABITED_STRING: lean_types::init::prelude::Inhabited<LString> =
        "l_String_instInhabited";
}

lean_obj::import! {
    pap fn dec_eq_string_pap() -> lean_obj::closure::Closure = "l_instDecidableEqString___boxed" / 2;
}

/// `Diff.diff original edited` on lines (`String`'s `BEq` from its `DecidableEq`, `Hashable`,
/// `Inhabited`), then `linesToString` (Lean source: src/Lean/Util/Diff.lean).
fn diff_lines(original: lean_obj::LArray<LString>, edited: lean_obj::LArray<LString>) -> LString {
    use lean_obj::Value as _;
    let beq = slean_init::core_data::init::prelude::inst_beq_of_decidable_eq(
        dec_eq_string_pap().into_obj(),
    );
    let d = crate::data::util::diff::diff(
        ::lean_obj::retype(beq),
        ::lean_obj::retype(
            slean_init::lean_globals::init::prelude::INST_HASHABLE_STRING
                .get()
                .clone(),
        ),
        ::lean_obj::retype(INHABITED_STRING.get().clone()),
        ::lean_obj::retype(original),
        ::lean_obj::retype(edited),
    );
    crate::data::util::diff::lines_to_string(
        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(TO_STRING_STRING.get().clone())),
        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(d)),
    )
}

/// `getDocStringText stx` at `CommandElabM`: the comment body's text, else `throwErrorAt stx
/// "unexpected doc string{indentD stx}"` (Lean source: src/Lean/DocString/Extension.lean).
fn get_doc_string_text_cmd(
    m: &mut lean_types::monad::CommandM<'_>,
    stx: &lean_types::init::prelude::Syntax,
) -> Result<LString, lean_types::lean::exception::Exception> {
    use crate::elab::port_util::arg;
    use lean_types::init::prelude::SyntaxView;
    let body = arg(stx, 1);

    if let SyntaxView::Node { kind: k, args, .. } = body.view() {
        if *k == kind(&["Lean", "Parser", "Command", "commentBody"]) && args.len() == 2 {
            if let SyntaxView::Atom { val, .. } = args.get(0).expect("two arguments").view() {
                return Ok(val.clone());
            }
        }
    }

    let msg = crate::m!(
        "unexpected doc string",
        crate::data::vocab::message::indent_d(crate::data::vocab::message_format::of_syntax(
            stx.clone()
        ))
    );
    crate::elab::syntax::throw_error_at_cmd(m, stx, msg)
}

lean_obj::import! {
    pap fn guard_msgs_code_action_pap() -> lean_obj::closure::Closure =
        "l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___boxed" / 6;
}

/// `@[builtin_command_code_action guardMsgsCmd] def guardMsgsCodeAction`'s registration (the
/// `_regBuiltin.….declare_1` entry): `CodeAction.insertBuiltin #[``guardMsgsCmd]
/// guardMsgsCodeAction`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.GuardMsgs.0.Lean.Elab.Tactic.GuardMsgs.guardMsgsCodeAction._regBuiltin.Lean.Elab.Tactic.GuardMsgs.guardMsgsCodeAction.declare_1._@.Lean.Elab.GuardMsgs.1904941021._hygCtx._hyg.354",
    io,
    boxed
)]
pub fn init_fn_guard_msgs_code_action() -> Result<(), lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    let kind =
        lean_obj::Shared::new(crate::core::rt::names::name(&["Lean", "guardMsgsCmd"])).into_inner();
    let args = lean_obj::Shared::new(lean_obj::LArray::from_vec(vec![kind])).into_inner();
    crate::server::server::code_actions::attr::exports::insert_builtin(
        &args,
        guard_msgs_code_action_pap().into_obj(),
    )
    .map(drop)
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::s;
    lean_obj::import! {
        fn f_l_lean_name_mkstr5(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr5";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Tactic.GuardMsgs.instTypeNameGuardMsgFailure", module = "Lean.Elab.GuardMsgs")] pub c_l_lean_elab_tactic_guardmsgs_insttypenameguardmsgfailure "Lean.Elab.Tactic.GuardMsgs.instTypeNameGuardMsgFailure" = {
        let v492_x_1 = s("GuardMsgFailure");
        let v492_x_2 = s("GuardMsgs");
        let v492_x_3 = s("Tactic");
        let v492_x_4 = s("Elab");
        let v492_x_5 = s("Lean");
        f_l_lean_name_mkstr5(v492_x_5.clone(), v492_x_4.clone(), v492_x_3.clone(), v492_x_2.clone(), v492_x_1.clone())
    } }
}

#[cfg(test)]
mod docstring_tests {
    use super::docstring_matches;

    /// spec 001 DEC-9: `#guard_msgs` matches its docstring up to the generated IDs' numbers
    /// (tests/elab/info_trees.lean's docstring, written by stock Lean, against native
    /// `SynthInstance`'s `_uniq.15.3`), in both modes; two IDs merged, one split, or two swapped
    /// across kinds still fail (positive controls).
    #[test]
    fn guard_msgs_docstrings_match_up_to_generated_ids() {
        let stock = "• Nat : some Sort.{?_uniq.1}\n• Nat.zero_le : some LE.le.{0} Nat _uniq.47.3 @";
        let native =
            "• Nat : some Sort.{?_uniq.1}\n• Nat.zero_le : some LE.le.{0} Nat _uniq.15.3 @";
        assert!(docstring_matches(stock, native, false));
        assert!(docstring_matches("?m.5 =?= ?m.6", "?m.12 =?= ?m.13", false));
        assert!(
            !docstring_matches("?m.5 =?= ?m.6", "?m.12 =?= ?m.12", false),
            "merged"
        );
        assert!(
            !docstring_matches("?m.5 =?= ?m.5", "?m.12 =?= ?m.13", false),
            "split"
        );
        assert!(
            !docstring_matches("?m.5 ?u.6", "?u.5 ?m.6", false),
            "kinds swapped"
        );
        assert!(!docstring_matches("x", "y", false));
        assert!(docstring_matches(
            "?m.5 = ?m.6",
            "error: ?m.12 = ?m.13 here",
            true
        ));
        assert!(!docstring_matches(
            "?m.5 = ?m.6",
            "error: ?m.12 = ?m.12 here",
            true
        ));
    }
}
