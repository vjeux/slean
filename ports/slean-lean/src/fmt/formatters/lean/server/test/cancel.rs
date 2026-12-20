//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Lean/Server/Test/Cancel.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_WAIT_FOR_CANCEL_ONCE_COMMAND =
        "Lean.Server.Test.Cancel.commandWait_for_cancel_once_command_";
    K_WAIT_FOR_TEST_TASK = "Lean.Server.Test.Cancel.tacticWait_for_test_task_";
    K_WAIT_FOR_SYNC = "Lean.Server.Test.Cancel.tacticWait_for_sync_";
    K_BLOCK_UNTIL_CANCELLED = "Lean.Server.Test.Cancel.tacticBlock_until_cancelled_";
    K_NUM = "num";
    K_STR = "str";
}

/// `tk arg`, `arg` of kind `k`: the keyword applied to its argument.
fn keyword_applied(m: &mut FmtM<'_>, stx: &Syntax, k: &Name) -> R<TaggedDoc> {
    let a = arg_of(stx, 1, k)?;
    let tk = fmt(m, arg(stx, 0))?;
    let a = fmt(m, a)?;
    Ok(l::pseudo_application(
        &[tk, a],
        l::PseudoApplicationFormat::default(),
    ))
}

#[lean_obj::builtin_fmt(
    "Lean.Server.Test.Cancel.commandWait_for_cancel_once_command_",
    decl = "Lean.Fmt.fmtWaitForCancelOnceCommand",
    lean_src = "Lean/Fmt/Formatters/Lean/Server/Test/Cancel.lean:17"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtWaitForCancelOnceCommand", boxed)]
pub fn fmt_wait_for_cancel_once_command(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_WAIT_FOR_CANCEL_ONCE_COMMAND.get()))?;
        keyword_applied(m, &stx, K_NUM.get())
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Server.Test.Cancel.tacticWait_for_test_task_",
    decl = "Lean.Fmt.fmtWaitForTestTask",
    lean_src = "Lean/Fmt/Formatters/Lean/Server/Test/Cancel.lean:26"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtWaitForTestTask", boxed)]
pub fn fmt_wait_for_test_task(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_WAIT_FOR_TEST_TASK.get()))?;
        keyword_applied(m, &stx, K_STR.get())
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Server.Test.Cancel.tacticWait_for_sync_",
    decl = "Lean.Fmt.fmtWaitForSync",
    lean_src = "Lean/Fmt/Formatters/Lean/Server/Test/Cancel.lean:35"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtWaitForSync", boxed)]
pub fn fmt_wait_for_sync(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_WAIT_FOR_SYNC.get()))?;
        keyword_applied(m, &stx, K_STR.get())
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Server.Test.Cancel.tacticBlock_until_cancelled_",
    decl = "Lean.Fmt.fmtBlockUntilCancelled",
    lean_src = "Lean/Fmt/Formatters/Lean/Server/Test/Cancel.lean:43"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBlockUntilCancelled", boxed)]
pub fn fmt_block_until_cancelled(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_BLOCK_UNTIL_CANCELLED.get()))?;
        keyword_applied(m, &stx, K_STR.get())
    })
}
