//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Std/Time/Notation.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::prelude::*;
use spec::{fmt_spec_application, fmt_spec_application_with_arg};

pub mod spec;

crate::static_name! {
    K_ZONED = "Std.Time.termZoned(_)";
    K_ZONED_WITH_TIME_ZONE = "Std.Time.termZoned(_,_)";
    K_DATETIME = "Std.Time.termDatetime(_)";
    K_DATE = "Std.Time.termDate(_)";
    K_TIME = "Std.Time.termTime(_)";
    K_OFFSET = "Std.Time.termOffset(_)";
    K_TIMEZONE = "Std.Time.termTimezone(_)";
}

#[lean_obj::builtin_fmt(
    "Std.Time.termZoned(_)",
    decl = "Lean.Fmt.fmtZonedDateTime",
    lean_src = "Lean/Fmt/Formatters/Std/Time/Notation.lean:18"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtZonedDateTime", boxed)]
pub fn fmt_zoned_date_time(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ZONED.get()))?;
        fmt_spec_application(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Std.Time.termZoned(_,_)",
    decl = "Lean.Fmt.fmtZonedDateTimeWithTimeZone",
    lean_src = "Lean/Fmt/Formatters/Std/Time/Notation.lean:27"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtZonedDateTimeWithTimeZone", boxed)]
pub fn fmt_zoned_date_time_with_time_zone(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ZONED_WITH_TIME_ZONE.get()))?;
        fmt_spec_application_with_arg(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Std.Time.termDatetime(_)",
    decl = "Lean.Fmt.fmtPlainDateTime",
    lean_src = "Lean/Fmt/Formatters/Std/Time/Notation.lean:38"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtPlainDateTime", boxed)]
pub fn fmt_plain_date_time(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DATETIME.get()))?;
        fmt_spec_application(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Std.Time.termDate(_)",
    decl = "Lean.Fmt.fmtPlainDate",
    lean_src = "Lean/Fmt/Formatters/Std/Time/Notation.lean:47"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtPlainDate", boxed)]
pub fn fmt_plain_date(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DATE.get()))?;
        fmt_spec_application(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Std.Time.termTime(_)",
    decl = "Lean.Fmt.fmtPlainTime",
    lean_src = "Lean/Fmt/Formatters/Std/Time/Notation.lean:56"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtPlainTime", boxed)]
pub fn fmt_plain_time(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TIME.get()))?;
        fmt_spec_application(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Std.Time.termOffset(_)",
    decl = "Lean.Fmt.fmtTimeZoneOffset",
    lean_src = "Lean/Fmt/Formatters/Std/Time/Notation.lean:65"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTimeZoneOffset", boxed)]
pub fn fmt_time_zone_offset(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_OFFSET.get()))?;
        fmt_spec_application(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Std.Time.termTimezone(_)",
    decl = "Lean.Fmt.fmtTimeZone",
    lean_src = "Lean/Fmt/Formatters/Std/Time/Notation.lean:74"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTimeZone", boxed)]
pub fn fmt_time_zone(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TIMEZONE.get()))?;
        fmt_spec_application(m, &stx)
    })
}
