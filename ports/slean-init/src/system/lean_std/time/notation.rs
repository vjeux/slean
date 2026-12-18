//! `Std.Time.Notation` (src/Std/Time/Notation.lean, Lean v4.37.0): the parser descriptors of its
//! term syntaxes (`date(…)`, `time(…)`, `datetime(…)`, `offset(…)`, `timezone(…)`, `zoned(…)`),
//! transcribed from the IR (`cargo xtask const-check --emit`, spec 016): the globals compiled code
//! reads (spec 035 FR10).

#![forbid(unsafe_code)]

pub mod spec;

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr3";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.termDate(_)", module = "Std.Time.Notation")] pub c_l_std_time_termdate_x28_x29 "Std.Time.«termDate(_)»" = {
        let x_1 = c_l_std_time_termdate_x28_x29_closed_6();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termdate_x28_x29_closed_0 "Std.Time.«termDate(_)»._closed_0" = {
        let x_1 = s("termDate(_)");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termdate_x28_x29_closed_1 "Std.Time.«termDate(_)»._closed_1" = {
        let x_1 = c_l_std_time_termdate_x28_x29_closed_0();
        let x_2 = c_l_private_std_time_notation_0_std_time_syntaxbounded_closed_3();
        let x_3 = c_l_private_std_time_notation_0_std_time_syntaxbounded_closed_2();
        let x_4 = f_l_lean_name_mkstr3(x_3.clone(), x_2.clone(), x_1.clone());
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termdate_x28_x29_closed_2 "Std.Time.«termDate(_)»._closed_2" = {
        let x_1 = s("date(");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termdate_x28_x29_closed_3 "Std.Time.«termDate(_)»._closed_3" = {
        let x_1 = c_l_std_time_termdate_x28_x29_closed_2();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termdate_x28_x29_closed_4 "Std.Time.«termDate(_)»._closed_4" = {
        let x_1 = c_l_std_time_termzoned_x28_x29_closed_6();
        let x_2 = c_l_std_time_termdate_x28_x29_closed_3();
        let x_3 = c_l_std_time_termzoned_x28_x29_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termdate_x28_x29_closed_5 "Std.Time.«termDate(_)»._closed_5" = {
        let x_1 = c_l_std_time_termzoned_x28_x29_closed_8();
        let x_2 = c_l_std_time_termdate_x28_x29_closed_4();
        let x_3 = c_l_std_time_termzoned_x28_x29_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termdate_x28_x29_closed_6 "Std.Time.«termDate(_)»._closed_6" = {
        let x_1 = c_l_std_time_termdate_x28_x29_closed_5();
        let x_2 = boxed(1024);
        let x_3 = c_l_std_time_termdate_x28_x29_closed_1();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.termDatetime(_)", module = "Std.Time.Notation")] pub c_l_std_time_termdatetime_x28_x29 "Std.Time.«termDatetime(_)»" = {
        let x_1 = c_l_std_time_termdatetime_x28_x29_closed_6();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termdatetime_x28_x29_closed_0 "Std.Time.«termDatetime(_)»._closed_0" = {
        let x_1 = s("termDatetime(_)");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termdatetime_x28_x29_closed_1 "Std.Time.«termDatetime(_)»._closed_1" = {
        let x_1 = c_l_std_time_termdatetime_x28_x29_closed_0();
        let x_2 = c_l_private_std_time_notation_0_std_time_syntaxbounded_closed_3();
        let x_3 = c_l_private_std_time_notation_0_std_time_syntaxbounded_closed_2();
        let x_4 = f_l_lean_name_mkstr3(x_3.clone(), x_2.clone(), x_1.clone());
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termdatetime_x28_x29_closed_2 "Std.Time.«termDatetime(_)»._closed_2" = {
        let x_1 = s("datetime(");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termdatetime_x28_x29_closed_3 "Std.Time.«termDatetime(_)»._closed_3" = {
        let x_1 = c_l_std_time_termdatetime_x28_x29_closed_2();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termdatetime_x28_x29_closed_4 "Std.Time.«termDatetime(_)»._closed_4" = {
        let x_1 = c_l_std_time_termzoned_x28_x29_closed_6();
        let x_2 = c_l_std_time_termdatetime_x28_x29_closed_3();
        let x_3 = c_l_std_time_termzoned_x28_x29_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termdatetime_x28_x29_closed_5 "Std.Time.«termDatetime(_)»._closed_5" = {
        let x_1 = c_l_std_time_termzoned_x28_x29_closed_8();
        let x_2 = c_l_std_time_termdatetime_x28_x29_closed_4();
        let x_3 = c_l_std_time_termzoned_x28_x29_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termdatetime_x28_x29_closed_6 "Std.Time.«termDatetime(_)»._closed_6" = {
        let x_1 = c_l_std_time_termdatetime_x28_x29_closed_5();
        let x_2 = boxed(1024);
        let x_3 = c_l_std_time_termdatetime_x28_x29_closed_1();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.termOffset(_)", module = "Std.Time.Notation")] pub c_l_std_time_termoffset_x28_x29 "Std.Time.«termOffset(_)»" = {
        let x_1 = c_l_std_time_termoffset_x28_x29_closed_6();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termoffset_x28_x29_closed_0 "Std.Time.«termOffset(_)»._closed_0" = {
        let x_1 = s("termOffset(_)");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termoffset_x28_x29_closed_1 "Std.Time.«termOffset(_)»._closed_1" = {
        let x_1 = c_l_std_time_termoffset_x28_x29_closed_0();
        let x_2 = c_l_private_std_time_notation_0_std_time_syntaxbounded_closed_3();
        let x_3 = c_l_private_std_time_notation_0_std_time_syntaxbounded_closed_2();
        let x_4 = f_l_lean_name_mkstr3(x_3.clone(), x_2.clone(), x_1.clone());
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termoffset_x28_x29_closed_2 "Std.Time.«termOffset(_)»._closed_2" = {
        let x_1 = s("offset(");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termoffset_x28_x29_closed_3 "Std.Time.«termOffset(_)»._closed_3" = {
        let x_1 = c_l_std_time_termoffset_x28_x29_closed_2();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termoffset_x28_x29_closed_4 "Std.Time.«termOffset(_)»._closed_4" = {
        let x_1 = c_l_std_time_termzoned_x28_x29_closed_6();
        let x_2 = c_l_std_time_termoffset_x28_x29_closed_3();
        let x_3 = c_l_std_time_termzoned_x28_x29_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termoffset_x28_x29_closed_5 "Std.Time.«termOffset(_)»._closed_5" = {
        let x_1 = c_l_std_time_termzoned_x28_x29_closed_8();
        let x_2 = c_l_std_time_termoffset_x28_x29_closed_4();
        let x_3 = c_l_std_time_termzoned_x28_x29_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termoffset_x28_x29_closed_6 "Std.Time.«termOffset(_)»._closed_6" = {
        let x_1 = c_l_std_time_termoffset_x28_x29_closed_5();
        let x_2 = boxed(1024);
        let x_3 = c_l_std_time_termoffset_x28_x29_closed_1();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.termTime(_)", module = "Std.Time.Notation")] pub c_l_std_time_termtime_x28_x29 "Std.Time.«termTime(_)»" = {
        let x_1 = c_l_std_time_termtime_x28_x29_closed_6();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termtime_x28_x29_closed_0 "Std.Time.«termTime(_)»._closed_0" = {
        let x_1 = s("termTime(_)");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termtime_x28_x29_closed_1 "Std.Time.«termTime(_)»._closed_1" = {
        let x_1 = c_l_std_time_termtime_x28_x29_closed_0();
        let x_2 = c_l_private_std_time_notation_0_std_time_syntaxbounded_closed_3();
        let x_3 = c_l_private_std_time_notation_0_std_time_syntaxbounded_closed_2();
        let x_4 = f_l_lean_name_mkstr3(x_3.clone(), x_2.clone(), x_1.clone());
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termtime_x28_x29_closed_2 "Std.Time.«termTime(_)»._closed_2" = {
        let x_1 = s("time(");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termtime_x28_x29_closed_3 "Std.Time.«termTime(_)»._closed_3" = {
        let x_1 = c_l_std_time_termtime_x28_x29_closed_2();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termtime_x28_x29_closed_4 "Std.Time.«termTime(_)»._closed_4" = {
        let x_1 = c_l_std_time_termzoned_x28_x29_closed_6();
        let x_2 = c_l_std_time_termtime_x28_x29_closed_3();
        let x_3 = c_l_std_time_termzoned_x28_x29_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termtime_x28_x29_closed_5 "Std.Time.«termTime(_)»._closed_5" = {
        let x_1 = c_l_std_time_termzoned_x28_x29_closed_8();
        let x_2 = c_l_std_time_termtime_x28_x29_closed_4();
        let x_3 = c_l_std_time_termzoned_x28_x29_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termtime_x28_x29_closed_6 "Std.Time.«termTime(_)»._closed_6" = {
        let x_1 = c_l_std_time_termtime_x28_x29_closed_5();
        let x_2 = boxed(1024);
        let x_3 = c_l_std_time_termtime_x28_x29_closed_1();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.termTimezone(_)", module = "Std.Time.Notation")] pub c_l_std_time_termtimezone_x28_x29 "Std.Time.«termTimezone(_)»" = {
        let x_1 = c_l_std_time_termtimezone_x28_x29_closed_6();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termtimezone_x28_x29_closed_0 "Std.Time.«termTimezone(_)»._closed_0" = {
        let x_1 = s("termTimezone(_)");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termtimezone_x28_x29_closed_1 "Std.Time.«termTimezone(_)»._closed_1" = {
        let x_1 = c_l_std_time_termtimezone_x28_x29_closed_0();
        let x_2 = c_l_private_std_time_notation_0_std_time_syntaxbounded_closed_3();
        let x_3 = c_l_private_std_time_notation_0_std_time_syntaxbounded_closed_2();
        let x_4 = f_l_lean_name_mkstr3(x_3.clone(), x_2.clone(), x_1.clone());
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termtimezone_x28_x29_closed_2 "Std.Time.«termTimezone(_)»._closed_2" = {
        let x_1 = s("timezone(");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termtimezone_x28_x29_closed_3 "Std.Time.«termTimezone(_)»._closed_3" = {
        let x_1 = c_l_std_time_termtimezone_x28_x29_closed_2();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termtimezone_x28_x29_closed_4 "Std.Time.«termTimezone(_)»._closed_4" = {
        let x_1 = c_l_std_time_termzoned_x28_x29_closed_6();
        let x_2 = c_l_std_time_termtimezone_x28_x29_closed_3();
        let x_3 = c_l_std_time_termzoned_x28_x29_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termtimezone_x28_x29_closed_5 "Std.Time.«termTimezone(_)»._closed_5" = {
        let x_1 = c_l_std_time_termzoned_x28_x29_closed_8();
        let x_2 = c_l_std_time_termtimezone_x28_x29_closed_4();
        let x_3 = c_l_std_time_termzoned_x28_x29_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termtimezone_x28_x29_closed_6 "Std.Time.«termTimezone(_)»._closed_6" = {
        let x_1 = c_l_std_time_termtimezone_x28_x29_closed_5();
        let x_2 = boxed(1024);
        let x_3 = c_l_std_time_termtimezone_x28_x29_closed_1();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.termZoned(_)", module = "Std.Time.Notation")] pub c_l_std_time_termzoned_x28_x29 "Std.Time.«termZoned(_)»" = {
        let x_1 = c_l_std_time_termzoned_x28_x29_closed_10();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termzoned_x28_x29_closed_0 "Std.Time.«termZoned(_)»._closed_0" = {
        let x_1 = s("termZoned(_)");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termzoned_x28_x29_closed_1 "Std.Time.«termZoned(_)»._closed_1" = {
        let x_1 = c_l_std_time_termzoned_x28_x29_closed_0();
        let x_2 = c_l_private_std_time_notation_0_std_time_syntaxbounded_closed_3();
        let x_3 = c_l_private_std_time_notation_0_std_time_syntaxbounded_closed_2();
        let x_4 = f_l_lean_name_mkstr3(x_3.clone(), x_2.clone(), x_1.clone());
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termzoned_x28_x29_closed_10 "Std.Time.«termZoned(_)»._closed_10" = {
        let x_1 = c_l_std_time_termzoned_x28_x29_closed_9();
        let x_2 = boxed(1024);
        let x_3 = c_l_std_time_termzoned_x28_x29_closed_1();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termzoned_x28_x29_closed_2 "Std.Time.«termZoned(_)»._closed_2" = {
        let x_1 = s("andthen");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termzoned_x28_x29_closed_3 "Std.Time.«termZoned(_)»._closed_3" = {
        let x_1 = c_l_std_time_termzoned_x28_x29_closed_2();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termzoned_x28_x29_closed_4 "Std.Time.«termZoned(_)»._closed_4" = {
        let x_1 = s("zoned(");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termzoned_x28_x29_closed_5 "Std.Time.«termZoned(_)»._closed_5" = {
        let x_1 = c_l_std_time_termzoned_x28_x29_closed_4();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termzoned_x28_x29_closed_6 "Std.Time.«termZoned(_)»._closed_6" = {
        let x_1 = c_l_private_std_time_notation_0_std_time_syntaxstring_closed_1();
        let x_2 = ctor(0, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termzoned_x28_x29_closed_7 "Std.Time.«termZoned(_)»._closed_7" = {
        let x_1 = c_l_std_time_termzoned_x28_x29_closed_6();
        let x_2 = c_l_std_time_termzoned_x28_x29_closed_5();
        let x_3 = c_l_std_time_termzoned_x28_x29_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termzoned_x28_x29_closed_8 "Std.Time.«termZoned(_)»._closed_8" = {
        let x_1 = c_l_private_std_time_notation_0_std_time_syntaxbounded_closed_49();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termzoned_x28_x29_closed_9 "Std.Time.«termZoned(_)»._closed_9" = {
        let x_1 = c_l_std_time_termzoned_x28_x29_closed_8();
        let x_2 = c_l_std_time_termzoned_x28_x29_closed_7();
        let x_3 = c_l_std_time_termzoned_x28_x29_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.termZoned(_,_)", module = "Std.Time.Notation")] pub c_l_std_time_termzoned_x28_x2c_x29 "Std.Time.«termZoned(_,_)»" = {
        let x_1 = c_l_std_time_termzoned_x28_x2c_x29_closed_10();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termzoned_x28_x2c_x29_closed_0 "Std.Time.«termZoned(_,_)»._closed_0" = {
        let x_1 = s("termZoned(_,_)");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termzoned_x28_x2c_x29_closed_1 "Std.Time.«termZoned(_,_)»._closed_1" = {
        let x_1 = c_l_std_time_termzoned_x28_x2c_x29_closed_0();
        let x_2 = c_l_private_std_time_notation_0_std_time_syntaxbounded_closed_3();
        let x_3 = c_l_private_std_time_notation_0_std_time_syntaxbounded_closed_2();
        let x_4 = f_l_lean_name_mkstr3(x_3.clone(), x_2.clone(), x_1.clone());
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termzoned_x28_x2c_x29_closed_10 "Std.Time.«termZoned(_,_)»._closed_10" = {
        let x_1 = c_l_std_time_termzoned_x28_x2c_x29_closed_9();
        let x_2 = boxed(1024);
        let x_3 = c_l_std_time_termzoned_x28_x2c_x29_closed_1();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termzoned_x28_x2c_x29_closed_2 "Std.Time.«termZoned(_,_)»._closed_2" = {
        let x_1 = s(",");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termzoned_x28_x2c_x29_closed_3 "Std.Time.«termZoned(_,_)»._closed_3" = {
        let x_1 = c_l_std_time_termzoned_x28_x2c_x29_closed_2();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termzoned_x28_x2c_x29_closed_4 "Std.Time.«termZoned(_,_)»._closed_4" = {
        let x_1 = c_l_std_time_termzoned_x28_x2c_x29_closed_3();
        let x_2 = c_l_std_time_termzoned_x28_x29_closed_7();
        let x_3 = c_l_std_time_termzoned_x28_x29_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termzoned_x28_x2c_x29_closed_5 "Std.Time.«termZoned(_,_)»._closed_5" = {
        let x_1 = s("term");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termzoned_x28_x2c_x29_closed_6 "Std.Time.«termZoned(_,_)»._closed_6" = {
        let x_1 = c_l_std_time_termzoned_x28_x2c_x29_closed_5();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termzoned_x28_x2c_x29_closed_7 "Std.Time.«termZoned(_,_)»._closed_7" = {
        let x_1 = boxed(0);
        let x_2 = c_l_std_time_termzoned_x28_x2c_x29_closed_6();
        let x_3 = ctor(7, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termzoned_x28_x2c_x29_closed_8 "Std.Time.«termZoned(_,_)»._closed_8" = {
        let x_1 = c_l_std_time_termzoned_x28_x2c_x29_closed_7();
        let x_2 = c_l_std_time_termzoned_x28_x2c_x29_closed_4();
        let x_3 = c_l_std_time_termzoned_x28_x29_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termzoned_x28_x2c_x29_closed_9 "Std.Time.«termZoned(_,_)»._closed_9" = {
        let x_1 = c_l_std_time_termzoned_x28_x29_closed_8();
        let x_2 = c_l_std_time_termzoned_x28_x2c_x29_closed_8();
        let x_3 = c_l_std_time_termzoned_x28_x29_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_time_notation_0_std_time_syntaxbounded_closed_2 "_private.Std.Time.Notation.0.Std.Time.syntaxBounded._closed_2" = {
        let x_1 = s("Std");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_time_notation_0_std_time_syntaxbounded_closed_3 "_private.Std.Time.Notation.0.Std.Time.syntaxBounded._closed_3" = {
        let x_1 = s("Time");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_time_notation_0_std_time_syntaxbounded_closed_49 "_private.Std.Time.Notation.0.Std.Time.syntaxBounded._closed_49" = {
        let x_1 = s(")");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_time_notation_0_std_time_syntaxstring_closed_0 "_private.Std.Time.Notation.0.Std.Time.syntaxString._closed_0" = {
        let x_1 = s("str");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_time_notation_0_std_time_syntaxstring_closed_1 "_private.Std.Time.Notation.0.Std.Time.syntaxString._closed_1" = {
        let x_1 = c_l_private_std_time_notation_0_std_time_syntaxstring_closed_0();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
}
