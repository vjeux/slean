//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Util/Module.lean`
//! (Copyright Lean FRO, Apache 2.0): module syntax construction for the auto-formatter.

#![forbid(unsafe_code)]

use crate::core::rt::names::name;
use lean_obj::{LArray, LString};
use lean_types::init::prelude::{
    Except, ExceptApi as _, Name, SourceInfo, SourceInfoApi as _, Syntax, SyntaxApi as _,
};
use lean_types::lean::fmt::fmt_m::error::{Error, ErrorApi as _, InputError, InputErrorApi as _};
use lean_types::{Option as LOption, OptionApi as _};

crate::static_name! {
    N_HEADER = "Lean.Parser.Module.header";
    N_MODULE = "Lean.Parser.Module.module";
    N_CMDS = "Lean.Parser.Module.cmds";
    N_EOI = "Lean.Parser.Command.eoi";
}

pub fn header_kind() -> Name {
    N_HEADER.get().clone()
}

pub fn module_kind() -> Name {
    N_MODULE.get().clone()
}

pub fn cmds_kind() -> Name {
    N_CMDS.get().clone()
}

/// `Lean.Fmt.findAbnormalTerminalCommand? stxs`.
#[lean_obj::lean_export("Lean.Fmt.findAbnormalTerminalCommand?", boxed)]
pub fn find_abnormal_terminal_command_q(stxs: &LArray<Syntax>) -> LOption<Syntax> {
    for stx in stxs.iter() {
        let is_term = crate::parser::safe::module::is_terminal_command(stx);
        if is_term
            && !slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), N_EOI.get())
        {
            return LOption::some(stx.clone());
        }
    }
    LOption::none()
}

/// `Lean.Fmt.mkModuleSyntax headerStx cmdStxs`.
#[lean_obj::lean_export("Lean.Fmt.mkModuleSyntax")]
pub fn mk_module_syntax(header_stx: Syntax, cmd_stxs: LArray<Syntax>) -> Except<Error, Syntax> {
    if let Some(abnormal) = find_abnormal_terminal_command_q(&cmd_stxs).get().cloned() {
        return Except::error(Error::input(InputError::early_termination_command(
            abnormal,
            LString::new("Cannot format file with early termination commands (e.g. `#exit`)."),
        )));
    }
    let cmds = Syntax::node(
        SourceInfo::none(),
        name(&["Lean", "Parser", "Module", "cmds"]),
        cmd_stxs,
    );
    let module_node = Syntax::node(
        SourceInfo::none(),
        name(&["Lean", "Parser", "Module", "module"]),
        LArray::from_vec(vec![header_stx, cmds]),
    );
    Except::ok(module_node)
}
/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::s;
    lean_obj::import! {
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.cmdsKind", module = "Lean.Fmt.Util.Module")] pub c_l_lean_fmt_cmdskind "Lean.Fmt.cmdsKind" = {
        let x_1 = c_l_lean_fmt_cmdskind_closed_1();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_cmdskind_closed_0 "Lean.Fmt.cmdsKind._closed_0" = {
        let x_1 = s("cmds");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_cmdskind_closed_1 "Lean.Fmt.cmdsKind._closed_1" = {
        let x_1 = c_l_lean_fmt_cmdskind_closed_0();
        let x_2 = c_l_lean_fmt_headerkind_closed_2();
        let x_3 = c_l_lean_fmt_headerkind_closed_1();
        let x_4 = c_l_lean_fmt_headerkind_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.headerKind", module = "Lean.Fmt.Util.Module")] pub c_l_lean_fmt_headerkind "Lean.Fmt.headerKind" = {
        let x_1 = c_l_lean_fmt_headerkind_closed_4();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_headerkind_closed_0 "Lean.Fmt.headerKind._closed_0" = {
        let x_1 = s("Lean");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_headerkind_closed_1 "Lean.Fmt.headerKind._closed_1" = {
        let x_1 = s("Parser");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_headerkind_closed_2 "Lean.Fmt.headerKind._closed_2" = {
        let x_1 = s("Module");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_headerkind_closed_3 "Lean.Fmt.headerKind._closed_3" = {
        let x_1 = s("header");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_headerkind_closed_4 "Lean.Fmt.headerKind._closed_4" = {
        let x_1 = c_l_lean_fmt_headerkind_closed_3();
        let x_2 = c_l_lean_fmt_headerkind_closed_2();
        let x_3 = c_l_lean_fmt_headerkind_closed_1();
        let x_4 = c_l_lean_fmt_headerkind_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.moduleKind", module = "Lean.Fmt.Util.Module")] pub c_l_lean_fmt_modulekind "Lean.Fmt.moduleKind" = {
        let x_1 = c_l_lean_fmt_modulekind_closed_1();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_modulekind_closed_0 "Lean.Fmt.moduleKind._closed_0" = {
        let x_1 = s("module");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_modulekind_closed_1 "Lean.Fmt.moduleKind._closed_1" = {
        let x_1 = c_l_lean_fmt_modulekind_closed_0();
        let x_2 = c_l_lean_fmt_headerkind_closed_2();
        let x_3 = c_l_lean_fmt_headerkind_closed_1();
        let x_4 = c_l_lean_fmt_headerkind_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
}
