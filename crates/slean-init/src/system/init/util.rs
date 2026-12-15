//! `Init.Util` (src/Init/Util.lean): panic messages. The debugging primitives (`dbgTrace` and the
//! like) are the runtime's (`@[extern]`).

use lean_obj::{LString, Nat, Obj};
use lean_types::init::prelude::Inhabited;

/// `mkPanicMessage modName line col msg`: `PANIC at <mod>:<line>:<col>: <msg>`.
pub fn mk_panic_message(mod_name: &LString, line: Nat, col: Nat, msg: &LString) -> LString {
    LString::new(&format!(
        "PANIC at {}:{}:{}: {}",
        mod_name.as_str(),
        line,
        col,
        msg.as_str()
    ))
}

/// `panicWithPos modName line col msg`: `panic` with that message.
pub fn panic_with_pos(
    inst: &Inhabited<Obj>,
    mod_name: &LString,
    line: Nat,
    col: Nat,
    msg: &LString,
) -> Obj {
    lean_calls::init::prelude::panic::<Obj>(inst, mk_panic_message(mod_name, line, col, msg))
}

/// `mkPanicMessageWithDecl modName declName line col msg`:
/// `PANIC at <decl> <mod>:<line>:<col>: <msg>`.
pub fn mk_panic_message_with_decl(
    mod_name: &LString,
    decl_name: &LString,
    line: Nat,
    col: Nat,
    msg: &LString,
) -> LString {
    LString::new(&format!(
        "PANIC at {} {}:{}:{}: {}",
        decl_name.as_str(),
        mod_name.as_str(),
        line,
        col,
        msg.as_str()
    ))
}

/// `panicWithPosWithDecl modName declName line col msg`: `panic` with that message.
pub fn panic_with_pos_with_decl(
    inst: &Inhabited<Obj>,
    mod_name: &LString,
    decl_name: &LString,
    line: Nat,
    col: Nat,
    msg: &LString,
) -> Obj {
    let m = mk_panic_message_with_decl(mod_name, decl_name, line, col, msg);
    lean_calls::init::prelude::panic::<Obj>(inst, m)
}
