//! `panic!` as compiled Lean code runs it (Init/Util.lean's `panicWithPosWithDecl`): for the ported
//! functions' panic paths, which the all-Rust binary cannot hand to a compiled original.

use lean_obj::{LString, Nat, Value};
use lean_types::init::prelude::{Inhabited, InhabitedApi};

/// `panic! msg` in declaration `decl` of module `module` at `line:col` (1-based line, 0-based
/// column, as the compiled code passes them): the message `mkPanicMessageWithDecl` builds, through
/// `panic` (Init.Prelude's `panicCore`) with `default`, so the printed message, the
/// `LEAN_ABORT_ON_PANIC` behavior and the returned value are the original's.
pub fn panic_with_pos<T: Value>(
    default: T,
    module: &str,
    decl: &str,
    line: u64,
    col: u64,
    msg: &str,
) -> T {
    let msg = slean_init::system::init::util::mk_panic_message_with_decl(
        &LString::new(module),
        &LString::new(decl),
        Nat::from_u64(line),
        Nat::from_u64(col),
        &LString::new(msg),
    );
    T::from_obj(slean_init::core_data::init::prelude::panic(
        lean_obj::retype_ref(&Inhabited::mk(default)),
        msg,
    ))
}

/// `toString n` for a `Name` inside an interpolated panic message (`Name.toString n`, escaped).
pub fn name_str(n: &lean_types::init::prelude::Name) -> String {
    slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
        .as_str()
        .to_string()
}

/// `outOfBounds`, what `xs[i]!` is past the end of a collection whose `GetElem?` instance comes from
/// a decidable bound: its report, and `default`.
pub fn out_of_bounds<T: Value>(default: T) -> T {
    let msg = "index out of bounds";
    panic_with_pos(default, "Init.GetElem", "outOfBounds", 18, 2, msg)
}
