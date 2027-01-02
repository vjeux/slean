//! `panic!` as compiled Lean code runs it (Init/Util.lean's `panicWithPosWithDecl`): for the ported
//! functions' panic paths, which the all-Rust binary cannot hand to a compiled original.

use lean_obj::{LArray, LString, Nat, Value};
use lean_types::init::prelude::{Inhabited, InhabitedApi};
use slean_base::number::Cut;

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

/// [`panic_with_pos`], where a table that's written once for each name has something else under this one: `default` is the table as it is. Where an old command's calls are only made again to see what an edit changes, that's no fault of
/// anybody's: a command that the edit put above has come first, and it goes on with the table without a word (spec 043 FR39).
pub fn unless_compared<T: Value>(
    default: T,
    module: &str,
    decl: &str,
    line: u64,
    col: u64,
    msg: &str,
) -> T {
    match slean_rt::observe::is_made_again() {
        slean_rt::observe::Again::Compared => default,
        _ => panic_with_pos(default, module, decl, line, col, msg),
    }
}

/// `unreachable!` at `decl` (`module:line:col`): [`panic_with_pos`].
pub fn unreachable_at<T: Value>(default: T, module: &str, decl: &str, line: u64, col: u64) -> T {
    let msg = "unreachable code has been reached";
    panic_with_pos(default, module, decl, line, col, msg)
}

/// `xs.head!` on a list: its head, or Lean's report and `default`.
pub fn head<T: Value>(xs: &lean_types::List<T>, default: impl FnOnce() -> T) -> T {
    use lean_types::ListApi as _;
    match xs.iter().next() {
        Some(x) => x.clone(),
        None => panic_with_pos(
            default(),
            "Init.Data.List.BasicAux",
            "List.head!",
            80,
            12,
            "empty list",
        ),
    }
}

/// `outOfBounds`, what `xs[i]!` is past the end of a collection whose `GetElem?` instance comes from
/// a decidable bound: its report, and `default`.
pub fn out_of_bounds<T: Value>(default: T) -> T {
    let msg = "index out of bounds";
    panic_with_pos(default, "Init.GetElem", "outOfBounds", 18, 2, msg)
}

/// `o.get!` of `none`: Lean's report, and `default`.
pub fn option_get_bang_none<T: Value>(default: T) -> T {
    let (module, decl) = ("Init.Data.Option.BasicAux", "Option.get!");
    panic_with_pos(default, module, decl, 22, 14, "value is none")
}

/// `o.get!` of an optional expression: the expression, or the report and `Expr`'s default.
pub fn option_expr(
    o: &lean_types::Option<lean_types::lean::expr::Expr>,
) -> lean_types::lean::expr::Expr {
    use lean_types::OptionApi as _;
    let none = || option_get_bang_none(crate::data::vocab::expr_consts::inst_inhabited_expr());
    o.get().cloned().unwrap_or_else(none)
}

/// `xs[i]!`: the element, or the report compiled Lean makes (`lean_array_get_panic`) and `default`.
pub fn elem<T: Clone>(xs: &[T], i: impl Into<Cut>, default: impl FnOnce() -> T) -> T {
    match i.into().of(xs) {
        Some(x) => x.clone(),
        None => crate::compiler_ir::array_get_bang_out_of_bounds(default()),
    }
}

/// `xs[xs.size - i - 1]!`, the free variable of the bound variable `i`: past the first one Lean's subtraction stops at 0, and it's the
/// first one still.
pub fn elem_from_the_end<T: Clone>(xs: &[T], i: &Nat, default: impl FnOnce() -> T) -> T {
    elem(xs, (xs.len() - i.cut()).saturating_sub(1), default)
}

/// `xs.set! i x`: `xs` with `x` there, or the report compiled Lean makes (`lean_array_set_panic`) and `xs` as it was.
pub fn set_elem<T>(xs: &mut [T], i: usize, x: T) {
    match xs.get_mut(i) {
        Some(place) => *place = x,
        None => crate::compiler_ir::array_set_bang_out_of_bounds(),
    }
}

/// [`set_elem`] of Lean's array itself.
pub fn array_set<T: Value>(xs: LArray<T>, i: usize, x: T) -> LArray<T> {
    if i < xs.len() {
        return xs.set(i, x);
    }
    crate::compiler_ir::array_set_bang_out_of_bounds();
    xs
}

/// `xs[i]!` of a persistent array: the element, or `outOfBounds`' report and `default`.
pub fn persistent_elem<T: Value>(
    xs: &lean_types::lean::data::persistent_array::PersistentArray<T>,
    i: &Nat,
    default: impl FnOnce() -> T,
) -> T {
    use crate::data::data::persistent_array::get_elem_bang;
    use lean_types::lean::data::persistent_array::PersistentArrayApi;
    use slean_rt::containers::PersistentArrayExt;
    // (The default is made only where it's asked for: what's allocated counts as heartbeats, and Lean has its own at hand.)
    let at = i.to_small().filter(|_| i < PersistentArrayApi::size(xs));
    match at.and_then(|at| PersistentArrayExt::get(xs, at)) {
        Some(x) => x.clone(),
        None => get_elem_bang(&lean_types::init::prelude::Inhabited::mk(default()), xs, i),
    }
}

/// `xs[i]!` of a `Subarray` (`ys[a...*][i]!`): the element, or `outOfBounds`' report and `default`.
pub fn slice_elem<T: Value>(xs: &[T], i: impl Into<Cut>, default: impl FnOnce() -> T) -> T {
    let none = || out_of_bounds(default());
    i.into().of(xs).cloned().unwrap_or_else(none)
}

/// `xs[i]!` of a persistent array of terms, such as a solver's variables.
pub fn persistent_expr(
    xs: &lean_types::lean::data::persistent_array::PersistentArray<lean_types::lean::expr::Expr>,
    i: &Nat,
) -> lean_types::lean::expr::Expr {
    persistent_elem(xs, i, crate::data::vocab::expr_consts::inst_inhabited_expr)
}

/// `xs.back!`.
pub fn back<T: Clone>(xs: &[T], default: impl FnOnce() -> T) -> T {
    elem(xs, xs.len().wrapping_sub(1), default)
}
