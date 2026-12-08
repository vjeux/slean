//! `Std.Format` constructors as compiled code builds them (Lean v4.36.0's
//! `src/Init/Data/Format/Basic.lean`): `nil` (0, a scalar), `line` (1, a scalar), `text` (3),
//! `nest` (4), `append` (5), `group` (6, with its `behavior` byte).

use slean_leanobj::compiled::{O, alloc};
use slean_rt::lean::*;

/// `Format.line`.
pub(crate) fn line() -> O {
    lean_box(1)
}

/// `Format.text s` (`s` owned).
pub(crate) unsafe fn text(s: O) -> O {
    unsafe { alloc(3, &[s]) }
}

/// `Format.nest indent f` (both owned).
pub(crate) unsafe fn nest(indent: O, f: O) -> O {
    unsafe { alloc(4, &[indent, f]) }
}

/// `a ++ b` (both owned).
pub(crate) unsafe fn append(a: O, b: O) -> O {
    unsafe { alloc(5, &[a, b]) }
}

/// `Format.group f` with the default `behavior` (`allOrNone`), in `cell` when given (a cell of
/// one object field and one scalar byte).
pub(crate) unsafe fn group_in(cell: Option<O>, f: O) -> O {
    unsafe {
        let g = match cell {
            Some(c) => {
                lean_ctor_set_tag(c, 6);
                c
            }
            None => lean_alloc_ctor(6, 1, 1),
        };
        lean_ctor_set(g, 0, f);
        lean_ctor_set_uint8(g, size_of::<*const lean_object>() as u32, 0);
        g
    }
}

/// `Format.group f`.
pub(crate) unsafe fn group(f: O) -> O {
    unsafe { group_in(None, f) }
}
