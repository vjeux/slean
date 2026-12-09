//! Port of Lake's `Lake.Config.Dependency` (`src/lake/Lake/Config/Dependency.lean`): a dependency's
//! version and names. `InputVer.parse` (through `VerRange.parse`), the sources and instances are
//! the original's. Lake code is not under a heartbeat budget.
//!
//! `InputVer`: 0 `none`, 1 `git rev`, 2 `ver range` (a `VerRange` holds its string first); a
//! `Dependency` holds `name`, `scope`, `version`, `src?` and `opts` in that order.

#![forbid(unsafe_code)]

use lean_obj::{LString, Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;
use lean_types::init::prelude::Name;

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

/// `Lake.InputVer.toString?`: nothing, `git#rev`, or the range's string.
pub fn input_ver_to_string_q(v: Obj) -> LOption<LString> {
    match v.ctor().map(|c| c.tag()) {
        Some(1) => LOption::some(LString::new(&format!(
            "git#{}",
            LString::cast_ref(field(&v, 0)).as_str()
        ))),
        Some(_) => LOption::some(LString::cast_ref(field(field(&v, 0), 0)).clone()),
        None => LOption::none(),
    }
}

fn unescaped_name(dep: &Obj) -> LString {
    let name = Name::cast_ref(field(dep, 0)).clone();
    lean_calls::init::data::to_string::name::to_string(name, false)
}

/// `Lake.Dependency.dirName`: the name, unescaped.
pub fn dir_name(dep: Obj) -> LString {
    unescaped_name(&dep)
}

/// `Lake.Dependency.prettyName`: the name, unescaped.
pub fn pretty_name(dep: Obj) -> LString {
    unescaped_name(&dep)
}

/// `Lake.Dependency.reservoirName`: the name, unescaped.
pub fn reservoir_name(dep: Obj) -> LString {
    unescaped_name(&dep)
}

/// `Lake.Dependency.fullName`: `scope/prettyName`.
pub fn full_name(dep: Obj) -> LString {
    LString::new(&format!(
        "{}/{}",
        LString::cast_ref(field(&dep, 1)).as_str(),
        unescaped_name(&dep).as_str()
    ))
}
