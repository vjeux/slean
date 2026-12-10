//! Port of Lake's `Lake.Config.LeanConfig` (`src/lake/Lake/Config/LeanConfig.lean`): the backend and
//! build type enumerations and the build type's options. The `LeanConfig` configuration's generated
//! code and the derived instances are the original's. Lake code is not under a heartbeat budget.
//!
//! `Backend`: 0 `c`, 1 `llvm`, 2 `default`; `BuildType`: 0 `debug`, 1 `relWithDebInfo`,
//! 2 `minSizeRel`, 3 `release`.

#![forbid(unsafe_code)]

use lean_obj::{LArray, LString, Obj};
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;

fn some_enum(v: Option<u8>) -> LOption<Obj> {
    LOption::from_option(v.map(|v| Obj::boxed(usize::from(v))))
}

/// `Lake.Backend.ofString?`.
pub fn backend_of_string_q(s: &LString) -> LOption<Obj> {
    some_enum(match s.as_str() {
        "c" => Some(0),
        "llvm" => Some(1),
        "default" => Some(2),
        _ => None,
    })
}

/// `Lake.Backend.toString`.
pub fn backend_to_string(b: u8) -> LString {
    LString::new(["c", "llvm", "default"][usize::from(b.min(2))])
}

/// `Lake.Backend.orPreferLeft a b`: `b` when `a` is `default`, else `a`.
pub fn or_prefer_left(a: u8, b: u8) -> u8 {
    if a == 2 { b } else { a }
}

/// `Lake.BuildType.leancArgs`.
pub fn leanc_args(t: u8) -> LArray<LString> {
    let args: &[&str] = match t {
        0 => &["-O0", "-g"],
        1 => &["-O3", "-g", "-DNDEBUG"],
        2 => &["-Os", "-DNDEBUG"],
        _ => &["-O3", "-DNDEBUG"],
    };
    LArray::from_vec(args.iter().map(|a| LString::new(a)).collect())
}

/// `String.decapitalize`: the first character ASCII-lowercased.
fn decapitalize(s: &str) -> String {
    let mut cs = s.chars();
    match cs.next() {
        Some(c) => c.to_ascii_lowercase().to_string() + cs.as_str(),
        None => String::new(),
    }
}

/// `Lake.BuildType.ofString?`: the decapitalized name.
pub fn build_type_of_string_q(s: LString) -> LOption<Obj> {
    some_enum(match decapitalize(s.as_str()).as_str() {
        "debug" => Some(0),
        "relWithDebInfo" => Some(1),
        "minSizeRel" => Some(2),
        "release" => Some(3),
        _ => None,
    })
}

/// `Lake.BuildType.toString`.
pub fn build_type_to_string(t: u8) -> LString {
    LString::new(["debug", "relWithDebInfo", "minSizeRel", "release"][usize::from(t.min(3))])
}

/// `Lake.BuildType.leanArgs`: none.
pub fn lean_args(_t: u8) -> LArray<LString> {
    LArray::new()
}

/// `Lake.BuildType.leanArgs._redArg`: none, whatever the build type.
pub fn lean_args_red_arg() -> LArray<LString> {
    LArray::new()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn build_types_read_their_decapitalized_names() {
        assert_eq!(decapitalize("Release"), "release");
        assert_eq!(decapitalize("RelWithDebInfo"), "relWithDebInfo");
        assert_eq!(decapitalize(""), "");
        assert_eq!((or_prefer_left(2, 1), or_prefer_left(0, 1)), (1, 0));
    }
}

/// `Lake.BuildType.leanOptions t`: `debugAssertions := true` for `debug`, else none (a
/// `LeanOptions` is its `NameMap LeanOptionValue`).
pub fn build_type_lean_options(t: u8) -> Obj {
    use lean_containers::TreeMapExt;
    use lean_types::init::prelude::{Name, NameApi};
    type NameMap = lean_types::lean_std::data::tree_map::basic::TreeMap<Name, Obj>;
    let m = NameMap::empty();
    if t != 0 {
        return m.into_obj();
    }
    // `LeanOptionValue.ofBool true`: constructor 1 with the byte.
    let v = Obj::new_ctor(1, [], 1).u8(0, 1).finish();
    let k = Name::str(Name::anonymous(), LString::new("debugAssertions"));
    m.insert(lean_containers::name::quick_cmp, k, v).into_obj()
}
