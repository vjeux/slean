//! Lake/Version.lean: Lake's version (5.0.0, its special description from Lean's release status
//! and githash) and the strings `lake --version` prints.

use lean_obj::{LString, Nat, Obj};

lean_obj::import! {
    fn version_get_is_release(u: Obj) -> u8 = "lean_version_get_is_release";
}

/// `version.major`.
pub fn major() -> Nat {
    Nat::from_u64(5)
}

/// `version.minor`.
pub fn minor() -> Nat {
    Nat::from_u64(0)
}

/// `version.patch`.
pub fn patch() -> Nat {
    Nat::from_u64(0)
}

/// `version.isRelease`: `Lean.version.isRelease` (a `Bool` constant, its byte).
pub fn is_release() -> u8 {
    version_get_is_release(Obj::boxed(0))
}

/// `version.specialDesc`: `src+<githash's first 7 characters>` for a release built from a known
/// commit, else `src`.
pub fn special_desc() -> LString {
    let githash = lean_calls::init::meta::defs::GITHASH.get();
    if is_release() != 0 && !githash.as_str().is_empty() {
        let short: String = githash.as_str().chars().take(7).collect();
        LString::new(&format!("src+{short}"))
    } else {
        LString::new("src")
    }
}

/// `versionStringCore`: `major.minor.patch`.
pub fn version_string_core() -> LString {
    LString::new(&format!("{}.{}.{}", major(), minor(), patch()))
}

/// `versionString`: the core version, with `-<specialDesc>` when there is one.
pub fn version_string() -> LString {
    let desc = special_desc();
    if !desc.as_str().is_empty() {
        LString::new(&format!(
            "{}-{}",
            version_string_core().as_str(),
            desc.as_str()
        ))
    } else {
        version_string_core()
    }
}

/// `uiVersionString`: `Lake version <versionString> (Lean version <Lean.versionString>)`.
pub fn ui_version_string() -> LString {
    LString::new(&format!(
        "Lake version {} (Lean version {})",
        version_string().as_str(),
        lean_calls::init::meta::defs::VERSION_STRING.get().as_str()
    ))
}
