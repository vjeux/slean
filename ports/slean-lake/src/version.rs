//! Lake/Version.lean: Lake's version (5.0.0, its special description from Lean's release status
//! and githash) and the strings `lake --version` prints.

use lean_obj::{LString, Nat};

/// `version.major`.
#[lean_obj::lean_export("Lake.version.major", module = "Lake.Version")]
pub fn major() -> Nat {
    Nat::from_u64(5)
}

/// `version.minor`.
#[lean_obj::lean_export("Lake.version.minor", module = "Lake.Version")]
pub fn minor() -> Nat {
    Nat::from_u64(0)
}

/// `version.patch`.
#[lean_obj::lean_export("Lake.version.patch", module = "Lake.Version")]
pub fn patch() -> Nat {
    Nat::from_u64(0)
}

/// `version.isRelease`: `Lean.version.isRelease`, `lean_version_get_is_release ()` (inline in
/// lean.h: the runtime's `LEAN_VERSION_IS_RELEASE`).
#[lean_obj::lean_export("Lake.version.isRelease", module = "Lake.Version")]
pub fn is_release() -> u8 {
    slean_rt::lean::LEAN_VERSION_IS_RELEASE
}

/// `version.specialDesc`: `src+<githash's first 7 characters>` for a release built from a known
/// commit, else `src`.
#[lean_obj::lean_export("Lake.version.specialDesc", module = "Lake.Version")]
pub fn special_desc() -> LString {
    let githash = slean_init::core_data::init::meta::defs::githash();
    if is_release() != 0 && !githash.as_str().is_empty() {
        let short: String = githash.as_str().chars().take(7).collect();
        LString::new(&format!("src+{short}"))
    } else {
        LString::new("src")
    }
}

/// `versionStringCore`: `major.minor.patch`.
#[lean_obj::lean_export("Lake.versionStringCore", module = "Lake.Version")]
pub fn version_string_core() -> LString {
    LString::new(&format!("{}.{}.{}", major(), minor(), patch()))
}

/// `versionString`: the core version, with `-<specialDesc>` when there is one.
#[lean_obj::lean_export("Lake.versionString", module = "Lake.Version")]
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
#[lean_obj::lean_export("Lake.uiVersionString", module = "Lake.Version")]
pub fn ui_version_string() -> LString {
    LString::new(&format!(
        "Lake version {} (Lean version {})",
        version_string().as_str(),
        slean_init::core_data::init::meta::defs::version_string().as_str()
    ))
}
