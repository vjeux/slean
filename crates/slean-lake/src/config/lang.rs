//! Port of Lake's `Lake.Config.Lang` (`src/lake/Lake/Config/Lang.lean`): the configuration
//! languages. `ConfigLang` is an enumeration, `lean` (0) and `toml` (1). The derived `Repr`, the
//! eliminators and the instances are the original's (export!'s forwarders and aliases). Lake code
//! is not under a heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::{LString, Nat, Obj, Value};
use lean_types::Option;
use lean_types::containers::OptionApi;

/// `ConfigLang.ofString?` on bytes: `lean` and `toml`, else nothing.
pub fn of_string(s: &[u8]) -> std::option::Option<u8> {
    match s {
        b"lean" => Some(0),
        b"toml" => Some(1),
        _ => None,
    }
}

/// `Lake.ConfigLang.ofString?`.
#[lean_obj::lean_export("Lake.ConfigLang.ofString?", boxed)]
pub fn of_string_q(s: &LString) -> Option<Obj> {
    Option::from_option(of_string(s.as_bytes()).map(|l| Obj::boxed(l as usize)))
}

/// `Lake.ConfigLang.fileExtension`.
#[lean_obj::lean_export("Lake.ConfigLang.fileExtension", boxed)]
pub fn file_extension(l: u8) -> LString {
    LString::new(if l == 0 { "lean" } else { "toml" })
}

/// `Lake.ConfigLang.ofNat` (derived for the enumeration): `lean` for 0, `toml` for any other.
#[lean_obj::lean_export("Lake.ConfigLang.ofNat", boxed)]
pub fn of_nat(n: &Nat) -> u8 {
    u8::from(n.to_u64() != Some(0))
}

/// `Lake.instDecidableEqConfigLang`.
#[lean_obj::lean_export("Lake.instDecidableEqConfigLang", boxed)]
pub fn dec_eq(a: u8, b: u8) -> bool {
    a == b
}

#[cfg(test)]
mod tests {
    use super::of_string;

    #[test]
    fn config_languages_are_lakes() {
        assert_eq!(of_string(b"lean"), Some(0));
        assert_eq!(of_string(b"toml"), Some(1));
        assert_eq!(of_string(b"Lean"), None);
        assert_eq!(of_string(b""), None);
    }
}

// ----- The module's closed terms, built in Rust (spec 002 FR16).

lean_obj::import! {
    pap fn file_extension_pap() -> lean_obj::closure::Closure = "l_Lake_ConfigLang_fileExtension___boxed" / 1;
    pap fn repr_config_lang_pap() -> lean_obj::closure::Closure = "l_Lake_instReprConfigLang_repr___boxed" / 2;
}

/// `Lake.instToStringConfigLang`: `⟨ConfigLang.fileExtension⟩`.
#[lean_obj::lean_export("Lake.instToStringConfigLang", module = "Lake.Config.Lang")]
pub fn inst_to_string_config_lang() -> Obj {
    file_extension_pap().into_obj()
}

/// `Lake.instReprConfigLang` (derived).
pub fn inst_repr_config_lang() -> Obj {
    repr_config_lang_pap().into_obj()
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    /// `Lake.ConfigLang.default`
    #[lean_obj::lean_export("Lake.ConfigLang.default", module = "Lake.Config.Lang")]
    pub fn c_l_lake_configlang_default() -> u8 {
        1u8
    }
    /// `Lake.instInhabitedConfigLang`
    #[lean_obj::lean_export("Lake.instInhabitedConfigLang", module = "Lake.Config.Lang")]
    pub fn c_l_lake_instinhabitedconfiglang() -> u8 {
        1u8
    }
}
