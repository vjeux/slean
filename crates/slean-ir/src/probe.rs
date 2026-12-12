//! The probe log (spec 015 FR17): `SLEAN_PROBE_LOG` names a file to which slean-ir appends one
//! line per event, the file opened in append mode for each write (never standard output or
//! error), shared with the all-Rust binary's other probes. slean-ir's event is `native-miss`: a
//! native that a declaration of Lean's own modules (`Lean.*`, `Lake.*`) has in Lean's compiled
//! binary, but this process does not provide, so that slean-ir runs the declaration's IR instead
//! (the all-Rust binary's gaps):
//!
//! `native-miss<TAB><symbol><TAB><declaration><TAB>caller=<declaration><TAB>via=interp|jit`
//!
//! once per symbol per process. A module whose initializer the process lacks has none of its
//! natives used (FR16): its initializer's symbol is the one logged, with the module's name.

use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::sync::{Mutex, OnceLock};

use crate::code::FxSet;
use crate::name::{Comp, Name};

/// The module of a declaration from an imported module: its name, its initializer's symbol, and
/// whether this process has that initializer, the sign that the module's natives are here (spec
/// 015 FR16).
#[derive(Clone, Debug)]
pub struct NativeModule {
    pub module: Name,
    pub init_symbol: String,
    pub has_native: bool,
}

fn path() -> Option<&'static PathBuf> {
    static PATH: OnceLock<Option<PathBuf>> = OnceLock::new();
    PATH.get_or_init(|| {
        std::env::var_os("SLEAN_PROBE_LOG")
            .filter(|v| !v.is_empty())
            .map(PathBuf::from)
    })
    .as_ref()
}

/// Whether the probe log is on (`SLEAN_PROBE_LOG` names a file).
pub fn enabled() -> bool {
    path().is_some()
}

/// Appends `text` as one line, when the probe log is on.
pub fn line(text: &str) {
    if let Some(p) = path() {
        append(p, text);
    }
}

/// The `native-miss` line for a lookup of `symbol`, the native code of `decl`, that missed — or
/// would have, had FR16 not skipped it for a module without its initializer — if it is a gap: a
/// declaration of an imported `Lean.*` or `Lake.*` module whose initializer is here (its symbol,
/// then), or of a `Lean.*` module whose initializer is not (the initializer's symbol). Never a
/// closed term (`_closed_N`, a static symbol Lean's C code does not export).
pub fn native_miss_line(
    decl: &Name,
    symbol: &str,
    module: Option<&NativeModule>,
    caller: Option<&Name>,
    via: &str,
) -> Option<String> {
    let m = module?;
    let root = match m.module.comps().first() {
        Some(Comp::Str(s)) => &**s,
        _ => return None,
    };
    if decl.last_str().is_some_and(|s| s.starts_with("_closed")) {
        return None;
    }
    let caller = caller.map(|c| c.to_string()).unwrap_or_default();
    if m.has_native && matches!(root, "Lean" | "Lake") {
        Some(format!(
            "native-miss\t{symbol}\t{decl}\tcaller={caller}\tvia={via}"
        ))
    } else if !m.has_native && root == "Lean" {
        Some(format!(
            "native-miss\t{}\t{}\tcaller={caller}\tvia={via}",
            m.init_symbol, m.module
        ))
    } else {
        None
    }
}

/// Logs the `native-miss` line of [`native_miss_line`], if any, the first time its symbol misses
/// in this process.
pub fn native_miss(
    decl: &Name,
    symbol: &str,
    module: Option<&NativeModule>,
    caller: Option<&Name>,
    via: &str,
) {
    let Some(p) = path() else { return };
    let Some(line) = native_miss_line(decl, symbol, module, caller, via) else {
        return;
    };
    let sym = line.split('\t').nth(1).unwrap_or_default().to_string();
    if first_miss(sym) {
        append(p, &line);
    }
}

/// Whether `symbol` misses for the first time in this process.
fn first_miss(symbol: String) -> bool {
    static SEEN: OnceLock<Mutex<FxSet<String>>> = OnceLock::new();
    SEEN.get_or_init(Default::default)
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .insert(symbol)
}

/// Appends `line` to the file `p` in one write (append mode: lines of concurrent processes do
/// not interleave).
fn append(p: &Path, line: &str) {
    if let Ok(mut f) = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(p)
    {
        let _ = f.write_all(format!("{line}\n").as_bytes());
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn module(m: &str, has_native: bool) -> NativeModule {
        NativeModule {
            module: Name::from_dotted(m),
            init_symbol: format!("initialize_{}", m.replace('.', "_")),
            has_native,
        }
    }

    /// spec 015 FR17: a miss is logged for a declaration of a `Lean.*` or `Lake.*` module whose
    /// initializer is here (the declaration's symbol), or of a `Lean.*` module whose initializer
    /// is not (the initializer's); never for another package, the module being elaborated, a
    /// `Lake.*` module that is not in this binary, or a closed term.
    #[test]
    fn native_misses_logged_only_for_gaps() {
        let f = Name::from_dotted("Lean.Meta.foo");
        let caller = Name::from_dotted("Lean.Elab.bar");
        assert_eq!(
            native_miss_line(
                &f,
                "l_Lean_Meta_foo",
                Some(&module("Lean.Meta.Basic", true)),
                Some(&caller),
                "interp"
            )
            .as_deref(),
            Some("native-miss\tl_Lean_Meta_foo\tLean.Meta.foo\tcaller=Lean.Elab.bar\tvia=interp")
        );
        assert_eq!(
            native_miss_line(
                &f,
                "l_Lean_Meta_foo",
                Some(&module("Lean.Meta.Basic", false)),
                None,
                "jit"
            )
            .as_deref(),
            Some("native-miss\tinitialize_Lean_Meta_Basic\tLean.Meta.Basic\tcaller=\tvia=jit")
        );
        let lake = Name::from_dotted("Lake.Package.foo");
        assert!(
            native_miss_line(
                &lake,
                "l_Lake_Package_foo",
                Some(&module("Lake.Config.Package", true)),
                None,
                "interp"
            )
            .is_some()
        );
        assert_eq!(
            native_miss_line(
                &lake,
                "l_Lake_Package_foo",
                Some(&module("Lake.Config.Package", false)),
                None,
                "interp"
            ),
            None
        );
        let mathlib = Name::from_dotted("Mathlib.foo");
        for has_native in [true, false] {
            assert_eq!(
                native_miss_line(
                    &mathlib,
                    "l_Mathlib_foo",
                    Some(&module("Mathlib.Tactic.Ring", has_native)),
                    None,
                    "interp"
                ),
                None
            );
        }
        assert_eq!(
            native_miss_line(&f, "l_Lean_Meta_foo", None, None, "interp"),
            None
        );
        let closed = Name::from_dotted("Lean.Meta.foo._closed_1");
        assert_eq!(
            native_miss_line(
                &closed,
                "l_Lean_Meta_foo___closed__1",
                Some(&module("Lean.Meta.Basic", true)),
                None,
                "interp"
            ),
            None
        );
    }

    /// spec 015 FR17: a symbol is logged once per process, each line appended to the file.
    #[test]
    fn each_symbol_logged_once_appended() {
        assert!(first_miss("l_probe_test_once".into()));
        assert!(!first_miss("l_probe_test_once".into()));
        let p = std::env::temp_dir().join(format!("slean-probe-test-{}", std::process::id()));
        let _ = std::fs::remove_file(&p);
        append(&p, "a\tb");
        append(&p, "c");
        assert_eq!(std::fs::read_to_string(&p).unwrap(), "a\tb\nc\n");
        let _ = std::fs::remove_file(&p);
    }
}
