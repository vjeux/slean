//! spec 016 FR8: the C entries of a crate's `#[lean_export]` functions as the sources of a crate above it, which calls the functions by
//! their paths. slean-lean has 47,290 such names (43,000 of them functions). They aren't in its own code, since the compiler goes over all
//! of a crate's names and macros after every edit, whatever it was.

use crate::ExportArgs;
use crate::lean_export::glue;
use crate::scan::{FnSite, scan};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

/// The crates whose C entries stand in the crate above them, `<crate>-capi`: its build script writes them there ([`of_crate`]), and the
/// attribute leaves the function as it is.
pub const HAS_THEM_ABOVE: &[&str] = &["slean-lean"];

/// The C entries of a crate.
pub struct Entries {
    /// By the module that the functions are in (`meta::infer_type`), the entries' source.
    pub by_module: BTreeMap<String, String>,
    /// The directories whose files say what the entries are.
    pub read: BTreeSet<PathBuf>,
}

/// The entries of the crate at `dir`.
pub fn of_crate(dir: &Path) -> Result<Entries, String> {
    let source = scan(dir)?;
    let name = dir.file_name().unwrap_or_default().to_string_lossy();
    let name = name.replace('-', "_");
    let mut by_module: BTreeMap<String, String> = BTreeMap::new();
    for f in source.exports() {
        let text = entry(&name, f, f.args())
            .map_err(|e| format!("{}:{}: {}: {e}", f.file.display(), f.line, f.rust))?;
        let module = f.rust.rsplit_once("::").map_or("", |(module, _)| module);
        let of_module = by_module.entry(module.to_string()).or_default();
        of_module.push_str(&text);
        of_module.push('\n');
    }
    let read = source.read;
    Ok(Entries { by_module, read })
}

/// The entries of the function `f` of the crate `krate`, which its attribute with the arguments `args` asks for.
fn entry(krate: &str, f: &FnSite, args: &ExportArgs) -> syn::Result<String> {
    let path = match f.rust.starts_with("::") {
        true => f.rust.clone(),
        false => format!("::{krate}::{}", f.rust),
    };
    let glue = glue(args, &f.sig(), Some(&syn::parse_str(&path)?))?;
    Ok(glue.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;
    use quote::quote;

    /// spec 016 FR19: the entries of a crate's functions as the crate above it has them: they call the function by its path, what the
    /// function's own signature says of its arguments they leave to the compiler, and a constant's global stands there, too. A module's
    /// are together, and the directories are named that they were read from.
    #[test]
    fn the_crate_above_has_the_entries() {
        let root = std::env::temp_dir().join(format!("lean-entries-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let src = root.join("ports/k-one/src");
        std::fs::create_dir_all(&src).unwrap();
        let write = |file: &str, text: &str| std::fs::write(src.join(file), text).unwrap();
        write(
            "lib.rs",
            "pub mod a;\n#[lean_obj::lean_export(\"Lean.c\", module = \"Lean.M\")]\npub fn c() -> Obj { x() }\n",
        );
        write(
            "a.rs",
            "type Own = lean_obj::LString;\n\
             #[lean_obj::lean_export(\"Lean.f\", boxed)]\npub fn f(a: &Own, b: Own, c: Obj, d: u8) -> Own { b }\n\
             #[lean_obj::lean_export(\"Lean.g\", types(x0 = \"&lean_obj::Nat\"), given(why = k_one::a::Why::Read))]\n\
             pub fn g<P: lean_obj::Value>(a: &P, why: Why) -> Own { x() }\npub fn plain() {}\n",
        );
        let entries = of_crate(&root.join("ports/k-one")).unwrap();
        let of = |module: &str| entries.by_module[module].replace(' ', "");
        assert_eq!(entries.by_module.len(), 2);
        let a = of("a");
        assert!(a.contains("fnl_Lean_f(x0:"), "{a}");
        assert!(a.contains("fnl_Lean_f___boxed(x0:"), "{a}");
        assert!(
            a.contains("::k_one::a::f(unsafe{::lean_obj::ffi::borrow::<_>(&v0)}"),
            "{a}"
        );
        assert!(
            a.contains("borrow::<lean_obj::Nat>(&v0)},k_one::a::Why::Read)"),
            "{a}"
        );
        assert!(!a.contains("Own") && !a.contains("plain"), "{a}");
        let of_root = of("");
        assert!(of_root.contains("staticmutl_Lean_c:"), "{of_root}");
        assert!(of_root.contains("into_raw(::k_one::c())"), "{of_root}");
        assert_eq!(entries.read, BTreeSet::from([src]));
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 016 FR19: what an entry does is the same in either place: beside the function the attribute writes, but for the path and for
    /// the types, what the crate above has.
    #[test]
    fn an_entry_is_the_same_in_either_place() {
        let args: ExportArgs = syn::parse_quote!("Lean.f", boxed, red_arg(x1, void), io);
        let f: syn::ItemFn = syn::parse_quote!(
            pub fn f(a: &lean_obj::Obj, b: lean_obj::Obj) -> Result<bool, lean_obj::Obj> {
                g(a, b)
            }
        );
        let beside = glue(&args, &f.sig, None).unwrap().to_string();
        let beside = beside.replace("< lean_obj :: Obj >", "< _ >");
        let above = glue(&args, &f.sig, Some(&syn::parse_quote!(::k::m::f))).unwrap();
        let above = above
            .to_string()
            .replace(&quote!(::k::m::f).to_string(), "f");
        assert!(beside.contains(&above), "{beside}\n\n{above}");
        assert_eq!(above.matches("no_mangle").count(), 3, "{above}");
    }
}
