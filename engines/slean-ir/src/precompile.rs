//! spec 015 FR21: what the code of a module has to do with C, by its IR: whether the library that Lake would
//! precompile with it (`precompileModules`, `precompileLibrary`) needs a C compiler, or runs on slean's
//! interpreter and JIT/AOT as it is.
//!
//! A library's own C code (`extern_lib`, `moreLinkObjs`) is the build planner's to see; this module
//! answers for the declarations: an extern whose C function stock Lean's process and slean's both have
//! ([`c_types::runs`]) runs as compiled code calls it; any other C function, an `inline` C pattern, or an
//! extern whose C name is its own mangled name needs the library's C, so a C compiler. That compiler also
//! refuses an extern whose types are not its C function's, and a definition exported as a function of
//! `lean.h`.

use crate::c_types;
use crate::fileenv::Linked;
use crate::library::ModuleAt;
use crate::types::{Callable as _, Decl, ExternEntry};

/// What the declarations of a module have to do with C ([`ModuleAt::in_c`]), or of several together (`sum`).
#[derive(Debug, Default, PartialEq)]
pub struct InC {
    /// Its externs that slean cannot run without C code: for each, the C function it names when slean does
    /// not run that one itself, else the declaration and why (an `inline` C pattern; C code by the
    /// declaration's mangled name; no C entry). Empty: the module runs without a C compiler.
    pub needs: Vec<String>,
    /// The names in C under which it exports definitions: C code may call them.
    pub exports: Vec<String>,
    /// spec 003 FR26, spec 015 FR80: what a C compiler would say of its externs, and of the definitions it
    /// exports, that it refuses: stock Lean then has no library with them.
    pub refused: Vec<String>,
}

impl std::iter::Sum for InC {
    fn sum<I: Iterator<Item = InC>>(modules: I) -> InC {
        let mut all = InC::default();
        for InC {
            needs,
            exports,
            refused,
        } in modules
        {
            all.needs.extend(needs);
            all.exports.extend(exports);
            all.refused.extend(refused);
        }
        all
    }
}

impl ModuleAt {
    /// Its externs, and the definitions it exports, each with its name in C.
    pub fn externs_and_exports(&self) -> Result<(Vec<Decl>, Vec<(String, Decl)>), String> {
        Linked::open(0, std::slice::from_ref(self), &[Vec::new()], &[])?.in_c(0)
    }

    /// What its declarations have to do with C, as its IR says, which is there once it is built.
    pub fn in_c(&self) -> Result<InC, String> {
        let (externs, exports) = self.externs_and_exports()?;
        let named = externs.iter().filter_map(|d| Some((d.names_in_c()?, d)));
        let refused = named.chain(exports.iter().map(|(sym, d)| (sym.as_str(), d)));
        Ok(InC {
            needs: externs.iter().filter_map(needs_c).collect(),
            refused: refused
                .filter_map(|(sym, d)| c_types::refused(sym, d))
                .collect(),
            exports: exports.into_iter().map(|(sym, _)| sym).collect(),
        })
    }
}

/// What the extern `d` needs from C code that slean lacks, if anything.
fn needs_c(d: &Decl) -> Option<String> {
    let ext = d.ext().unwrap_or(&[]);
    let why = match crate::jit::c_extern_entry(ext) {
        Some(ExternEntry::Standard(_, sym)) => {
            return (!c_types::runs(sym)).then(|| sym.to_string());
        }
        Some(ExternEntry::Inline(..)) => "inline C",
        Some(ExternEntry::Adhoc(_)) => "C code by its mangled name",
        // (`[init]` and `meta` declarations, which IR stores as opaque externs, are no C code)
        _ if crate::types::is_opaque(ext) => return None,
        _ => "no C entry",
    };
    Some(format!("{} ({why})", d.name()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::name::Name;

    /// spec 003 FR26: none of Lean's own externs is refused: each has the type `lean.h` gives its C function.
    #[test]
    fn leans_own_externs_have_their_c_functions_types() {
        let Some(stock) = slean_test_env::stock_lean() else {
            return;
        };
        let (mut compared, mut dirs) = (0, vec![(stock.join("lib/lean"), String::new())]);
        while let Some((dir, prefix)) = dirs.pop() {
            for e in std::fs::read_dir(dir).unwrap() {
                let path = e.unwrap().path();
                let stem = path.file_stem().unwrap().to_string_lossy();
                if path.is_dir() {
                    dirs.push((path.clone(), format!("{prefix}{stem}.")));
                    continue;
                }
                if path.extension().is_none_or(|e| e != "ir") {
                    continue;
                }
                let there = |ends: &[&str]| -> Vec<_> {
                    let files = ends.iter().map(|end| path.with_extension(end));
                    files.filter(|f| f.is_file()).collect()
                };
                let data = there(&["olean", "olean.server", "olean.private"]);
                let name = Name::from_dotted(&format!("{prefix}{stem}"));
                let m = ModuleAt::by_files(name, (data, there(&["ir.sig", "ir"]))).unwrap();
                assert!(m.in_c().unwrap().refused.is_empty(), "{}", m.name);
                let externs = m.externs_and_exports().unwrap().0;
                let of_header = |d: &&Decl| {
                    d.names_in_c()
                        .is_some_and(|f| c_types::in_header(f).is_some())
                };
                compared += externs.iter().filter(of_header).count();
            }
        }
        assert!(compared > 400, "{compared} externs of lean.h's functions");
    }
}
