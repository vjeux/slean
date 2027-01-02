//! Symbol tables of static libraries (`.a` archives of ELF or Mach-O objects), read with the
//! `object` crate: which global symbols each member defines and which it leaves undefined, by
//! their C names (a Mach-O symbol without its leading underscore, spec 035 FR7).

use object::read::archive::ArchiveFile;
use object::{Object, ObjectSymbol};
use slean_base::symbol::of_sleans_own;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

#[derive(Clone, Debug, Default)]
pub struct Member {
    /// Member file name, e.g. `instantiate.cpp.o` or `Prelude.c.o.export`.
    pub name: String,
    pub defined: BTreeSet<String>,
    pub undefined: BTreeSet<String>,
}

/// A symbol's C name: Mach-O prefixes C symbols with an underscore (spec 035 FR7); ELF does not.
pub fn c_name<'a>(file: &object::File<'_>, name: &'a str) -> &'a str {
    match file.format() {
        object::BinaryFormat::MachO => name.strip_prefix('_').unwrap_or(name),
        _ => name,
    }
}

/// Whether `name` is a compiler/linker-internal COFF symbol (`.refptr.*`, `.weak.*`, `@feat.00`,
/// section labels) rather than a Lean/C ABI symbol (spec 035 FR11).
fn is_internal_coff_sym(file: &object::File<'_>, name: &str) -> bool {
    file.format() == object::BinaryFormat::Coff && (name.starts_with('.') || name.starts_with('@'))
}
/// Views a `u64` buffer as bytes.
fn bytemuck_bytes(v: &mut [u64]) -> &mut [u8] {
    // SAFETY: u8 has no alignment or validity requirements and the length covers exactly the
    // same memory.
    unsafe { std::slice::from_raw_parts_mut(v.as_mut_ptr().cast::<u8>(), v.len() * 8) }
}

/// What `f` says of the object file `bytes`, an archive's member: it lies at an even address there, and ELF's tables want a multiple of 8.
pub(crate) fn of_member<R>(
    bytes: &[u8],
    f: impl FnOnce(&object::File) -> R,
) -> Result<R, object::Error> {
    let mut aligned = vec![0u64; bytes.len().div_ceil(8)];
    let aligned = &mut bytemuck_bytes(&mut aligned)[..bytes.len()];
    aligned.copy_from_slice(bytes);
    Ok(f(&object::File::parse(&*aligned)?))
}

/// What an archive for Windows has for a function of a DLL, if `bytes`, one of its members, is that: no object file, but its name and the DLL's. A linker makes two names of it, the function's and that of the place with its address.
fn of_a_dll(bytes: &[u8]) -> Option<Member> {
    let its = object::read::coff::ImportFile::parse(bytes).ok()?;
    let name = String::from_utf8_lossy(its.symbol()).into_owned();
    Some(Member {
        defined: BTreeSet::from([format!("__imp_{name}"), name]),
        ..Member::default()
    })
}

#[derive(Clone, Debug, Default)]
pub struct Library {
    pub members: Vec<Member>,
}

impl Library {
    pub fn read(path: &Path) -> Result<Library, String> {
        Self::read_impl(path, false, false)
    }

    /// Like `read`, but skips members that are not object files (an rlib's `lib.rmeta`).
    pub fn read_lenient(path: &Path) -> Result<Library, String> {
        Self::read_impl(path, false, true)
    }

    fn read_impl(path: &Path, strong_only: bool, lenient: bool) -> Result<Library, String> {
        let data = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
        let archive = ArchiveFile::parse(&*data).map_err(|e| format!("{}: {e}", path.display()))?;
        let mut members = Vec::new();
        for member in archive.members() {
            let member = member.map_err(|e| format!("{}: {e}", path.display()))?;
            let name = String::from_utf8_lossy(member.name()).to_string();
            let bytes = member
                .data(&*data)
                .map_err(|e| format!("{}: {name}: {e}", path.display()))?;
            if let Some(its) = of_a_dll(bytes) {
                members.push(Member { name, ..its });
                continue;
            }
            let of = |file: &object::File| {
                let mut m = Member::default();
                for sym in file.symbols() {
                    let Ok(sym_name) = sym.name().map(|n| c_name(file, n)) else {
                        continue;
                    };
                    if sym_name.is_empty() || is_internal_coff_sym(file, sym_name) {
                        continue;
                    }
                    if sym.is_undefined() && !sym.is_weak() {
                        m.undefined.insert(sym_name.to_string());
                    } else if (sym.is_global() && (sym.is_definition() || sym.is_common())
                        || (file.format() == object::BinaryFormat::Coff && sym.is_weak()))
                        && !(strong_only && sym.is_weak())
                    {
                        m.defined.insert(sym_name.to_string());
                    }
                }
                m
            };
            match of_member(bytes, of) {
                Ok(m) => members.push(Member { name, ..m }),
                Err(_) if lenient => {}
                Err(e) => return Err(format!("{}: {name}: {e}", path.display())),
            }
        }
        Ok(Library { members })
    }

    pub fn defined(&self) -> BTreeSet<String> {
        self.members
            .iter()
            .flat_map(|m| m.defined.iter().cloned())
            .collect()
    }

    pub fn undefined(&self) -> BTreeSet<String> {
        self.members
            .iter()
            .flat_map(|m| m.undefined.iter().cloned())
            .collect()
    }

    /// The runtime's functions that this library asks for by their names in C, though `runtime` has each under one of slean's own (spec 010 FR25): C code of a program can have a
    /// function of the first, which would run in the runtime's place.
    pub fn asks_by_names_in_c(&self, runtime: &Library) -> Vec<String> {
        let has = runtime.defined();
        let asked = self.undefined().into_iter();
        asked.filter(|s| has.contains(&of_sleans_own(s))).collect()
    }

    /// Symbol -> name of the first member defining it.
    pub fn definer(&self) -> BTreeMap<String, String> {
        let mut map = BTreeMap::new();
        for m in &self.members {
            for s in &m.defined {
                map.entry(s.clone()).or_insert_with(|| m.name.clone());
            }
        }
        map
    }

    /// Symbol -> names of the members referencing it.
    pub fn users(&self) -> BTreeMap<String, BTreeSet<String>> {
        let mut map: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for m in &self.members {
            for s in &m.undefined {
                map.entry(s.clone()).or_default().insert(m.name.clone());
            }
        }
        map
    }
}

/// The global, strong (non-weak) symbols the object file at `path` defines.
pub fn object_definitions(path: &Path) -> Result<BTreeSet<String>, String> {
    let data = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let file = object::File::parse(&*data).map_err(|e| format!("{}: {e}", path.display()))?;
    Ok(file
        .symbols()
        .filter(|s| s.is_global() && s.is_definition() && !s.is_weak())
        .filter_map(|s| {
            s.name()
                .ok()
                .map(|n| c_name(&file, n))
                .filter(|n| !n.is_empty() && !is_internal_coff_sym(&file, n))
                .map(str::to_string)
        })
        .collect())
}

/// The undefined symbols the object file at `path` references.
pub fn object_undefined(path: &Path) -> Result<BTreeSet<String>, String> {
    let data = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let file = object::File::parse(&*data).map_err(|e| format!("{}: {e}", path.display()))?;
    Ok(file
        .symbols()
        .filter(|s| s.is_undefined() && !s.is_weak())
        .filter_map(|s| {
            s.name()
                .ok()
                .map(|n| c_name(&file, n))
                .filter(|n| !n.is_empty() && !is_internal_coff_sym(&file, n))
                .map(str::to_string)
        })
        .collect())
}

/// The global data symbols the object file at `path` defines, each with whether it is
/// zero-initialized (`.bss` or common: a global that the module's initializer sets, in Lean's
/// generated C) rather than initialized data (a static object).
pub fn object_data_symbols(path: &Path) -> Result<BTreeMap<String, bool>, String> {
    use object::{ObjectSection, SectionKind, SymbolKind, SymbolSection};
    let data = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let file = object::File::parse(&*data).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut out = BTreeMap::new();
    for s in file.symbols() {
        if !s.is_global() || !(s.is_definition() || s.is_common()) || s.kind() != SymbolKind::Data {
            continue;
        }
        let Ok(name) = s.name().map(|n| c_name(&file, n)) else {
            continue;
        };
        let zeroed = match s.section() {
            SymbolSection::Common => true,
            SymbolSection::Section(i) => file.section_by_index(i).is_ok_and(|sec| {
                // (Mach-O's `__DATA,__common`, where -fno-common puts a global without an
                // initializer, is a zero-filled section of its own kind: spec 035 FR7. The object
                // crate reports it as uninitialized data.)
                matches!(
                    sec.kind(),
                    SectionKind::UninitializedData | SectionKind::UninitializedTls
                )
            }),
            _ => false,
        };
        out.insert(name.to_string(), zeroed);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::{Library, Member};

    /// spec 010 FR25: which of the runtime's functions are asked for by a name that C code can have, by another library or by the runtime itself. One that has no second name is
    /// Lean's library's own (`lean_mk_io_user_error`), or C's.
    #[test]
    fn what_has_a_name_of_sleans_own_is_asked_for_by_it() {
        let member = |defined: &[&str], undefined: &[&str]| {
            let set = |names: &[&str]| names.iter().map(|n| n.to_string()).collect();
            let (defined, undefined) = (set(defined), set(undefined));
            Member {
                name: "a.o".into(),
                defined,
                undefined,
            }
        };
        let of = |members: &[Member]| Library {
            members: members.to_vec(),
        };
        let gcd = ["lean_nat_gcd", "lean_nat_gcd$slean"];
        let others = ["malloc", "lean_mk_io_user_error", "lean_nat_gcd$slean"];
        let runtime = of(&[member(&gcd, &[]), member(&[], &others)]);
        assert_eq!(runtime.asks_by_names_in_c(&runtime), [""; 0]);
        // (a declaration in another of its crates without `#[abi]`)
        let wrong = of(&[member(&gcd, &[]), member(&[], &["lean_nat_gcd"])]);
        assert_eq!(wrong.asks_by_names_in_c(&wrong), ["lean_nat_gcd"]);
        let init = of(&[member(&["l_Nat_gcd"], &["lean_nat_gcd", "malloc"])]);
        assert_eq!(init.asks_by_names_in_c(&runtime), ["lean_nat_gcd"]);
    }

    /// spec 035 FR11: an archive for Windows says of a function that's in a DLL only which one that is. It's read like the object files beside it: whoever links with the archive has the function.
    #[test]
    fn a_function_of_a_dll_is_one_that_the_archive_has() {
        // (`IMPORT_OBJECT_HEADER`: two numbers that no object file begins with, the version, the processor (x86-64), the time, how long the two names are, an ordinal, and what it is: code, by its name)
        let names = b"ucal_open\0icu.dll\0";
        let mut import = [0, 0xffff, 0, 0x8664].map(u16::to_le_bytes).concat();
        import.extend([0, names.len() as u32].map(u32::to_le_bytes).concat());
        import.extend([0, 1 << 2].map(u16::to_le_bytes).concat());
        import.extend(names);
        let archive = |member: &[u8]| {
            let head = format!(
                "{:<16}{:<12}{:<6}{:<6}{:<8}{:<10}`\n",
                "icu.dll/",
                0,
                0,
                0,
                644,
                member.len()
            );
            [
                b"!<arch>\n",
                head.as_bytes(),
                member,
                &b"\n"[..member.len() % 2],
            ]
            .concat()
        };
        let path = std::env::temp_dir().join(format!("slean-symbols-{}.a", std::process::id()));
        let read = |bytes: &[u8]| {
            std::fs::write(&path, bytes).unwrap();
            [Library::read(&path), Library::read_lenient(&path)]
        };
        for its in read(&archive(&import)) {
            let its = its.unwrap();
            assert!(its.defined().iter().eq(["__imp_ucal_open", "ucal_open"]));
            assert!(its.undefined().is_empty());
        }
        // (and what is neither is refused, as before)
        let [strict, lenient] = read(&archive(b"no object file, and none of a DLL's names"));
        assert!(strict.is_err() && lenient.unwrap().members.is_empty());
        std::fs::remove_file(&path).unwrap();
    }
}
