//! Symbol tables of static libraries (`.a` archives of ELF or Mach-O objects), read with the
//! `object` crate: which global symbols each member defines and which it leaves undefined, by
//! their C names (a Mach-O symbol without its leading underscore, spec 035 FR7).

use object::read::archive::ArchiveFile;
use object::{Object, ObjectSymbol};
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

/// Whether the object file at `path` defines the global symbol `name`.
pub fn defines(path: &Path, name: &str) -> Result<bool, String> {
    let data = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let file = object::File::parse(&*data).map_err(|e| format!("{}: {e}", path.display()))?;
    Ok(file.symbols().any(|s| {
        s.is_global() && s.is_definition() && s.name().map(|n| c_name(&file, n)) == Ok(name)
    }))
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

    /// Like `read`, with only strong (non-weak) definitions in `defined`: the symbols that
    /// tell which member a linked binary took its definition from.
    pub fn read_strong(path: &Path) -> Result<Library, String> {
        Self::read_impl(path, true, false)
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
            // Archive members are only 2-byte aligned; ELF parsing wants 8.
            let mut aligned = vec![0u64; bytes.len().div_ceil(8)];
            let aligned_bytes = &mut bytemuck_bytes(&mut aligned)[..bytes.len()];
            aligned_bytes.copy_from_slice(bytes);
            let file = match object::File::parse(&*aligned_bytes) {
                Ok(f) => f,
                Err(_) if lenient => continue,
                Err(e) => return Err(format!("{}: {name}: {e}", path.display())),
            };
            let mut m = Member {
                name,
                ..Default::default()
            };
            for sym in file.symbols() {
                let Ok(sym_name) = sym.name().map(|n| c_name(&file, n)) else {
                    continue;
                };
                if sym_name.is_empty() || is_internal_coff_sym(&file, sym_name) {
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
            members.push(m);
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

/// The weak symbols the object file at `path` defines (including COFF weak externals, which the
/// `object` crate reports with `is_weak() && !is_definition()`, spec 035 FR11).
pub fn object_weak_definitions(path: &Path) -> Result<BTreeSet<String>, String> {
    let data = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let file = object::File::parse(&*data).map_err(|e| format!("{}: {e}", path.display()))?;
    let is_coff = file.format() == object::BinaryFormat::Coff;
    Ok(file
        .symbols()
        .filter(|s| s.is_weak() && (s.is_definition() || is_coff))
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

/// The global functions and data the object file at `path` defines, each with its section's name,
/// its offset in that section (where an alias of it must point) and whether it is a function.
pub fn object_symbol_locations(
    path: &Path,
) -> Result<BTreeMap<String, (String, u64, bool)>, String> {
    use object::{ObjectSection, SymbolKind, SymbolSection};
    let data = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let file = object::File::parse(&*data).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut out = BTreeMap::new();
    for s in file.symbols() {
        let function = match s.kind() {
            SymbolKind::Text => true,
            SymbolKind::Data => false,
            _ => continue,
        };
        if !s.is_global() || !s.is_definition() {
            continue;
        }
        let (Ok(name), SymbolSection::Section(i)) =
            (s.name().map(|n| c_name(&file, n)), s.section())
        else {
            continue;
        };
        let section = file
            .section_by_index(i)
            .and_then(|sec| sec.name().map(str::to_string))
            .map_err(|e| format!("{}: {name}: {e}", path.display()))?;
        out.insert(name.to_string(), (section, s.address(), function));
    }
    Ok(out)
}
