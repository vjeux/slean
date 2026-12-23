//! Loading IR from Lean's module files with `slean-olean`.
//!
//! A module-system module keeps its full IR in `X.ir`, the second part of the compacted-region
//! chain (`X.ir.sig`, `X.ir`) written by `Lean.writeModule`; the `.olean` only keeps the IR of
//! `meta` declarations and opaque externs for public ones. A non-module file keeps all of its IR
//! in its `.olean`. Either way the IR is the entries of the `Lean.IR.declMapExt` extension, sorted
//! by `Name.quickLt`, next to the `[init]` pairs of `Lean.regularInitAttr` and the package of
//! `Lean.modPkgExt` (see `exportIREntries` in `src/Lean/Compiler/IR/CompilerM.lean`).

use std::path::{Path, PathBuf};

use slean_olean::image::check_child;
use slean_olean::{Image, ModuleData, Ptr};

use crate::decode::{DecodeError, Decoder, Result, View};
use crate::name::Name;
use crate::types::Decl;

/// An object inside a mapped chain of module files.
#[derive(Clone, Copy)]
pub struct FileObj<'a> {
    pub img: &'a Image,
    pub ptr: Ptr,
}

fn olean_err(e: slean_olean::Error) -> DecodeError {
    DecodeError(e.to_string())
}

/// The entries array of environment extension `ext` (dotted) in `md`: under its name, or under
/// the name Lean gives a `private` declaration, `_private.<module>.<n>.<name>`, as in v4.36.0's
/// `modPkgExt` and `metaExt`.
pub fn ext_entries(
    img: &Image,
    md: &ModuleData,
    ext: &str,
) -> std::result::Result<Option<Ptr>, slean_olean::Error> {
    use slean_olean::image::NameComponent;
    let want: Vec<&str> = ext.split('.').collect();
    for &(name, arr) in &md.entries {
        let comps = img.name_components(name)?;
        let strs = |cs: &[NameComponent]| -> Option<Vec<String>> {
            cs.iter()
                .map(|c| match c {
                    NameComponent::Str(s) => Some(s.to_string()),
                    NameComponent::Num(_) => None,
                })
                .collect()
        };
        if comps.len() == want.len() && strs(&comps).is_some_and(|s| s == want) {
            return Ok(Some(arr));
        }
        let private = matches!(comps.first(), Some(NameComponent::Str("_private")));
        if private && comps.len() > want.len() + 1 {
            let tail = &comps[comps.len() - want.len()..];
            let before = &comps[comps.len() - want.len() - 1];
            if matches!(before, NameComponent::Num(_)) && strs(tail).is_some_and(|s| s == want) {
                return Ok(Some(arr));
            }
        }
    }
    Ok(None)
}

impl<'a> FileObj<'a> {
    fn obj(self) -> Result<slean_olean::Obj<'a>> {
        self.img.obj(self.ptr).map_err(olean_err)
    }
}

impl View for FileObj<'_> {
    fn is_scalar(self) -> bool {
        self.ptr.is_scalar()
    }
    fn unbox(self) -> usize {
        self.ptr.unbox().unwrap_or(0) as usize
    }
    fn addr(self) -> usize {
        self.ptr.0 as usize
    }
    fn tag(self) -> Result<u8> {
        Ok(self.obj()?.tag())
    }
    fn num_objs(self) -> Result<usize> {
        let o = self.obj()?;
        if !o.is_ctor() {
            return Err(DecodeError(format!(
                "expected a constructor object at {:?}, found tag {}",
                self.ptr,
                o.tag()
            )));
        }
        Ok(o.num_objs())
    }
    fn field(self, i: usize) -> Result<Self> {
        let child = self.obj()?.field(i).map_err(olean_err)?;
        check_child(self.ptr, child).map_err(olean_err)?;
        Ok(FileObj {
            img: self.img,
            ptr: child,
        })
    }
    fn ctor_u8(self, offset: usize) -> Result<u8> {
        let o = self.obj()?;
        let objs = 8 * o.num_objs();
        if offset < objs {
            return Err(DecodeError("scalar offset inside the object fields".into()));
        }
        o.scalar_u8(offset - objs).map_err(olean_err)
    }
    fn string(self) -> Result<String> {
        Ok(self.img.str(self.ptr).map_err(olean_err)?.to_string())
    }
    fn str_eq(self, s: &str) -> bool {
        self.img.str(self.ptr).is_ok_and(|x| x == s)
    }
    fn mpz_limbs(self) -> Result<Vec<u64>> {
        match self.img.nat(self.ptr).map_err(olean_err)? {
            slean_olean::Nat::Small(n) => Ok(vec![n]),
            slean_olean::Nat::Big(limbs) => Ok(limbs.to_vec()),
        }
    }
    fn array(self) -> Result<Vec<Self>> {
        let it = self.img.array(self.ptr).map_err(olean_err)?;
        let mut out = Vec::with_capacity(it.len());
        for p in it {
            check_child(self.ptr, p).map_err(olean_err)?;
            out.push(FileObj {
                img: self.img,
                ptr: p,
            });
        }
        Ok(out)
    }
}

/// The IR-related contents of one module file.
#[derive(Clone, Debug, Default)]
pub struct ModuleIr {
    pub is_module: bool,
    /// The IR declarations, sorted by name as Lean stores them.
    pub decls: Vec<Decl>,
    /// `[init]` declarations and their initializers (`Lean.regularInitAttr`), in order; an
    /// anonymous initializer means the declaration itself is an `IO Unit` action.
    pub init_decls: Vec<(Name, Name)>,
    /// The package of the module (`Lean.modPkgExt`), which prefixes its C symbols.
    pub package: Option<String>,
}

/// Decodes the IR of the module whose `ModuleData` is the root of `img`.
pub fn decode_module(img: &Image) -> Result<ModuleIr> {
    let md = ModuleData::read(img, img.root()).map_err(olean_err)?;
    let mut d = Decoder::new();
    let mut out = ModuleIr {
        is_module: md.is_module,
        ..ModuleIr::default()
    };
    let entries = |ext: &str| -> Result<Vec<FileObj<'_>>> {
        match ext_entries(img, &md, ext).map_err(olean_err)? {
            Some(arr) => FileObj { img, ptr: arr }.array(),
            None => Ok(Vec::new()),
        }
    };
    for e in entries("Lean.IR.declMapExt")? {
        out.decls.push(d.decl(e, None)?);
    }
    for e in entries("Lean.regularInitAttr")? {
        out.init_decls
            .push((d.name(e.field(0)?)?, d.name(e.field(1)?)?));
    }
    if let Some(e) = entries("Lean.modPkgExt")?.first() {
        // `Option PkgId`: `none` is `box(0)`, `some s` is tag 1 with field `[s]`.
        if !e.is_scalar() {
            out.package = Some(e.field(0)?.string()?);
        }
    }
    Ok(out)
}

/// Reads the IR of a module from its `.ir` file (and the `.ir.sig` part before it).
pub fn read_ir_file(ir: &Path) -> Result<ModuleIr> {
    let sig = ir.with_extension("ir.sig");
    let img = Image::open_chain(&[sig, ir.to_path_buf()]).map_err(olean_err)?;
    decode_module(&img)
}

/// Reads the IR stored in an `.olean` (all IR for a non-module file).
pub fn read_olean(olean: &Path) -> Result<ModuleIr> {
    let img = Image::open_chain(&[olean]).map_err(olean_err)?;
    decode_module(&img)
}

/// The file of `module` with extension `ext` in the search-path directory `dir`: the extension added to
/// its last component, whatever `.` that holds (spec 017 FR45).
pub fn module_file(dir: &Path, module: &Name, ext: &str) -> PathBuf {
    slean_base::modname::path(dir, &crate::fileenv::module_key_of(module), ext)
}

/// The file of `module` with extension `ext` under the search path `dirs`, if any.
pub fn find_module_file(dirs: &[PathBuf], module: &Name, ext: &str) -> Option<PathBuf> {
    dirs.iter()
        .map(|d| module_file(d, module, ext))
        .find(|p| p.is_file())
}

#[cfg(test)]
mod module_file_tests {
    use crate::name::{Comp, Name};

    /// spec 017 FR45: a module whose last component holds a `.` is read from its own file, not from
    /// the file of the module that component starts with (`A.«v1.2»` from `A/v1.olean`: a program
    /// got the other module's constants and functions).
    #[test]
    fn a_module_named_with_a_dot_is_read_from_its_own_file() {
        let d = std::env::temp_dir().join(format!("slean-ir-module-file-{}", std::process::id()));
        std::fs::create_dir_all(d.join("A")).unwrap();
        std::fs::write(d.join("A/v1.olean"), "").unwrap();
        let dirs = [d.clone()];
        let name = |c: &str| Name::from_comps(["A", c].map(|c| Comp::Str(c.into())).to_vec());
        let find = |c: &str| super::find_module_file(&dirs, &name(c), "olean");
        assert_eq!(find("v1"), Some(d.join("A/v1.olean")));
        assert_eq!(find("v1.2"), None);
        std::fs::write(d.join("A/v1.2.olean"), "").unwrap();
        assert_eq!(find("v1.2"), Some(d.join("A/v1.2.olean")));
        let _ = std::fs::remove_dir_all(&d);
    }
}

#[cfg(test)]
mod refusal_tests {
    /// spec 003 FR14: slean-ir's own reader of a module's IR (`.ir` after its `.ir.sig`, decoded
    /// into IR declarations, never executed) refuses a corrupted file with an error, not a crash:
    /// the root pointing outside the file, an object's tag made unknown, the file cut short.
    #[test]
    fn a_corrupted_ir_file_does_not_decode() {
        let lib = slean_test_env::stock_toolchain()
            .expect("a Lean toolchain: set LEAN_SYSROOT")
            .join("lib")
            .join("lean")
            .join("Init");
        let sig = std::fs::read(lib.join("Prelude.ir.sig")).unwrap();
        let ir = std::fs::read(lib.join("Prelude.ir")).unwrap();
        let d = std::env::temp_dir().join(format!("slean-ir-refusal-{}", std::process::id()));
        std::fs::create_dir_all(&d).unwrap();
        let decode = |name: &str, b: &[u8]| {
            std::fs::write(d.join(format!("{name}.ir.sig")), &sig).unwrap();
            let p = d.join(format!("{name}.ir"));
            std::fs::write(&p, b).unwrap();
            super::read_ir_file(&p)
        };
        const HEADER: usize = 88;
        assert!(decode("Prelude", &ir).is_ok(), "a pristine copy decodes");
        let mut root = ir.clone();
        root[HEADER..HEADER + 8].copy_from_slice(&0x7777_0000_0000u64.to_le_bytes());
        assert!(decode("Root", &root).is_err(), "a root outside the file");
        let mut tag = ir.clone();
        tag[HEADER + 8 + 7] = 255;
        assert!(decode("Tag", &tag).is_err(), "an unknown tag");
        assert!(
            decode("Cut", &ir[..ir.len() / 2]).is_err(),
            "a file cut short"
        );
        let _ = std::fs::remove_dir_all(&d);
    }
}
