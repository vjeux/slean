//! `Lean.ModuleData`, the root object of every module file.
//!
//! ```lean
//! structure ModuleData where          -- lean4 src/Lean/Environment.lean (v4.36.0)
//!   isModule        : Bool
//!   imports         : Array Import
//!   constNames      : Array Name
//!   constants       : Array ConstantInfo
//!   extraConstNames : Array Name
//!   entries         : Array (Name × Array EnvExtensionEntry)
//!   -- v4.37.0 adds the prefix trees `writeModule` sets (lean4 src/Lean/ConstTrie.lean):
//!   constTrie?      : Option (ConstTrie ConstantInfo) := none
//!   extraConstTrie? : Option (ConstTrie Unit) := none
//!
//! structure Import where              -- lean4 src/Lean/Setup.lean
//!   module     : Name
//!   importAll  : Bool := false
//!   isExported : Bool := true
//!   isMeta     : Bool := false
//! ```
//!
//! In memory: the object fields in declaration order, then the `Bool`s as bytes.

use crate::error::{Result, corrupt};
use crate::image::{Image, Ptr};
use slean_base::names::NameLit;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Import {
    /// A `Name`.
    pub module: Ptr,
    pub import_all: bool,
    pub is_exported: bool,
    pub is_meta: bool,
}

/// A decoded `ModuleData`. Names, constants and entries stay pointers into the image; decode
/// them with [`crate::decode::Decoder`] or the image's accessors.
#[derive(Clone, Debug)]
pub struct ModuleData {
    pub ptr: Ptr,
    pub is_module: bool,
    pub imports: Vec<Import>,
    /// `Name`s, parallel to `constants`.
    pub const_names: Vec<Ptr>,
    /// `ConstantInfo`s.
    pub constants: Vec<Ptr>,
    /// `Name`s of auxiliary declarations the code generator made.
    pub extra_const_names: Vec<Ptr>,
    /// Per persistent environment extension: its name and the `Array` of its entries.
    pub entries: Vec<(Ptr, Ptr)>,
    /// v4.37: the `Option (ConstTrie ConstantInfo)` and `Option (ConstTrie Unit)` objects
    /// (`constTrie?`, `extraConstTrie?`); `None` in an earlier release's file.
    pub const_tries: Option<(Ptr, Ptr)>,
}

/// The import statements of the `ModuleData` at `p`, without the rest of it.
pub fn import_statements(img: &Image, p: Ptr) -> Result<Vec<Import>> {
    let of = img.ctor(p, "ModuleData")?.field(0)?;
    let import = |i: Ptr| {
        let io = img.ctor(i, "Import")?;
        if io.tag() != 0 || io.num_objs() != 1 {
            return Err(corrupt(format!("expected Import at {i:?}")));
        }
        Ok(Import {
            module: io.field(0)?,
            import_all: io.scalar_bool(0)?,
            is_exported: io.scalar_bool(1)?,
            is_meta: io.scalar_bool(2)?,
        })
    };
    img.array(of)?.map(import).collect()
}

impl ModuleData {
    pub fn read(img: &Image, p: Ptr) -> Result<ModuleData> {
        let o = img.ctor(p, "ModuleData")?;
        // 5 objects up to v4.36, 7 from v4.37 (`constTrie?`, `extraConstTrie?`).
        if o.tag() != 0 || (o.num_objs() != 5 && o.num_objs() != 7) {
            return Err(corrupt(format!("expected ModuleData at {p:?}")));
        }
        let is_module = o.scalar_bool(0)?;
        let imports = import_statements(img, p)?;
        let const_names: Vec<Ptr> = img.array(o.field(1)?)?.collect();
        let constants: Vec<Ptr> = img.array(o.field(2)?)?.collect();
        if const_names.len() != constants.len() {
            return Err(corrupt(format!(
                "ModuleData at {p:?} has {} constNames but {} constants",
                const_names.len(),
                constants.len()
            )));
        }
        let extra_const_names = img.array(o.field(3)?)?.collect();
        let mut entries = Vec::new();
        for e in img.array(o.field(4)?)? {
            let pair = img.ctor(e, "a (Name × Array EnvExtensionEntry) pair")?;
            if pair.tag() != 0 || pair.num_objs() != 2 {
                return Err(corrupt(format!("expected a pair at {e:?}")));
            }
            entries.push((pair.field(0)?, pair.field(1)?));
        }
        let const_tries = if o.num_objs() == 7 {
            Some((o.field(5)?, o.field(6)?))
        } else {
            None
        };
        Ok(ModuleData {
            ptr: p,
            is_module,
            imports,
            const_names,
            constants,
            extra_const_names,
            entries,
            const_tries,
        })
    }

    /// The entries `Array` of the extension named `ext` (`Lean.IR.declMapExt`).
    pub fn entries_of(&self, img: &Image, ext: NameLit) -> Result<Option<Ptr>> {
        for &(name, arr) in &self.entries {
            if img.name_is(name, ext)? {
                return Ok(Some(arr));
            }
        }
        Ok(None)
    }
}
