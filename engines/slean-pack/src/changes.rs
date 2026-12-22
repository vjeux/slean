//! spec 031 FR129: what building a module again changed: its old pack against its new one.
//!
//! After an edit, a module above needs to run again only when something it asked for is different. What is
//! different is said by name here: constants, functions, namespaces, and the entries of those of Lean's own
//! tables that are read by a declaration's name ([`TABLES`]). Any other difference is all of the module
//! ([`Changed::All`]): what a module above got from a table read whole, from a header or from the order of
//! the imports is not the answer for a name.

use crate::adapter::{Error, PartInfo, name_string, open_mapped, part_infos};
use crate::format::{NONE, Profile, Ref, value_kind};
use crate::index::{DECL_MAP_EXT, Last, is_name};
use crate::merge::{Map, thaw_pack_tables};
use crate::raw::{Consts, Error as PackError, Lists, Pack, Values};
use crate::tables::{ListTable, ValueTable};
use crate::terms::TermTables;
use rustc_hash::{FxHashMap, FxHashSet};
use slean_olean::{Image, ModuleData, Ptr};
use slean_term::{NameView, Store};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

type Result<T> = std::result::Result<T, Error>;

/// Names, by the hash Lean gives them (`Name.hash`), which is what they are compared by; the text is for
/// people.
pub type Names = BTreeMap<u64, String>;

/// What the new files of a module say otherwise than its old ones, by name.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Changes {
    /// The constants and the functions added, removed or changed.
    pub declared: Names,
    /// The names of which an entry of one of the other [`TABLES`] says something else.
    pub entries: Names,
    /// The declarations that are elsewhere in the source.
    pub ranges: Names,
    /// The tables of the module's own that differ ([`OWN`]).
    pub own: BTreeSet<String>,
}

/// What a module's new files say otherwise than its old ones.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Changed {
    Names(Changes),
    /// All of the module, and why.
    All(String),
}

/// Where an entry of a table says the declaration it is about.
#[derive(Clone, Copy)]
enum Key {
    /// It is the name.
    Own,
    /// Its first field.
    First,
    /// The first field of its first field.
    Second,
}

/// What an entry of a table is for the name it is about.
#[derive(Clone, Copy)]
enum As {
    Code,
    Entry,
    Range,
}

/// The tables of Lean's own that answer for a name with the entry that the module declaring it has, and with
/// nothing else, each under the function that reads it. Importing them does nothing, but for two:
/// `Match.Extension` and `namespacesExt` make a map of all entries by name, which cannot fail.
#[rustfmt::skip]
const TABLES: &[(&str, Key, As)] = &[
    // `IR.findEnvDecl`
    ("Lean.IR.declMapExt", Key::First, As::Code),
    // `TagDeclarationExtension.isTagged`
    ("Lean.protectedExt", Key::Own, As::Entry),
    ("Lean.auxRecExt", Key::Own, As::Entry),
    ("_private.Lean.AuxRecursor.0.Lean.sparseCasesOnExt", Key::Own, As::Entry),
    ("Lean.noncomputableExt", Key::Own, As::Entry),
    ("recExt", Key::Own, As::Entry),
    ("Lean.Meta.completionBlackListExt", Key::Own, As::Entry),
    ("Lean.Meta.matcherLikeExt", Key::Own, As::Entry),
    ("_private.Lean.Compiler.MetaAttr.0.Lean.metaExt", Key::Own, As::Entry),
    // `TagAttribute.hasTag`
    ("Lean.defeqAttr", Key::Own, As::Entry),
    ("Lean.backwardDefeqAttr", Key::Own, As::Entry),
    // `EnumAttributes.getValue`
    ("Lean.Compiler.inlineAttrs", Key::First, As::Entry),
    // `MapDeclarationExtension.find?`
    ("Lean.declRangeExt", Key::First, As::Range),
    ("Lean.docStringExt", Key::First, As::Entry),
    ("_private.Lean.DocString.Extension.0.Lean.inheritDocStringExt", Key::First, As::Entry),
    ("Lean.versoDocStringExt", Key::First, As::Entry),
    ("_private.Lean.OriginalConstKind.0.Lean.privateConstKindsExt", Key::First, As::Entry),
    ("Lean.noConfusionExt", Key::First, As::Entry),
    ("Lean.projectionFnInfoExt", Key::First, As::Entry),
    ("Lean.auxParentProjInfoExt", Key::First, As::Entry),
    ("Lean.Meta.congrKindsExt", Key::First, As::Entry),
    ("Lean.Meta.funIndInfoExt", Key::First, As::Entry),
    ("_private.Lean.Meta.Constructions.SparseCasesOn.0.Lean.Meta.sparseCasesOnInfoExt", Key::First, As::Entry),
    ("Lean.Elab.Structural.eqnInfoExt", Key::First, As::Entry),
    ("Lean.Elab.WF.eqnInfoExt", Key::First, As::Entry),
    ("Lean.Elab.PartialFixpoint.eqnInfoExt", Key::First, As::Entry),
    ("_private.Lean.Compiler.LCNF.MonoTypes.0.Lean.Compiler.LCNF.trivialStructureInfoExt", Key::First, As::Entry),
    ("Lean.Compiler.LCNF.monoTypeExt", Key::First, As::Entry),
    ("_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureTypeExt", Key::First, As::Entry),
    ("_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureTrivialStructureInfoExt", Key::First, As::Entry),
    ("_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.ctorLayoutExt", Key::First, As::Entry),
    // `getReducibilityStatusCore`
    ("reducibilityCore", Key::First, As::Entry),
    // `ExportedAxiomsState.find?`
    ("_private.Lean.Util.CollectAxioms.0.Lean.exportedAxiomsExt", Key::First, As::Entry),
    // `getStructureInfo?`
    ("_private.Lean.Structure.0.Lean.structureExt", Key::First, As::Entry),
    // `Match.Extension.getMatcherInfo?`
    ("Lean.Meta.Match.Extension.extension", Key::First, As::Entry),
    // `getBaseDecl?`, `getMonoDecl?`, `getImpureSignature?`, `getSpecParamInfo?`, `getFunctionSummary?`
    ("Lean.Compiler.LCNF.baseExt", Key::Second, As::Entry),
    ("Lean.Compiler.LCNF.monoExt", Key::Second, As::Entry),
    ("Lean.Compiler.LCNF.impureSigExt", Key::First, As::Entry),
    ("Lean.Compiler.LCNF.specExtension", Key::First, As::Entry),
    ("Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt", Key::First, As::Entry),
    // `Environment.isNamespace`
    ("_private.Lean.Namespace.0.Lean.namespacesExt", Key::Own, As::Entry),
];

/// The tables that a module above reads only by asking for the module: its documentation, and the modules
/// that it used and its imports do not say (for `shake`).
const OWN: &[&str] = &[
    "_private.Lean.DocString.Extension.0.Lean.moduleDocExt",
    "_private.Lean.DocString.Extension.0.Lean.versoModuleDocExt",
    "_private.Lean.ExtraModUses.0.Lean.extraModUses",
];

/// One of the two packs, and its rows' ids in the tables that both share: two rows of one id say the same.
struct Side<'a> {
    terms: TermTables<'a>,
    values: Values<'a>,
    lists: Lists<'a>,
    consts: Consts<'a>,
    module: u32,
    parts: Vec<PartInfo>,
    map: Map,
}

/// What is said of names, by a name's shared id: its id in the pack, and that.
type ByName<T> = FxHashMap<u32, (u32, T)>;

impl Side<'_> {
    fn named(&self, name: u32) -> Result<(u64, String)> {
        Ok((
            self.terms.name(name)?.hash(),
            name_string(&self.terms, name)?,
        ))
    }

    /// The constants of `part`, each with all that its row says. `None` when it has one twice.
    fn constants(&self, part: &PartInfo) -> Result<Option<ByName<[u32; 7]>>> {
        let mut all = ByName::default();
        for id in part.consts.0..part.consts.1 {
            let c = self.consts.get(id)?;
            let some = |x: u32, id: &dyn Fn(u32) -> Result<u32>| match x {
                NONE => Ok(NONE),
                x => id(x),
            };
            let row = [
                c.kind as u32,
                c.flags as u32,
                c.level as u32,
                self.map.list(c.level_params)?,
                self.map.expr(c.ty)?,
                some(c.value, &|x| self.map.expr(x))?,
                some(c.extra, &|x| self.map.value(x))?,
            ];
            if all.insert(self.map.name(c.name)?, (c.name, row)).is_some() {
                return Ok(None);
            }
        }
        Ok(Some(all))
    }

    /// The names that `part` has code for and no constant.
    fn extra(&self, part: &PartInfo) -> Result<ByName<()>> {
        let names = self.lists.get(part.extra)?;
        names.map(|n| Ok((self.map.name(n)?, (n, ())))).collect()
    }

    /// The tables of `part` that have entries: the row of each one's. `None` when it has one twice.
    fn tables(&self, part: &PartInfo) -> Result<Option<ByName<u32>>> {
        let mut all = ByName::default();
        for (name, entries) in tables(&self.values, part)? {
            if all.insert(self.map.name(name)?, (name, entries)).is_some() {
                return Ok(None);
            }
        }
        Ok(Some(all))
    }

    /// The entries `entries` of a table by the declaration each is about, which `key` finds. `None` when one
    /// is about none, or two are about one.
    fn keyed(&self, entries: Option<u32>, key: Key) -> Result<Option<ByName<Ref>>> {
        let mut all = ByName::default();
        let Some(entries) = entries else {
            return Ok(Some(all));
        };
        for r in self.values.get(entries)?.fields() {
            let r = r?;
            let first = |r: Ref| match r {
                Ref::Value(v) => self.values.get(v).and_then(|v| v.field(0)).ok(),
                _ => None,
            };
            let name = match key {
                Key::Own => Some(r),
                Key::First => first(r),
                Key::Second => first(r).and_then(first),
            };
            let Some(Ref::Name(name)) = name else {
                return Ok(None);
            };
            let entry = (name, self.map.reference(r)?);
            if all.insert(self.map.name(name)?, entry).is_some() {
                return Ok(None);
            }
        }
        Ok(Some(all))
    }
}

/// Whether the value `r` of `values` holds a reference, a thunk or a task, which is more to a reader than
/// what it holds.
fn holds_reference(values: &ValueTable, r: Ref) -> bool {
    let (mut stack, mut seen) = (vec![r], FxHashSet::default());
    while let Some(r) = stack.pop() {
        let Ref::Value(v) = r else { continue };
        if !seen.insert(v) {
            continue;
        }
        if values.rows[v as usize].kind == value_kind::THUNK {
            return true;
        }
        stack.extend(
            values
                .row_refs(v as usize)
                .iter()
                .filter_map(|&w| Ref::decode(w)),
        );
    }
    false
}

/// The tables of `part` that have entries, in order: each one's name, and the row of its entries.
fn tables(values: &Values<'_>, part: &PartInfo) -> Result<Vec<(u32, u32)>> {
    let table = |pair: std::result::Result<Ref, PackError>| -> Result<(u32, u32)> {
        if let Ref::Value(pair) = pair?
            && let (Ref::Name(name), Ref::Value(entries)) =
                (values.get(pair)?.field(0)?, values.get(pair)?.field(1)?)
        {
            return Ok((name, entries));
        }
        Err(Error::Pack(PackError::Truncated("a table")))
    };
    values.get(part.entries)?.fields().map(table).collect()
}

/// The names for which the two sides do not say the same, each with a side and what that says of it.
fn differing<'a, T: PartialEq>(
    (old, was): (&'a Side<'a>, &'a ByName<T>),
    (new, is): (&'a Side<'a>, &'a ByName<T>),
) -> impl Iterator<Item = (&'a Side<'a>, u32, &'a T)> {
    let apart = |side, its: &'a ByName<T>, others: &'a ByName<T>| {
        let differs = |(id, x): &(&u32, &(u32, T))| others.get(id).is_none_or(|y| y.1 != x.1);
        its.iter()
            .filter(differs)
            .map(move |(_, (name, x))| (side, *name, x))
            .collect::<Vec<_>>()
    };
    let old = apart(old, was, is);
    old.into_iter().chain(apart(new, is, was))
}

/// What the module of the module pack `new` says otherwise than the one of `old`, its pack before it was
/// built again.
pub fn compare(old: &Pack, new: &Pack) -> Result<Changed> {
    let mut c = Changes::default();
    if old.content_id == new.content_id {
        return Ok(Changed::Names(c));
    }
    let all = |why: &str| Ok(Changed::All(why.to_string()));
    if old.modules()?.len() != 1 || new.modules()?.len() != 1 {
        return all("a pack of several modules");
    }
    // (not where each part would be mapped, which the size of those before it says)
    let headers = |p| -> Result<Vec<_>> {
        let header = |p: PartInfo| {
            (
                p.level,
                p.version,
                p.flags,
                p.is_module,
                p.lean_version,
                p.githash,
            )
        };
        Ok(part_infos(p)?.into_iter().map(header).collect())
    };
    if headers(old)? != headers(new)? {
        return all("its headers");
    }
    let store = Store::new();
    let mut b = store.builder();
    let (mut values, mut lists) = (ValueTable::default(), ListTable::new());
    let mut side = |p| {
        let terms = TermTables::of(p)?;
        let ids = terms.thaw_into(&mut b)?;
        let scratch = (&mut Vec::new(), &mut Vec::new());
        Ok::<_, Error>(Side {
            terms,
            values: p.values()?,
            lists: p.lists()?,
            consts: p.consts()?,
            module: p.modules()?.get(0)?.name,
            parts: part_infos(p)?,
            map: thaw_pack_tables(p, ids, &mut values, &mut lists, 0, 0, scratch.0, scratch.1)?,
        })
    };
    let (old, new) = (side(old)?, side(new)?);
    if old.map.name(old.module)? != new.map.name(new.module)? {
        return all("its name");
    }
    for (was, is) in old.parts.iter().zip(&new.parts) {
        if old.map.value(was.imports)? != new.map.value(is.imports)? {
            return all("its imports");
        }
        let (Some(a), Some(z)) = (old.constants(was)?, new.constants(is)?) else {
            return all("a constant that it has twice");
        };
        for (side, name, _) in differing((&old, &a), (&new, &z)) {
            c.declared.extend([side.named(name)?]);
        }
        let (a, z) = (old.extra(was)?, new.extra(is)?);
        for (side, name, _) in differing((&old, &a), (&new, &z)) {
            c.declared.extend([side.named(name)?]);
        }
        let (Some(a), Some(z)) = (old.tables(was)?, new.tables(is)?) else {
            return all("a table that it has twice");
        };
        let ids: BTreeSet<u32> = a.keys().chain(z.keys()).copied().collect();
        for id in ids {
            let (a, z) = (a.get(&id), z.get(&id));
            let shared = |side: &Side<'_>, t: Option<&(u32, u32)>| {
                t.map(|t| side.map.value(t.1)).transpose()
            };
            if shared(&old, a)? == shared(&new, z)? {
                continue;
            }
            let table = match (a, z) {
                (Some(t), _) => old.named(t.0)?.1,
                (None, Some(t)) => new.named(t.0)?.1,
                (None, None) => continue,
            };
            if OWN.contains(&table.as_str()) {
                c.own.insert(table);
                continue;
            }
            let Some((_, key, kind)) = TABLES.iter().find(|t| t.0 == table) else {
                return all(&table);
            };
            let (a, z) = (a.map(|t| t.1), z.map(|t| t.1));
            let (Some(a), Some(z)) = (old.keyed(a, *key)?, new.keyed(z, *key)?) else {
                return all(&table);
            };
            let into = match kind {
                As::Code => &mut c.declared,
                As::Entry => &mut c.entries,
                As::Range => &mut c.ranges,
            };
            for (side, name, entry) in differing((&old, &a), (&new, &z)) {
                if holds_reference(&values, *entry) {
                    return all(&table);
                }
                into.extend([side.named(name)?]);
            }
        }
    }
    match c == Changes::default() {
        // the order of its constants, or of a table's entries
        true => all("their order"),
        false => Ok(Changed::Names(c)),
    }
}

/// The modules of the file `file`, a module's `X.slean` or `X.olean` or a package's, each with the names that
/// it declares, by `Name.hash`: its constants, and its functions (helpers that are no constants among them).
/// `None` for the name of a file that is one module.
pub fn declared(file: &Path) -> Result<Vec<(Option<String>, Vec<u64>)>> {
    if file.extension().is_none_or(|x| x != "slean") {
        return Ok(vec![(None, in_olean(file)?)]);
    }
    // (a file that holds nothing says that its package's file no longer has the module)
    let Some(pack) = open_mapped(file) else {
        return Ok(Vec::new());
    };
    let modules = pack.modules()?;
    let terms = TermTables::of(&pack)?;
    let mut all = Vec::with_capacity(modules.len() as usize);
    for id in 0..modules.len() {
        all.push((
            Some(name_string(&terms, modules.get(id)?.name)?),
            Vec::new(),
        ));
    }
    for part in part_infos(&pack)? {
        if let Some((_, names)) = all.get_mut(part.module as usize) {
            in_part(&pack, &terms, &part, names)?;
        }
    }
    if pack.profile == Profile::Module as u8 {
        all.iter_mut().for_each(|m| m.0 = None);
    }
    Ok(all)
}

/// Adds the names that the part `part` of `pack` declares to `names`.
fn in_part(
    pack: &Pack,
    terms: &TermTables<'_>,
    part: &PartInfo,
    names: &mut Vec<u64>,
) -> Result<()> {
    let (consts, lists, values) = (pack.consts()?, pack.lists()?, pack.values()?);
    let last = |n: u32| -> std::result::Result<Last<'_>, PackError> {
        Ok(match terms.name(n)?.view() {
            NameView::Anonymous => Last::Anonymous,
            NameView::Str(p, s) => Last::Str(p.0, terms.str(s.0)?),
            NameView::Num(p, _) => Last::Num(p.0),
        })
    };
    for id in part.consts.0..part.consts.1 {
        names.push(terms.name(consts.get(id)?.name)?.hash());
    }
    for name in lists.get(part.extra)? {
        names.push(terms.name(name)?.hash());
    }
    for (table, entries) in tables(&values, part)? {
        if !is_name(table, &DECL_MAP_EXT, &last)? {
            continue;
        }
        for d in values.get(entries)?.fields() {
            if let Ref::Value(d) = d?
                && let Ref::Name(name) = values.get(d)?.field(0)?
            {
                names.push(terms.name(name)?.hash());
            }
        }
    }
    Ok(())
}

fn in_olean(olean: &Path) -> Result<Vec<u64>> {
    let mut images = vec![Image::open_module(olean)?];
    let ir = [olean.with_extension("ir.sig"), olean.with_extension("ir")];
    if ir.iter().all(|f| f.exists()) {
        images.push(Image::open_chain(&ir)?);
    }
    let mut all = Vec::new();
    for img in images {
        let m = ModuleData::read(&img, img.root())?;
        let mut names: Vec<Ptr> = m
            .const_names
            .iter()
            .chain(&m.extra_const_names)
            .copied()
            .collect();
        if let Some(decls) = m.entries_of(&img, "Lean.IR.declMapExt")? {
            for d in img.array(decls)? {
                names.push(img.obj(d)?.field(0)?);
            }
        }
        for n in names {
            // (`Name.hash` is the first of its scalar fields)
            all.push(img.obj(n)?.scalar_u64(0)?);
        }
    }
    Ok(all)
}
