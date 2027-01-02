//! Lean's official files of a module to its own file, and back (spec 017 DEC-15).
//!
//! [`module_pack`] makes the file of the objects in a module's official files (`.olean`, `.olean.server`, `.olean.private`, `.ir.sig`, `.ir`), which slean-olean
//! reads with their bounds checked; [`file_of_objects`] makes it of any graph of objects, Lean's own in memory too ([`crate::form::own`]). What an object is
//! there, a name, an expression or a value like any other, is said in `form/walk.rs`.
//!
//! [`module_files`] writes the official files back, each object where Lean's `saveModuleDataParts` comes to it ([`Back`]): the terms by slean-olean's encoder,
//! which reads each one's row where an object needs it, and computes every computed field.

use crate::form::own::{Official, Own};
use crate::format::*;
use crate::held::Held;
use crate::raw::{Error as PackError, Pack, Values};
use crate::tables::{ListTable, ValueTable};
use crate::terms::TermTables;
use crate::write::Section;
use slean_base::const_trie::{Trees, tree_of};
use slean_base::hash::table::FxHashMap;
use slean_base::names::{self, Name};
use slean_base::part::Part;
use slean_olean::decode::ConstantInfo;
use slean_olean::encode::{Encoder, TermRows};
use slean_olean::image::{Image, Ptr, TAG_PROMISE, TAG_REF, TAG_TASK};
use slean_olean::writer::{Child, Compactor, Node, ObjGraph, Says};
use slean_term::decl::{
    AxiomVal, ConstantVal, ConstructorVal, DefinitionSafety, DefinitionVal, InductiveVal,
    OpaqueVal, QuotKind, QuotVal, RecursorRule, RecursorVal, ReducibilityHints, TheoremVal,
};
use slean_term::{
    ByNumber, ExprId, ExprView, KVMap, LevelId, LevelView, LevelsId, MDataId, NameId, NameView,
    NatId, Store, StrId, SyntaxId, SyntaxNode,
};
use std::fmt;

/// Why a module's files could not become a pack, or a pack its files.
#[derive(Debug)]
pub enum Error {
    /// The module files are malformed (slean-olean's checks).
    Olean(slean_olean::error::Error),
    /// The pack is malformed.
    Pack(PackError),
    /// An object a pack cannot hold (a closure, an external object, a cell, a promise).
    Unstorable(String),
    /// A part's file could not be written: its path and why ([`for_each_module_file`]).
    Write(String),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Olean(e) => write!(f, "{e}"),
            Error::Pack(e) => write!(f, "{e}"),
            Error::Unstorable(m) => write!(f, "cannot be stored in a pack: {m}"),
            Error::Write(m) => write!(f, "{m}"),
        }
    }
}

impl std::error::Error for Error {}

impl From<slean_olean::error::Error> for Error {
    fn from(e: slean_olean::error::Error) -> Error {
        Error::Olean(e)
    }
}

impl From<PackError> for Error {
    fn from(e: PackError) -> Error {
        Error::Pack(e)
    }
}

type Result<T> = std::result::Result<T, Error>;

/// One part file: its header, kept so that [`module_files`] writes it back as it was, and its
/// `ModuleData`'s rows.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PartInfo {
    pub level: u8,
    pub version: u8,
    pub flags: u8,
    pub base_addr: u64,
    pub lean_version: String,
    pub githash: String,
    pub is_module: bool,
    /// The value row of its `imports` array.
    pub imports: u32,
    /// The value row of its `entries` array.
    pub entries: u32,
    /// The id list of its `extraConstNames`.
    pub extra: u32,
    /// Its constants: `[start, end)` of the constant table.
    pub consts: (u32, u32),
    /// The module row it belongs to (0 in a module pack; a package pack holds its modules'
    /// parts in order).
    pub module: u32,
}

/// The heads of a pack's official files, each read with its bounds checked: each module's those that a module has, in their order.
pub fn part_infos(pack: &Pack) -> Result<Vec<PartInfo>> {
    pack.parts_are_a_module_s()?;
    Ok(pack.form().parts()?)
}

/// The import statements of a part whose `imports` is the value row `row` ([`PartInfo::imports`]): each module, and whether it's imported by
/// `import all`, `public import` and `meta import`. No object is made of them.
pub fn imports_in(pack: &Pack, row: u32) -> Result<Vec<(Name, [bool; 3])>> {
    let names = TermTables::of(pack)?;
    each_import(pack, row, |module, how| Ok((names.kept_name(module)?, how)))
}

/// What `f` makes of each of these import statements ([`imports_in`]), given the row of the module's name, for whoever has met most of them before.
pub fn each_import<T>(
    pack: &Pack,
    row: u32,
    mut f: impl FnMut(u32, [bool; 3]) -> std::result::Result<T, PackError>,
) -> Result<Vec<T>> {
    use crate::format::{Ref, value_kind};
    let values = pack.values()?;
    let bad = |what: &str| Error::Pack(PackError::Directory(what.into()));
    let all = values.get(row)?;
    if all.kind != value_kind::ARRAY {
        return Err(bad("a part's imports are no array"));
    }
    let import = |import: std::result::Result<Ref, PackError>| {
        let import = match import? {
            Ref::Value(import) => values.get(import)?,
            _ => return Err(bad("an import that is not an `Import`")),
        };
        // (made just as Lean makes one: whoever builds the object goes by that type)
        let is_made_so = (import.kind, import.tag, import.len()) == (value_kind::CTOR, 0, 1);
        // (three bytes, and what fills the word)
        let [all, exported, meta, _, _, _, _, _] = import.scalars else {
            return Err(bad("an import without its flags"));
        };
        let module = import.field(0).ok().filter(|_| is_made_so);
        let Some(Ref::Name(module)) = module else {
            return Err(bad("an import without a module"));
        };
        Ok(f(module, [*all != 0, *exported != 0, *meta != 0])?)
    };
    all.fields().map(import).collect()
}

/// An error unless the module data `part` of `pack` is what an import takes it for: its imports ([`each_import`]), and its entries an array of pairs of an extension's name
/// and an array. (So a file is refused by whoever checks it, too.)
pub fn is_module_data(pack: &Pack, part: &PartInfo) -> Result<()> {
    each_import(pack, part.imports, |_, _| Ok(()))?;
    each_list(pack, part.entries, EntryList::of).map(drop)
}

/// A list of a part's entries: the rows of its extension's name and of its array, and how many entries that has.
#[derive(Clone, Copy)]
pub struct EntryList {
    pub name: u32,
    pub list: u32,
    pub len: usize,
}

impl EntryList {
    /// That of the value row `pair`, which is a pair of a name and an array, and nothing else: whoever builds the object makes one of the two.
    pub fn of(values: &Values<'_>, pair: u32) -> std::result::Result<EntryList, PackError> {
        use crate::format::{Ref, value_kind};
        let its = values.get(pair)?;
        let is_pair =
            (its.kind, its.tag, its.len()) == (value_kind::CTOR, 0, 2) && its.scalars.is_empty();
        let of = |i| its.field(i).ok().filter(|_| is_pair);
        if let (Some(name), Some(Ref::Value(list))) = (of(0).and_then(Ref::name), of(1)) {
            let all = values.get(list)?;
            if all.kind == value_kind::ARRAY {
                let len = all.len();
                return Ok(EntryList { name, list, len });
            }
        }
        Err(no_such_value(pair))
    }
}

fn no_such_value(id: u32) -> PackError {
    PackError::Shape {
        table: SectionKind::Value,
        id: id.into(),
    }
}

/// The lists of entries of a module's parts, each read once: its parts have most of them in common. One of these is for one pack.
#[derive(Default)]
pub struct EntryLists {
    module: u32,
    /// By the rows of their pairs.
    known: FxHashMap<u32, EntryList>,
}

impl EntryLists {
    /// Those of a part of the module `module` of `pack` whose `entries` is the value row `row`, each with the row of its pair.
    pub fn of_part(&mut self, pack: &Pack, module: u32, row: u32) -> Result<Vec<(u32, EntryList)>> {
        if self.module != module {
            self.known.clear();
            self.module = module;
        }
        each_list(pack, row, |values, pair| {
            if let Some(&its) = self.known.get(&pair) {
                return Ok((pair, its));
            }
            let its = EntryList::of(values, pair)?;
            self.known.insert(pair, its);
            Ok((pair, its))
        })
    }
}

/// What `f` makes of each of the lists of a part whose `entries` is the value row `row`, by the row of its pair ([`EntryList::of`]).
fn each_list<T>(
    pack: &Pack,
    row: u32,
    mut f: impl FnMut(&Values<'_>, u32) -> std::result::Result<T, PackError>,
) -> Result<Vec<T>> {
    use crate::format::{Ref, value_kind};
    let values = pack.values()?;
    let all = values.get(row)?;
    if all.kind != value_kind::ARRAY {
        return Err(no_such_value(row).into());
    }
    let each = |pair: std::result::Result<Ref, PackError>| match pair? {
        Ref::Value(pair) => f(&values, pair),
        _ => Err(no_such_value(row)),
    };
    Ok(all
        .fields()
        .map(each)
        .collect::<std::result::Result<_, _>>()?)
}

/// What the object of the tag `tag` is that no pack holds. (spec 017 FR51: what's read of a module's file is there once for all, and nobody may
/// change it, as a program does with a cell or a promise.)
pub(crate) fn no_data(tag: u8) -> String {
    let what = match tag {
        TAG_REF => "a mutable reference (`IO.Ref`)",
        TAG_PROMISE => "a promise (`IO.Promise`)",
        _ => return format!("an object of tag {tag}"),
    };
    format!(
        "{what}. One possible cause of this error is an entry of a persistent environment extension that has one in it."
    )
}

fn hints_scalar(h: &ReducibilityHints) -> u64 {
    match h {
        ReducibilityHints::Opaque => 0,
        ReducibilityHints::Abbrev => 1,
        ReducibilityHints::Regular(n) => 2 + *n as u64,
    }
}

fn name_array(v: &mut ValueTable, ns: &[NameId]) -> Result<Ref> {
    let refs: Vec<Ref> = ns.iter().map(|n| Ref::Name(n.0)).collect();
    Ok(Ref::Value(v.intern(value_kind::ARRAY, 0, &refs, &[])?))
}

/// A number of a constant (its parameters, its fields), stored as the boxed scalar it is; Lean
/// stores one of 2^63 or more otherwise, and a pack none (spec 017 FR71).
fn count(n: u64) -> Result<Ref> {
    Ref::scalar(n)
        .ok_or_else(|| Error::Unstorable(format!("a constant's number past 63 bits: {n}")))
}

/// Where a constant's row puts its lists of names, and its kind's own fields.
pub(crate) struct Counted<'t> {
    pub values: &'t mut ValueTable,
    pub lists: &'t mut ListTable,
}

/// A constant's row: its kind's own fields in one value row (`extra`).
pub(crate) fn const_row(
    enc: &mut Counted<'_>,
    ci: &ConstantInfo<NameId, ExprId>,
    level: u8,
    module: u32,
) -> Result<ConstRow> {
    use const_kind::*;
    let cv = ci.cval();
    let lp: Vec<u32> = cv.level_params.iter().map(|n| n.0).collect();
    let level_params = enc.lists.intern(&lp)?;
    let v = &mut *enc.values;
    let ctor = |v: &mut ValueTable, k: u8, refs: &[Ref]| v.intern(value_kind::CTOR, k, refs, &[]);
    let (kind, flags, value, extra) = match ci {
        ConstantInfo::Axiom(AxiomVal { is_unsafe, .. }) => (AXIOM, *is_unsafe as u8, NONE, NONE),
        ConstantInfo::Defn(DefinitionVal {
            value,
            hints,
            safety,
            all,
            ..
        }) => {
            let all = name_array(v, all)?;
            let x = ctor(v, DEFN, &[all, Ref::Scalar(hints_scalar(hints))])?;
            (DEFN, *safety as u8, value.0, x)
        }
        ConstantInfo::Thm(TheoremVal { value, all, .. }) => {
            let all = name_array(v, all)?;
            (THM, 0, value.0, ctor(v, THM, &[all])?)
        }
        ConstantInfo::Opaque(OpaqueVal {
            value,
            is_unsafe,
            all,
            ..
        }) => {
            let all = name_array(v, all)?;
            (OPAQUE, *is_unsafe as u8, value.0, ctor(v, OPAQUE, &[all])?)
        }
        ConstantInfo::Quot(QuotVal { kind, .. }) => (QUOT, *kind as u8, NONE, NONE),
        ConstantInfo::Induct(InductiveVal {
            num_params,
            num_indices,
            all,
            ctors,
            num_nested,
            is_rec,
            is_unsafe,
            is_reflexive,
            ..
        }) => {
            let (all, ctors) = (name_array(v, all)?, name_array(v, ctors)?);
            let x = ctor(
                v,
                INDUCT,
                &[
                    all,
                    ctors,
                    count(*num_params)?,
                    count(*num_indices)?,
                    count(*num_nested)?,
                ],
            )?;
            let fl = (*is_rec as u8) | (*is_unsafe as u8) << 1 | (*is_reflexive as u8) << 2;
            (INDUCT, fl, NONE, x)
        }
        ConstantInfo::Ctor(ConstructorVal {
            induct,
            cidx,
            num_params,
            num_fields,
            is_unsafe,
            ..
        }) => {
            let x = ctor(
                v,
                CTOR,
                &[
                    Ref::Name(induct.0),
                    count(*cidx)?,
                    count(*num_params)?,
                    count(*num_fields)?,
                ],
            )?;
            (CTOR, *is_unsafe as u8, NONE, x)
        }
        ConstantInfo::Rec(RecursorVal {
            all,
            num_params,
            num_indices,
            num_motives,
            num_minors,
            rules,
            k,
            is_unsafe,
            ..
        }) => {
            let all = name_array(v, all)?;
            let rules: Vec<Ref> = rules
                .iter()
                .map(|r| {
                    let refs = [Ref::Name(r.ctor.0), count(r.nfields)?, Ref::Expr(r.rhs.0)];
                    Ok(Ref::Value(ctor(v, 0, &refs)?))
                })
                .collect::<Result<_>>()?;
            let rules = Ref::Value(v.intern(value_kind::ARRAY, 0, &rules, &[])?);
            let x = ctor(
                v,
                REC,
                &[
                    all,
                    rules,
                    count(*num_params)?,
                    count(*num_indices)?,
                    count(*num_motives)?,
                    count(*num_minors)?,
                ],
            )?;
            (REC, (*k as u8) | (*is_unsafe as u8) << 1, NONE, x)
        }
    };
    Ok(ConstRow {
        name: cv.name.0,
        kind,
        flags,
        level,
        level_params,
        ty: cv.ty.0,
        value,
        extra,
        module,
    })
}

/// A module's official files as one graph: those with its data, and those with its code.
struct Files<'a>([Option<slean_olean::writer::ImageGraph<'a>>; 2]);

impl ObjGraph for Files<'_> {
    type Id = (bool, Ptr);
    fn node(&self, (is_code, p): (bool, Ptr)) -> slean_olean::error::Result<Node<'_, (bool, Ptr)>> {
        let graph = self.0[usize::from(is_code)]
            .as_ref()
            .expect("whose object this is");
        Ok(graph.node(p)?.named(|p| (is_code, p)))
    }
}

/// The file of `module`: its data's official files (`img`), its code's (`ir`), where it has them, and what's beside these.
pub fn module_pack(
    module: &Name,
    img: &Image,
    ir: Option<&Image>,
    extra: Vec<Section>,
) -> Result<Vec<u8>> {
    file_of(Profile::Module, module, Some(img), ir, &extra)
}

fn file_of(
    profile: Profile,
    module: &Name,
    img: Option<&Image>,
    ir: Option<&Image>,
    extra: &[Section],
) -> Result<Vec<u8>> {
    let graph = Files([img, ir].map(|img| img.map(|img| slean_olean::writer::ImageGraph { img })));
    let of = |level: u8| {
        let is_code = level >= Level::Ir as u8;
        let (img, place) = match is_code {
            true => (ir?, level - Level::Ir as u8),
            false => (img?, level),
        };
        let part = img.parts().get(usize::from(place))?;
        let h = part.header();
        Some(Official {
            level,
            version: h.version,
            flags: h.flags,
            // (the others lie behind it)
            base_addr: if place == 0 { h.base_addr } else { 0 },
            lean_version: h.lean_version.clone(),
            githash: h.githash.clone(),
            root: match part.root() {
                p if p.is_scalar() => Child::Scalar(p.0),
                p => Child::Obj((is_code, p)),
            },
        })
    };
    file_of_objects(profile, module, &graph, of, extra).map_err(|(_, e)| e)
}

/// The file of `module`, whose official files are what `of` says of each level, their objects in `graph`; and what's beside these. An error with the level of
/// the official file that it's in.
pub fn file_of_objects<G: ObjGraph>(
    profile: Profile,
    module: &Name,
    graph: &G,
    of: impl FnMut(u8) -> Option<Official<G::Id>>,
    extra: &[Section],
) -> std::result::Result<Vec<u8>, (u8, Error)> {
    use crate::form::write::{Beside, Kind};
    let store = Store::new();
    let mut own = Own::new(graph, module, store.builder());
    own.add_all(of)?;
    let writer = *slean_base::made::number();
    own.file(Beside::of(extra), Kind { profile, writer })
        .map_err(|e| (0, e))
}

/// The pack of the module `module` with nothing in it but `extra`: the smallest there is, for the tests of whoever has to do with packs.
pub fn empty_module(module: &Name, extra: Vec<Section>) -> Vec<u8> {
    /// Its data (Lean v4.37: imports, names, constants, extra names, entries, the trees of both lists of names, then whether it's a `module`).
    struct Empty;
    impl ObjGraph for Empty {
        type Id = usize;
        fn node(&self, id: usize) -> slean_olean::error::Result<Node<'_, usize>> {
            Ok(match id {
                0 => Node::Ctor {
                    tag: 0,
                    fields: [vec![Child::Obj(1); 5], vec![Child::Obj(2); 2]].concat(),
                    scalars: &[0; 8],
                },
                // (`some` tree of no names: the node of the anonymous one)
                2 => Node::Ctor {
                    tag: 1,
                    fields: vec![Child::Obj(3)],
                    scalars: &[],
                },
                3 => Node::Ctor {
                    tag: 1,
                    fields: vec![Child::Scalar(1), Child::Obj(1)],
                    scalars: &[],
                },
                _ => Node::Array(vec![]),
            })
        }
    }
    let (lean, githash) = (
        slean_base::lean_release::VERSION,
        slean_base::lean_release::GITHASH,
    );
    let flags = slean_olean::header::FLAG_GMP;
    let part =
        Compactor::new(0x1000_0000).write_part(&Empty, Child::Obj(0), lean, githash, flags, 4);
    let part = part
        .and_then(|b| slean_olean::image::Part::from_vec("a module with nothing in it".into(), b));
    let image = part.and_then(|part| Image::from_parts(vec![part]));
    module_pack(
        module,
        &image.expect("a module with nothing in it"),
        None,
        extra,
    )
    .expect("its pack")
}

/// spec 017 FR46: the pack of the IR parts `ir` of `module`, both or the first, which `leanir` writes after the
/// module's own pack.
pub fn code_pack(module: &Name, ir: &Image) -> Result<Vec<u8>> {
    file_of(Profile::Code, module, None, Some(ir), &[])
}

// ----- Back to the files -----

/// A pack's term rows as slean-olean's encoder reads them.
impl TermRows for TermTables<'_> {
    fn read_str(&self, s: StrId) -> slean_olean::Result<&str> {
        self.str(s.0).map_err(unreadable)
    }
    fn read_str_hash(&self, s: StrId) -> slean_olean::Result<u64> {
        self.str_hash(s.0).map_err(unreadable)
    }
    fn read_name(&self, n: NameId) -> slean_olean::Result<NameView> {
        self.name(n.0).map_err(unreadable)
    }
    fn read_name_hash(&self, n: NameId) -> slean_olean::Result<u64> {
        self.name_hash(n.0).map_err(unreadable)
    }
    fn read_level(&self, l: LevelId) -> slean_olean::Result<LevelView> {
        self.level(l.0).map_err(unreadable)
    }
    fn read_levels(&self, ls: LevelsId) -> slean_olean::Result<Vec<LevelId>> {
        self.levels(ls.0).map_err(unreadable)
    }
    fn read_nat(&self, n: NatId) -> slean_olean::Result<Vec<u64>> {
        Ok(self.nat(n.0).map_err(unreadable)?.limbs().to_vec())
    }
    fn read_mdata(&self, m: MDataId) -> slean_olean::Result<KVMap> {
        self.mdata(m.0).map_err(unreadable)
    }
    fn read_syntax(&self, s: SyntaxId) -> slean_olean::Result<SyntaxNode> {
        self.syntax(s.0).map_err(unreadable)
    }
    fn read_expr(&self, e: ExprId) -> slean_olean::Result<ExprView> {
        self.expr(e.0).map_err(unreadable)
    }
}

/// A row that can't be read, as slean-olean says it.
fn unreadable(e: PackError) -> slean_olean::error::Error {
    slean_olean::error::Error::Corrupt(e.to_string())
}

/// A chain of a module's official files while it's written: each object straight where Lean's compactor comes to it, after all that it holds, whose first field comes first. What was written once
/// is found by its row's number.
struct Back<'a> {
    enc: Encoder<'a, TermTables<'a>, ()>,
    values: crate::raw::Values<'a>,
    /// The word of each value that's written, 0 of the others.
    words: ByNumber<u64>,
}

/// A value while all that it holds is written: from which one on its references are among those of all open ones, and the words of those that are done.
struct Open<'a> {
    row: crate::raw::ValueView<'a>,
    refs: usize,
    words: usize,
}

impl Back<'_> {
    /// The word of the array that the value `v` is, or of an empty one where there's none.
    fn array(&mut self, v: u32) -> Result<u64> {
        match v {
            NONE => Ok(self.enc.array(&[])?),
            v => self.value(v),
        }
    }

    /// The word of the value `v`. (Not by recursion: it's as deep as it likes. A value refers to earlier rows alone, so this ends.)
    fn value(&mut self, v: u32) -> Result<u64> {
        if let Some(word) = self.word(v) {
            return Ok(word);
        }
        let (mut open, mut refs, mut words) = (Vec::<Open<'_>>::new(), Vec::new(), Vec::new());
        let mut next = v;
        loop {
            let row = self.values.get(next)?;
            open.push(Open {
                row,
                refs: refs.len(),
                words: words.len(),
            });
            for r in row.fields() {
                refs.push(r?);
            }
            next = loop {
                let at = open.last().expect("the first one's word is given back");
                let Some(r) = refs.get(at.refs + words.len() - at.words) else {
                    let word = self.put(&at.row, &words[at.words..])?;
                    *self.words.entry(at.row.id) = word;
                    refs.truncate(at.refs);
                    words.truncate(at.words);
                    words.push(word);
                    open.pop();
                    if open.is_empty() {
                        return Ok(word);
                    }
                    continue;
                };
                words.push(match *r {
                    Ref::Scalar(x) => x << 1 | 1,
                    Ref::Value(v) | Ref::Nat(v) => match self.word(v) {
                        Some(word) => word,
                        None => break v,
                    },
                    Ref::Name(n) => self.enc.name(NameId(n))?,
                    Ref::Expr(e) => self.enc.expr(ExprId(e))?.0,
                    Ref::Level(l) => self.enc.level(LevelId(l))?.0,
                    Ref::Str(s) => self.enc.str_id(StrId(s))?,
                });
            };
        }
    }

    fn word(&self, v: u32) -> Option<u64> {
        self.words.get(v).copied().filter(|word| *word != 0)
    }

    /// The object of the value `row`, `words` being those of what it holds.
    fn put(&mut self, row: &crate::raw::ValueView<'_>, words: &[u64]) -> Result<u64> {
        let (tag, scalars) = (row.tag, row.scalars);
        let digits: Vec<u64>;
        let says = match row.kind {
            value_kind::CTOR => Says::Ctor { tag, scalars },
            value_kind::ARRAY => Says::Array,
            value_kind::SARRAY => Says::Numbers(tag, scalars),
            value_kind::NAT => {
                let digit = |b: &[u8]| {
                    let mut whole = [0; 8];
                    whole[..b.len()].copy_from_slice(b);
                    u64::from_le_bytes(whole)
                };
                digits = scalars.chunks(8).map(digit).collect();
                Says::Big(tag != 0, &digits)
            }
            // (it holds its value and nothing else: `Values::get`)
            value_kind::THUNK if tag == TAG_TASK => Says::Task,
            value_kind::THUNK => Says::Thunk,
            kind => {
                let what = format!("value row {} of kind {kind}", row.id);
                return Err(slean_olean::error::Error::Corrupt(what).into());
            }
        };
        Ok(self.enc.to.add(says, words)?)
    }

    /// The `ModuleData` of the part `p`.
    fn part_object(
        &mut self,
        p: &PartInfo,
        consts: &crate::raw::Consts<'_>,
        lists: &crate::raw::Lists<'_>,
    ) -> Result<u64> {
        let imports = self.array(p.imports)?;
        let rows = p.consts.0..p.consts.1;
        let (mut names, mut named) = (Vec::with_capacity(rows.len()), Vec::new());
        for id in rows.clone() {
            let name = NameId(consts.get(id)?.name);
            named.push(name);
            names.push(self.enc.name(name)?);
        }
        let names = self.enc.array(&names)?;
        let mut all = Vec::with_capacity(rows.len());
        for id in rows {
            let c = const_info(&consts.get(id)?, lists, &self.values)?;
            all.push(self.enc.constant(&c)?);
        }
        let of_constants = named.into_iter().zip(all.iter().copied()).collect();
        let all = self.enc.array(&all)?;
        let (mut extra, mut of_extra) = (Vec::new(), Vec::new());
        for n in lists.get(p.extra)? {
            extra.push(self.enc.name(NameId(n))?);
            of_extra.push((NameId(n), UNIT));
        }
        let extra = self.enc.array(&extra)?;
        let entries = self.array(p.entries)?;
        let mut fields = vec![imports, names, all, extra, entries];
        if p.version == 4 {
            // Format 4 (v4.37) adds `constTrie?` and `extraConstTrie?`, which Lean's import takes to be there (`data.constTrie?.get!`).
            for named in [of_constants, of_extra] {
                let tree = self.tree(named)?;
                fields.push(self.enc.ctor(1, &[tree], &[])?);
            }
        }
        Ok(self.enc.ctor(0, &fields, &[p.is_module as u8])?)
    }

    /// The prefix tree that `writeModule` stores beside the names `named` of a module, each with the word of what it leads to (`ConstTrie.ofArrays`).
    fn tree(&mut self, named: Vec<(NameId, u64)>) -> Result<u64> {
        let mut names = ByRows {
            t: self.enc.t,
            places: FxHashMap::default(),
            nodes: Vec::new(),
        };
        let mut next = tree_of(&mut names, NameId::ANONYMOUS, named)?;
        // Each node behind its name and all below it, as Lean's compactor comes to them: those that are begun, with their names' words and those of what's
        // below them so far. (Not by recursion: a name is as deep as it likes.)
        let mut open: Vec<(&TreeNode, u64, Vec<u64>)> = Vec::new();
        loop {
            let node = &names.nodes[next];
            open.push((node, self.enc.name(node.name)?, Vec::new()));
            next = loop {
                let (node, name, below) = open.last().expect("the first one's word is given back");
                if let Some(next) = node.below.get(below.len()) {
                    break *next;
                }
                let word = match node.val {
                    Some(val) if below.is_empty() => self.enc.ctor(0, &[*name, val], &[])?,
                    Some(val) => {
                        let below = self.enc.array(below)?;
                        self.enc.ctor(2, &[*name, val, below], &[])?
                    }
                    None => {
                        let below = self.enc.array(below)?;
                        self.enc.ctor(1, &[*name, below], &[])?
                    }
                };
                open.pop();
                match open.last_mut() {
                    Some((_, _, below)) => below.push(word),
                    None => return Ok(word),
                }
            };
        }
    }
}

/// The word of `()`.
const UNIT: u64 = 1;

/// A node of such a tree, those below it by their places among all.
struct TreeNode {
    name: NameId,
    val: Option<u64>,
    below: Vec<usize>,
}

/// The names of a pack for such a tree: each by its row, as a pack has a name once.
struct ByRows<'b, 'a> {
    t: &'b TermTables<'a>,
    places: FxHashMap<u32, u32>,
    nodes: Vec<TreeNode>,
}

impl Trees for ByRows<'_, '_> {
    type Name = NameId;
    /// A word.
    type Val = u64;
    type Tree = usize;
    type Error = Error;

    fn above(&self, name: &NameId) -> Result<Option<NameId>> {
        Ok(self.t.last_part(name.0)?.map(|(prefix, _)| NameId(prefix)))
    }

    fn hash(&self, name: &NameId, above: u64) -> Result<u64> {
        let part = self.t.last_part(name.0)?;
        Ok(part.map_or(names::ANONYMOUS_HASH, |(_, part)| names::hash(above, part)))
    }

    fn place(&mut self, name: &NameId) -> &mut u32 {
        self.places.entry(name.0).or_default()
    }

    fn make(&mut self, name: &NameId, val: Option<u64>, below: &[usize]) -> Result<usize> {
        self.nodes.push(TreeNode {
            name: *name,
            val,
            below: below.to_vec(),
        });
        Ok(self.nodes.len() - 1)
    }

    fn are_apart(&self, names: &[&NameId]) -> Result<()> {
        Ok(self.t.are_apart(names.iter().map(|n| n.0))?)
    }
}

/// The `ConstantInfo` of a constant row, its kind's fields read back from its `extra` row.
pub fn const_info(
    row: &ConstRow,
    lists: &crate::raw::Lists<'_>,
    values: &crate::raw::Values<'_>,
) -> Result<ConstantInfo<NameId, ExprId>> {
    use const_kind::*;
    let bad = |m: &str| Error::Pack(PackError::Header(format!("constant row: {m}")));
    let cv = ConstantVal {
        name: NameId(row.name),
        level_params: lists.get(row.level_params)?.map(NameId).collect(),
        ty: ExprId(row.ty),
    };
    let extra = || -> Result<Vec<Ref>> {
        if row.extra == NONE {
            return Err(bad("no extra row"));
        }
        Ok(values
            .get(row.extra)?
            .fields()
            .collect::<std::result::Result<Vec<_>, _>>()?)
    };
    let names = |r: Ref| -> Result<Vec<NameId>> {
        let Ref::Value(v) = r else {
            return Err(bad("a name array"));
        };
        values
            .get(v)?
            .fields()
            .map(|f| match f? {
                Ref::Name(n) => Ok(NameId(n)),
                _ => Err(bad("a name")),
            })
            .collect()
    };
    let scalar = |r: Ref| match r {
        Ref::Scalar(v) => Ok(v),
        _ => Err(bad("a scalar")),
    };
    let value = || {
        if row.value == NONE {
            Err(bad("no value"))
        } else {
            Ok(ExprId(row.value))
        }
    };
    Ok(match row.kind {
        AXIOM => ConstantInfo::Axiom(AxiomVal {
            cval: cv,
            is_unsafe: row.flags != 0,
        }),
        DEFN => {
            let x = extra()?;
            let [all, h] = x.as_slice() else {
                return Err(bad("a definition's fields"));
            };
            let hints = match scalar(*h)? {
                0 => ReducibilityHints::Opaque,
                1 => ReducibilityHints::Abbrev,
                n => ReducibilityHints::Regular(
                    u32::try_from(n - 2).map_err(|_| bad("a definition height"))?,
                ),
            };
            ConstantInfo::Defn(DefinitionVal {
                cval: cv,
                value: value()?,
                hints,
                safety: DefinitionSafety::from_u8(row.flags)
                    .ok_or_else(|| bad("a definition's safety"))?,
                all: names(*all)?,
            })
        }
        THM => {
            let x = extra()?;
            let [all] = x.as_slice() else {
                return Err(bad("a theorem's fields"));
            };
            ConstantInfo::Thm(TheoremVal {
                cval: cv,
                value: value()?,
                all: names(*all)?,
            })
        }
        OPAQUE => {
            let x = extra()?;
            let [all] = x.as_slice() else {
                return Err(bad("an opaque's fields"));
            };
            ConstantInfo::Opaque(OpaqueVal {
                cval: cv,
                value: value()?,
                is_unsafe: row.flags != 0,
                all: names(*all)?,
            })
        }
        QUOT => ConstantInfo::Quot(QuotVal {
            cval: cv,
            kind: QuotKind::from_u8(row.flags).ok_or_else(|| bad("a quotient constant's kind"))?,
        }),
        INDUCT => {
            let x = extra()?;
            let [all, ctors, np, ni, nn] = x.as_slice() else {
                return Err(bad("an inductive's fields"));
            };
            ConstantInfo::Induct(InductiveVal {
                cval: cv,
                num_params: scalar(*np)?,
                num_indices: scalar(*ni)?,
                all: names(*all)?,
                ctors: names(*ctors)?,
                num_nested: scalar(*nn)?,
                is_rec: row.flags & 1 != 0,
                is_unsafe: row.flags & 2 != 0,
                is_reflexive: row.flags & 4 != 0,
            })
        }
        CTOR => {
            let x = extra()?;
            let [Ref::Name(induct), cidx, np, nf] = x.as_slice() else {
                return Err(bad("a constructor's fields"));
            };
            ConstantInfo::Ctor(ConstructorVal {
                cval: cv,
                induct: NameId(*induct),
                cidx: scalar(*cidx)?,
                num_params: scalar(*np)?,
                num_fields: scalar(*nf)?,
                is_unsafe: row.flags != 0,
            })
        }
        REC => {
            let x = extra()?;
            let [all, Ref::Value(rules), np, ni, nmo, nmi] = x.as_slice() else {
                return Err(bad("a recursor's fields"));
            };
            let mut rs = Vec::new();
            for r in values.get(*rules)?.fields() {
                let Ref::Value(rv) = r? else {
                    return Err(bad("a recursor rule"));
                };
                let f = values
                    .get(rv)?
                    .fields()
                    .collect::<std::result::Result<Vec<_>, _>>()?;
                let [Ref::Name(c), n, Ref::Expr(rhs)] = f.as_slice() else {
                    return Err(bad("a recursor rule's fields"));
                };
                rs.push(RecursorRule {
                    ctor: NameId(*c),
                    nfields: scalar(*n)?,
                    rhs: ExprId(*rhs),
                });
            }
            ConstantInfo::Rec(RecursorVal {
                cval: cv,
                all: names(*all)?,
                num_params: scalar(*np)?,
                num_indices: scalar(*ni)?,
                num_motives: scalar(*nmo)?,
                num_minors: scalar(*nmi)?,
                rules: rs,
                k: row.flags & 1 != 0,
                is_unsafe: row.flags & 2 != 0,
            })
        }
        k => return Err(bad(&format!("kind {k}"))),
    })
}

/// The part files of every module of `pack`, in order (each module's data parts, then its IR
/// parts), as Lean writes them.
pub fn module_files(pack: &Pack) -> Result<Vec<(PartInfo, Vec<u8>)>> {
    let mut out = Vec::new();
    files_of(pack, &|_| true, &mut |p, b| {
        out.push((p.clone(), b));
        Ok(())
    })?;
    Ok(out)
}

/// [`module_files`] of one module of `pack` (its module row): what its own module pack gives back.
pub fn module_files_of(pack: &Pack, module: u32) -> Result<Vec<(PartInfo, Vec<u8>)>> {
    let mut out = Vec::new();
    files_of(pack, &|p| p.module == module, &mut |p, b| {
        out.push((p.clone(), b));
        Ok(())
    })?;
    Ok(out)
}

/// The part file of level `level` of one module of `pack` (its module row), as [`module_files_of`] gives it, if it has that part.
/// Those after it aren't made: no byte of it depends on them, as on the ones before it.
fn module_file_of(pack: &Pack, module: u32, level: u8) -> Result<Option<Vec<u8>>> {
    let chain = if level < Level::Ir as u8 {
        Level::Exported
    } else {
        Level::Ir
    };
    let up_to_it = chain as u8..=level;
    let mut file = None;
    let select = |p: &PartInfo| p.module == module && up_to_it.contains(&p.level);
    files_of(pack, &select, &mut |p, b| {
        file = (p.level == level).then_some(b);
        Ok(())
    })?;
    Ok(file)
}

/// spec 035 FR16: [`module_files`], each file given to `f` once written, in the same order, so
/// that a caller writing them out holds one at a time (an install of Mathlib's object held all of them:
/// 25 GB). An error of `f` stops it.
pub fn for_each_module_file(
    pack: &Pack,
    mut f: impl FnMut(&PartInfo, Vec<u8>) -> Result<()>,
) -> Result<()> {
    files_of(pack, &|_| true, &mut f)
}

fn files_of(
    pack: &Pack,
    select: &dyn Fn(&PartInfo) -> bool,
    give: &mut dyn FnMut(&PartInfo, Vec<u8>) -> Result<()>,
) -> Result<()> {
    // (the rows themselves, and no copy of them all: a package's pack has those of all its modules)
    let tt = TermTables::of(pack)?;
    let parts: Vec<PartInfo> = part_infos(pack)?
        .into_iter()
        .filter(|p| select(p))
        .collect();
    let consts = pack.consts()?;
    let lists = pack.lists()?;
    // Each module's data parts are one chain of files and its IR parts another; a package pack
    // holds its modules' parts in order, so a part at the first level of its kind starts a chain.
    let mut chains: Vec<Vec<&PartInfo>> = Vec::new();
    for p in &parts {
        if chains.is_empty() || p.level == Level::Exported as u8 || p.level == Level::Ir as u8 {
            chains.push(Vec::new());
        }
        chains.last_mut().expect("a chain").push(p);
    }
    // spec 035 FR13: each chain's objects encoded by an encoder of its own, dropped once its files
    // are written (one encoder of every part's objects held a Mathlib object's: 19 GB).
    for chain in chains {
        let mut to = Compactor::new(chain[0].base_addr);
        // A pack's terms are hash-consed: equal bignums are one, as the files' objects are once
        // every bignum equal by value is shared (Lean writes each heap bignum once per identity).
        to.share_mpz = true;
        let mut files = Back {
            enc: Encoder::new(&tt, to),
            values: pack.values()?,
            words: ByNumber::default(),
        };
        for p in chain {
            let part = files.enc.to.open_part(p.version)?;
            let root = files.part_object(p, &consts, &lists)?;
            let to = &mut files.enc.to;
            give(
                p,
                to.close_part(part, root, &p.lean_version, &p.githash, p.flags),
            )?;
        }
    }
    Ok(())
}

/// Every module of `pack`, in row order.
pub fn module_names(pack: &Pack) -> Result<Vec<Name>> {
    let modules = pack.modules()?;
    let tt = TermTables::of(pack)?;
    let name = |row| Ok(tt.kept_name(modules.get(row)?.name)?);
    (0..modules.len()).map(name).collect()
}

/// A module pack's module and its content id (the pack's, first 16 bytes).
pub fn module_identity(pack: &Pack) -> Result<(Name, [u8; 16])> {
    let m = pack.modules()?.get(0)?;
    let name = TermTables::of(pack)?.kept_name(m.name)?;
    let mut id = [0u8; 16];
    id.copy_from_slice(&pack.content_id[..16]);
    Ok((name, id))
}

/// spec 017 FR50: what stands for each of a module's part files in Lake's traces, as its own pack says it ([`crate::form::layout::PartSumRow`]; a package's
/// pack has none). It's another number where the module says something else there, or in one of those that everybody sees who sees this one.
pub fn part_hashes(pack: &Pack) -> Option<Vec<(Part, u64)>> {
    let sums = pack.form().part_sums();
    let part = |(level, sum)| Some((Part::of_level(u8::try_from(level).ok()?)?, sum));
    let sums: Vec<_> = sums.into_iter().map(part).collect::<Option<_>>()?;
    (!sums.is_empty()).then_some(sums)
}

/// Whether the file at `path`, a module's `.ir` or `.ir.sig`, is a pack of its code ([`code_pack`]).
pub fn holds_code(path: &std::path::Path) -> bool {
    let mut head = [0u8; 16];
    std::fs::File::open(path)
        .and_then(|mut f| std::io::Read::read_exact(&mut f, &mut head))
        .is_ok_and(|()| crate::raw::is_code(&head))
}

/// spec 017 FR57: the bytes of the module part file at `path` (`X.olean`, `.olean.server`,
/// `.olean.private`, `.ir.sig` or `.ir`; `X.slean` names its pack's `.olean`) as Lean writes them,
/// when a pack holds it and the file system does not ([`part_at`]). Or the file at `path` is a pack itself, of a
/// module's code ([`code_pack`]). What a program compiled against slean's
/// runtime reads with `readModuleDataParts` from a pack-only build (slean's own processes build a
/// pack's objects from its rows instead); the bytes are made in memory, nothing is written.
pub fn held_part_file(path: &std::path::Path) -> Option<Vec<u8>> {
    held_part(path).map(|(bytes, _)| bytes)
}

/// [`held_part_file`], with the pack that holds it.
pub fn held_part(path: &std::path::Path) -> Option<(Vec<u8>, crate::raw::Key)> {
    if holds_code(path) {
        let code = crate::install::open(path).ok()?;
        return Some((module_files_of(&code, 0).ok()?.pop()?.1, code.key()));
    }
    let Some((held, pack, level)) = part_at(path) else {
        slean_base::logln!("held-parts", "{}: no pack holds it", path.display());
        return None;
    };
    let row = held.row();
    let found = match module_file_of(&pack, row, level) {
        Ok(f) => f,
        Err(e) => {
            slean_base::logln!(
                "held-parts",
                "{}: its pack's module row {row} gives no files: {e}",
                path.display()
            );
            return None;
        }
    };
    match &found {
        Some(b) => slean_base::logln!(
            "held-parts",
            "{}: from module row {row} of a pack ({} bytes)",
            path.display(),
            b.len()
        ),
        None => slean_base::logln!(
            "held-parts",
            "{}: its pack's module row {row} has no part of level {level}",
            path.display()
        ),
    }
    found.map(|bytes| (bytes, pack.key()))
}

/// The path of a module without an ending, and the level in a pack of the part file that `s` names (a module pack
/// `X.slean` stands for level 0).
fn part_stem(s: &str) -> Option<(&str, u8)> {
    let (stem, part) = Part::split(s)?;
    let level = match part {
        Part::Slean => 0,
        part => part.level()?,
    };
    Some((stem, level))
}

/// spec 017 FR45: the pack's file, when a pack holds the module part file at `path` and the file
/// system does not: what `pathExists`, a file's metadata and its real path answer for it. As the
/// packs are now, found as [`held_part_file`] finds them: a program that builds a package and looks
/// again sees the build, whatever its own import saw.
pub fn held_part_pack(path: &std::path::Path) -> Option<std::path::PathBuf> {
    let (held, pack, level) = part_file_at(path)?;
    let has = match &held {
        Held::Own(_) => part_infos(&pack).ok()?.iter().any(|p| p.level == level),
        Held::Package(_, row) => package_files(&pack)?.parts.contains(&(*row, level)),
    };
    has.then(|| held.path().to_path_buf())
}

/// The files that the package pack `pack` stands for, by the pack: a program may ask of each of a
/// package's 9,000 modules.
fn package_files(pack: &Pack) -> Option<std::sync::Arc<PackageFiles>> {
    type Known = Option<FxHashMap<crate::raw::Key, std::sync::Arc<PackageFiles>>>;
    static KNOWN: slean_base::sync::Mutex<Known> = slean_base::sync::Mutex::new(None);
    let known = || KNOWN.lock().unwrap_or_else(|e| e.into_inner());
    if let Some(files) = known().as_ref().and_then(|k| k.get(&pack.key())) {
        return Some(files.clone());
    }
    let infos = part_infos(pack).ok()?;
    let files = std::sync::Arc::new(PackageFiles {
        parts: infos.iter().map(|p| (p.module, p.level)).collect(),
        directories: slean_base::sync::OnceLock::new(),
    });
    known()
        .get_or_insert_with(FxHashMap::default)
        .insert(pack.key(), files.clone());
    Some(files)
}

/// The files that a package pack stands for ([`package_files`]).
struct PackageFiles {
    /// The parts that its modules have, each its module's row and its level.
    parts: slean_base::hash::table::FxHashSet<(u32, u8)>,
    /// What each directory has that they would lie in ([`directories_of`]).
    directories: slean_base::sync::OnceLock<Option<Directories>>,
}

/// The names of the files and of the directories in each directory, by its path from the one that the pack is in, `/`
/// between its parts.
type Directories = FxHashMap<String, std::collections::BTreeMap<String, bool>>;

/// The directories that the modules of `pack`, Lean's own library at `file`, would lie in if they were files, as stock Lean's
/// release has them: each module's parts and its `.ilean`, and the directory that the modules below a name are in.
fn directories_of(
    pack: &Pack,
    file: &std::path::Path,
    parts: &slean_base::hash::table::FxHashSet<(u32, u8)>,
) -> Option<Directories> {
    let mut all = Directories::default();
    let mut put = |path: &str| {
        // (each directory in the one above it, up to the first that is there)
        let mut path = path;
        let mut is_directory = false;
        loop {
            let (dir, name) = path.rsplit_once('/').unwrap_or(("", path));
            let new = !all.contains_key(dir);
            all.entry(dir.to_owned())
                .or_default()
                .insert(name.to_owned(), is_directory);
            if !new || dir.is_empty() {
                return;
            }
            path = dir;
            is_directory = true;
        }
    };
    for (row, module) in (0..).zip(module_names(pack).ok()?) {
        let stem = slean_base::modname::stem(&module);
        let levels = (0..).zip(Part::LEVELS);
        for (_, part) in levels.filter(|(level, _)| parts.contains(&(row, *level))) {
            put(&part.name(&stem));
        }
    }
    let dir = file.parent()?;
    for ilean in crate::ilean::held_in(file) {
        let below = ilean.strip_prefix(dir).ok()?;
        let names: Option<Vec<&str>> = below.iter().map(|name| name.to_str()).collect();
        put(&names?.join("/"));
    }
    Some(all)
}

/// spec 017 FR45: what's at a path in the directory of Lean's own library, whose modules are in one pack: there as
/// stock Lean's release has it, though it's no file and no directory.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InLibrary {
    /// One of a module's files.
    File,
    /// A directory, with the names of what's in it and whether each is a directory.
    Directory(Vec<(String, bool)>),
}

/// spec 017 FR45: what Lean's own library has at `path`, and the pack that it's in. That's asked for `lib/lean`, which a
/// toolchain is made with, and for no package's directory: what's built there is deleted by whoever lists it, too.
pub fn in_library(path: &std::path::Path) -> Option<(std::path::PathBuf, InLibrary)> {
    // (that's all that most paths cost that are asked for)
    if !path.iter().any(|name| name == "lean") {
        return None;
    }
    let mut above = path.ancestors().filter(|dir| dir.ends_with("lib/lean"));
    let (dir, here) = above.find_map(|dir| {
        let first = crate::held::packages(&crate::held::Observed, dir)
            .next()?
            .ok()?;
        first.is_lean_s_own().then_some((dir, first))
    })?;
    let below: Option<Vec<&str>> = path
        .strip_prefix(dir)
        .ok()?
        .iter()
        .map(|name| name.to_str())
        .collect();
    let below = below?.join("/");
    let files = package_files(&here.pack)?;
    let directories = files
        .directories
        .get_or_init(|| directories_of(&here.pack, &here.path, &files.parts));
    let directories = directories.as_ref()?;
    let is = match directories.get(&below) {
        Some(names) => {
            InLibrary::Directory(names.iter().map(|(name, is)| (name.clone(), *is)).collect())
        }
        None => {
            let (dir, name) = below.rsplit_once('/').unwrap_or(("", &below));
            directories
                .get(dir)?
                .contains_key(name)
                .then_some(InLibrary::File)?
        }
    };
    Some((here.path, is))
}

/// spec 017 FR45: what the `.hash` file beside the module part file at `path` holds in stock Lake's
/// build of the module, and the pack's file: the hash of a module Lake built, whose pack
/// has its trace. None for a module `lean -o M.slean` wrote by itself and for Lean's own library:
/// stock Lean writes no `.hash`, nor does its release have one.
pub fn held_hash_file(path: &std::path::Path) -> Option<(std::path::PathBuf, u64)> {
    let (held, pack, level) = part_file_at(path)?;
    let file = held.path();
    let hashes = part_hashes(&pack)?;
    let lakes = crate::lake_traces::read_pack(file)
        .is_some_and(|records| records.keys().any(|k| k.ends_with(".trace")))
        || Part::Trace.beside(file).exists();
    if !lakes {
        return None;
    }
    if !hashes.iter().any(|(part, _)| part.level() == Some(level)) {
        return None;
    }
    // (made of the pack for whoever asks: nobody of slean's does)
    let (bytes, _) = held_part(path)?;
    Some((file.to_path_buf(), crate::records::lake_hash(&bytes)))
}

/// The pack that the module is in whose part file `path` would be, and the part's level ([`crate::held`], nothing
/// decoded).
fn part_at(path: &std::path::Path) -> Option<(Held, std::sync::Arc<Pack>, u8)> {
    let (stem, level) = part_stem(path.to_str()?)?;
    let held = crate::held::module_at(stem.as_ref())?;
    let pack = crate::install::open(held.path()).ok()?;
    Some((held, pack, level))
}

/// [`part_at`] of a file a build under `SLEAN_PACK=0` has: a module's `.slean` is none.
fn part_file_at(path: &std::path::Path) -> Option<(Held, std::sync::Arc<Pack>, u8)> {
    (!Part::Slean.is(path)).then(|| part_at(path))?
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::form::changed::{Apart, ByHand, OneValue, called};
    use crate::form::layout::{self, Table, module, part};
    use slean_term::TermsMut as _;

    /// An official file of the module `module`, of this level, which says nothing.
    fn head(module: u32, level: u8, is_module: bool) -> PartInfo {
        PartInfo {
            level,
            version: 4,
            flags: 0,
            base_addr: 0,
            lean_version: slean_base::lean_release::VERSION.into(),
            githash: String::new(),
            is_module,
            imports: 0,
            entries: NONE,
            extra: 0,
            consts: (0, 0),
            module,
        }
    }

    /// A library of `modules` modules, one name each, with the official files `parts`; its values are an empty array and what follows.
    fn rows(modules: usize, parts: Vec<PartInfo>, values: Vec<OneValue>) -> ByHand {
        let row = |m: usize| ModuleRow {
            name: 1 + m as u32,
            is_module: parts
                .iter()
                .find(|p| p.module as usize == m)
                .is_some_and(|p| p.is_module),
            entries: [NONE; 3],
            ir: [NONE; 2],
            ..Default::default()
        };
        let nothing = (value_kind::ARRAY, 0, vec![], vec![]);
        ByHand {
            modules: (0..modules).map(row).collect(),
            values: [vec![nothing], values].concat(),
            lists: vec![vec![]],
            parts,
            ..Default::default()
        }
    }

    fn file(its: ByHand, names: usize) -> Vec<u8> {
        let named = |b: &mut slean_term::Builder<'_>| {
            (0..names).for_each(|i| _ = b.mk_name_str(NameId::ANONYMOUS, &format!("N{i}")));
        };
        its.file(named).unwrap().0
    }

    /// spec 003 FR18: a module whose constants are no range of the constant table that begins where the last module's end (or goes
    /// past its end) is refused: its readers size the part's arrays by it.
    #[test]
    fn a_part_whose_constants_are_no_range_of_the_table_is_refused() {
        let good = file(rows(1, vec![head(0, 0, false)], vec![]), 1);
        assert_eq!(
            part_infos(&Pack::of_bytes(good.clone()).unwrap())
                .unwrap()
                .len(),
            1
        );
        for (word, says) in [
            (module::CONSTS, 1),
            (module::COUNTS, 1),
            (module::COUNTS + 2, u32::MAX),
        ] {
            let mut apart = Apart::of(&good).unwrap();
            let its = apart.word_of_module(0, word).unwrap();
            its.copy_from_slice(&u32::to_le_bytes(says));
            let e = Pack::of_bytes(apart.file()).err();
            assert!(matches!(e, Some(PackError::Directory(_))), "{word}: {e:?}");
        }
    }

    /// spec 017 FR74: a pack whose modules' parts are not those that a module has, in their order, gives none: a
    /// part twice, out of order or left out, a server or private part of what is no `module`, a level past the
    /// last, a part of no module.
    #[test]
    fn a_module_s_parts_are_those_a_module_has() {
        // (module row, level, whether in the module system)
        let read = |modules: usize, parts: &[(u32, u8, bool)]| {
            // (what's written is right: the heads are changed in the file)
            let right = (0..parts.len()).map(|_| head(0, 0, false)).collect();
            let mut apart = Apart::of(&file(rows(modules, right, vec![]), modules)).unwrap();
            for (m, first) in (0..modules as u32).map(|m| (m, parts.iter().find(|p| p.0 == m))) {
                let is_module = first.is_some_and(|p| p.2);
                let flags = apart.word_of_module(m, module::FLAGS).unwrap();
                flags.copy_from_slice(&u32::to_le_bytes(u32::from(is_module) * module::IS_MODULE));
            }
            apart.change_columns(Table::Part, part::COLUMNS, |columns| {
                for (i, &(m, level, is_module)) in parts.iter().enumerate() {
                    (columns[0][i], columns[1][i]) = (m.into(), level.into());
                    columns[2][i] = 2 | u64::from(is_module) << 16;
                }
            });
            part_infos(&Pack::of_bytes(apart.file()).unwrap())
                .map(|its| its.len())
                .ok()
        };
        let one = |parts: &[(u32, u8, bool)]| read(1, parts) == Some(parts.len());
        let whole = [(0, 0, true), (0, 1, true), (0, 2, true)];
        assert!(one(&[(0, 0, false)]) && one(&whole));
        let with_code = [(0, 0, false), (0, 3, true), (0, 4, true), (1, 0, false)];
        assert_eq!(read(2, &with_code), Some(4));
        assert!(!one(&whole[1..]) && !one(&whole[..2]) && !one(&whole[..1]));
        assert!(!one(&[whole[0], whole[2], whole[1]]), "out of order");
        assert!(!one(&[(0, 0, false), (0, 0, false)]), "twice");
        assert_eq!(
            read(2, &[(0, 0, false), (1, 0, false), (0, 0, false)]),
            None,
            "twice"
        );
        assert_eq!(read(2, &[(0, 0, false)]), None, "a module without one");
        assert!(!one(&[(0, 0, false), (0, 1, false), (0, 2, false)]));
        assert!(!one(&[(0, 0, true), (0, 1, true), (0, 2, false)]));
        assert!(!one(&[(0, 4, true)]) && !one(&[(0, 3, true), (0, 4, true)]));
        assert_eq!(read(2, &[(1, 0, false), (0, 0, false)]), None);
        assert!(!one(&[(2, 0, false)]) && !one(&[(0, 0, false), (2, 0, false)]));
        let ir = [whole[0], whole[1], whole[2], (0, 3, true), (0, 4, true)];
        assert!(one(&ir) && !one(&[&ir[..], &[(0, 5, true)]].concat()));
    }

    /// spec 017 FR51: a file that says of an official file an address which no program has is refused, by whoever writes one and by whoever reads one. Laid out for an address just below
    /// the last one there is, the first of its levels came to lie at 0, which said that it isn't there yet: it was made again and again, without an end.
    #[test]
    fn a_file_for_an_address_that_no_program_has_is_refused() {
        let of = |base| {
            let mut its = rows(
                1,
                vec![PartInfo {
                    base_addr: base,
                    ..head(0, 0, false)
                }],
                vec![],
            );
            its.consts.push(axiom());
            its.modules[0].consts = [(0, 1), (1, 1), (1, 1)];
            (its.modules[0].extra_const_names, its.modules[0].entries[0]) = (0, 0);
            its.parts[0].entries = 0;
            // (`Sort 2`)
            its.file(|b| {
                b.mk_name_str(NameId::ANONYMOUS, "Ax");
                let two = [(); 2].iter().fold(LevelId::ZERO, |l, ()| b.mk_succ(l));
                b.mk_sort(two);
            })
        };
        const FAR: u64 = 0x7eff_ffff_0000;
        let good = of(FAR).unwrap().0;
        let laid_out = |base: u64| {
            let mut apart = Apart::of(&good).unwrap();
            apart
                .change_columns(Table::Part, part::COLUMNS, |columns| columns[4][0] = base)
                .unwrap();
            module_files(&Pack::of_bytes(apart.file()).unwrap()).map(|mut its| its.remove(0).1)
        };
        let file = laid_out(FAR).unwrap();
        // (`Level.succ`: 24 bytes, one field, tag 1. The first one is that of 0.)
        let level = (24_u64 << 32 | 1 << 48 | 1 << 56).to_le_bytes();
        let first = file
            .as_chunks::<8>()
            .0
            .iter()
            .position(|word| word[2..] == level[2..]);
        let at = 8 * first.expect("a level") as u64;
        for base in [at.wrapping_neg(), 1 << 48, u64::MAX] {
            assert!(laid_out(base).is_err() && of(base).is_err(), "{base:#x}");
        }
    }

    /// spec 017 FR46: a pack of a module's code is of one module, its first IR part or both, and holds no constant. No
    /// module is its code alone.
    #[test]
    fn code_alone_is_the_ir_parts_of_one_module() {
        let read = |profile, modules: usize, consts: u32, levels: &[u8]| {
            let parts = levels.iter().map(|&level| head(0, level, true));
            let mut its = rows(modules, parts.collect(), vec![]);
            its.consts = (0..consts).map(|_| axiom()).collect();
            if let Some(row) = its.modules.first_mut() {
                row.consts[0].1 = consts;
                row.consts[1..].fill((consts, consts));
            }
            let pack = Pack::of_bytes(called(file(its, modules), profile));
            pack.is_ok_and(|pack| part_infos(&pack).is_ok())
        };
        let code = Profile::Code;
        assert!(read(code, 1, 0, &[3]) && read(code, 1, 0, &[3, 4]));
        let others: [&[u8]; 6] = [&[], &[0], &[4], &[4, 3], &[3, 3], &[3, 4, 4]];
        assert!(others.iter().all(|levels| !read(code, 1, 0, levels)));
        assert!(!read(code, 0, 0, &[]) && !read(code, 2, 0, &[3]) && !read(code, 1, 1, &[3]));
        assert!(!read(Profile::Module, 1, 0, &[3]) && !read(Profile::Package, 1, 0, &[3, 4]));
    }

    /// spec 017 FR59: the lists of a module's parts are the ones that the file says, each with how many entries it has, whatever was read of another part or another module before; and what's
    /// no pair of a name and an array is refused each time, not kept as one.
    #[test]
    fn the_lists_of_entries_are_those_of_each_part() {
        let array = |its: Vec<Ref>| (value_kind::ARRAY, 0, its, vec![]);
        let pair = |its: Vec<Ref>| (value_kind::CTOR, 0, its, vec![]);
        let all = |pairs: &[u32]| array(pairs.iter().map(|&p| Ref::Value(p)).collect());
        // (row 0 is an empty array: `rows`)
        let values = vec![
            array(vec![Ref::Name(1), Ref::Name(2)]),               // 1
            pair(vec![Ref::Name(1), Ref::Value(1)]), // 2: two entries of the first name's
            pair(vec![Ref::Name(2), Ref::Value(0)]), // 3: none of the second one's
            pair(vec![Ref::Name(2), Ref::Value(1)]), // 4: two of the second one's
            all(&[2, 3]),                            // 5
            all(&[2, 4]),                            // 6
            pair(vec![Ref::Name(1), Ref::Value(2)]), // 7: its second is no array
            pair(vec![Ref::Value(1), Ref::Value(1)]), // 8: its first is no name
            pair(vec![Ref::Name(1), Ref::Value(1), Ref::Name(1)]), // 9: three
            all(&[2, 7]),
            all(&[2, 8]),
            all(&[2, 9]),
            array(vec![Ref::Name(1)]), // 13: a name, no pair
        ];
        let pack = Pack::of_bytes(file(
            rows(2, vec![head(0, 0, false), head(1, 0, false)], values),
            2,
        ))
        .unwrap();
        let mut lists = EntryLists::default();
        let mut read = |module, row| {
            let its = lists.of_part(&pack, module, row).ok()?;
            let says = |(pair, its): &(u32, EntryList)| (*pair, its.name, its.list, its.len);
            Some(its.iter().map(says).collect::<Vec<_>>())
        };
        let (first, second) = (
            vec![(2, 1, 1, 2), (3, 2, 0, 0)],
            vec![(2, 1, 1, 2), (4, 2, 1, 2)],
        );
        // (a part, the next one with some of the same lists, the first one again; then another module's)
        for (module, row, says) in [
            (0, 5, &first),
            (0, 6, &second),
            (0, 5, &first),
            (1, 6, &second),
            (1, 0, &vec![]),
        ] {
            assert_eq!(
                read(module, row).as_ref(),
                Some(says),
                "module {module}, row {row}"
            );
        }
        for row in [10, 11, 12, 13, 2] {
            assert!(
                read(1, row).is_none() && read(1, row).is_none(),
                "row {row}"
            );
        }
        assert_eq!(read(1, 5), Some(first));
    }

    /// An axiom with the first name and the first term.
    fn axiom() -> ConstRow {
        ConstRow {
            name: 1,
            kind: const_kind::AXIOM,
            flags: 0,
            level: 0,
            level_params: 0,
            ty: 0,
            value: NONE,
            extra: NONE,
            module: 0,
        }
    }

    /// spec 017 FR51: a number of a constant's row, a value's or a list's that's past the table which it's one of is refused with an error where the module's files are
    /// made, never panicking with an out-of-bounds store read.
    #[test]
    fn oob_term_ids_in_pack_rows_are_refused() {
        const FAR: u32 = 999_999;
        let files = |of: [u32; 5]| {
            let [name, ty, params, of_value, of_list] = of;
            // (its entries: an array of one name)
            let entries = (value_kind::ARRAY, 0, vec![Ref::Name(1)], vec![]);
            let mut its = rows(1, vec![head(0, 0, false)], vec![entries]);
            its.consts.push(axiom());
            let row = &mut its.modules[0];
            (row.consts, row.entries[0]) = ([(0, 1), (1, 1), (1, 1)], 1);
            (row.extra_const_names, its.parts[0].extra) = (1, 1);
            its.lists.push(vec![1]);
            let made = its.file(|b| {
                b.mk_name_str(NameId::ANONYMOUS, "Ax");
                b.mk_sort(slean_term::LevelId::ZERO);
            });
            let mut apart = Apart::of(&made.unwrap().0).unwrap();
            apart.change_columns(Table::Const, layout::constant::COLUMNS, |columns| {
                (columns[0][0], columns[2][0], columns[3][0]) =
                    (name.into(), params.into(), ty.into());
            });
            // The values' far numbers: how many there are of each kind, then of the only one, which is a name, how long it is, less one, and itself.
            let (values, _) = apart.place(Table::Value, 1).unwrap();
            let b = &mut apart.pieces[values];
            assert_eq!(b[..10], [0, 0, 1, 0, 0, 0, 0, 0, 0, 1]);
            b.splice(8..10, [&[3][..], &of_value.to_le_bytes()].concat());
            // The lists: how many each has, and the one's number, twice as much.
            let (lists, _) = apart.place(Table::List, 1).unwrap();
            assert_eq!(apart.pieces[lists], [0, 1, 2]);
            apart.pieces[lists].truncate(2);
            layout::put_number(&mut apart.pieces[lists], layout::folded(of_list.into()));
            module_files(&Pack::of_bytes(apart.file()).unwrap()).map(|its| its.len())
        };
        assert_eq!(
            files([1, 0, 0, 1, 1]).expect("a pack with right numbers"),
            1
        );
        for place in 0..5 {
            let mut of = [1, 0, 0, 1, 1];
            of[place] = FAR;
            assert!(files(of).is_err(), "{of:?}");
        }
    }

    /// spec 017 FR71: a constant's number of 2^63 or more (a crafted file's) is an error: a boxed
    /// scalar would keep its low 63 bits.
    #[test]
    fn a_constant_s_number_past_63_bits_is_an_error() {
        let top = (1 << 63) - 1;
        assert_eq!(count(top).unwrap(), Ref::Scalar(top));
        assert_eq!(
            Ref::decode(count(top).unwrap().encode()),
            Some(Ref::Scalar(top))
        );
        assert!(matches!(count(top + 1), Err(Error::Unstorable(_))));
    }

    /// spec 017 FR50: a file of format 4 (v4.37) holds the prefix trees of its constants' and its
    /// extra names, which stock Lean's import takes to be there (`data.constTrie?.get!` panicked on
    /// a file without them): a node for each name and prefix, sorted by hash below its parent, whose
    /// values are the constants' own objects. An earlier format has none.
    #[test]
    fn files_of_format_4_hold_their_prefix_trees() {
        use slean_olean::image::{Image, Part, Ptr};
        // The names `A`, `A.b`, `A.c`, `A.c.7` and `A.b._cstage1` have the numbers 1 to 5.
        let axiom = |name| ConstRow {
            name,
            kind: const_kind::AXIOM,
            flags: 0,
            level: 0,
            level_params: 0,
            ty: 0,
            value: NONE,
            extra: NONE,
            module: 0,
        };
        let part = PartInfo {
            flags: slean_olean::header::FLAG_GMP,
            base_addr: 0x1000_0000,
            githash: slean_base::lean_release::GITHASH.into(),
            extra: 1,
            consts: (0, 3),
            ..head(0, 0, false)
        };
        let mut its = ByHand {
            lists: vec![vec![], vec![5]],
            consts: vec![axiom(2), axiom(4), axiom(1)],
            ..rows(1, vec![part], vec![])
        };
        its.modules[0].consts = [(0, 3), (3, 3), (3, 3)];
        its.modules[0].extra_const_names = 1;
        let terms = |b: &mut slean_term::Builder<'_>| {
            let a = b.mk_name_str(NameId::ANONYMOUS, "A");
            let ab = b.mk_name_str(a, "b");
            let ac = b.mk_name_str(a, "c");
            b.mk_name_num(ac, 7);
            b.mk_name_str(ab, "_cstage1");
            b.mk_sort(slean_term::LevelId::ZERO);
        };
        let pack = Pack::of_bytes(its.file(terms).unwrap().0).unwrap();
        let file = module_files(&pack).unwrap().remove(0).1;
        let image =
            |b: Vec<u8>| Image::from_parts(vec![Part::from_vec("m".into(), b).unwrap()]).unwrap();
        // The tree below `p`: `name=value (children)`, the value the index of the constant whose
        // object it is (`()` for `Unit`).
        fn show(img: &Image, consts: &[Ptr], p: Ptr) -> String {
            let o = img.obj(p).unwrap();
            let f: Vec<Ptr> = o.fields().collect();
            let (val, kids) = match o.tag() {
                0 => (Some(f[1]), None),
                1 => (None, Some(f[1])),
                2 => (Some(f[1]), Some(f[2])),
                t => panic!("a ConstTrie's constructor {t}"),
            };
            let mut s = if f[0].is_scalar() {
                "_".into()
            } else {
                img.name_string(f[0]).unwrap()
            };
            if let Some(v) = val {
                s += &match consts.iter().position(|&c| c == v) {
                    Some(i) => format!("={i}"),
                    None => {
                        assert_eq!(v.unbox(), Some(0), "a value of its own");
                        "=()".into()
                    }
                };
            }
            if let Some(k) = kids {
                let mut c: Vec<String> = img
                    .array(k)
                    .unwrap()
                    .map(|c| show(img, consts, c))
                    .collect();
                c.sort();
                s += &format!("({})", c.join(" "));
            }
            s
        }
        let img = image(file);
        let root = img.obj(img.root()).unwrap();
        assert_eq!(root.num_objs(), 7);
        let consts: Vec<Ptr> = img.array(root.field(2).unwrap()).unwrap().collect();
        let tree = |i: usize| {
            let some = img.obj(root.field(i).unwrap()).unwrap();
            assert_eq!((some.tag(), some.num_objs()), (1, 1), "some tree");
            show(&img, &consts, some.field(0).unwrap())
        };
        assert_eq!(tree(5), "_(A=2(A.b=0 A.c(A.c.7=1)))");
        assert_eq!(tree(6), "_(A(A.b(A.b._cstage1=())))");
        // `findChildIdx?` searches a node's children by their names' hashes: in order.
        let a = img
            .obj(
                img.array(
                    img.obj(img.obj(root.field(5).unwrap()).unwrap().field(0).unwrap())
                        .unwrap()
                        .field(1)
                        .unwrap(),
                )
                .unwrap()
                .next()
                .unwrap(),
            )
            .unwrap();
        let hashes: Vec<u64> = img
            .array(a.field(2).unwrap())
            .unwrap()
            .map(|c| {
                let key = img.obj(c).unwrap().field(0).unwrap();
                img.obj(key).unwrap().scalar_u64(0).unwrap()
            })
            .collect();
        assert_eq!(hashes.len(), 2);
        assert!(hashes[0] < hashes[1], "sorted by hash");
    }
}
