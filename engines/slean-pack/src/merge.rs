//! A package pack from module packs (spec 017 FR53, DEC-9): the core or a whole package as one
//! pack, its modules' tables merged and deduplicated. Each module pack's term tables are interned
//! into one store ([`TermTables::thaw_into`]: a term two modules share becomes one row), then its
//! values, lists, constants, modules and parts are appended with every reference mapped to the
//! ids its targets got; values and lists are hash-consed, so equal rows become one. The result
//! is a pack of [`Profile::Package`] whose modules are the module packs' in order: what
//! [`adapter::module_files`] gives back from it is what it gives back from each module pack.

use crate::adapter::{self, Error, PartInfo, part_infos};
use crate::format::*;
use crate::index::Last;
use crate::raw::{Error as PackError, Pack};
use crate::tables::{DeclTables, ListTable, ValueTable};
use crate::terms::{TermMap, TermTables};
use crate::write;
use slean_term::{NameId, NameView, Store, Terms};

type Result<T> = std::result::Result<T, Error>;

fn bad(table: SectionKind, id: u32, len: usize) -> Error {
    Error::Pack(PackError::Row {
        table,
        id: id as u64,
        len: len as u64,
    })
}

fn at(v: &[u32], table: SectionKind, id: u32) -> Result<u32> {
    v.get(id as usize).copied().ok_or(bad(table, id, v.len()))
}

/// `id` mapped through `v`, or [`NONE`] for none.
fn opt(v: &[u32], table: SectionKind, id: u32) -> Result<u32> {
    if id == NONE {
        Ok(NONE)
    } else {
        at(v, table, id)
    }
}

/// One module pack's ids in the package pack: its term tables' ([`TermMap`]), its values', its
/// lists', and where its constants and modules start.
struct Map {
    terms: TermMap,
    values: Vec<u32>,
    lists: Vec<u32>,
    consts: u32,
    modules: u32,
}

impl Map {
    fn name(&self, id: u32) -> Result<u32> {
        self.terms.names.get(id as usize).map(|n| n.0).ok_or(bad(
            SectionKind::Name,
            id,
            self.terms.names.len(),
        ))
    }

    fn expr(&self, id: u32) -> Result<u32> {
        self.terms.exprs.get(id as usize).map(|e| e.0).ok_or(bad(
            SectionKind::Expr,
            id,
            self.terms.exprs.len(),
        ))
    }

    fn range(&self, (start, end): (u32, u32)) -> (u32, u32) {
        (start + self.consts, end + self.consts)
    }
}

/// The package pack of `modules` (module packs, in the order their modules are to be kept).
pub fn package(modules: &[&Pack]) -> Result<Vec<u8>> {
    package_of(modules.iter().copied())
}

/// [`package`] of module packs given one at a time: each is merged, then dropped, so that a merge
/// holds one module pack at a time (the core's 2,591 module packs are 1.4 GB).
pub fn package_of<P: std::borrow::Borrow<Pack>>(
    modules: impl IntoIterator<Item = P>,
) -> Result<Vec<u8>> {
    let store = Store::new();
    let mut b = store.builder();
    let mut values = ValueTable::default();
    let mut lists = ListTable::new();
    let mut decls = DeclTables::default();
    let mut parts: Vec<PartInfo> = Vec::new();
    for p in modules {
        let p: &Pack = p.borrow();
        let terms = TermTables::of(p)?.thaw_into(&mut b)?;
        let mut m = Map {
            terms,
            values: Vec::new(),
            lists: Vec::new(),
            consts: decls.consts.len() as u32,
            modules: decls.modules.len() as u32,
        };
        let vs = p.values()?;
        m.values.reserve(vs.len() as usize);
        let mut refs = Vec::new();
        for v in 0..vs.len() {
            let row = vs.get(v)?;
            refs.clear();
            for r in row.fields() {
                let t = &m.terms;
                let id = |v: &[slean_term::NameId], k, x| {
                    v.get(x as usize).map(|n| n.0).ok_or(bad(k, x, v.len()))
                };
                refs.push(match r? {
                    Ref::Scalar(x) => Ref::Scalar(x),
                    Ref::Value(x) => Ref::Value(at(&m.values, SectionKind::Value, x)?),
                    Ref::Nat(x) => Ref::Nat(at(&m.values, SectionKind::Value, x)?),
                    Ref::Name(x) => Ref::Name(id(&t.names, SectionKind::Name, x)?),
                    Ref::Level(x) => {
                        Ref::Level(t.levels.get(x as usize).map(|l| l.0).ok_or(bad(
                            SectionKind::Level,
                            x,
                            t.levels.len(),
                        ))?)
                    }
                    Ref::Expr(x) => Ref::Expr(m.expr(x)?),
                    Ref::Str(x) => Ref::Str(t.strs.get(x as usize).map(|s| s.0).ok_or(bad(
                        SectionKind::Str,
                        x,
                        t.strs.len(),
                    ))?),
                });
            }
            let id = values.intern(row.kind, row.tag, &refs, row.scalars);
            m.values.push(id);
        }
        // Lists hold names (level parameters, extra constant names).
        let ls = p.lists()?;
        for l in 0..ls.len() {
            let ids = ls
                .get(l)?
                .map(|n| m.name(n))
                .collect::<Result<Vec<u32>>>()?;
            m.lists.push(lists.intern(&ids));
        }
        let cs = p.consts()?;
        for c in 0..cs.len() {
            let r = cs.get(c)?;
            decls.consts.push(ConstRow {
                name: m.name(r.name)?,
                level_params: at(&m.lists, SectionKind::List, r.level_params)?,
                ty: m.expr(r.ty)?,
                value: if r.value == NONE {
                    NONE
                } else {
                    m.expr(r.value)?
                },
                extra: opt(&m.values, SectionKind::Value, r.extra)?,
                module: r.module + m.modules,
                ..r
            });
        }
        let own = part_infos(p)?;
        let data = own.iter().filter(|q| q.level != Level::Ir as u8).count();
        let ms = p.modules()?;
        for i in 0..ms.len() {
            let r = ms.get(i)?;
            let mut row = ModuleRow {
                name: m.name(r.name)?,
                imports: opt(&m.values, SectionKind::Value, r.imports)?,
                ..r
            };
            // A module row's levels past its data parts hold nothing (their defaults stay).
            for l in 0..data.min(3) {
                row.consts[l] = m.range(r.consts[l]);
                row.entries[l] = opt(&m.values, SectionKind::Value, r.entries[l])?;
            }
            if data > 0 {
                row.extra_const_names = opt(&m.lists, SectionKind::List, r.extra_const_names)?;
            }
            for l in 0..2 {
                row.ir[l] = opt(&m.values, SectionKind::Value, r.ir[l])?;
            }
            decls.modules.push(row);
        }
        for q in own {
            parts.push(PartInfo {
                imports: opt(&m.values, SectionKind::Value, q.imports)?,
                entries: opt(&m.values, SectionKind::Value, q.entries)?,
                extra: opt(&m.lists, SectionKind::List, q.extra)?,
                consts: m.range(q.consts),
                module: q.module + m.modules,
                const_trie: opt(&m.values, SectionKind::Value, q.const_trie)?,
                extra_const_trie: opt(&m.values, SectionKind::Value, q.extra_const_trie)?,
                ..q
            });
        }
    }
    b.give_back();
    drop(b);
    let frozen = store.freeze();
    // The IR index first (it reads the values and the names), then each table's section, every
    // builder dropped once its section is made: a merge of the core holds its tables or its
    // sections, not both.
    let ir = crate::index::ir_index_bytes(
        parts
            .iter()
            .filter(|p| p.level >= Level::Ir as u8 && p.entries != NONE)
            .map(|p| p.entries),
        &|v| {
            let r = values.rows.get(v as usize).ok_or(PackError::Row {
                table: SectionKind::Value,
                id: v as u64,
                len: values.rows.len() as u64,
            })?;
            values.refs[r.refs_at as usize..r.refs_at as usize + r.count as usize]
                .iter()
                .map(|&w| {
                    Ref::decode(w).ok_or(PackError::Ref {
                        table: SectionKind::Value,
                        id: v as u64,
                        word: w,
                    })
                })
                .collect()
        },
        &|n| {
            let last = |n: u32| -> std::result::Result<Last<'_>, PackError> {
                Ok(match frozen.name(NameId(n)).view() {
                    NameView::Anonymous => Last::Anonymous,
                    NameView::Str(p, s) => Last::Str(p.0, frozen.str(s)),
                    NameView::Num(p, _) => Last::Num(p.0),
                })
            };
            crate::index::is_name(n, &crate::index::DECL_MAP_EXT, &last).unwrap_or(false)
        },
        &|n| Ok(frozen.name(NameId(n)).hash()),
    )?;
    let mut sections = crate::terms::sections(&frozen, frozen.counts());
    drop(frozen);
    sections.extend(write::value_sections(&values));
    drop(values);
    sections.push(write::list_section(&lists));
    drop(lists);
    sections.extend(write::decl_sections(&decls));
    drop(decls);
    sections.push(adapter::parts_section(&parts));
    let of = |k: SectionKind| {
        sections
            .iter()
            .find(|s| s.kind == k)
            .map_or(&[][..], |s| s.bytes.as_slice())
    };
    let index = crate::index::index_section(
        of(SectionKind::Name),
        of(SectionKind::Module),
        of(SectionKind::Const),
    )?;
    sections.push(index);
    sections.push(write::Section {
        kind: SectionKind::IrIndex,
        level: 0,
        rows: u32::from_le_bytes(ir[..4].try_into().expect("4 bytes")) as u64,
        bytes: ir,
    });
    let toolchain = parts.first().map_or("", |p| p.lean_version.as_str());
    Ok(write::to_bytes(Profile::Package, toolchain, &sections).0)
}
