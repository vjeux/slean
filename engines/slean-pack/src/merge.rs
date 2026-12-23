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
use crate::tables::{DeclTables, ListTable, Most, ValueTable, number};
use crate::terms::{TermMap, TermTables};
use crate::write;
use slean_term::{NameId, NameView, Store, Terms, TermsMut as _};

type Result<T> = std::result::Result<T, Error>;

fn bad(table: SectionKind, id: u32, len: usize) -> Error {
    Error::Pack(PackError::Row {
        table,
        id: id as u64,
        len: len as u64,
    })
}

fn at(v: &[u32], table: SectionKind, id: u32) -> Result<u32> {
    v.get(id as usize)
        .copied()
        .ok_or_else(|| bad(table, id, v.len()))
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
        self.terms
            .names
            .get(id as usize)
            .map(|n| n.0)
            .ok_or_else(|| bad(SectionKind::Name, id, self.terms.names.len()))
    }

    fn expr(&self, id: u32) -> Result<u32> {
        self.terms
            .exprs
            .get(id as usize)
            .map(|e| e.0)
            .ok_or_else(|| bad(SectionKind::Expr, id, self.terms.exprs.len()))
    }

    /// Rows `start..end` of the pack's constants in the package's.
    fn range(&self, (start, end): (u32, u32), most: &Most) -> Result<(u32, u32)> {
        let at = |c: u32| {
            let row = c as usize + self.consts as usize;
            number(SectionKind::Const, row, most.rows)
        };
        Ok((at(start)?, at(end)?))
    }

    /// The pack's module `m` in the package's.
    fn module(&self, m: u32, most: &Most) -> Result<u32> {
        let row = m as usize + self.modules as usize;
        Ok(number(SectionKind::Module, row, most.rows)?)
    }
}

/// Thaws `p`'s values and lists into `values` and `lists` (its terms got the ids `terms`), reusing
/// caller scratch buffers (`words`, `list_buf`) so merging hundreds of modules does zero per-row
/// heap allocation.
#[allow(clippy::too_many_arguments)]
fn thaw_pack_tables(
    p: &Pack,
    terms: TermMap,
    values: &mut ValueTable,
    lists: &mut ListTable,
    consts_start: u32,
    modules_start: u32,
    words: &mut Vec<u64>,
    list_buf: &mut Vec<u32>,
) -> Result<Map> {
    let vs = p.values()?;
    let mut ids = Vec::with_capacity(vs.len() as usize);
    for v in 0..vs.len() {
        let row = vs.get(v)?;
        value_words(&row, &terms, &ids, words)?;
        ids.push(values.intern_encoded(row.kind, row.tag, words, row.scalars)?);
    }
    let lists = thaw_lists(p, &terms, lists, list_buf)?;
    Ok(Map {
        terms,
        values: ids,
        lists,
        consts: consts_start,
        modules: modules_start,
    })
}

/// The references of value row `row` of a pack, as `words`: its terms' ids `terms`, the values it
/// holds (earlier rows of the pack) `values`.
fn value_words(
    row: &crate::raw::ValueView<'_>,
    terms: &TermMap,
    values: &[u32],
    words: &mut Vec<u64>,
) -> Result<()> {
    words.clear();
    let get = |v: &[u32], table, x: u32| -> Result<u32> {
        v.get(x as usize)
            .copied()
            .ok_or_else(|| bad(table, x, v.len()))
    };
    let names = |x: u32| get_id(&terms.names, SectionKind::Name, x, |n| n.0);
    for r in row.fields() {
        let mapped = match r? {
            Ref::Scalar(x) => Ref::Scalar(x),
            Ref::Value(x) => Ref::Value(get(values, SectionKind::Value, x)?),
            Ref::Nat(x) => Ref::Nat(get(values, SectionKind::Value, x)?),
            Ref::Name(x) => Ref::Name(names(x)?),
            Ref::Level(x) => Ref::Level(get_id(&terms.levels, SectionKind::Level, x, |l| l.0)?),
            Ref::Expr(x) => Ref::Expr(get_id(&terms.exprs, SectionKind::Expr, x, |e| e.0)?),
            Ref::Str(x) => Ref::Str(get_id(&terms.strs, SectionKind::Str, x, |s| s.0)?),
        };
        words.push(mapped.encode());
    }
    Ok(())
}

/// Id `x` of a pack's table `table` in the ids `v` its rows got.
fn get_id<T: Copy>(v: &[T], table: SectionKind, x: u32, id: impl Fn(T) -> u32) -> Result<u32> {
    v.get(x as usize)
        .map(|&t| id(t))
        .ok_or_else(|| bad(table, x, v.len()))
}

/// Thaws `p`'s name lists into `lists` (its names got the ids `terms.names`): the ids its lists
/// got.
fn thaw_lists(
    p: &Pack,
    terms: &TermMap,
    lists: &mut ListTable,
    list_buf: &mut Vec<u32>,
) -> Result<Vec<u32>> {
    let ls = p.lists()?;
    let mut ids = Vec::with_capacity(ls.len() as usize);
    for l in 0..ls.len() {
        list_buf.clear();
        for n in ls.get(l)? {
            list_buf.push(get_id(&terms.names, SectionKind::Name, n, |n| n.0)?);
        }
        ids.push(lists.intern(list_buf)?);
    }
    Ok(ids)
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
    merge_in_order(modules.into_iter().map(|p| (None, p)), &Most::PACK)
}

/// [`package_of`] of the modules of several packages, each with the name of its package's directory: what an install puts
/// into the directory of each (spec 035 FR22), where the pack stands for that one's modules ([`crate::held::Here`]).
pub fn packages_of<'a, P: std::borrow::Borrow<Pack>>(
    modules: impl IntoIterator<Item = (&'a str, P)>,
) -> Result<Vec<u8>> {
    let modules = modules.into_iter().map(|(of, p)| (Some(of), p));
    merge_in_order(modules, &Most::PACK)
}

/// [`package_of`] and [`packages_of`], the package's numbers below `most` (spec 017 FR71).
fn merge_in_order<'a, P: std::borrow::Borrow<Pack>>(
    modules: impl IntoIterator<Item = (Option<&'a str>, P)>,
    most: &Most,
) -> Result<Vec<u8>> {
    let store = Store::new();
    let mut b = store.builder();
    let mut values = ValueTable::below(*most);
    let mut lists = ListTable::below(*most);
    let mut decls = DeclTables::default();
    let mut parts: Vec<PartInfo> = Vec::new();
    let mut words: Vec<u64> = Vec::new();
    let mut list_buf: Vec<u32> = Vec::new();
    for (package, p) in modules {
        let p: &Pack = p.borrow();
        let package = package.map(|of| b.mk_name_str(NameId::ANONYMOUS, of).0);
        let terms = TermTables::of(p)?.thaw_into(&mut b)?;
        let m = thaw_pack_tables(
            p,
            terms,
            &mut values,
            &mut lists,
            decls.next_const(most)?,
            decls.next_module(most)?,
            &mut words,
            &mut list_buf,
        )?;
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
                module: m.module(r.module, most)?,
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
                package: package.map_or_else(|| m.name(r.package), Ok)?,
                ..r
            };
            // A module row's levels past its data parts hold nothing (their defaults stay).
            for l in 0..data.min(3) {
                row.consts[l] = m.range(r.consts[l], most)?;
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
                consts: m.range(q.consts, most)?,
                module: m.module(q.module, most)?,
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
    let mut sections = crate::terms::sections(&frozen, frozen.counts(), most)?;
    drop(frozen);
    sections.extend(write::value_sections(&values)?);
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

#[cfg(test)]
mod tests {
    use super::*;
    use slean_term::{LevelId, TermsMut};

    /// How many constants a [`module`] has.
    const VALUES: u32 = 300;

    /// The module pack of module `m`: `VALUES` constants, each with a name, a list and a value of
    /// its own.
    fn module(m: &str) -> Pack {
        let store = Store::new();
        let mut b = store.builder();
        let name = b.mk_name_from_dotted(m);
        let ty = b.mk_sort(LevelId::ZERO);
        let mut values = ValueTable::default();
        let mut lists = ListTable::new();
        let mut decls = DeclTables::default();
        let none = values.intern(value_kind::ARRAY, 0, &[], &[]).unwrap();
        let empty = lists.intern(&[]).unwrap();
        let mut all = Vec::new();
        for i in 0..VALUES {
            let c = b.mk_name_str(name, &format!("c{i}"));
            let refs = [Ref::Name(c.0), Ref::Scalar(i.into())];
            let v = values.intern(value_kind::CTOR, 0, &refs, &[1; 2]).unwrap();
            all.push(Ref::Value(v));
            decls.consts.push(ConstRow {
                name: c.0,
                kind: const_kind::AXIOM,
                flags: 0,
                level: 0,
                level_params: lists.intern(&[c.0]).unwrap(),
                ty: ty.0,
                value: NONE,
                extra: v,
                module: 0,
            });
        }
        let entries = values.intern(value_kind::ARRAY, 0, &all, &[]).unwrap();
        decls.modules.push(ModuleRow {
            name: name.0,
            imports: none,
            consts: [(0, VALUES), (0, 0), (0, 0)],
            extra_const_names: empty,
            entries: [entries, NONE, NONE],
            ir: [NONE, NONE],
            ..Default::default()
        });
        let part = PartInfo {
            level: 0,
            version: 2,
            flags: 0,
            base_addr: 0x1000_0000,
            lean_version: slean_base::lean_release::VERSION.into(),
            githash: String::new(),
            is_module: false,
            imports: none,
            entries,
            extra: empty,
            consts: (0, VALUES),
            module: 0,
        };
        b.give_back();
        drop(b);
        let f = store.freeze();
        let mut s = crate::terms::sections(&f, f.counts(), &Most::PACK).unwrap();
        s.extend(write::value_sections(&values).unwrap());
        s.push(write::list_section(&lists));
        s.extend(write::decl_sections(&decls));
        s.push(adapter::parts_section(&[part]));
        Pack::of_bytes(write::to_bytes(Profile::Module, "test", &s).0).unwrap()
    }

    /// [`merge_in_order`] of module packs that don't say whose package's they are.
    fn in_order(refs: &[&Pack], most: &Most) -> Result<Vec<u8>> {
        merge_in_order(refs.iter().map(|p| (None, *p)), most)
    }

    /// spec 017 FR71: whatever the largest numbers of a pack are (its rows, its places, the
    /// indexes its references hold), a merge of module packs either writes the pack it writes
    /// without a limit or is an error: up to the last number the pack needs, and that pack from
    /// there on.
    #[test]
    fn a_merge_out_of_numbers_is_an_error_never_another_pack() {
        let packs = [module("A"), module("B.C")];
        let refs: Vec<&Pack> = packs.iter().collect();
        let want = package(&refs).unwrap();
        type Limit = (&'static str, fn(u32) -> Most);
        let limits: [Limit; 3] = [
            ("rows", |rows| Most { rows, ..Most::PACK }),
            ("places", |places| Most {
                places,
                ..Most::PACK
            }),
            ("refs", |refs| Most { refs, ..Most::PACK }),
        ];
        for (name, most) in limits {
            let enough = |n: u32| match in_order(&refs, &most(n)) {
                Ok(b) => {
                    assert!(b == want, "{name} below {n}: another pack");
                    true
                }
                Err(Error::Pack(PackError::Full { most, .. })) => {
                    assert_eq!(most, n, "{name}");
                    false
                }
                Err(e) => panic!("{name} below {n}: {e}"),
            };
            let (mut lo, mut hi) = (0, 1 << 20);
            assert!(!enough(lo) && enough(hi), "{name}");
            while hi - lo > 1 {
                let mid = (lo + hi) / 2;
                *if enough(mid) { &mut hi } else { &mut lo } = mid;
            }
            match name {
                // The values: each constant's, each module's array of them, and the empty array.
                "rows" => assert_eq!(hi, 2 * VALUES + 3),
                // The names: each constant's, `A`, `B`, `B.C` and the anonymous one.
                "refs" => assert_eq!(hi, 2 * VALUES + 4),
                _ => {}
            }
            // Around the first that is enough, and where the numbers are small.
            for n in (1..12).chain(hi - 8..hi + 8) {
                assert_eq!(enough(n), n >= hi, "{name} below {n}");
            }
        }
    }
}
