//! A package pack's name index (spec 017 FR53, DEC-9): its modules and its constants by
//! `Name.hash`, sorted, so that a reader finds a module or a constant by name with a binary
//! search, equal hashes resolved by comparing names. The index is derived from the module and
//! constant rows and their names' rows: [`crate::merge`] builds it, the compact encoding leaves
//! it out and its unpack builds it again (FR52), both with [`index_bytes`].

use crate::adapter::PartInfo;
use crate::format::*;
use crate::raw::{Error, Pack};
use crate::tables::number;
use crate::terms::TermTables;
use crate::write::Section;
use slean_base::code_exts::CodeExt;
use slean_term::NameNode;
use std::cmp::Ordering;
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};

/// An index entry: a name's hash (u64), then the row (u32).
const ENTRY: usize = 12;

fn u32_at(b: &[u8], o: usize) -> u32 {
    u32::from_le_bytes(b[o..o + 4].try_into().expect("4 bytes"))
}

/// The INDEX section's bytes for a pack's NAME, MODULE and CONST sections: the module count and
/// the constant count (u32 each), then each table's `(hash, row)` entries sorted by hash, then
/// row. A row's name past the name table, or a name row that is not a name, is an error.
pub fn index_bytes(names: &[u8], modules: &[u8], consts: &[u8]) -> Result<Vec<u8>, Error> {
    let n_names = names.len() / 24;
    let hash = |table: SectionKind, row: usize, name: u32| -> Result<u64, Error> {
        let bad = Error::Ref {
            table,
            id: row as u64,
            word: u64::from(name),
        };
        if name as usize >= n_names {
            return Err(bad);
        }
        let r: &[u8; 24] = names[name as usize * 24..name as usize * 24 + 24]
            .try_into()
            .expect("24 bytes");
        NameNode::from_le_bytes(r).map(|n| n.hash()).ok_or(bad)
    };
    let entries = |rows: &[u8], len: usize, table: SectionKind| -> Result<Vec<(u64, u32)>, Error> {
        // (spec 017 FR71: the count, and so each row's index, is a 32-bit number)
        let n = number(SectionKind::Index, rows.len() / len, u32::MAX)?;
        let mut v = Vec::with_capacity(n as usize);
        for (i, r) in rows.chunks_exact(len).enumerate() {
            // A module row and a constant row both start with their name.
            v.push((hash(table, i, u32_at(r, 0))?, i as u32));
        }
        v.sort_unstable();
        Ok(v)
    };
    let ms = entries(modules, MODULE_ROW_LEN, SectionKind::Module)?;
    let cs = entries(consts, CONST_ROW_LEN, SectionKind::Const)?;
    let mut out = Vec::with_capacity(8 + (ms.len() + cs.len()) * ENTRY);
    out.extend_from_slice(&(ms.len() as u32).to_le_bytes());
    out.extend_from_slice(&(cs.len() as u32).to_le_bytes());
    for (h, r) in ms.iter().chain(&cs) {
        out.extend_from_slice(&h.to_le_bytes());
        out.extend_from_slice(&r.to_le_bytes());
    }
    Ok(out)
}

/// The INDEX section of a pack's NAME, MODULE and CONST sections ([`index_bytes`]).
pub fn index_section(names: &[u8], modules: &[u8], consts: &[u8]) -> Result<Section, Error> {
    let bytes = index_bytes(names, modules, consts)?;
    Ok(Section {
        kind: SectionKind::Index,
        level: 0,
        rows: ((modules.len() / MODULE_ROW_LEN) + (consts.len() / CONST_ROW_LEN)) as u64,
        bytes,
    })
}

/// spec 017 FR74: a module of the package pack `pack` that has another's name, by its row: two that one name
/// finds ([`Index::modules`]). A pack without an index has none that a name finds.
pub fn of_one_name(pack: &Pack) -> Result<Option<u32>, Error> {
    let index = match Index::of(pack) {
        Err(Error::Missing(_)) => return Ok(None),
        i => i?,
    };
    let entry = |i: usize| {
        let e = &index.modules[i * ENTRY..(i + 1) * ENTRY];
        let hash = u64::from_le_bytes(e[..8].try_into().expect("8 bytes"));
        (hash, u32_at(e, 8))
    };
    let n = index.modules.len() / ENTRY;
    let (mut names, modules) = (None, pack.modules()?);
    for i in 1..n {
        let (hash, row) = entry(i);
        // (names of one hash are neighbours)
        for (_, other) in (0..i).rev().map(entry).take_while(|e| e.0 == hash) {
            let tt = match &names {
                Some(tt) => tt,
                None => &*names.insert(TermTables::of(pack)?),
            };
            if same_name(tt, modules.get(row)?.name, modules.get(other)?.name)? {
                return Ok(Some(row));
            }
        }
    }
    Ok(None)
}

/// Whether the names at the rows `a` and `b` are one, component by component.
fn same_name(tt: &TermTables<'_>, mut a: u32, mut b: u32) -> Result<bool, Error> {
    use slean_term::NameView;
    while a != b {
        (a, b) = match (tt.name(a)?.view(), tt.name(b)?.view()) {
            (NameView::Str(p, s), NameView::Str(q, t)) if tt.str(s.0)? == tt.str(t.0)? => {
                (p.0, q.0)
            }
            (NameView::Num(p, m), NameView::Num(q, n))
                if tt.name_number_digits(m)? == tt.name_number_digits(n)? =>
            {
                (p.0, q.0)
            }
            (NameView::Anonymous, NameView::Anonymous) => return Ok(true),
            _ => return Ok(false),
        };
    }
    Ok(true)
}

/// A pack's name index, its layout checked.
pub struct Index<'a> {
    modules: &'a [u8],
    consts: &'a [u8],
}

impl<'a> Index<'a> {
    /// The index of `pack` (a package pack's INDEX section).
    pub fn of(pack: &'a Pack) -> Result<Index<'a>, Error> {
        let (b, _) = pack.section(SectionKind::Index)?;
        let bad = Error::Truncated("index");
        if b.len() < 8 {
            return Err(bad);
        }
        let (m, c) = (u32_at(b, 0) as usize, u32_at(b, 4) as usize);
        let split = m
            .checked_mul(ENTRY)
            .and_then(|x| x.checked_add(8))
            .ok_or(Error::Truncated("index"))?;
        let end = c
            .checked_mul(ENTRY)
            .and_then(|x| x.checked_add(split))
            .ok_or(Error::Truncated("index"))?;
        if end != b.len() {
            return Err(bad);
        }
        Ok(Index {
            modules: &b[8..split],
            consts: &b[split..end],
        })
    }

    fn with(table: &'a [u8], hash: u64) -> impl Iterator<Item = u32> + 'a {
        let n = table.len() / ENTRY;
        let key = |i: usize| {
            u64::from_le_bytes(table[i * ENTRY..i * ENTRY + 8].try_into().expect("8 bytes"))
        };
        // The first entry whose hash is not below `hash`.
        let (mut lo, mut hi) = (0usize, n);
        while lo < hi {
            let mid = (lo + hi) / 2;
            if key(mid) < hash {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        (lo..n)
            .take_while(move |&i| key(i) == hash)
            .map(move |i| u32_at(table, i * ENTRY + 8))
    }

    /// The module rows whose name has this `Name.hash`, in row order.
    pub fn modules(&self, hash: u64) -> impl Iterator<Item = u32> + 'a {
        Index::with(self.modules, hash)
    }

    /// The constant rows whose name has this `Name.hash`, in row order.
    pub fn consts(&self, hash: u64) -> impl Iterator<Item = u32> + 'a {
        Index::with(self.consts, hash)
    }
}

/// Says each function of a part's `entries` to `its`, an array of (extension name, its entries) pairs: its name, and the value that it is.
fn each_function(
    entries: u32,
    fields: &dyn Fn(u32) -> Result<Vec<Ref>, Error>,
    is_decl_map: &dyn Fn(u32) -> bool,
    its: &mut dyn FnMut(u32, u32) -> Result<(), Error>,
) -> Result<(), Error> {
    for pair in fields(entries)? {
        let Ref::Value(pair) = pair else { continue };
        let p = fields(pair)?;
        let (Some(Ref::Name(ext)), Some(Ref::Value(decls))) = (p.first(), p.get(1)) else {
            continue;
        };
        if !is_decl_map(*ext) {
            continue;
        }
        for d in fields(*decls)? {
            let Ref::Value(d) = d else { continue };
            if let Some(Ref::Name(n)) = fields(d)?.first() {
                its(*n, d)?;
            }
        }
    }
    Ok(())
}

/// The IRINDEX section's bytes: the IR declarations of a pack's IR parts (the entries of
/// `Lean.IR.declMapExt` in each part of level [`Level::Ir`] or later; a declaration is a value row
/// whose first field is its name), as a count (u32) then `(hash, value row)` entries sorted by
/// hash, then row. `ir_entries` are those parts' `entries` value rows, `fields` a value row's
/// fields, `is_decl_map` whether a name is `Lean.IR.declMapExt`, `hash` a name's `Name.hash`.
pub fn ir_index_bytes(
    ir_entries: impl Iterator<Item = u32>,
    fields: &dyn Fn(u32) -> Result<Vec<Ref>, Error>,
    is_decl_map: &dyn Fn(u32) -> bool,
    hash: &dyn Fn(u32) -> Result<u64, Error>,
) -> Result<Vec<u8>, Error> {
    let mut v: Vec<(u64, u32)> = Vec::new();
    for entries in ir_entries {
        each_function(entries, fields, is_decl_map, &mut |name, row| {
            v.push((hash(name)?, row));
            Ok(())
        })?;
    }
    v.sort_unstable();
    v.dedup();
    let n = number(SectionKind::IrIndex, v.len(), u32::MAX)?;
    let mut out = Vec::with_capacity(4 + v.len() * ENTRY);
    out.extend_from_slice(&n.to_le_bytes());
    for (h, r) in &v {
        out.extend_from_slice(&h.to_le_bytes());
        out.extend_from_slice(&r.to_le_bytes());
    }
    Ok(out)
}

/// A pack's IR declaration index ([`ir_index_bytes`]), its layout checked.
pub struct IrIndex<'a> {
    decls: &'a [u8],
}

impl<'a> IrIndex<'a> {
    /// The IR index of `pack` (a package pack's IRINDEX section).
    pub fn of(pack: &'a Pack) -> Result<IrIndex<'a>, Error> {
        let (b, _) = pack.section(SectionKind::IrIndex)?;
        if b.len() < 4 {
            return Err(Error::Truncated("IR index"));
        }
        let n = u32_at(b, 0) as usize;
        if n.checked_mul(ENTRY).and_then(|x| x.checked_add(4)) != Some(b.len()) {
            return Err(Error::Truncated("IR index"));
        }
        Ok(IrIndex { decls: &b[4..] })
    }

    /// The value rows of the IR declarations whose name has this `Name.hash`, in row order.
    pub fn decls(&self, hash: u64) -> impl Iterator<Item = u32> + 'a {
        Index::with(self.decls, hash)
    }
}

/// Entry `i` of an index's table: the hash, and the row.
fn entry(table: &[u8], i: usize) -> (u64, u32) {
    let e = &table[i * ENTRY..(i + 1) * ENTRY];
    let hash = u64::from_le_bytes(e[..8].try_into().expect("8 bytes"));
    (hash, u32_at(e, 8))
}

/// Whether each entry of `table` is behind the one before it, so that a search finds it and none is there twice, and `is` it one that belongs there: its hash, and its row.
fn is_in_order(
    table: &[u8],
    is: impl Fn(u64, u32) -> Result<bool, Error> + Sync,
) -> Result<bool, Error> {
    crate::terms::all_rows(table.len() / ENTRY, |i| {
        let its = entry(table, i);
        let is_behind = i
            .checked_sub(1)
            .is_none_or(|before| entry(table, before) < its);
        Ok(is_behind && is(its.0, its.1)?)
    })
}

/// spec 014 FR90: an error unless `pack` finds its modules, its constants and its functions by their names, each of them and no other: a name by the hash that it has, those by the pack's
/// indexes, and a constant's module by what its row says. An import and the interpreter go by these, and who checks a pack goes by its tables.
pub fn agree(pack: &Pack) -> Result<(), Error> {
    let or = |is: bool, what| is.then_some(()).ok_or(Error::TwoThings(what));
    let names = crate::terms::TermTables::of(pack)?;
    or(names.have_their_hashes()?, "a name's hash")?;
    let hash = |name: u32| Ok::<_, Error>(names.name(name)?.hash());
    let (consts, modules) = (pack.consts()?, pack.modules()?);
    let parts = crate::adapter::part_infos(pack).map_err(crate::adapter::Error::of_the_pack)?;
    // (no two parts are of one level of one module, so none has another one's constant if each is as its row says)
    let of_parts = parts.iter().map(|p| u64::from(p.consts.1 - p.consts.0));
    let is_its = |k: usize| {
        let part = &parts[k];
        let its = |c| {
            let c = consts.get(c)?;
            Ok((c.module, c.level) == (part.module, part.level))
        };
        (part.consts.0..part.consts.1).try_fold(true, |all, c| Ok(all && its(c)?))
    };
    let each_has_one = of_parts.sum::<u64>() == u64::from(consts.len());
    or(
        each_has_one && crate::terms::all(parts.len(), is_its)?,
        "a constant's module",
    )?;

    // (as many entries as rows, and none of them twice)
    let index = match Index::of(pack) {
        Err(Error::Missing(_)) => None,
        index => Some(index?),
    };
    if let Some(index) = index {
        let has = |table: &[u8], rows: u32| table.len() / ENTRY == rows as usize;
        let is_right = has(index.modules, modules.len())
            && has(index.consts, consts.len())
            && is_in_order(index.modules, |h, row| {
                Ok(hash(modules.get(row)?.name)? == h)
            })?
            && is_in_order(index.consts, |h, row| Ok(hash(consts.get(row)?.name)? == h))?;
        or(is_right, "its index of modules and constants")?;
    }
    // Each function is in the index, and each entry of that is one's. (A function may be in two of a module's files.)
    let index = match IrIndex::of(pack) {
        Err(Error::Missing(_)) => None,
        index => Some(index?.decls),
    };
    if let Some(index) = index {
        let n = index.len() / ENTRY;
        let seen: Vec<AtomicBool> = (0..n).map(|_| AtomicBool::new(false)).collect();
        let (values, functions) = (pack.values()?, CodeExt::Functions.name().into());
        let with_code = |p: &&PartInfo| p.level >= Level::Ir as u8 && p.entries != NONE;
        let with_code: Vec<&PartInfo> = parts.iter().filter(with_code).collect();
        let are_there = |k: usize| {
            let mut are_there = true;
            let fields = |v: u32| values.get(v)?.fields().collect();
            let is_decl_map = |n: u32| names.is_name(n, &functions).unwrap_or(false);
            each_function(
                with_code[k].entries,
                &fields,
                &is_decl_map,
                &mut |name, row| {
                    let its = (hash(name)?, row);
                    let (mut lo, mut hi) = (0, n);
                    while lo < hi {
                        let mid = (lo + hi) / 2;
                        match entry(index, mid).cmp(&its) {
                            Ordering::Less => lo = mid + 1,
                            Ordering::Greater => hi = mid,
                            Ordering::Equal => {
                                seen[mid].store(true, Relaxed);
                                return Ok(());
                            }
                        }
                    }
                    are_there = false;
                    Ok(())
                },
            )?;
            Ok(are_there)
        };
        let is_right = is_in_order(index, |_, _| Ok(true))?
            && crate::terms::all(with_code.len(), are_there)?
            && seen.iter().all(|seen| seen.load(Relaxed));
        or(is_right, "its index of functions")?;
    }
    Ok(())
}

/// [`ir_index_bytes`] of a pack, read through its own tables.
pub fn ir_index_of(pack: &Pack) -> Result<Vec<u8>, Error> {
    let tt = crate::terms::TermTables::of(pack)?;
    let values = pack.values()?;
    let parts = crate::adapter::part_infos(pack).map_err(crate::adapter::Error::of_the_pack)?;
    let functions = CodeExt::Functions.name().into();
    ir_index_bytes(
        parts
            .iter()
            .filter(|p| p.level >= Level::Ir as u8 && p.entries != NONE)
            .map(|p| p.entries),
        &|v| values.get(v)?.fields().collect(),
        &|n| tt.is_name(n, &functions).unwrap_or(false),
        &|n| Ok(tt.name(n)?.hash()),
    )
}
