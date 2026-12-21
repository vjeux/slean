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
use crate::terms::{O_EXPR, O_LEVEL, O_LIST, O_MDATA, O_NAME, O_NAT, O_STR, O_SYNTAX};
use crate::terms::{ORDER_KINDS, RowOrder, TermMap, TermTables};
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

    fn range(&self, (start, end): (u32, u32)) -> (u32, u32) {
        (start + self.consts, end + self.consts)
    }
}

/// Options for [`package_with_overrides`]: package-pack merging with module override deduplication
/// and optional preservation of `PartHashes`, `ProofCache`, and `LakeTraces` (spec 017 DEC-13).
#[derive(Clone, Debug)]
pub struct MergeOptions<'a> {
    /// Package name used to prefix module-pack `LakeTraces` keys (`"{pkg}/{rel}"`) and emit a
    /// trailing `SectionKind::LakeTraces` slot. When `None`, no `LakeTraces` section is emitted.
    pub pkg_name: Option<&'a str>,
    /// Additional `LakeTraces` records (already keyed as `"{pkg}/{rel}"`) overlaid last on top of
    /// any records read from the input packs.
    pub extra_traces: &'a crate::lake_traces::Records,
    /// When `true`, preserves per-module `PartHashes` (when every surviving module carries one).
    /// A package pack holds no `ProofCache` section (spec 017 FR61): the proof-term cache's
    /// entries are the machine's, its local cache's (FR48), and a cold build of Mathlib merged
    /// 1.3 GB of them into its package pack (3.70 GB against 2.40 without).
    pub preserve_records: bool,
}

impl Default for MergeOptions<'static> {
    fn default() -> Self {
        static EMPTY: std::sync::OnceLock<crate::lake_traces::Records> = std::sync::OnceLock::new();
        Self {
            pkg_name: None,
            extra_traces: EMPTY.get_or_init(crate::lake_traces::Records::new),
            preserve_records: false,
        }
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
        ids.push(values.intern_encoded(row.kind, row.tag, words, row.scalars));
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
        ids.push(lists.intern(list_buf));
    }
    Ok(ids)
}

/// spec 017 DEC-13: the value rows of `packs` (their terms' ids `terms`) interned on threads into
/// tables sharded by content, then numbered as one table interning the packs in order would have
/// ([`first_occurrence`]): that table, and each pack's value ids in it.
fn thaw_values(packs: &[&Pack], terms: &[TermMap]) -> Result<(ValueTable, Vec<Vec<u32>>)> {
    use slean_base::concurrency::par_map;
    use std::sync::Mutex;
    // A row's provisional id: its shard's index above `LOCAL`, its row there below.
    const SHARD_BITS: u32 = 8;
    const LOCAL: u32 = 32 - SHARD_BITS;
    let shards: Vec<Mutex<ValueTable>> = (0..1 << SHARD_BITS).map(|_| Mutex::default()).collect();
    let ids = par_map(packs.len(), |j| -> Result<Vec<u32>> {
        let vs = packs[j].values()?;
        let (mut ids, mut words) = (Vec::with_capacity(vs.len() as usize), Vec::new());
        for v in 0..vs.len() {
            let row = vs.get(v)?;
            value_words(&row, &terms[j], &ids, &mut words)?;
            let h = ValueTable::content_hash(row.kind, row.tag, &words, row.scalars);
            let s = (h >> (64 - SHARD_BITS)) as u32;
            let mut t = shards[s as usize].lock().unwrap_or_else(|e| e.into_inner());
            let i = t.intern_hashed(h, row.kind, row.tag, &words, row.scalars);
            ids.push((s << LOCAL) | i);
        }
        Ok(ids)
    });
    let ids = ids.into_iter().collect::<Result<Vec<_>>>()?;
    let shards: Vec<ValueTable> = shards
        .into_iter()
        .map(|t| t.into_inner().unwrap_or_else(|e| e.into_inner()))
        .collect();
    // Provisional ids made dense: the shards' rows one after the other.
    let mut base = Vec::with_capacity(shards.len());
    let mut n = 0;
    for t in &shards {
        base.push(n);
        n += t.len() as u32;
    }
    let dense = |p: u32| base[(p >> LOCAL) as usize] + (p & ((1 << LOCAL) - 1));
    let ids: Vec<Vec<u32>> = par_map(ids.len(), |j| ids[j].iter().map(|&p| dense(p)).collect());
    let (new, order) = first_occurrence(&ids, n, 0);
    // The rows in their new order, renumbered: built in chunks on threads, then joined.
    const CHUNK: usize = 1 << 16;
    let chunks = par_map(order.len().div_ceil(CHUNK), |c| {
        let mut part = ValueTable::default();
        let mut words = Vec::new();
        for &d in &order[c * CHUNK..((c + 1) * CHUNK).min(order.len())] {
            let s = base.partition_point(|&b| b <= d) - 1;
            let (t, i) = (&shards[s], (d - base[s]) as usize);
            let renumber = |w: u64| match Ref::decode(w) {
                Some(Ref::Value(x)) => Ref::Value(new[dense(x) as usize]).encode(),
                Some(Ref::Nat(x)) => Ref::Nat(new[dense(x) as usize]).encode(),
                _ => w,
            };
            words.clear();
            words.extend(t.row_refs(i).iter().map(|&w| renumber(w)));
            part.push_unique(t.rows[i].kind, t.rows[i].tag, &words, t.row_scalars(i));
        }
        part
    });
    let mut table = ValueTable::default();
    for part in &chunks {
        table.append_unique(part);
    }
    let ids = par_map(ids.len(), |j| {
        ids[j].iter().map(|&d| new[d as usize]).collect()
    });
    Ok((table, ids))
}

/// spec 017 DEC-13: the term tables of `packs` interned into one store on threads (each its own
/// builder), then each table's rows numbered in the order one thread interning the packs in order
/// would have given them (each row where it first occurs: by pack, then by its row there), so the
/// same packs give the same ids whatever the threads did. The store, that order, and each pack's
/// row ids in it.
fn thaw_terms(packs: &[&Pack]) -> Result<(slean_term::Frozen, RowOrder, Vec<TermMap>)> {
    use slean_base::concurrency::{par_map, par_map_init_with_mem};
    use slean_term::*;
    let store = Store::new();
    // Room for every row the packs hold, so that no index table grows as they are interned.
    let mut rows = (0, 0, 0);
    for p in packs {
        let (n, s, e) = TermTables::of(p)?.rows();
        rows = (
            rows.0 + n as usize,
            rows.1 + s as usize,
            rows.2 + e as usize,
        );
    }
    store.reserve_index(rows.0, rows.1, rows.2);
    let maps = par_map_init_with_mem(
        packs.len(),
        0,
        || store.builder(),
        |b, i| TermTables::of(packs[i]).and_then(|t| t.thaw_into(b)),
    );
    let maps = maps
        .into_iter()
        .collect::<std::result::Result<Vec<_>, _>>()?;
    let frozen = store.freeze();
    let counts = frozen.counts();
    // The store's own rows (`Name.anonymous`, the empty string, `Level.zero`, the empty level
    // list) keep id 0, as they do in a store one thread fills.
    type Ids = fn(&TermMap) -> Vec<u32>;
    let kinds: [(u32, u32, Ids); ORDER_KINDS] = [
        (counts.strs, 1, |m| m.strs.iter().map(|x| x.0).collect()),
        (counts.names, 1, |m| m.names.iter().map(|x| x.0).collect()),
        (counts.levels, 1, |m| m.levels.iter().map(|x| x.0).collect()),
        (counts.level_lists, 1, |m| {
            m.lists.iter().map(|x| x.0).collect()
        }),
        (counts.nats, 0, |m| m.nats.iter().map(|x| x.0).collect()),
        (counts.syntaxes, 0, |m| {
            m.syntaxes.iter().map(|x| x.0).collect()
        }),
        (counts.mdatas, 0, |m| m.mdatas.iter().map(|x| x.0).collect()),
        (counts.exprs, 0, |m| m.exprs.iter().map(|x| x.0).collect()),
    ];
    let mut order = RowOrder {
        store: Default::default(),
        new: Default::default(),
    };
    for (k, (n, preset, ids)) in kinds.into_iter().enumerate() {
        let ids: Vec<Vec<u32>> = par_map(maps.len(), |j| ids(&maps[j]));
        (order.new[k], order.store[k]) = first_occurrence(&ids, n, preset);
    }
    let renumbered: Vec<TermMap> = par_map(maps.len(), |j| {
        let m = &maps[j];
        let at = |k: usize, x: u32| order.new[k][x as usize];
        TermMap {
            strs: m.strs.iter().map(|x| StrId(at(O_STR, x.0))).collect(),
            names: m.names.iter().map(|x| NameId(at(O_NAME, x.0))).collect(),
            levels: m.levels.iter().map(|x| LevelId(at(O_LEVEL, x.0))).collect(),
            lists: m.lists.iter().map(|x| LevelsId(at(O_LIST, x.0))).collect(),
            nats: m.nats.iter().map(|x| NatId(at(O_NAT, x.0))).collect(),
            syntaxes: m
                .syntaxes
                .iter()
                .map(|x| SyntaxId(at(O_SYNTAX, x.0)))
                .collect(),
            mdatas: m.mdatas.iter().map(|x| MDataId(at(O_MDATA, x.0))).collect(),
            exprs: m.exprs.iter().map(|x| ExprId(at(O_EXPR, x.0))).collect(),
        }
    });
    Ok((frozen, order, renumbered))
}

/// The rows `0..n` of one kind of a store numbered by where each first occurs in `ids` (pack `j`'s
/// row `r` holds the store's row `ids[j][r]`; a pack's rows come before the next pack's, in their
/// order), the store's own rows below `preset` keeping their ids: each row's new id (`u32::MAX`
/// for a row no pack holds), and each new id's row.
fn first_occurrence(ids: &[Vec<u32>], n: u32, preset: u32) -> (Vec<u32>, Vec<u32>) {
    use slean_base::concurrency::{par_for, par_map};
    use std::sync::atomic::{AtomicU32, AtomicU64, Ordering::Relaxed};
    let key = |j: usize, r: usize| ((j as u64) << 32) | r as u64;
    let first: Vec<AtomicU64> = (0..n).map(|_| AtomicU64::new(u64::MAX)).collect();
    par_for(ids.len(), |j| {
        for (r, &x) in ids[j].iter().enumerate() {
            if x >= preset {
                first[x as usize].fetch_min(key(j, r), Relaxed);
            }
        }
    });
    let is_first =
        |j: usize, r: usize, x: u32| x >= preset && first[x as usize].load(Relaxed) == key(j, r);
    let counts: Vec<u32> = par_map(ids.len(), |j| {
        let firsts = ids[j]
            .iter()
            .enumerate()
            .filter(|&(r, &x)| is_first(j, r, x));
        firsts.count() as u32
    });
    let mut base = Vec::with_capacity(ids.len());
    let mut next = preset;
    for c in &counts {
        base.push(next);
        next += c;
    }
    let new: Vec<AtomicU32> = (0..n)
        .map(|x| AtomicU32::new(if x < preset { x } else { u32::MAX }))
        .collect();
    par_for(ids.len(), |j| {
        let mut at = base[j];
        for (r, &x) in ids[j].iter().enumerate() {
            if is_first(j, r, x) {
                new[x as usize].store(at, Relaxed);
                at += 1;
            }
        }
    });
    let new: Vec<u32> = new.into_iter().map(AtomicU32::into_inner).collect();
    let mut store = vec![0; next as usize];
    for (x, &y) in new.iter().enumerate() {
        if y != u32::MAX {
            store[y as usize] = x as u32;
        }
    }
    (new, store)
}

/// spec 017 DEC-13: merges `sources` (each a `Module` or `Package` pack, ordered oldest-to-newest)
/// into one `Profile::Package` pack. When two sources hold a module of the same dotted name, the
/// later source wins and the shadowed module's rows, parts, and constants are dropped.
pub fn package_with_overrides<P: std::borrow::Borrow<Pack>>(
    sources: &[P],
    opts: &MergeOptions<'_>,
) -> Result<Vec<u8>> {
    use rustc_hash::FxHashMap;
    // Pass 1: resolve the winning `(src_idx, old_mod_row)` for each dotted module name (last wins).
    let mut winner: FxHashMap<String, (usize, u32)> = FxHashMap::default();
    let mut order: Vec<String> = Vec::new();
    let mut names_by_src: Vec<Vec<String>> = Vec::with_capacity(sources.len());
    for (src_idx, src) in sources.iter().enumerate() {
        let p: &Pack = src.borrow();
        let names = adapter::module_names(p)?;
        for (mod_row, name) in names.iter().enumerate() {
            if !winner.contains_key(name) {
                order.push(name.clone());
            }
            winner.insert(name.clone(), (src_idx, mod_row as u32));
        }
        names_by_src.push(names);
    }
    // Group surviving module rows per source pack.
    let mut keep_by_src: Vec<Vec<u32>> = vec![Vec::new(); sources.len()];
    for name in &order {
        let &(src_idx, mod_row) = &winner[name];
        keep_by_src[src_idx].push(mod_row);
    }

    // The kept packs' terms, interned on threads and numbered as one thread interning them in
    // order would have (spec 017 DEC-13).
    let kept: Vec<&Pack> = (0..sources.len())
        .filter(|&i| !keep_by_src[i].is_empty())
        .map(|i| sources[i].borrow())
        .collect();
    let (frozen, order, maps) = thaw_terms(&kept)?;
    let (values, value_ids) = thaw_values(&kept, &maps)?;
    let (mut maps, mut value_ids) = (maps.into_iter(), value_ids.into_iter());
    let mut lists = ListTable::new();
    let mut decls = DeclTables::default();
    let mut parts: Vec<PartInfo> = Vec::new();
    let mut part_hashes_buf: Vec<u8> = Vec::new();
    let mut all_have_part_hashes = opts.preserve_records;
    let mut merged_traces: crate::lake_traces::Records = crate::lake_traces::Records::new();
    let mut merged_ileans: std::collections::BTreeMap<String, Vec<u8>> =
        std::collections::BTreeMap::new();

    let mut list_buf: Vec<u32> = Vec::new();

    for (src_idx, src) in sources.iter().enumerate() {
        let p: &Pack = src.borrow();
        let keep = &keep_by_src[src_idx];
        if keep.is_empty() {
            continue;
        }
        let terms = maps.next().expect("a kept pack's term ids");
        let m = Map {
            lists: thaw_lists(p, &terms, &mut lists, &mut list_buf)?,
            terms,
            values: value_ids.next().expect("a kept pack's value ids"),
            consts: decls.consts.len() as u32,
            modules: decls.modules.len() as u32,
        };

        let cs = p.consts()?;
        let ms = p.modules()?;
        let own = part_infos(p)?;
        // Group `PartInfo`s by their old module row so we copy only surviving modules' parts and
        // constants (dropping shadowed modules' constants cleanly).
        let mut parts_by_mod: Vec<Vec<PartInfo>> = vec![Vec::new(); ms.len() as usize];
        for q in own {
            if let Some(slot) = parts_by_mod.get_mut(q.module as usize) {
                slot.push(q);
            }
        }
        let ph_slices: Option<Vec<&[u8]>> = if all_have_part_hashes {
            adapter::part_hashes(p).and_then(|b| crate::records::split_part_hashes_records(b).ok())
        } else {
            None
        };

        for &old_mod in keep {
            let new_mod = decls.modules.len() as u32;
            let r = ms.get(old_mod)?;
            let mod_parts = std::mem::take(&mut parts_by_mod[old_mod as usize]);
            let data = mod_parts
                .iter()
                .filter(|q| q.level != Level::Ir as u8)
                .count();
            let mut row = ModuleRow {
                name: m.name(r.name)?,
                imports: opt(&m.values, SectionKind::Value, r.imports)?,
                ..r
            };
            for l in 0..data.min(3) {
                row.entries[l] = opt(&m.values, SectionKind::Value, r.entries[l])?;
            }
            if data > 0 {
                row.extra_const_names = opt(&m.lists, SectionKind::List, r.extra_const_names)?;
            }
            for l in 0..2 {
                row.ir[l] = opt(&m.values, SectionKind::Value, r.ir[l])?;
            }
            for q in mod_parts {
                let c_start = decls.consts.len() as u32;
                for c in q.consts.0..q.consts.1 {
                    let cr = cs.get(c)?;
                    decls.consts.push(ConstRow {
                        name: m.name(cr.name)?,
                        level_params: at(&m.lists, SectionKind::List, cr.level_params)?,
                        ty: m.expr(cr.ty)?,
                        value: if cr.value == NONE {
                            NONE
                        } else {
                            m.expr(cr.value)?
                        },
                        extra: opt(&m.values, SectionKind::Value, cr.extra)?,
                        module: new_mod,
                        ..cr
                    });
                }
                let c_end = decls.consts.len() as u32;
                if (q.level as usize) < 3 {
                    row.consts[q.level as usize] = (c_start, c_end);
                }
                parts.push(PartInfo {
                    imports: opt(&m.values, SectionKind::Value, q.imports)?,
                    entries: opt(&m.values, SectionKind::Value, q.entries)?,
                    extra: opt(&m.lists, SectionKind::List, q.extra)?,
                    consts: (c_start, c_end),
                    module: new_mod,
                    ..q
                });
            }
            decls.modules.push(row);
            if all_have_part_hashes {
                if let Some(slice) = ph_slices
                    .as_ref()
                    .and_then(|v| v.get(old_mod as usize).copied())
                {
                    part_hashes_buf.extend_from_slice(slice);
                } else {
                    all_have_part_hashes = false;
                    part_hashes_buf.clear();
                }
            }
        }

        if let Some(pkg) = opts.pkg_name
            && let Ok((ib, _)) = p.section(SectionKind::Ilean)
            && let Some(sec) = crate::ilean::open(ib)
        {
            let is_pkg_pack = p.profile == Profile::Package as u8;
            let src_names = &names_by_src[src_idx];
            if is_pkg_pack {
                // Keep only surviving modules' `.ilean` entries from a base package pack so
                // shadowed modules are replaced cleanly by later overlays.
                let mut kept_keys: rustc_hash::FxHashSet<String> = rustc_hash::FxHashSet::default();
                for &old_mod in keep {
                    if let Some(name) = src_names.get(old_mod as usize) {
                        let rel = name.replace('.', "/");
                        kept_keys.insert(format!("{pkg}/lib/lean/{rel}.ilean"));
                    }
                }
                for k in sec.keys() {
                    if kept_keys.contains(k)
                        && let Some(bytes) = sec.get(k)
                    {
                        merged_ileans.insert(k.to_owned(), bytes);
                    }
                }
            } else if let Some(&old_mod) = keep.first()
                && let Some(name) = src_names.get(old_mod as usize)
                && let Some(first_key) = sec.keys().next()
                && let Some(bytes) = sec.get(first_key)
            {
                let rel = name.replace('.', "/");
                merged_ileans.insert(format!("{pkg}/lib/lean/{rel}.ilean"), bytes);
            }
        }
        if let Some(pkg) = opts.pkg_name
            && let Ok((tb, _)) = p.section(SectionKind::LakeTraces)
            && let Some(recs) = crate::lake_traces::decode(tb)
        {
            let is_pkg_pack = p.profile == Profile::Package as u8;
            for (k, v) in recs {
                let key = if is_pkg_pack { k } else { format!("{pkg}/{k}") };
                merged_traces.insert(key, v);
            }
        }
    }

    if opts.pkg_name.is_some() {
        for (k, v) in opts.extra_traces {
            merged_traces.insert(k.clone(), v.clone());
        }
    }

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
            // A name's id here is its new one ([`RowOrder`]), and so are its prefix's.
            let last = |n: u32| -> std::result::Result<Last<'_>, PackError> {
                let name = frozen.name(NameId(order.store[O_NAME][n as usize]));
                Ok(match name.view() {
                    NameView::Anonymous => Last::Anonymous,
                    NameView::Str(p, s) => {
                        Last::Str(order.new[O_NAME][p.0 as usize], frozen.str(s))
                    }
                    NameView::Num(p, _) => Last::Num(order.new[O_NAME][p.0 as usize]),
                })
            };
            crate::index::is_name(n, &crate::index::DECL_MAP_EXT, &last).unwrap_or(false)
        },
        &|n| Ok(frozen.name(NameId(order.store[O_NAME][n as usize])).hash()),
    )?;
    let mut sections = crate::terms::sections_renumbered(&frozen, &order);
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
    if all_have_part_hashes && !part_hashes_buf.is_empty() {
        sections.push(adapter::part_hashes_section(part_hashes_buf));
    }
    // spec 017 FR62 / DEC-10 / DEC-13: trailing sections outside `content_id` in exact
    // `[Ilean, LakeTraces]` order (`LakeTraces` is always the last section when present).
    if opts.pkg_name.is_some() {
        if !merged_ileans.is_empty() {
            sections.push(write::Section {
                kind: SectionKind::Ilean,
                level: 0,
                rows: merged_ileans.len() as u64,
                bytes: crate::ilean::encode(&merged_ileans),
            });
        }
        let trace_bytes = if merged_traces.is_empty() {
            Vec::new()
        } else {
            crate::lake_traces::encode(&merged_traces)
        };
        sections.push(write::Section {
            kind: SectionKind::LakeTraces,
            level: 0,
            rows: merged_traces.len() as u64,
            bytes: trace_bytes,
        });
    }
    let toolchain = parts.first().map_or("", |p| p.lean_version.as_str());
    Ok(write::to_bytes(Profile::Package, toolchain, &sections).0)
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
    let mut words: Vec<u64> = Vec::new();
    let mut list_buf: Vec<u32> = Vec::new();
    for p in modules {
        let p: &Pack = p.borrow();
        let terms = TermTables::of(p)?.thaw_into(&mut b)?;
        let m = thaw_pack_tables(
            p,
            terms,
            &mut values,
            &mut lists,
            decls.consts.len() as u32,
            decls.modules.len() as u32,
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
