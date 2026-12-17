//! A layout 4 store decoded segment by segment (spec 017 FR40, spec 017 FR49): a module's files need
//! the store's shared table (the objects several of its modules reach, numbered first) and the one
//! segment holding the module's own objects, so that a fill decodes a segment, writes the modules it
//! holds, and drops it; and a process that imports some of a store's modules decodes their segments
//! alone. A delta store's references into its base decode the base the same way.

use super::*;
use std::cell::OnceCell;
use std::sync::Arc;

/// The objects a block of [`Lazy`]'s segment index covers.
const BLOCK: usize = 4096;

/// One decoded segment: its objects `start..start + tags.len()`, in [`Flat`]'s arrays (offsets
/// from the segment's own children and data), its derived fields derived.
pub(super) struct SegData {
    start: usize,
    tags: Vec<u8>,
    kid_at: Vec<u32>,
    kids: Vec<u32>,
    big: FxHashMap<u32, u64>,
    data_at: Vec<u32>,
    data: Vec<u8>,
}

impl SegData {
    fn flat(&self) -> Flat<'_> {
        Flat {
            tags: &self.tags,
            kid_at: &self.kid_at,
            kids: &self.kids,
            big: &self.big,
            data_at: &self.data_at,
            data: &self.data,
        }
    }

    fn holds(&self, id: usize) -> bool {
        id >= self.start && id - self.start < self.tags.len()
    }

    /// The bytes it holds decoded.
    fn bytes(&self) -> usize {
        self.tags.len()
            + 4 * (self.kid_at.len() + self.kids.len() + self.data_at.len())
            + self.data.len()
            + 16 * self.big.len()
    }
}

/// A store decoded segment by segment, each segment when first needed.
pub struct Lazy {
    enc: Arc<Encoded>,
    /// The id of the store's first object (a delta store's base's object count, else 0).
    first: usize,
    blocks: Vec<refcode::Block>,
    segs: Vec<SegStart>,
    shared_end: usize,
    modules: Vec<ModuleParts>,
    /// Per module, the segment holding its own objects (none: it has none, or it is its base's).
    own: Vec<Option<usize>>,
    /// Per module, how many own objects it has.
    own_count: Vec<usize>,
    /// Per segment, the modules whose own objects it holds.
    held: Vec<Vec<usize>>,
    /// Per block of [`BLOCK`] objects from `first`, the segment holding its first object.
    blk: Vec<u32>,
    base: Option<Arc<Lazy>>,
    slots: Vec<Mutex<Option<Arc<SegData>>>>,
}

impl Lazy {
    /// The store `enc`, over `base` when it is a delta store (the base's own `Lazy`).
    pub fn new(enc: Arc<Encoded>, base: Option<Arc<Lazy>>) -> Result<Lazy> {
        let first = enc.base.map_or(0, |b| b.count as usize);
        match (enc.base, &base) {
            (None, None) => {}
            (Some(b), Some(l)) if l.total() == b.count as usize && l.content_id() == b.id => {}
            (Some(_), _) => return Err(corrupt("a delta store decodes over its own base only")),
            (None, Some(_)) => return Err(corrupt("a store that is not a delta store")),
        }
        let blocks = refcode::blocks(&enc.refs)?;
        let Table {
            segs,
            shared_end,
            modules,
        } = module_table(&enc)?;
        check_segments(&enc, &blocks, &segs)?;
        if shared_end < first || shared_end > first + enc.count as usize {
            return Err(corrupt("a shared table outside the store"));
        }
        // Each module's own range: from where the previous one of the store's own ended (the
        // shared table's end, first) to its bound, all in one segment.
        let mut own = Vec::with_capacity(modules.len());
        let mut own_count = Vec::with_capacity(modules.len());
        let mut at = shared_end;
        for m in &modules {
            let end = m.end as usize;
            own_count.push(end.saturating_sub(at.max(first)));
            if end <= first {
                own.push(None);
                continue;
            }
            if end < at {
                return Err(corrupt(
                    "a module whose own objects come before the last\x27s",
                ));
            }
            if end == at {
                own.push(None);
                continue;
            }
            let k = segs.partition_point(|s| s.id <= at) - 1;
            let seg_end = segs.get(k + 1).map_or(first + enc.count as usize, |s| s.id);
            if segs[k].id > at || end > seg_end {
                return Err(corrupt("a module whose own objects are not in one segment"));
            }
            own.push(Some(k));
            at = end;
        }
        let slots = (0..segs.len()).map(|_| Mutex::new(None)).collect();
        let n = enc.count as usize;
        let blk: Vec<u32> = (0..n.div_ceil(BLOCK))
            .map(|b| (segs.partition_point(|s| s.id <= first + b * BLOCK) - 1) as u32)
            .collect();
        let mut held = vec![Vec::new(); segs.len()];
        for (i, k) in own.iter().enumerate() {
            if let Some(k) = *k {
                held[k].push(i);
            }
        }
        Ok(Lazy {
            enc,
            first,
            blocks,
            segs,
            shared_end,
            modules,
            own,
            own_count,
            held,
            blk,
            base,
            slots,
        })
    }

    /// The objects there are: the base's, then the store's.
    fn total(&self) -> usize {
        self.first + self.enc.count as usize
    }

    /// The store's content id.
    pub fn content_id(&self) -> [u8; 16] {
        self.enc.content_id_bytes()
    }

    /// The modules of its table.
    pub fn modules(&self) -> &[ModuleParts] {
        &self.modules
    }

    /// Its base (a delta store's).
    pub fn base(&self) -> Option<&Lazy> {
        self.base.as_deref()
    }

    /// Whether module `i` is its base's (a delta store's unchanged module: its objects the base's).
    pub fn is_base_module(&self, i: usize) -> bool {
        self.modules
            .get(i)
            .is_some_and(|m| (m.end as usize) <= self.first && self.first > 0)
    }

    /// The index of the module `name` in its table.
    pub fn index_of(&self, name: &str) -> Option<usize> {
        self.modules.iter().position(|m| m.name == name)
    }

    /// The segment holding module `i`'s own objects, if it has any in this store.
    pub fn own_segment(&self, i: usize) -> Option<usize> {
        self.own.get(i).copied().flatten()
    }

    /// The modules whose own objects segment `k` holds.
    pub fn held_by(&self, k: usize) -> &[usize] {
        self.held.get(k).map_or(&[], |v| v)
    }

    /// How many of its segments are decoded now.
    pub fn decoded_segments(&self) -> usize {
        self.slots
            .iter()
            .filter(|s| s.lock().unwrap_or_else(|e| e.into_inner()).is_some())
            .count()
    }

    /// Where its shared table ends (its objects before are the ones several of its modules reach).
    pub fn shared_end(&self) -> usize {
        self.shared_end
    }

    /// How many of its segments hold the shared table.
    pub fn shared_segment_count(&self) -> usize {
        self.shared_segments().len()
    }

    /// How many segments it has.
    pub fn segments(&self) -> usize {
        self.segs.len()
    }

    /// The segments of the shared table.
    fn shared_segments(&self) -> std::ops::Range<usize> {
        0..self.segs.partition_point(|s| s.id < self.shared_end)
    }

    /// The segment holding object `id` of the store (not its base's): from its block's, segments
    /// being longer than a block but the last.
    fn seg_of(&self, id: usize) -> Option<usize> {
        if id < self.first || id >= self.total() {
            return None;
        }
        let mut k = self.blk[(id - self.first) / BLOCK] as usize;
        while self.segs.get(k + 1).is_some_and(|s| s.id <= id) {
            k += 1;
        }
        Some(k)
    }

    /// Segment `k`, decoded if it is not.
    fn seg(&self, k: usize) -> Result<Arc<SegData>> {
        let mut slot = self.slots[k].lock().unwrap_or_else(|e| e.into_inner());
        if let Some(s) = &*slot {
            return Ok(s.clone());
        }
        let s = Arc::new(self.decode(k)?);
        *slot = Some(s.clone());
        Ok(s)
    }

    /// Decodes segment `k` if it is not.
    pub fn decode_segment(&self, k: usize) -> Result<()> {
        self.seg(k).map(|_| ())
    }

    /// Drops segment `k` (those using it keep it until they are done).
    pub fn release(&self, k: usize) {
        *self.slots[k].lock().unwrap_or_else(|e| e.into_inner()) = None;
    }

    /// The shared table decoded (its segments in parallel, then derived in order).
    pub fn decode_shared(&self) -> Result<()> {
        use rayon::prelude::*;
        let ks: Vec<usize> = self
            .shared_segments()
            .filter(|&k| {
                self.slots[k]
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .is_none()
            })
            .collect();
        let parsed: Vec<(SegData, Vec<u8>)> = run_on(decode_pool(), || {
            ks.par_iter().map(|&k| self.parse(k)).collect::<Result<_>>()
        })?;
        for (k, (mut sd, codes)) in ks.into_iter().zip(parsed) {
            self.derive_all(&mut sd, &codes)?;
            *self.slots[k].lock().unwrap_or_else(|e| e.into_inner()) = Some(Arc::new(sd));
        }
        Ok(())
    }

    /// How many bytes its decoded segments hold.
    pub fn decoded_bytes(&self) -> usize {
        self.slots
            .iter()
            .filter_map(|s| {
                s.lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .as_ref()
                    .map(|d| d.bytes())
            })
            .sum()
    }

    /// Segment `k` decoded, its derived fields derived: what it references outside it (the shared
    /// table's objects, the base's) decoded first.
    fn decode(&self, k: usize) -> Result<SegData> {
        let (mut sd, codes) = self.parse(k)?;
        self.derive_all(&mut sd, &codes)?;
        Ok(sd)
    }

    /// Segment `k`'s objects, its derived fields left zero, and each object's formula.
    fn parse(&self, k: usize) -> Result<(SegData, Vec<u8>)> {
        let total = self.total();
        let (o, nk, nd) = seg_sizes(&self.enc, &self.segs, &self.blocks, total, k)?;
        let mut sd = SegData {
            start: self.segs[k].id,
            tags: zeroed(o)?,
            kid_at: zeroed(o + 1)?,
            kids: zeroed(nk)?,
            big: FxHashMap::default(),
            data_at: zeroed(o + 1)?,
            data: zeroed(nd)?,
        };
        let (codes, big) = segment_into(
            &self.enc,
            &self.segs,
            &self.blocks,
            total,
            k,
            SegSlices {
                tags: &mut sd.tags,
                kid_at: &mut sd.kid_at[1..],
                kids: &mut sd.kids,
                data_at: &mut sd.data_at[1..],
                data: &mut sd.data,
                kid_base: 0,
                data_base: 0,
            },
        )?;
        sd.big = big.into_iter().collect();
        Ok((sd, codes))
    }

    /// The derived fields of `sd`, in id order: its own objects' come before (an object's children
    /// come before it), the others' are in segments decoded on their own.
    fn derive_all(&self, sd: &mut SegData, codes: &[u8]) -> Result<()> {
        let objs = Objs::new(self);
        for (j, &code) in codes.iter().enumerate() {
            if code == 0 {
                continue;
            }
            let w = {
                let cur = Cur { objs: &objs, sd };
                let fields: Vec<Child<u32>> = sd.flat().kids(j).map(unpack).collect();
                derive(&cur, code, &fields)
                    .ok_or_else(|| corrupt("a derived field that does not derive"))?
            };
            let at = sd.data_at[j] as usize;
            sd.data[at..at + 8].copy_from_slice(&w.to_le_bytes());
        }
        Ok(())
    }

    /// The files of module `i` (`(suffix, bytes)` per part): from the shared table, its own
    /// segment, and what of its base it references.
    pub fn module_files(&self, i: usize) -> Result<Vec<(&'static str, Vec<u8>)>> {
        let mp = self
            .modules
            .get(i)
            .ok_or_else(|| corrupt("no such module"))?;
        files_of(&Objs::new(self), mp, self.own_count[i])
    }
}

/// `n` zeroes, refused (not aborted) when they cannot be had: the sizes a malformed store declares.
fn zeroed<T: Copy + Default>(n: usize) -> Result<Vec<T>> {
    let mut v = Vec::new();
    v.try_reserve_exact(n)
        .map_err(|_| corrupt("a segment too large to decode"))?;
    v.resize(n, T::default());
    Ok(v)
}

/// The checks a decoder makes of a store's segment table against its columns: each segment
/// starts at a block, and the table fits the columns.
pub(super) fn check_segments(
    enc: &Encoded,
    blocks: &[refcode::Block],
    segs: &[SegStart],
) -> Result<()> {
    let total: usize = blocks.iter().map(|b| b.refs).sum();
    let mut before = Vec::with_capacity(blocks.len() + 1);
    before.push(0usize);
    for b in blocks {
        before.push(before.last().unwrap() + b.refs);
    }
    for s in segs {
        if before.get(s.block) != Some(&s.refs) {
            return Err(corrupt("a segment that does not start at a block"));
        }
    }
    if segs
        .first()
        .is_some_and(|s| s.lens != 0 || s.bodies != 0 || s.refs != 0)
        || segs.last().is_some_and(|s| {
            s.lens > enc.lens.len() || s.bodies > enc.bodies.len() || s.refs > total
        })
    {
        return Err(corrupt("a segment table that does not fit the columns"));
    }
    Ok(())
}

/// The objects of a [`Lazy`] store (and its base's), each segment taken from it once by whoever
/// reads through this: what a module's compaction, or a segment's derivation, reads.
struct Objs<'a> {
    lazy: &'a Lazy,
    cells: Vec<OnceCell<Arc<SegData>>>,
    base: Option<Box<Objs<'a>>>,
}

impl<'a> Objs<'a> {
    fn new(lazy: &'a Lazy) -> Objs<'a> {
        Objs {
            lazy,
            cells: (0..lazy.segs.len()).map(|_| OnceCell::new()).collect(),
            base: lazy.base.as_deref().map(|b| Box::new(Objs::new(b))),
        }
    }

    /// Object `id`: its segment and its index there.
    fn at(&self, id: usize) -> Result<(&SegData, usize)> {
        if id < self.lazy.first {
            return self
                .base
                .as_ref()
                .ok_or_else(|| corrupt("an object before the store without a base"))?
                .at(id);
        }
        let k = self
            .lazy
            .seg_of(id)
            .ok_or_else(|| corrupt("a value out of range"))?;
        let cell = &self.cells[k];
        if cell.get().is_none() {
            let _ = cell.set(self.lazy.seg(k)?);
        }
        let s = cell.get().expect("set");
        Ok((s, id - s.start))
    }
}

impl ObjGraph for Objs<'_> {
    type Id = u32;
    fn node(&self, id: u32) -> slean_olean::Result<Node<'_, u32>> {
        let (s, i) = self
            .at(id as usize)
            .map_err(|e| slean_olean::Error::Corrupt(e.to_string()))?;
        node_in(s.flat(), i, id)
    }
}

/// [`Objs`] while segment `sd` is derived: its objects read from it (those before the one being
/// derived are derived already), the others through `objs`.
struct Cur<'a, 'b> {
    objs: &'b Objs<'a>,
    sd: &'b SegData,
}

impl Cur<'_, '_> {
    fn at(&self, c: Child<u32>) -> Option<(Flat<'_>, usize)> {
        let Child::Obj(id) = c else {
            return None;
        };
        let id = id as usize;
        if self.sd.holds(id) {
            return Some((self.sd.flat(), id - self.sd.start));
        }
        let (s, i) = self.objs.at(id).ok()?;
        Some((s.flat(), i))
    }
}

impl Objects for Cur<'_, '_> {
    type Id = u32;
    fn word0(&self, c: Child<u32>) -> Option<u64> {
        let (f, i) = self.at(c)?;
        f.word0(Child::Obj(i as u32))
    }
    fn string(&self, c: Child<u32>) -> Option<&[u8]> {
        let (f, i) = self.at(c)?;
        (f.tags[i] == TAG_STRING).then(|| f.data(i))
    }
    fn nat_low(&self, c: Child<u32>) -> Option<u64> {
        match c {
            Child::Scalar(_) => self.sd.flat().nat_low(c),
            Child::Obj(_) => {
                let (f, i) = self.at(c)?;
                f.nat_low(Child::Obj(i as u32))
            }
        }
    }
    fn ctor(&self, c: Child<u32>) -> Option<(u8, Vec<Child<u32>>)> {
        let (f, i) = self.at(c)?;
        f.ctor(Child::Obj(i as u32))
    }
}
