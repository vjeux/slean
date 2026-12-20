//! [`Local`]: a single-threaded overlay on a [`Frozen`] store.

use crate::hash::lean_string_hash;
use crate::ids::*;
use crate::mdata::{self, KVMap, SyntaxNode};
use crate::node::*;
use crate::store::{BoxEntry, Frozen, ListEntry, StrEntry};
use crate::terms::{Env, Terms, TermsMut, big_nat_hash, levels_hash_flags};
use crate::{EqvMemo, IdTable, SubstMemo};
use hashbrown::HashTable;
use num_bigint::BigUint;

// The name, level, level list and expression indexes are [`IdTable`]s of local indexes under
// 32 bits of their object's hash: a table grows by reading its slots alone, where it read every
// object again for its hash (a cache miss each: the four tables' growth was 2.1% of Mathlib's
// Data/Matrix/Basic), a lookup reads an object only when the hash bits match, and a clear
// empties only the slots written since the last one while they are few.

/// The 32 hash bits an entry keeps of a 64-bit hash.
#[inline(always)]
fn idx_fold(h: u64) -> u32 {
    (h ^ (h >> 32)) as u32
}

/// A per-worker store layered on a shared [`Frozen`] base.
///
/// Interning first looks the object up in the base (without locks), so an object that
/// exists in the base keeps its base id; new objects get local ids (top bit set).
/// [`Local::clear`] drops every local object at once, invalidating local ids.
pub struct Local<'a> {
    base: &'a Frozen,
    names: Vec<NameNode>,
    name_idx: IdTable,
    strs: Vec<StrEntry>,
    str_idx: HashTable<u32>,
    levels: Vec<LevelNode>,
    level_idx: IdTable,
    lists: Vec<ListEntry>,
    list_idx: IdTable,
    exprs: Vec<ExprNode>,
    /// The cold fields of `exprs`, one entry each (spec 014 DEC-20).
    colds: Vec<Cold>,
    expr_idx: IdTable,
    nats: Vec<BoxEntry<BigUint>>,
    nat_idx: HashTable<u32>,
    mdatas: Vec<BoxEntry<KVMap>>,
    mdata_idx: HashTable<u32>,
    syntaxes: Vec<BoxEntry<SyntaxNode>>,
    syntax_idx: HashTable<u32>,
    bytes: Vec<StrEntry>,
    bytes_idx: HashTable<u32>,
    /// The results of the substitutions done in the overlay's terms.
    substs: SubstMemo,
    /// The `Expr.eqv` classes found for the overlay's and the base's terms.
    eqv: EqvMemo,
}

// SAFETY: the raw pointers in the entries point to heap objects owned by this overlay.
unsafe impl Send for Local<'_> {}

#[inline(always)]
fn local_index(id: u32) -> usize {
    (id & !LOCAL_BIT) as usize
}

impl<'a> Local<'a> {
    /// An empty overlay on `base`.
    pub fn new(base: &'a Frozen) -> Local<'a> {
        Local {
            base,
            names: Vec::new(),
            name_idx: IdTable::default(),
            strs: Vec::new(),
            str_idx: HashTable::new(),
            levels: Vec::new(),
            level_idx: IdTable::default(),
            lists: Vec::new(),
            list_idx: IdTable::default(),
            exprs: Vec::new(),
            colds: Vec::new(),
            expr_idx: IdTable::default(),
            nats: Vec::new(),
            nat_idx: HashTable::new(),
            mdatas: Vec::new(),
            mdata_idx: HashTable::new(),
            syntaxes: Vec::new(),
            syntax_idx: HashTable::new(),
            bytes: Vec::new(),
            bytes_idx: HashTable::new(),
            substs: SubstMemo::default(),
            eqv: EqvMemo::default(),
        }
    }

    /// The `Expr.eqv` classes found for the terms (slean-meta-arena's `eqv_key`), kept with them.
    pub fn eqv_memo(&mut self) -> &mut EqvMemo {
        &mut self.eqv
    }

    /// The shared base.
    pub fn base(&self) -> &'a Frozen {
        self.base
    }

    /// The number of local expressions.
    pub fn num_local_exprs(&self) -> usize {
        self.exprs.len()
    }

    /// Whether no object has been added locally (every one interned was the base's).
    pub fn is_empty(&self) -> bool {
        self.names.is_empty()
            && self.strs.is_empty()
            && self.levels.is_empty()
            && self.lists.is_empty()
            && self.exprs.is_empty()
            && self.nats.is_empty()
            && self.mdatas.is_empty()
            && self.syntaxes.is_empty()
            && self.bytes.is_empty()
    }

    /// An estimate of the heap bytes held by local objects.
    pub fn local_bytes(&self) -> usize {
        self.exprs.capacity() * std::mem::size_of::<ExprNode>()
            + self.colds.capacity() * std::mem::size_of::<Cold>()
            + self.expr_idx.bytes()
            + self.levels.capacity() * std::mem::size_of::<LevelNode>()
            + self.names.capacity() * std::mem::size_of::<NameNode>()
    }

    /// Clears the overlay's terms (expressions, big numbers, metadata, syntax) and keeps its
    /// names, strings, levels and level lists, whose ids stay valid.
    pub fn clear_terms(&mut self) {
        self.free_heap(false);
        self.exprs.clear();
        self.colds.clear();
        self.expr_idx.clear();
        self.nats.clear();
        self.nat_idx.clear();
        self.mdatas.clear();
        self.mdata_idx.clear();
        self.syntaxes.clear();
        self.syntax_idx.clear();
        self.bytes.clear();
        self.bytes_idx.clear();
        self.substs.clear();
        self.eqv.clear();
    }

    /// The number of levels added locally.
    pub fn num_local_levels(&self) -> usize {
        self.levels.len()
    }

    /// Drops every local object. Every local id handed out before becomes invalid.
    pub fn clear(&mut self) {
        self.free_heap(true);
        self.names.clear();
        self.name_idx.clear();
        self.strs.clear();
        self.str_idx.clear();
        self.levels.clear();
        self.level_idx.clear();
        self.lists.clear();
        self.list_idx.clear();
        self.exprs.clear();
        self.colds.clear();
        self.expr_idx.clear();
        self.nats.clear();
        self.nat_idx.clear();
        self.mdatas.clear();
        self.mdata_idx.clear();
        self.syntaxes.clear();
        self.syntax_idx.clear();
        self.bytes.clear();
        self.bytes_idx.clear();
        self.substs.clear();
        self.eqv.clear();
    }

    /// [`Local::clear`], then gives back the room a large overlay grew to (spec 014 FR19): a
    /// table with room for more than `4 * keep` entries is made again with room for `keep`, so
    /// that an overlay reused for one declaration after another (a native Meta core's, one per
    /// declaration) holds no more memory after a large declaration than before it, and its next
    /// clear costs what the next declaration used, not the largest one's room.
    pub fn clear_and_shrink(&mut self, keep: usize) {
        self.clear();
        fn vec<T>(v: &mut Vec<T>, keep: usize) {
            if v.capacity() > 4 * keep {
                *v = Vec::with_capacity(keep);
            }
        }
        fn idx<T>(t: &mut HashTable<T>, keep: usize) {
            if t.capacity() > 4 * keep {
                *t = HashTable::with_capacity(keep);
            }
        }
        let keep = keep.max(1);
        vec(&mut self.names, keep);
        self.name_idx.reset(keep);
        vec(&mut self.strs, keep);
        idx(&mut self.str_idx, keep);
        vec(&mut self.levels, keep);
        self.level_idx.reset(keep);
        vec(&mut self.lists, keep);
        self.list_idx.reset(keep);
        vec(&mut self.exprs, keep);
        vec(&mut self.colds, keep);
        self.expr_idx.reset(keep);
        vec(&mut self.nats, keep);
        idx(&mut self.nat_idx, keep);
        vec(&mut self.mdatas, keep);
        idx(&mut self.mdata_idx, keep);
        vec(&mut self.syntaxes, keep);
        idx(&mut self.syntax_idx, keep);
        vec(&mut self.bytes, keep);
        idx(&mut self.bytes_idx, keep);
        if self.substs.len() > 4 * keep {
            self.substs = SubstMemo::default();
        }
        if self.eqv.len() > 4 * keep {
            self.eqv = EqvMemo::default();
        }
    }

    /// Frees the heap objects of the entries about to be cleared: big numbers, metadata and
    /// syntax, and with `all` strings and level lists.
    fn free_heap(&mut self, all: bool) {
        let (strs, lists): (&[StrEntry], &[ListEntry]) = if all {
            (&self.strs, &self.lists)
        } else {
            (&[], &[])
        };
        // SAFETY: the overlay owns these entries; the vectors are cleared right after.
        unsafe {
            for e in strs {
                e.free();
            }
            for e in lists {
                e.free();
            }
            for e in &self.nats {
                e.free();
            }
            for e in &self.mdatas {
                e.free();
            }
            for e in &self.syntaxes {
                e.free();
            }
            for e in &self.bytes {
                e.free();
            }
        }
    }

    fn push<T>(v: &mut Vec<T>, x: T) -> u32 {
        let i = v.len();
        assert!(i < LOCAL_BIT as usize - 1, "slean-term local store is full");
        v.push(x);
        i as u32 | LOCAL_BIT
    }
}

/// An overlay's own entries without its base ([`Local::into_parts`]): kept between sessions on
/// one store, they are put back with [`Local::from_parts`].
#[derive(Default)]
pub struct LocalParts {
    names: Vec<NameNode>,
    name_idx: IdTable,
    strs: Vec<StrEntry>,
    str_idx: HashTable<u32>,
    levels: Vec<LevelNode>,
    level_idx: IdTable,
    lists: Vec<ListEntry>,
    list_idx: IdTable,
    exprs: Vec<ExprNode>,
    /// The cold fields of `exprs`, one entry each (spec 014 DEC-20).
    colds: Vec<Cold>,
    expr_idx: IdTable,
    nats: Vec<BoxEntry<BigUint>>,
    nat_idx: HashTable<u32>,
    mdatas: Vec<BoxEntry<KVMap>>,
    mdata_idx: HashTable<u32>,
    syntaxes: Vec<BoxEntry<SyntaxNode>>,
    syntax_idx: HashTable<u32>,
    bytes: Vec<StrEntry>,
    bytes_idx: HashTable<u32>,
    substs: SubstMemo,
    eqv: EqvMemo,
}

impl Drop for LocalParts {
    fn drop(&mut self) {
        if self.strs.is_empty()
            && self.lists.is_empty()
            && self.nats.is_empty()
            && self.mdatas.is_empty()
            && self.syntaxes.is_empty()
            && self.bytes.is_empty()
        {
            return;
        }
        // An overlay holding them frees their heap entries (its base is not read for that).
        let empty = crate::Store::new().freeze();
        drop(Local::from_parts(&empty, std::mem::take(self)));
    }
}

impl<'a> Local<'a> {
    /// The overlay's own entries, to keep for a later session on the same store
    /// ([`Local::from_parts`]).
    pub fn into_parts(mut self) -> LocalParts {
        LocalParts {
            names: std::mem::take(&mut self.names),
            name_idx: std::mem::replace(&mut self.name_idx, IdTable::spent()),
            strs: std::mem::take(&mut self.strs),
            str_idx: std::mem::take(&mut self.str_idx),
            levels: std::mem::take(&mut self.levels),
            level_idx: std::mem::replace(&mut self.level_idx, IdTable::spent()),
            lists: std::mem::take(&mut self.lists),
            list_idx: std::mem::replace(&mut self.list_idx, IdTable::spent()),
            exprs: std::mem::take(&mut self.exprs),
            colds: std::mem::take(&mut self.colds),
            expr_idx: std::mem::replace(&mut self.expr_idx, IdTable::spent()),
            nats: std::mem::take(&mut self.nats),
            nat_idx: std::mem::take(&mut self.nat_idx),
            mdatas: std::mem::take(&mut self.mdatas),
            mdata_idx: std::mem::take(&mut self.mdata_idx),
            syntaxes: std::mem::take(&mut self.syntaxes),
            syntax_idx: std::mem::take(&mut self.syntax_idx),
            bytes: std::mem::take(&mut self.bytes),
            bytes_idx: std::mem::take(&mut self.bytes_idx),
            substs: std::mem::take(&mut self.substs),
            eqv: std::mem::take(&mut self.eqv),
        }
    }

    /// The overlay `parts` on `base`: the store they were made on, or that store grown since (a
    /// store keeps its ids, spec 014 FR8).
    pub fn from_parts(base: &'a Frozen, mut parts: LocalParts) -> Local<'a> {
        Local {
            base,
            names: std::mem::take(&mut parts.names),
            name_idx: std::mem::replace(&mut parts.name_idx, IdTable::spent()),
            strs: std::mem::take(&mut parts.strs),
            str_idx: std::mem::take(&mut parts.str_idx),
            levels: std::mem::take(&mut parts.levels),
            level_idx: std::mem::replace(&mut parts.level_idx, IdTable::spent()),
            lists: std::mem::take(&mut parts.lists),
            list_idx: std::mem::replace(&mut parts.list_idx, IdTable::spent()),
            exprs: std::mem::take(&mut parts.exprs),
            colds: std::mem::take(&mut parts.colds),
            expr_idx: std::mem::replace(&mut parts.expr_idx, IdTable::spent()),
            nats: std::mem::take(&mut parts.nats),
            nat_idx: std::mem::take(&mut parts.nat_idx),
            mdatas: std::mem::take(&mut parts.mdatas),
            mdata_idx: std::mem::take(&mut parts.mdata_idx),
            syntaxes: std::mem::take(&mut parts.syntaxes),
            syntax_idx: std::mem::take(&mut parts.syntax_idx),
            bytes: std::mem::take(&mut parts.bytes),
            bytes_idx: std::mem::take(&mut parts.bytes_idx),
            substs: std::mem::take(&mut parts.substs),
            eqv: std::mem::take(&mut parts.eqv),
        }
    }
}

impl Drop for Local<'_> {
    fn drop(&mut self) {
        self.free_heap(true);
    }
}

impl Terms for Local<'_> {
    #[inline(always)]
    fn expr(&self, e: ExprId) -> &ExprNode {
        if e.0 & LOCAL_BIT != 0 {
            &self.exprs[local_index(e.0)]
        } else {
            self.base.data.exprs.get(e.0)
        }
    }
    #[inline]
    fn cold(&self, e: ExprId) -> Cold {
        if e.0 & LOCAL_BIT != 0 {
            self.colds[local_index(e.0)]
        } else {
            self.base.data.cold(e.0)
        }
    }
    #[inline(always)]
    fn level(&self, l: LevelId) -> &LevelNode {
        if l.0 & LOCAL_BIT != 0 {
            &self.levels[local_index(l.0)]
        } else {
            self.base.data.levels.get(l.0)
        }
    }
    #[inline(always)]
    fn name(&self, n: NameId) -> &NameNode {
        if n.0 & LOCAL_BIT != 0 {
            &self.names[local_index(n.0)]
        } else {
            self.base.data.names.get(n.0)
        }
    }
    #[inline(always)]
    fn str(&self, s: StrId) -> &str {
        if s.0 & LOCAL_BIT != 0 {
            self.strs[local_index(s.0)].as_str()
        } else {
            self.base.data.str(s)
        }
    }
    #[inline(always)]
    fn bytes(&self, b: BytesId) -> &[u8] {
        if b.0 & LOCAL_BIT != 0 {
            self.bytes[local_index(b.0)].as_bytes()
        } else {
            self.base.data.bytes(b)
        }
    }
    #[inline(always)]
    fn levels(&self, ls: LevelsId) -> &[LevelId] {
        if ls.0 & LOCAL_BIT != 0 {
            self.lists[local_index(ls.0)].as_slice()
        } else {
            self.base.data.levels(ls)
        }
    }
    #[inline(always)]
    fn nat(&self, n: NatId) -> &BigUint {
        if n.0 & LOCAL_BIT != 0 {
            self.nats[local_index(n.0)].get()
        } else {
            self.base.data.nats.get(n.0).get()
        }
    }
    #[inline(always)]
    fn mdata(&self, m: MDataId) -> &KVMap {
        if m.0 & LOCAL_BIT != 0 {
            self.mdatas[local_index(m.0)].get()
        } else {
            self.base.data.mdatas.get(m.0).get()
        }
    }
    #[inline(always)]
    fn syntax(&self, s: SyntaxId) -> &SyntaxNode {
        if s.0 & LOCAL_BIT != 0 {
            self.syntaxes[local_index(s.0)].get()
        } else {
            self.base.data.syntaxes.get(s.0).get()
        }
    }
    #[inline(always)]
    fn str_hash(&self, s: StrId) -> u64 {
        if s.0 & LOCAL_BIT != 0 {
            self.strs[local_index(s.0)].hash
        } else {
            self.base.data.strs.get(s.0).hash
        }
    }
    #[inline(always)]
    fn bytes_hash(&self, b: BytesId) -> u64 {
        if b.0 & LOCAL_BIT != 0 {
            self.bytes[local_index(b.0)].hash
        } else {
            self.base.data.bytes.get(b.0).hash
        }
    }
    #[inline(always)]
    fn levels_info(&self, ls: LevelsId) -> (u64, u8) {
        let e = if ls.0 & LOCAL_BIT != 0 {
            &self.lists[local_index(ls.0)]
        } else {
            self.base.data.lists.get(ls.0)
        };
        (e.hash, e.flags)
    }
    #[inline(always)]
    fn nat_hash(&self, n: NatId) -> u64 {
        if n.0 & LOCAL_BIT != 0 {
            self.nats[local_index(n.0)].hash
        } else {
            self.base.data.nats.get(n.0).hash
        }
    }
    #[inline(always)]
    fn mdata_hash(&self, m: MDataId) -> u64 {
        if m.0 & LOCAL_BIT != 0 {
            self.mdatas[local_index(m.0)].hash
        } else {
            self.base.data.mdatas.get(m.0).hash
        }
    }
    #[inline(always)]
    fn syntax_hash(&self, s: SyntaxId) -> u64 {
        if s.0 & LOCAL_BIT != 0 {
            self.syntaxes[local_index(s.0)].hash
        } else {
            self.base.data.syntaxes.get(s.0).hash
        }
    }
}

impl TermsMut for Local<'_> {
    fn subst_memo(&mut self) -> Option<&mut SubstMemo> {
        Some(&mut self.substs)
    }

    fn intern_str(&mut self, s: &str) -> StrId {
        let hash = lean_string_hash(s);
        if let Some(id) = self.base.find_str(s, hash) {
            return id;
        }
        let strs = &self.strs;
        if let Some(&id) = self
            .str_idx
            .find(hash, |&id| strs[local_index(id)].as_str() == s)
        {
            return StrId(id);
        }
        let id = Self::push(&mut self.strs, StrEntry::new(s));
        let strs = &self.strs;
        self.str_idx
            .insert_unique(hash, id, |&id| strs[local_index(id)].hash);
        StrId(id)
    }

    fn intern_bytes(&mut self, b: &[u8]) -> BytesId {
        let hash = crate::hash::lean_byte_array_hash(b);
        if let Some(id) = self.base.find_bytes(b, hash) {
            return id;
        }
        let bytes = &self.bytes;
        if let Some(&id) = self
            .bytes_idx
            .find(hash, |&id| bytes[local_index(id)].as_bytes() == b)
        {
            return BytesId(id);
        }
        let id = Self::push(&mut self.bytes, StrEntry::new_bytes(b));
        let bytes = &self.bytes;
        self.bytes_idx
            .insert_unique(hash, id, |&id| bytes[local_index(id)].hash);
        BytesId(id)
    }

    fn intern_name(&mut self, v: NameView) -> NameId {
        let node = match v {
            NameView::Anonymous => return NameId::ANONYMOUS,
            NameView::Str(p, s) => NameNode {
                kind: crate::node::NAME_STR,
                prefix: p.0,
                payload: u64::from(s.0),
                hash: crate::hash::name_str_hash(self.name(p).hash, self.str_hash(s)),
            },
            NameView::Num(p, n) => NameNode {
                kind: crate::node::NAME_NUM,
                prefix: p.0,
                payload: n,
                hash: crate::hash::name_num_hash(self.name(p).hash, n),
            },
        };
        let base_children = node.prefix & LOCAL_BIT == 0
            && (node.kind != crate::node::NAME_STR || (node.payload as u32) & LOCAL_BIT == 0);
        if base_children && let Some(id) = self.base.find_name(&node) {
            return id;
        }
        let h = idx_fold(node.hash);
        let names = &self.names;
        match self
            .name_idx
            .find_or_vacant(h, |i| names[i as usize].same(&node))
        {
            Ok(i) => NameId(i | LOCAL_BIT),
            Err(slot) => {
                let id = Self::push(&mut self.names, node);
                self.name_idx.insert_at(slot, h, id & !LOCAL_BIT);
                NameId(id)
            }
        }
    }

    fn intern_level(&mut self, v: LevelView) -> LevelId {
        let node = LevelNode::build(
            v,
            |l| {
                let n = self.level(l);
                (n.hash, n.flags)
            },
            |n| self.name(n).hash,
        );
        let base_children = match node.kind {
            LevelKind::Max | LevelKind::IMax => (node.a | node.b) & LOCAL_BIT == 0,
            _ => node.a & LOCAL_BIT == 0,
        };
        if base_children && let Some(id) = self.base.find_level(&node) {
            return id;
        }
        let h = idx_fold(node.hash);
        let levels = &self.levels;
        match self
            .level_idx
            .find_or_vacant(h, |i| levels[i as usize].same(&node))
        {
            Ok(i) => LevelId(i | LOCAL_BIT),
            Err(slot) => {
                let id = Self::push(&mut self.levels, node);
                self.level_idx.insert_at(slot, h, id & !LOCAL_BIT);
                LevelId(id)
            }
        }
    }

    fn intern_levels(&mut self, ls: &[LevelId]) -> LevelsId {
        let (hash, flags) = levels_hash_flags(self, ls);
        if ls.iter().all(|l| !l.is_local())
            && let Some(id) = self.base.find_levels(ls, hash)
        {
            return id;
        }
        let h = idx_fold(hash);
        let lists = &self.lists;
        match self
            .list_idx
            .find_or_vacant(h, |i| lists[i as usize].as_slice() == ls)
        {
            Ok(i) => LevelsId(i | LOCAL_BIT),
            Err(slot) => {
                let id = Self::push(&mut self.lists, ListEntry::new(ls, hash, flags));
                self.list_idx.insert_at(slot, h, id & !LOCAL_BIT);
                LevelsId(id)
            }
        }
    }

    #[inline]
    fn intern_expr(&mut self, v: ExprView) -> ExprId {
        let (node, cold) = ExprNode::build(v, &Env(&*self));
        let hash = node.hash();
        if node.children_are_base(cold)
            && let Some(id) = self.base.find_expr(&node, cold, hash)
        {
            return id;
        }
        let h = idx_fold(hash);
        let (exprs, colds) = (&self.exprs, &self.colds);
        match self.expr_idx.find_or_vacant(h, |i| {
            exprs[i as usize].same(|| colds[i as usize], &node, cold)
        }) {
            Ok(i) => ExprId(i | LOCAL_BIT),
            Err(slot) => {
                let id = Self::push(&mut self.exprs, node);
                self.colds.push(cold);
                self.expr_idx.insert_at(slot, h, id & !LOCAL_BIT);
                ExprId(id)
            }
        }
    }

    fn intern_big_nat(&mut self, n: BigUint) -> NatId {
        let hash = big_nat_hash(&n);
        if let Some(id) = self.base.find_nat(&n, hash) {
            return id;
        }
        let nats = &self.nats;
        if let Some(&id) = self
            .nat_idx
            .find(hash, |&id| *nats[local_index(id)].get() == n)
        {
            return NatId(id);
        }
        let id = Self::push(&mut self.nats, BoxEntry::new(n, hash));
        let nats = &self.nats;
        self.nat_idx
            .insert_unique(hash, id, |&id| nats[local_index(id)].hash);
        NatId(id)
    }

    fn intern_mdata(&mut self, m: KVMap) -> MDataId {
        let hash = mdata::kvmap_hash(&m, &Env(&*self));
        if let Some(id) = self.base.find_mdata(&m, hash) {
            return id;
        }
        let ms = &self.mdatas;
        if let Some(&id) = self
            .mdata_idx
            .find(hash, |&id| *ms[local_index(id)].get() == m)
        {
            return MDataId(id);
        }
        let id = Self::push(&mut self.mdatas, BoxEntry::new(m, hash));
        let ms = &self.mdatas;
        self.mdata_idx
            .insert_unique(hash, id, |&id| ms[local_index(id)].hash);
        MDataId(id)
    }

    fn intern_syntax(&mut self, s: SyntaxNode) -> SyntaxId {
        let hash = mdata::syntax_hash(&s, &Env(&*self));
        if let Some(id) = self.base.find_syntax(&s, hash) {
            return id;
        }
        let ss = &self.syntaxes;
        if let Some(&id) = self
            .syntax_idx
            .find(hash, |&id| *ss[local_index(id)].get() == s)
        {
            return SyntaxId(id);
        }
        let id = Self::push(&mut self.syntaxes, BoxEntry::new(s, hash));
        let ss = &self.syntaxes;
        self.syntax_idx
            .insert_unique(hash, id, |&id| ss[local_index(id)].hash);
        SyntaxId(id)
    }
}

#[cfg(test)]
mod tests {
    use crate::*;

    /// spec 014 FR1: clearing an overlay's terms keeps its names, levels and level lists (their
    /// ids stay valid and are found again) and drops its expressions; clearing it whole drops
    /// everything.
    #[test]
    fn clearing_the_terms_keeps_the_levels() {
        let base = Store::new().freeze();
        let mut l = base.local();
        let u = l.mk_name_from_dotted("u");
        let p = l.mk_param(u);
        let s = l.mk_succ(p);
        let ls = l.intern_levels(&[s, p]);
        let e = l.mk_sort(s);
        assert!(e.0 & LOCAL_BIT != 0);
        l.clear_terms();
        assert_eq!(l.num_local_exprs(), 0);
        assert_eq!(l.mk_name_from_dotted("u"), u);
        assert_eq!(l.mk_param(u), p);
        assert_eq!(l.mk_succ(p), s);
        assert_eq!(l.intern_levels(&[s, p]), ls);
        assert_eq!(l.levels(ls), &[s, p]);
        let e2 = l.mk_sort(s);
        assert_eq!(l.expr_view(e2), ExprView::Sort(s));
        assert_eq!(l.num_local_exprs(), 1);
        l.clear();
        assert_eq!(l.num_local_levels(), 0);
        assert_eq!(l.num_local_exprs(), 0);
    }

    /// spec 027 FR39: an overlay handed from one question to the next through its parts keeps its
    /// terms (the same ids found again), and the tables left behind in the value it leaves hold
    /// no slots (nothing allocated for them).
    #[test]
    fn an_overlay_handed_over_through_its_parts_keeps_its_terms() {
        let base = Store::new().freeze();
        let mut l = base.local();
        let u = l.mk_name_from_dotted("u.v");
        let p = l.mk_param(u);
        let ls = l.intern_levels(&[p]);
        let e = l.mk_sort(p);
        let parts = l.into_parts();
        let mut l = Local::from_parts(&base, parts);
        assert_eq!(l.mk_name_from_dotted("u.v"), u);
        assert_eq!(l.mk_param(u), p);
        assert_eq!(l.intern_levels(&[p]), ls);
        assert_eq!(l.mk_sort(p), e);
        assert_eq!(l.num_local_exprs(), 1);
        assert_eq!(IdTable::spent().slot_room(), 0);
    }

    /// spec 014 FR19: an overlay reused for one declaration after another gives back the room a
    /// large one grew it to; the base's terms keep their ids and the next declaration's local
    /// terms intern again from the start.
    #[test]
    fn a_cleared_overlay_gives_back_a_large_declarations_room() {
        let store = Store::new();
        let (n, c) = {
            let mut b = store.builder();
            let n = b.mk_name_from_dotted("c");
            (n, b.mk_const(n, LevelsId::EMPTY))
        };
        let base = store.freeze();
        let mut l = base.local();
        let small = l.local_bytes();
        let mut e = c;
        for i in 0..200_000u32 {
            let v = l.mk_fvar(FVarId(i));
            e = l.mk_app(e, v);
        }
        assert!(l.num_local_exprs() >= 200_000);
        let large = l.local_bytes();
        assert!(large > 8 << 20, "{large} bytes for 400,000 terms");
        l.clear_and_shrink(1 << 10);
        assert_eq!(l.num_local_exprs(), 0);
        assert!(
            l.local_bytes() < 1 << 20,
            "{} bytes after the shrink",
            l.local_bytes()
        );
        assert!(small < 1 << 20);
        assert_eq!(l.mk_const(n, LevelsId::EMPTY), c);
        let v = l.mk_fvar(FVarId(0));
        assert_eq!(v.0, LOCAL_BIT);
        assert_eq!(l.expr_view(v), ExprView::FVar(FVarId(0)));
    }
}
