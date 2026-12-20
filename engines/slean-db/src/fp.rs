//! 128-bit content fingerprints: BLAKE3 truncated to 128 bits over a
//! canonical serialization, with no ids or pointers, so a fingerprint means the same thing in
//! every process and on every machine.
//!
//! Names, levels and expressions are hashed node by node, each node over its own fields and the
//! fingerprints of its children (a Merkle hash), so a fingerprint can be memoized per node id.
//! Binder names, binder infos and metadata are included: they all change elaboration. The
//! [`FP_VERSION`] changes with the serialization.

use rustc_hash::FxHashMap;
use slean_term::{
    BigUint, DataValue, ExprId, ExprView, Frozen, KVMap, LevelId, LevelView, NameId, NameView,
    NatValue, Preresolved, SourceInfo, Substring, SyntaxId, SyntaxNode, Terms,
};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

/// A 128-bit fingerprint: the first 16 bytes of a BLAKE3 hash, little-endian.
pub type Fp = u128;

/// Version of the canonical serialization (stored in the database header's fingerprint
/// section).
pub const FP_VERSION: u32 = 1;

/// BLAKE3-128 of `bytes`.
pub fn fp_bytes(bytes: &[u8]) -> Fp {
    let h = blake3::hash(bytes);
    u128::from_le_bytes(h.as_bytes()[..16].try_into().unwrap())
}

/// A canonical serialization in progress.
#[derive(Default)]
pub struct Buf(pub Vec<u8>);

impl Buf {
    pub fn new(tag: &[u8]) -> Buf {
        Buf(tag.to_vec())
    }
    pub fn u8(&mut self, v: u8) -> &mut Self {
        self.0.push(v);
        self
    }
    pub fn u64(&mut self, v: u64) -> &mut Self {
        self.0.extend_from_slice(&v.to_le_bytes());
        self
    }
    pub fn fp(&mut self, v: Fp) -> &mut Self {
        self.0.extend_from_slice(&v.to_le_bytes());
        self
    }
    /// Length-prefixed bytes.
    pub fn bytes(&mut self, b: &[u8]) -> &mut Self {
        self.u64(b.len() as u64);
        self.0.extend_from_slice(b);
        self
    }
    /// A natural number as its little-endian 64-bit limbs, without leading zero limbs.
    pub fn nat_limbs(&mut self, limbs: &[u64]) -> &mut Self {
        let n = limbs.iter().rposition(|&l| l != 0).map_or(0, |i| i + 1);
        self.u64(n as u64);
        for &l in &limbs[..n] {
            self.u64(l);
        }
        self
    }
    pub fn finish(&self) -> Fp {
        fp_bytes(&self.0)
    }
}

fn nat_value(b: &mut Buf, t: &impl Terms, v: NatValue) {
    match v {
        NatValue::Small(x) => b.nat_limbs(&[x]),
        NatValue::Big(n) => b.nat_limbs(&t.nat(n).to_u64_digits()),
    };
}

fn big_nat(b: &mut Buf, n: &BigUint) {
    b.nat_limbs(&n.to_u64_digits());
}

/// Fingerprint tables of a frozen store, indexed by node id (built in parallel by
/// [`FpTables::build`], or read from a database).
pub struct FpTables<'a> {
    pub names: &'a [Fp],
    pub levels: &'a [Fp],
    pub exprs: &'a [Fp],
}

/// Fingerprints of the nodes of any [`Terms`], memoized; nodes of the base store are looked up
/// in its tables when given.
pub struct Fingerprinter<'a> {
    base: Option<FpTables<'a>>,
    names: FxHashMap<NameId, Fp>,
    levels: FxHashMap<LevelId, Fp>,
    exprs: FxHashMap<ExprId, Fp>,
    syntax: FxHashMap<SyntaxId, Fp>,
}

impl<'a> Fingerprinter<'a> {
    pub fn new(base: Option<FpTables<'a>>) -> Self {
        Fingerprinter {
            base,
            names: FxHashMap::default(),
            levels: FxHashMap::default(),
            exprs: FxHashMap::default(),
            syntax: FxHashMap::default(),
        }
    }

    /// Forget memoized local nodes (after the overlay they came from was cleared).
    pub fn clear(&mut self) {
        self.names.clear();
        self.levels.clear();
        self.exprs.clear();
        self.syntax.clear();
    }

    pub fn name(&mut self, t: &impl Terms, n: NameId) -> Fp {
        if let Some(b) = &self.base
            && !n.is_local()
        {
            return b.names[n.0 as usize];
        }
        if let Some(&f) = self.names.get(&n) {
            return f;
        }
        let f = match t.name_view(n) {
            NameView::Anonymous => name_anonymous(),
            NameView::Str(p, s) => {
                let p = self.name(t, p);
                name_str(p, t.str(s))
            }
            NameView::Num(p, v) => {
                let p = self.name(t, p);
                name_num(p, v)
            }
        };
        self.names.insert(n, f);
        f
    }

    pub fn level(&mut self, t: &impl Terms, l: LevelId) -> Fp {
        if let Some(b) = &self.base
            && !l.is_local()
        {
            return b.levels[l.0 as usize];
        }
        if let Some(&f) = self.levels.get(&l) {
            return f;
        }
        let r = match t.level_view(l) {
            LevelView::Zero => LevelFps::Zero,
            LevelView::Succ(a) => LevelFps::Succ(self.level(t, a)),
            LevelView::Max(a, b) => LevelFps::Max(self.level(t, a), self.level(t, b)),
            LevelView::IMax(a, b) => LevelFps::IMax(self.level(t, a), self.level(t, b)),
            LevelView::Param(n) => LevelFps::Param(self.name(t, n)),
            LevelView::MVar(n) => LevelFps::MVar(self.name(t, n)),
        };
        let f = level_node(r);
        self.levels.insert(l, f);
        f
    }

    fn syntax_fp(&mut self, t: &impl Terms, s: SyntaxId) -> Fp {
        if let Some(&f) = self.syntax.get(&s) {
            return f;
        }
        let node = t.syntax(s).clone();
        let mut b = Buf::new(b"S");
        match &node {
            SyntaxNode::Missing => {
                b.u8(0);
            }
            SyntaxNode::Node { info, kind, args } => {
                b.u8(1);
                source_info(&mut b, t, info);
                b.fp(self.name(t, *kind));
                b.u64(args.len() as u64);
                for &a in args {
                    let f = self.syntax_fp(t, a);
                    b.fp(f);
                }
            }
            SyntaxNode::Atom { info, val } => {
                b.u8(2);
                source_info(&mut b, t, info);
                b.bytes(t.str(*val).as_bytes());
            }
            SyntaxNode::Ident {
                info,
                raw_val,
                val,
                preresolved,
            } => {
                b.u8(3);
                source_info(&mut b, t, info);
                substring(&mut b, t, raw_val);
                b.fp(self.name(t, *val));
                b.u64(preresolved.len() as u64);
                for p in preresolved {
                    match p {
                        Preresolved::Namespace(n) => {
                            b.u8(0).fp(self.name(t, *n));
                        }
                        Preresolved::Decl(n, fields) => {
                            b.u8(1).fp(self.name(t, *n)).u64(fields.len() as u64);
                            for &f in fields {
                                b.bytes(t.str(f).as_bytes());
                            }
                        }
                    }
                }
            }
        }
        let f = b.finish();
        self.syntax.insert(s, f);
        f
    }

    fn kvmap(&mut self, t: &impl Terms, m: &KVMap) -> Fp {
        let mut b = Buf::new(b"M");
        b.u64(m.0.len() as u64);
        for (k, v) in &m.0 {
            b.fp(self.name(t, *k));
            match v {
                DataValue::String(s) => {
                    b.u8(0).bytes(t.str(*s).as_bytes());
                }
                DataValue::Bool(x) => {
                    b.u8(1).u8(u8::from(*x));
                }
                DataValue::Name(n) => {
                    b.u8(2).fp(self.name(t, *n));
                }
                DataValue::Nat(n) => {
                    b.u8(3);
                    nat_value(&mut b, t, *n);
                }
                DataValue::Int { neg, mag } => {
                    b.u8(4).u8(u8::from(*neg));
                    nat_value(&mut b, t, *mag);
                }
                DataValue::Syntax(s) => {
                    let f = self.syntax_fp(t, *s);
                    b.u8(5).fp(f);
                }
            }
        }
        b.finish()
    }

    /// The fingerprint of an expression (iterative: proofs can be very deep).
    pub fn expr(&mut self, t: &impl Terms, e: ExprId) -> Fp {
        let mut stack = vec![e];
        while let Some(&x) = stack.last() {
            if self.known(x).is_some() {
                stack.pop();
                continue;
            }
            let mut pending = false;
            for c in expr_children(t.expr_view(x)).into_iter().flatten() {
                if self.known(c).is_none() {
                    stack.push(c);
                    pending = true;
                }
            }
            if pending {
                continue;
            }
            stack.pop();
            let f = self.expr_node(t, x);
            self.exprs.insert(x, f);
        }
        self.known(e).unwrap()
    }

    fn known(&self, e: ExprId) -> Option<Fp> {
        if let Some(b) = &self.base
            && !e.is_local()
        {
            return Some(b.exprs[e.0 as usize]);
        }
        self.exprs.get(&e).copied()
    }

    /// One node, its children known.
    fn expr_node(&mut self, t: &impl Terms, e: ExprId) -> Fp {
        let v = t.expr_view(e);
        let child = |s: &Self, c: ExprId| s.known(c).expect("children first");
        match v {
            ExprView::MData(m, b) => {
                let m = t.mdata(m).clone();
                let mf = self.kvmap(t, &m);
                let bf = child(self, b);
                Buf::new(b"E").u8(11).fp(mf).fp(bf).finish()
            }
            _ => {
                // Names and levels first, then the node.
                let mut names = Vec::new();
                let mut levels = Vec::new();
                expr_refs(t, v, &mut |n| names.push(n), &mut |l| levels.push(l));
                let names: FxHashMap<NameId, Fp> =
                    names.into_iter().map(|n| (n, self.name(t, n))).collect();
                let levels: FxHashMap<LevelId, Fp> =
                    levels.into_iter().map(|l| (l, self.level(t, l))).collect();
                let mut b = Buf::new(b"E");
                expr_fields(
                    &mut b,
                    t,
                    v,
                    |c| child(self, c),
                    &mut |n| names[&n],
                    &mut |l| levels[&l],
                );
                b.finish()
            }
        }
    }
}

fn source_info(b: &mut Buf, t: &impl Terms, i: &SourceInfo) {
    match i {
        SourceInfo::Original {
            leading,
            pos,
            trailing,
            end_pos,
        } => {
            b.u8(0);
            substring(b, t, leading);
            b.u64(*pos);
            substring(b, t, trailing);
            b.u64(*end_pos);
        }
        SourceInfo::Synthetic {
            pos,
            end_pos,
            canonical,
        } => {
            b.u8(1).u64(*pos).u64(*end_pos).u8(u8::from(*canonical));
        }
        SourceInfo::None => {
            b.u8(2);
        }
    }
}

fn substring(b: &mut Buf, t: &impl Terms, s: &Substring) {
    b.bytes(t.str(s.str).as_bytes()).u64(s.start).u64(s.stop);
}

pub fn name_anonymous() -> Fp {
    Buf::new(b"N").u8(0).finish()
}

// The name fingerprints hash their serialization as it streams (the bytes `Buf` would hold,
// without allocating it): millions are computed in parallel when a database is built or unpacked.

pub fn name_str(prefix: Fp, s: &str) -> Fp {
    let mut h = blake3::Hasher::new();
    h.update(b"N\x01");
    h.update(&prefix.to_le_bytes());
    h.update(&(s.len() as u64).to_le_bytes());
    h.update(s.as_bytes());
    u128::from_le_bytes(h.finalize().as_bytes()[..16].try_into().unwrap())
}

pub fn name_num(prefix: Fp, v: u64) -> Fp {
    let mut h = blake3::Hasher::new();
    h.update(b"N\x02");
    h.update(&prefix.to_le_bytes());
    h.update(&v.to_le_bytes());
    u128::from_le_bytes(h.finalize().as_bytes()[..16].try_into().unwrap())
}

/// The fingerprint of a dotted name (each component a string).
pub fn name_dotted(s: &str) -> Fp {
    s.split('.').fold(name_anonymous(), name_str)
}

/// A level node with its children's fingerprints.
enum LevelFps {
    Zero,
    Succ(Fp),
    Max(Fp, Fp),
    IMax(Fp, Fp),
    Param(Fp),
    MVar(Fp),
}

fn level_node(v: LevelFps) -> Fp {
    let mut b = Buf::new(b"L");
    match v {
        LevelFps::Zero => b.u8(0),
        LevelFps::Succ(a) => b.u8(1).fp(a),
        LevelFps::Max(x, y) => b.u8(2).fp(x).fp(y),
        LevelFps::IMax(x, y) => b.u8(3).fp(x).fp(y),
        LevelFps::Param(n) => b.u8(4).fp(n),
        LevelFps::MVar(n) => b.u8(5).fp(n),
    };
    b.finish()
}

/// The expression children of a node (metadata maps and binder names are not expressions).
fn expr_children(v: ExprView) -> [Option<ExprId>; 3] {
    match v {
        ExprView::App(f, a) => [Some(f), Some(a), None],
        ExprView::Lam(_, d, b, _) | ExprView::Pi(_, d, b, _) => [Some(d), Some(b), None],
        ExprView::Let(_, ty, v, b, _) => [Some(ty), Some(v), Some(b)],
        ExprView::MData(_, b) | ExprView::Proj(_, _, b) => [Some(b), None, None],
        _ => [None, None, None],
    }
}

/// Every field of an expression node but metadata maps.
fn expr_fields(
    b: &mut Buf,
    t: &impl Terms,
    v: ExprView,
    child: impl Fn(ExprId) -> Fp,
    name: &mut impl FnMut(NameId) -> Fp,
    level: &mut impl FnMut(LevelId) -> Fp,
) {
    match v {
        ExprView::BVar(i) => {
            b.u8(0).u64(u64::from(i));
        }
        ExprView::FVar(f) => {
            b.u8(1).u64(u64::from(f.0));
        }
        ExprView::MVar(n) => {
            b.u8(2).fp(name(n));
        }
        ExprView::Sort(l) => {
            b.u8(3).fp(level(l));
        }
        ExprView::Const(n, ls) => {
            b.u8(4).fp(name(n));
            let ls = t.levels(ls);
            b.u64(ls.len() as u64);
            for &l in ls {
                b.fp(level(l));
            }
        }
        ExprView::App(f, a) => {
            b.u8(5).fp(child(f)).fp(child(a));
        }
        ExprView::Lam(n, d, body, bi) => {
            b.u8(6)
                .fp(name(n))
                .u8(bi as u8)
                .fp(child(d))
                .fp(child(body));
        }
        ExprView::Pi(n, d, body, bi) => {
            b.u8(7)
                .fp(name(n))
                .u8(bi as u8)
                .fp(child(d))
                .fp(child(body));
        }
        ExprView::Let(n, ty, val, body, nondep) => {
            b.u8(8)
                .fp(name(n))
                .u8(u8::from(nondep))
                .fp(child(ty))
                .fp(child(val))
                .fp(child(body));
        }
        ExprView::NatSmall(x) => {
            b.u8(9).nat_limbs(&[x]);
        }
        ExprView::NatBig(n) => {
            b.u8(9);
            big_nat(b, t.nat(n));
        }
        ExprView::Str(s) => {
            b.u8(10).bytes(t.str(s).as_bytes());
        }
        ExprView::ByteArray(bs) => {
            b.u8(11).bytes(t.bytes(bs));
        }
        ExprView::Proj(s, i, e) => {
            b.u8(12).fp(name(s)).u64(u64::from(i)).fp(child(e));
        }
        ExprView::MData(..) => unreachable!("metadata is hashed by the caller"),
    }
}

/// A table filled concurrently: a slot is written once its value is known (two threads may
/// compute the same slot; they write the same value).
struct SharedFps {
    lo: Vec<AtomicU64>,
    hi: Vec<AtomicU64>,
    done: Vec<AtomicBool>,
}

impl SharedFps {
    fn new(n: usize) -> Self {
        let s = SharedFps {
            lo: (0..n).map(|_| AtomicU64::new(0)).collect(),
            hi: (0..n).map(|_| AtomicU64::new(0)).collect(),
            done: (0..n).map(|_| AtomicBool::new(false)).collect(),
        };
        // The zeroed vectors come from fresh pages: fault them in here, one store per page, so
        // that the parallel workers do not all fault on first touch (with 166 threads, unpacking
        // `Lean`'s names spent 60% of its time on the page table lock).
        for i in (0..n).step_by(4096 / 8) {
            s.lo[i].store(0, Ordering::Relaxed);
            s.hi[i].store(0, Ordering::Relaxed);
        }
        for i in (0..n).step_by(4096) {
            s.done[i].store(false, Ordering::Relaxed);
        }
        s
    }
    fn get(&self, i: u32) -> Option<Fp> {
        let i = i as usize;
        self.done[i].load(Ordering::Acquire).then(|| {
            u128::from(self.lo[i].load(Ordering::Relaxed))
                | (u128::from(self.hi[i].load(Ordering::Relaxed)) << 64)
        })
    }
    fn set(&self, i: u32, f: Fp) {
        let i = i as usize;
        self.lo[i].store(f as u64, Ordering::Relaxed);
        self.hi[i].store((f >> 64) as u64, Ordering::Relaxed);
        self.done[i].store(true, Ordering::Release);
    }
    fn into_vec(self) -> Vec<Fp> {
        self.lo
            .into_iter()
            .zip(self.hi)
            .map(|(l, h)| u128::from(l.into_inner()) | (u128::from(h.into_inner()) << 64))
            .collect()
    }
}

/// Owned fingerprint tables of a frozen store.
pub struct OwnedFpTables {
    pub names: Vec<Fp>,
    pub levels: Vec<Fp>,
    pub exprs: Vec<Fp>,
}

impl OwnedFpTables {
    pub fn view(&self) -> FpTables<'_> {
        FpTables {
            names: &self.names,
            levels: &self.levels,
            exprs: &self.exprs,
        }
    }

    /// Fingerprint every node of `t`, in parallel.
    pub fn build(t: &Frozen) -> OwnedFpTables {
        let counts = t.counts();
        let names = name_fps(t);
        OwnedFpTables::build_over_names(t, names, counts)
    }
}

/// The fingerprint of every name of `t` (by id), in parallel: what a database's `FP_NAMES` holds.
pub fn name_fps(t: &Frozen) -> Vec<Fp> {
    use rayon::prelude::*;
    let counts = t.counts();
    {
        // Names: parents first.
        let names = SharedFps::new(counts.names as usize);
        (0..counts.names)
            .into_par_iter()
            .for_each_init(Vec::new, |stack, i| {
                stack.clear();
                stack.push(NameId(i));
                while let Some(&n) = stack.last() {
                    if names.get(n.0).is_some() {
                        stack.pop();
                        continue;
                    }
                    let f = match t.name_view(n) {
                        NameView::Anonymous => Some(name_anonymous()),
                        NameView::Str(p, s) => names.get(p.0).map(|p| name_str(p, t.str(s))),
                        NameView::Num(p, v) => names.get(p.0).map(|p| name_num(p, v)),
                    };
                    match f {
                        Some(f) => {
                            names.set(n.0, f);
                            stack.pop();
                        }
                        None => match t.name_view(n) {
                            NameView::Str(p, _) | NameView::Num(p, _) => stack.push(p),
                            NameView::Anonymous => unreachable!(),
                        },
                    }
                }
            });
        names.into_vec()
    }
}

impl OwnedFpTables {
    /// [`OwnedFpTables::build`]'s levels and expressions, over the names' fingerprints.
    fn build_over_names(
        t: &Frozen,
        names: Vec<Fp>,
        counts: slean_term::TermCounts,
    ) -> OwnedFpTables {
        use rayon::prelude::*;
        // Levels.
        let levels = SharedFps::new(counts.levels as usize);
        (0..counts.levels).into_par_iter().for_each(|i| {
            let mut stack = vec![LevelId(i)];
            while let Some(&l) = stack.last() {
                if levels.get(l.0).is_some() {
                    stack.pop();
                    continue;
                }
                let v = t.level_view(l);
                let kids: [Option<LevelId>; 2] = match v {
                    LevelView::Succ(a) => [Some(a), None],
                    LevelView::Max(a, b) | LevelView::IMax(a, b) => [Some(a), Some(b)],
                    _ => [None, None],
                };
                let missing: Vec<LevelId> = kids
                    .into_iter()
                    .flatten()
                    .filter(|k| levels.get(k.0).is_none())
                    .collect();
                if missing.is_empty() {
                    let lv = |x: LevelId| levels.get(x.0).unwrap();
                    let f = level_node(match v {
                        LevelView::Zero => LevelFps::Zero,
                        LevelView::Succ(a) => LevelFps::Succ(lv(a)),
                        LevelView::Max(a, b) => LevelFps::Max(lv(a), lv(b)),
                        LevelView::IMax(a, b) => LevelFps::IMax(lv(a), lv(b)),
                        LevelView::Param(n) => LevelFps::Param(names[n.0 as usize]),
                        LevelView::MVar(n) => LevelFps::MVar(names[n.0 as usize]),
                    });
                    levels.set(l.0, f);
                    stack.pop();
                } else {
                    stack.extend(missing);
                }
            }
        });
        let levels = levels.into_vec();
        // Expressions.
        let exprs = SharedFps::new(counts.exprs as usize);
        (0..counts.exprs).into_par_iter().for_each_init(
            || Fingerprinter::new(None),
            |fper, i| {
                if t.expr(ExprId(i)).is_hole() {
                    return;
                }
                let mut stack = vec![ExprId(i)];
                while let Some(&e) = stack.last() {
                    if exprs.get(e.0).is_some() {
                        stack.pop();
                        continue;
                    }
                    let v = t.expr_view(e);
                    let mut pending = false;
                    for c in expr_children(v).into_iter().flatten() {
                        if exprs.get(c.0).is_none() {
                            stack.push(c);
                            pending = true;
                        }
                    }
                    if pending {
                        continue;
                    }
                    stack.pop();
                    let child = |c: ExprId| exprs.get(c.0).unwrap();
                    let f = match v {
                        ExprView::MData(m, b) => {
                            let mf = fper.kvmap(t, t.mdata(m));
                            Buf::new(b"E").u8(11).fp(mf).fp(child(b)).finish()
                        }
                        _ => {
                            let mut b = Buf::new(b"E");
                            expr_fields(
                                &mut b,
                                t,
                                v,
                                child,
                                &mut |n| names[n.0 as usize],
                                &mut |l| levels[l.0 as usize],
                            );
                            b.finish()
                        }
                    };
                    exprs.set(e.0, f);
                }
            },
        );
        OwnedFpTables {
            names,
            levels,
            exprs: exprs.into_vec(),
        }
    }
}

/// The names and levels an expression node refers to directly.
fn expr_refs(
    t: &impl Terms,
    v: ExprView,
    name: &mut impl FnMut(NameId),
    level: &mut impl FnMut(LevelId),
) {
    match v {
        ExprView::MVar(n) => name(n),
        ExprView::Sort(l) => level(l),
        ExprView::Const(n, ls) => {
            name(n);
            for &l in t.levels(ls) {
                level(l);
            }
        }
        ExprView::Lam(n, ..) | ExprView::Pi(n, ..) | ExprView::Let(n, ..) => name(n),
        ExprView::Proj(s, ..) => name(s),
        _ => {}
    }
}

/// The interface and body fingerprints of a constant (`ABSENT` = 0 for a constant without a
/// body). The body of a definition or opaque constant is part of its interface (whoever sees
/// this version of the constant can unfold it); a theorem's proof is not. `expr` gives the
/// fingerprints of its terms; `proof` is a theorem's proof fingerprint (its value in `ci` is a
/// placeholder in the database build).
pub fn constant_fps(
    ci: &slean_olean::decode::ConstantInfo<NameId, ExprId>,
    mut name: impl FnMut(NameId) -> Fp,
    mut expr: impl FnMut(ExprId) -> Fp,
    proof: Option<Fp>,
) -> (Fp, Fp) {
    use slean_olean::decode::{ConstantInfo, ReducibilityHints};
    let cv = ci.cv();
    let mut b = Buf::new(b"C");
    let kind = match ci {
        ConstantInfo::Axiom { .. } => 0,
        ConstantInfo::Defn { .. } => 1,
        ConstantInfo::Thm { .. } => 2,
        ConstantInfo::Opaque { .. } => 3,
        ConstantInfo::Quot { .. } => 4,
        ConstantInfo::Induct { .. } => 5,
        ConstantInfo::Ctor { .. } => 6,
        ConstantInfo::Rec { .. } => 7,
    };
    b.u8(kind)
        .fp(name(cv.name))
        .u64(cv.level_params.len() as u64);
    for &p in &cv.level_params {
        b.fp(name(p));
    }
    b.fp(expr(cv.ty));
    let mut list = |b: &mut Buf, ns: &[NameId]| {
        b.u64(ns.len() as u64);
        for &n in ns {
            b.fp(name(n));
        }
    };
    let body = match ci {
        ConstantInfo::Axiom { is_unsafe, .. } => {
            b.u8(u8::from(*is_unsafe));
            None
        }
        ConstantInfo::Defn {
            value,
            hints,
            safety,
            all,
            ..
        } => {
            match hints {
                ReducibilityHints::Opaque => b.u8(0).u64(0),
                ReducibilityHints::Abbrev => b.u8(1).u64(0),
                ReducibilityHints::Regular(h) => b.u8(2).u64(u64::from(*h)),
            };
            b.u8(*safety as u8);
            list(&mut b, all);
            let v = expr(*value);
            b.fp(v);
            Some(v)
        }
        ConstantInfo::Thm { value, all, .. } => {
            list(&mut b, all);
            Some(proof.unwrap_or_else(|| expr(*value)))
        }
        ConstantInfo::Opaque {
            value,
            is_unsafe,
            all,
            ..
        } => {
            b.u8(u8::from(*is_unsafe));
            list(&mut b, all);
            let v = expr(*value);
            b.fp(v);
            Some(v)
        }
        ConstantInfo::Quot { kind, .. } => {
            b.u8(*kind as u8);
            None
        }
        ConstantInfo::Induct {
            num_params,
            num_indices,
            all,
            ctors,
            num_nested,
            is_rec,
            is_unsafe,
            is_impredicative,
            is_k,
            has_projections,
            has_eta,
            has_large_elim,
            ..
        } => {
            b.u64(*num_params).u64(*num_indices);
            list(&mut b, all);
            list(&mut b, ctors);
            b.u64(*num_nested)
                .u8(u8::from(*is_rec))
                .u8(u8::from(*is_unsafe))
                .u8(u8::from(*is_impredicative))
                .u8(u8::from(*is_k))
                .u8(u8::from(*has_projections))
                .u8(u8::from(*has_eta))
                .u8(u8::from(*has_large_elim));
            None
        }
        ConstantInfo::Ctor {
            induct,
            cidx,
            num_params,
            num_fields,
            is_unsafe,
            ..
        } => {
            let i = name(*induct);
            b.fp(i)
                .u64(*cidx)
                .u64(*num_params)
                .u64(*num_fields)
                .u8(u8::from(*is_unsafe));
            None
        }
        ConstantInfo::Rec {
            all,
            num_params,
            num_indices,
            num_motives,
            num_minors,
            rules,
            k,
            is_unsafe,
            ..
        } => {
            list(&mut b, all);
            b.u64(*num_params)
                .u64(*num_indices)
                .u64(*num_motives)
                .u64(*num_minors)
                .u64(rules.len() as u64);
            for r in rules {
                let c = name(r.ctor);
                let rhs = expr(r.rhs);
                b.fp(c).u64(r.nfields).fp(rhs);
            }
            b.u8(u8::from(*k)).u8(u8::from(*is_unsafe));
            None
        }
    };
    let body = body.map_or(0, |v| Buf::new(b"B").fp(v).finish());
    (b.finish(), body)
}

/// The fingerprint of an `.olean` object graph rooted at `p`, without typed decoders: per object
/// its kind, tag and fields (scalar bytes as stored, children by fingerprint; a boxed scalar by
/// its value). `memo` caches objects by address within one image.
pub fn object_fp(
    img: &slean_olean::Image,
    p: slean_olean::Ptr,
    memo: &mut FxHashMap<u64, Fp>,
) -> crate::Result<Fp> {
    use slean_olean::image::*;
    let leaf = |p: slean_olean::Ptr| -> Option<Fp> {
        p.unbox().map(|v| Buf::new(b"O").u8(0).u64(v).finish())
    };
    if let Some(f) = leaf(p) {
        return Ok(f);
    }
    let mut stack = vec![p];
    while let Some(&q) = stack.last() {
        if memo.contains_key(&q.0) {
            stack.pop();
            continue;
        }
        let o = img
            .obj(q)
            .map_err(|e| crate::Error::Corrupt(e.to_string()))?;
        let kids = o.children();
        let mut pending = false;
        for &c in &kids {
            if c.unbox().is_none() && !memo.contains_key(&c.0) {
                stack.push(c);
                pending = true;
            }
        }
        if pending {
            continue;
        }
        stack.pop();
        let kid = |c: slean_olean::Ptr| leaf(c).unwrap_or_else(|| memo[&c.0]);
        let corrupt = |e: slean_olean::Error| crate::Error::Corrupt(e.to_string());
        let mut b = Buf::new(b"O");
        match o.tag() {
            0..=TAG_MAX_CTOR => {
                b.u8(1).u8(o.tag()).u64(kids.len() as u64);
                for &c in &kids {
                    b.fp(kid(c));
                }
                b.bytes(o.scalars());
            }
            TAG_ARRAY => {
                b.u8(2).u64(kids.len() as u64);
                for &c in &kids {
                    b.fp(kid(c));
                }
            }
            TAG_SCALAR_ARRAY => {
                let (elem, bytes) = o.sarray().map_err(corrupt)?;
                b.u8(3).u64(elem as u64).bytes(bytes);
            }
            TAG_STRING => {
                b.u8(4).bytes(o.str().map_err(corrupt)?.as_bytes());
            }
            TAG_MPZ => {
                let (neg, limbs) = o.mpz_limbs().map_err(corrupt)?;
                b.u8(5).u8(u8::from(neg)).nat_limbs(&limbs);
            }
            TAG_THUNK | TAG_TASK | TAG_REF => {
                b.u8(6).u8(o.tag()).fp(kid(kids[0]));
            }
            t => {
                return Err(crate::Error::Corrupt(format!(
                    "no fingerprint for an object of tag {t} at {q:?}"
                )));
            }
        }
        memo.insert(q.0, b.finish());
    }
    Ok(memo[&p.0])
}

/// The fingerprint of one module's entries of one extension, in order.
pub fn ext_entries_fp(ext: Fp, entries: &[Fp]) -> Fp {
    let mut b = Buf::new(b"X");
    b.fp(ext).u64(entries.len() as u64);
    for &e in entries {
        b.fp(e);
    }
    b.finish()
}

/// The fingerprint of a discrimination-tree key (`K`: 0 star, 1 other, 2 literal (0 nat: limbs,
/// 1 string: bytes), 3 fvar: name, arity, 4 const: name, arity, 5 arrow, 6 proj: structure name,
/// index, arity).
pub fn key_fp(t: &impl Terms, names: &[Fp], k: &crate::dtree::KeyRec) -> Fp {
    use crate::dtree::*;
    let mut b = Buf::new(b"K");
    match k.kind {
        K_STAR => b.u8(0),
        K_OTHER => b.u8(1),
        K_ARROW => b.u8(5),
        K_LIT => match k.lit {
            0 => b
                .u8(2)
                .u8(0)
                .nat_limbs(&[u64::from(k.a) | u64::from(k.b) << 32]),
            1 => {
                b.u8(2).u8(0);
                big_nat(&mut b, t.nat(slean_term::NatId(k.a)));
                &mut b
            }
            _ => b
                .u8(2)
                .u8(1)
                .bytes(t.str(slean_term::StrId(k.a)).as_bytes()),
        },
        K_FVAR => b.u8(3).fp(names[k.a as usize]).u64(u64::from(k.b)),
        K_CONST => b.u8(4).fp(names[k.a as usize]).u64(u64::from(k.b)),
        _ => b
            .u8(6)
            .fp(names[k.a as usize])
            .u64(u64::from(k.b))
            .u64(u64::from(k.c)),
    };
    b.finish()
}

/// The Merkle fingerprint of a trie node from its parts (`T`: key, values, children, each list
/// in order).
pub fn trie_node_fp(key: Fp, values: &[Fp], children: &[Fp]) -> Fp {
    let mut b = Buf::new(b"T");
    b.fp(key).u64(values.len() as u64);
    for &v in values {
        b.fp(v);
    }
    b.u64(children.len() as u64);
    for &c in children {
        b.fp(c);
    }
    b.finish()
}

/// The fingerprint of a whole tree from its roots' fingerprints in fold order (`R`).
pub fn trie_roots_fp(roots: &[Fp]) -> Fp {
    let mut b = Buf::new(b"R");
    b.u64(roots.len() as u64);
    for &r in roots {
        b.fp(r);
    }
    b.finish()
}
