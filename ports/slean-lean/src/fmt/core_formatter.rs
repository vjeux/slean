//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Core/Formatter.lean`
//! (Copyright Lean FRO, Apache 2.0): optimal pretty-expressive printer DP engine
//! (`Doc.preprocess`, `Measure`, skyline `MeasureSet`, defunctionalized `TaintedMeasure`,
//! memoized `Resolver`, `DefaultCost`, and `format?`).

#![forbid(unsafe_code)]

use crate::fmt::core_basic::{self as cb, FmtDoc};
use lean_obj::{LString, Nat, Obj, Value as _};
use lean_types::Option as LOption;
use lean_types::OptionApi as _;
use lean_types::init::prelude::Except;
use lean_types::lean::fmt::core::basic::{Assertion, AssertionApi as _};
use lean_types::lean::fmt::core::formatter::{DefaultCost, DefaultCostApi as _, FormattingError};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

// ---- Cost value (5-tuple matching `DefaultCost`) ----

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CostVal {
    pub failure_fallback_penalty: u128,
    pub overflow_cost: u128,
    pub overflow_fallback_penalty: u128,
    pub height_cost: u128,
    pub height_fallback_penalty: u128,
}

impl CostVal {
    pub const ZERO: Self = Self {
        failure_fallback_penalty: 0,
        overflow_cost: 0,
        overflow_fallback_penalty: 0,
        height_cost: 0,
        height_fallback_penalty: 0,
    };

    pub fn from_lean(c: &DefaultCost) -> Self {
        Self {
            failure_fallback_penalty: c.failure_fallback_penalty().to_u64().unwrap_or(u64::MAX)
                as u128,
            overflow_cost: c.overflow_cost().to_u64().unwrap_or(u64::MAX) as u128,
            overflow_fallback_penalty: c.overflow_fallback_penalty().to_u64().unwrap_or(u64::MAX)
                as u128,
            height_cost: c.height_cost().to_u64().unwrap_or(u64::MAX) as u128,
            height_fallback_penalty: c.height_fallback_penalty().to_u64().unwrap_or(u64::MAX)
                as u128,
        }
    }

    #[inline]
    pub fn add(self, other: Self) -> Self {
        Self {
            failure_fallback_penalty: self
                .failure_fallback_penalty
                .saturating_add(other.failure_fallback_penalty),
            overflow_cost: self.overflow_cost.saturating_add(other.overflow_cost),
            overflow_fallback_penalty: self
                .overflow_fallback_penalty
                .saturating_add(other.overflow_fallback_penalty),
            height_cost: self.height_cost.saturating_add(other.height_cost),
            height_fallback_penalty: self
                .height_fallback_penalty
                .saturating_add(other.height_fallback_penalty),
        }
    }

    #[inline]
    pub fn le(self, other: Self) -> bool {
        if self.failure_fallback_penalty != other.failure_fallback_penalty {
            self.failure_fallback_penalty < other.failure_fallback_penalty
        } else if self.overflow_cost != other.overflow_cost {
            self.overflow_cost < other.overflow_cost
        } else if self.overflow_fallback_penalty != other.overflow_fallback_penalty {
            self.overflow_fallback_penalty < other.overflow_fallback_penalty
        } else if self.height_cost != other.height_cost {
            self.height_cost < other.height_cost
        } else {
            self.height_fallback_penalty <= other.height_fallback_penalty
        }
    }

    #[inline]
    pub fn text_cost(soft_width: usize, col: usize, len: usize) -> Self {
        let ov = if col + len <= soft_width {
            0u128
        } else if col <= soft_width {
            let d = (col + len - soft_width) as u128;
            d * d
        } else {
            let co = (col - soft_width) as u128;
            let lo = len as u128;
            lo * (2 * co + lo)
        };
        Self {
            overflow_cost: ov,
            ..Self::ZERO
        }
    }

    #[inline]
    pub const fn newline_cost() -> Self {
        Self {
            height_cost: 1,
            ..Self::ZERO
        }
    }
}

// ---- Output writer tree (exact O(n) replay of `StateM InternalOutput Unit`) ----

#[derive(Clone)]
enum OutputOp {
    Text(LString),
    Newline(usize),
    Seq(Rc<OutputOp>, Rc<OutputOp>),
    Tag(u64, Rc<OutputOp>),
}

/// Rust-native formatted output: rendered string + tag_id -> set of byte `(start, stop)` ranges.
#[derive(Clone, Debug, Default)]
pub struct RustOutput {
    pub rendering: String,
    pub tags: HashMap<u64, HashSet<(usize, usize)>>,
}

fn replay_output(op: &OutputOp, out: &mut RustOutput) {
    match op {
        OutputOp::Text(s) => out.rendering.push_str(s.as_str()),
        OutputOp::Newline(indent) => {
            out.rendering.push('\n');
            for _ in 0..*indent {
                out.rendering.push(' ');
            }
        }
        OutputOp::Seq(a, b) => {
            replay_output(a, out);
            replay_output(b, out);
        }
        OutputOp::Tag(tag, inner) => {
            let start = out.rendering.len();
            replay_output(inner, out);
            let end = out.rendering.len();
            out.tags.entry(*tag).or_default().insert((start, end));
        }
    }
}

// ---- Preprocessing (`Doc.preprocess` + `Doc.appendMergingTexts`) ----

fn append_merging_texts(max_text_len: usize, d1: FmtDoc, d2: FmtDoc) -> FmtDoc {
    let merge = |s1: &LString, s2: &LString| -> Option<FmtDoc> {
        let len1 = s1.as_str().chars().count();
        let len2 = s2.as_str().chars().count();
        if len1 + len2 <= max_text_len {
            let mut buf = String::with_capacity(s1.as_str().len() + s2.as_str().len());
            buf.push_str(s1.as_str());
            buf.push_str(s2.as_str());
            Some(cb::doc_text(LString::new(&buf)))
        } else {
            None
        }
    };
    let t1 = d1.as_obj().tag();
    let t2 = d2.as_obj().tag();
    if t1 == Some(2) && t2 == Some(2) {
        let s1 = LString::cast_ref(d1.as_obj().ctor().unwrap().field(1));
        let s2 = LString::cast_ref(d2.as_obj().ctor().unwrap().field(1));
        if let Some(m) = merge(s1, s2) {
            return m;
        }
    } else if t1 == Some(15) && t2 == Some(2) {
        let c1 = d1.as_obj().ctor().unwrap();
        let right = c1.field(2);
        if right.tag() == Some(2) {
            let s1 = LString::cast_ref(right.ctor().unwrap().field(1));
            let s2 = LString::cast_ref(d2.as_obj().ctor().unwrap().field(1));
            if let Some(m) = merge(s1, s2) {
                let left = FmtDoc::from_obj(c1.field(1).clone());
                return cb::doc_append_raw(left, m);
            }
        }
    } else if t1 == Some(2) && t2 == Some(15) {
        let c2 = d2.as_obj().ctor().unwrap();
        let left = c2.field(1);
        if left.tag() == Some(2) {
            let s1 = LString::cast_ref(d1.as_obj().ctor().unwrap().field(1));
            let s2 = LString::cast_ref(left.ctor().unwrap().field(1));
            if let Some(m) = merge(s1, s2) {
                let right = FmtDoc::from_obj(c2.field(2).clone());
                return cb::doc_append_raw(m, right);
            }
        }
    }
    cb::doc_append_raw(d1, d2)
}

struct Preprocessor {
    max_text_len: usize,
    // Keep input docs alive so `Obj::addr()` is unique for the duration of preprocessing.
    keep_alive: Vec<FmtDoc>,
    cache: HashMap<(usize, bool), FmtDoc>,
}

impl Preprocessor {
    fn go_memoized(&mut self, d: FmtDoc, is_flat: bool) -> FmtDoc {
        let meta = cb::doc_meta(&d);
        let has_nl = meta
            .max_newline_count
            .as_ref()
            .map(|n| !n.is_zero())
            .unwrap_or(false);
        let is_flat = is_flat && has_nl;
        let key = (d.as_obj().addr(), is_flat);
        if let Some(cached) = self.cache.get(&key) {
            return cached.clone();
        }
        self.keep_alive.push(d.clone());
        let mut res = self.go(d, is_flat);
        if cb::doc_meta(&res).failure_set == 0xFFFF {
            res = cb::doc_failure();
        }
        self.cache.insert(key, res.clone());
        res
    }

    fn go(&mut self, d: FmtDoc, is_flat: bool) -> FmtDoc {
        let o = d.as_obj();
        if o.unbox() == Some(0) {
            return d;
        }
        let c = o.ctor().expect("Doc");
        match c.tag() {
            1 => {
                // newline f
                let f = LString::cast_ref(c.field(1)).clone();
                if is_flat {
                    cb::doc_text(f)
                } else {
                    cb::doc_newline(f)
                }
            }
            2 => {
                // text s
                let s = LString::cast_ref(c.field(1)).clone();
                if !s.as_str().contains('\n') {
                    cb::doc_text(s)
                } else if is_flat {
                    cb::doc_failure()
                } else {
                    let parts: Vec<FmtDoc> = s
                        .as_str()
                        .split('\n')
                        .map(|p| cb::doc_text(LString::new(p)))
                        .collect();
                    cb::doc_join_using(&cb::doc_nl(), &parts)
                }
            }
            3 => {
                // tagged id inner
                let id = Nat::cast_ref(c.field(1)).clone();
                let inner = self.go_memoized(FmtDoc::from_obj(c.field(2).clone()), is_flat);
                cb::doc_tagged(id, inner)
            }
            4 => {
                // flattened inner
                self.go_memoized(FmtDoc::from_obj(c.field(1).clone()), true)
            }
            5 => {
                // unflattenable inner
                if is_flat {
                    cb::doc_failure()
                } else {
                    self.go_memoized(FmtDoc::from_obj(c.field(1).clone()), false)
                }
            }
            6 => {
                // indented n is_cumulative inner
                let n = Nat::cast_ref(c.field(1)).clone();
                let cum = c.u8(8) != 0;
                let inner = self.go_memoized(FmtDoc::from_obj(c.field(2).clone()), is_flat);
                cb::doc_indented(n, cum, inner)
            }
            7 => {
                let inner = self.go_memoized(FmtDoc::from_obj(c.field(1).clone()), is_flat);
                cb::doc_aligned(inner)
            }
            8 => {
                let onc = c.u8(8) != 0;
                let inner = self.go_memoized(FmtDoc::from_obj(c.field(1).clone()), is_flat);
                cb::doc_unindented(onc, inner)
            }
            9 => {
                let inner = self.go_memoized(FmtDoc::from_obj(c.field(1).clone()), is_flat);
                cb::doc_final(inner)
            }
            10 => {
                let inner = self.go_memoized(FmtDoc::from_obj(c.field(1).clone()), is_flat);
                cb::doc_initial(inner)
            }
            11 => {
                let inner = self.go_memoized(FmtDoc::from_obj(c.field(1).clone()), is_flat);
                cb::doc_free(inner)
            }
            12 => {
                let p = Assertion::cast_ref(c.field(1)).clone();
                let inner = self.go_memoized(FmtDoc::from_obj(c.field(2).clone()), is_flat);
                cb::doc_guarded(p, inner)
            }
            13 => {
                let cost = DefaultCost::cast_ref(c.field(1)).clone();
                let inner = self.go_memoized(FmtDoc::from_obj(c.field(2).clone()), is_flat);
                cb::doc_costing(cost, inner)
            }
            14 => {
                let d1 = self.go_memoized(FmtDoc::from_obj(c.field(1).clone()), is_flat);
                let d2 = self.go_memoized(FmtDoc::from_obj(c.field(2).clone()), is_flat);
                if d1.as_obj().unbox() == Some(0) {
                    d2
                } else if d2.as_obj().unbox() == Some(0) {
                    d1
                } else {
                    cb::doc_either(d1, d2)
                }
            }
            15 => {
                let d1 = self.go_memoized(FmtDoc::from_obj(c.field(1).clone()), is_flat);
                let d2 = self.go_memoized(FmtDoc::from_obj(c.field(2).clone()), is_flat);
                append_merging_texts(self.max_text_len, d1, d2)
            }
            _ => unreachable!("Doc tag out of range"),
        }
    }
}

/// Structural hash-consing of a preprocessed `FmtDoc` DAG (`ShareCommon.shareCommon`).
/// Equal subtrees share the same `Obj` allocation so `Resolver`'s pointer-keyed memoization
/// resolves each distinct subtree at most once.
fn share_common_doc(d: FmtDoc) -> FmtDoc {
    #[derive(Hash, PartialEq, Eq)]
    enum Key {
        Failure,
        Newline(Vec<u8>),
        Text(Vec<u8>),
        Tagged(Vec<u8>, usize),
        Unary(u8, usize),
        Indented(Vec<u8>, bool, usize),
        Unindented(bool, usize),
        Guarded(Vec<u8>, usize),
        Costing([u128; 5], usize),
        Binary(u8, usize, usize),
    }

    struct Cons {
        visited: HashMap<usize, FmtDoc>,
        intern: HashMap<Key, FmtDoc>,
        keep: Vec<FmtDoc>,
    }

    impl Cons {
        fn go(&mut self, d: FmtDoc) -> FmtDoc {
            let o = d.as_obj();
            if o.unbox() == Some(0) {
                return d;
            }
            let addr = o.addr();
            if let Some(cached) = self.visited.get(&addr) {
                return cached.clone();
            }
            self.keep.push(d.clone());
            let c = o.ctor().expect("Doc");
            let (key, rebuilt) = match c.tag() {
                1 => {
                    let s = LString::cast_ref(c.field(1)).clone();
                    (Key::Newline(s.as_bytes().to_vec()), d.clone())
                }
                2 => {
                    let s = LString::cast_ref(c.field(1)).clone();
                    (Key::Text(s.as_bytes().to_vec()), d.clone())
                }
                3 => {
                    let id = Nat::cast_ref(c.field(1)).clone();
                    let inner = self.go(FmtDoc::from_obj(c.field(2).clone()));
                    let k = Key::Tagged(id.to_string().into_bytes(), inner.as_obj().addr());
                    (k, cb::doc_tagged(id, inner))
                }
                4 => {
                    let inner = self.go(FmtDoc::from_obj(c.field(1).clone()));
                    (
                        Key::Unary(4, inner.as_obj().addr()),
                        cb::doc_flattened(inner),
                    )
                }
                5 => {
                    let inner = self.go(FmtDoc::from_obj(c.field(1).clone()));
                    (
                        Key::Unary(5, inner.as_obj().addr()),
                        cb::doc_unflattenable(inner),
                    )
                }
                6 => {
                    let n = Nat::cast_ref(c.field(1)).clone();
                    let cum = c.u8(8) != 0;
                    let inner = self.go(FmtDoc::from_obj(c.field(2).clone()));
                    let k = Key::Indented(n.to_string().into_bytes(), cum, inner.as_obj().addr());
                    (k, cb::doc_indented(n, cum, inner))
                }
                7 => {
                    let inner = self.go(FmtDoc::from_obj(c.field(1).clone()));
                    (Key::Unary(7, inner.as_obj().addr()), cb::doc_aligned(inner))
                }
                8 => {
                    let onc = c.u8(8) != 0;
                    let inner = self.go(FmtDoc::from_obj(c.field(1).clone()));
                    (
                        Key::Unindented(onc, inner.as_obj().addr()),
                        cb::doc_unindented(onc, inner),
                    )
                }
                9 => {
                    let inner = self.go(FmtDoc::from_obj(c.field(1).clone()));
                    (Key::Unary(9, inner.as_obj().addr()), cb::doc_final(inner))
                }
                10 => {
                    let inner = self.go(FmtDoc::from_obj(c.field(1).clone()));
                    (
                        Key::Unary(10, inner.as_obj().addr()),
                        cb::doc_initial(inner),
                    )
                }
                11 => {
                    let inner = self.go(FmtDoc::from_obj(c.field(1).clone()));
                    (Key::Unary(11, inner.as_obj().addr()), cb::doc_free(inner))
                }
                12 => {
                    let p = Assertion::cast_ref(c.field(1)).clone();
                    let inner = self.go(FmtDoc::from_obj(c.field(2).clone()));
                    let id_str = slean_init::core_data::init::data::to_string::name::name_to_string(
                        p.id().clone(),
                        true,
                    );
                    let k = Key::Guarded(id_str.as_bytes().to_vec(), inner.as_obj().addr());
                    (k, cb::doc_guarded(p, inner))
                }
                13 => {
                    let cost = DefaultCost::cast_ref(c.field(1)).clone();
                    let cv = CostVal::from_lean(&cost);
                    let inner = self.go(FmtDoc::from_obj(c.field(2).clone()));
                    let k = Key::Costing(
                        [
                            cv.failure_fallback_penalty,
                            cv.overflow_cost,
                            cv.overflow_fallback_penalty,
                            cv.height_cost,
                            cv.height_fallback_penalty,
                        ],
                        inner.as_obj().addr(),
                    );
                    (k, cb::doc_costing(cost, inner))
                }
                14 => {
                    let d1 = self.go(FmtDoc::from_obj(c.field(1).clone()));
                    let d2 = self.go(FmtDoc::from_obj(c.field(2).clone()));
                    (
                        Key::Binary(14, d1.as_obj().addr(), d2.as_obj().addr()),
                        cb::doc_either(d1, d2),
                    )
                }
                15 => {
                    let d1 = self.go(FmtDoc::from_obj(c.field(1).clone()));
                    let d2 = self.go(FmtDoc::from_obj(c.field(2).clone()));
                    (
                        Key::Binary(15, d1.as_obj().addr(), d2.as_obj().addr()),
                        cb::doc_append_raw(d1, d2),
                    )
                }
                _ => (Key::Failure, d.clone()),
            };
            let shared = self.intern.entry(key).or_insert(rebuilt).clone();
            self.visited.insert(addr, shared.clone());
            shared
        }
    }

    let mut cons = Cons {
        visited: HashMap::new(),
        intern: HashMap::new(),
        keep: Vec::new(),
    };
    cons.go(d)
}

pub fn preprocess(d: FmtDoc, max_text_len: usize) -> FmtDoc {
    let mut pp = Preprocessor {
        max_text_len,
        keep_alive: Vec::new(),
        cache: HashMap::new(),
    };
    let out = pp.go_memoized(d, false);
    share_common_doc(out)
}

// ---- Measure, TaintedMeasure, MeasureSet ----

#[derive(Clone)]
struct Measure {
    last_line_len: usize,
    cost: CostVal,
    has_pending_non_cum: bool,
    output: Rc<OutputOp>,
}

impl Measure {
    #[inline]
    fn dominates(&self, other: &Self) -> bool {
        self.last_line_len <= other.last_line_len
            && self.cost.le(other.cost)
            && (self.has_pending_non_cum || !other.has_pending_non_cum)
    }

    fn append(&self, other: &Self) -> Self {
        Self {
            last_line_len: other.last_line_len,
            cost: self.cost.add(other.cost),
            has_pending_non_cum: other.has_pending_non_cum,
            output: Rc::new(OutputOp::Seq(self.output.clone(), other.output.clone())),
        }
    }

    fn set_pending(&self, non_cum: usize) -> Self {
        Self {
            has_pending_non_cum: non_cum > 0,
            ..self.clone()
        }
    }

    fn add_tag(&self, tag: u64) -> Self {
        Self {
            output: Rc::new(OutputOp::Tag(tag, self.output.clone())),
            ..self.clone()
        }
    }

    fn make_free_at(&self, col: usize) -> Self {
        Self {
            last_line_len: col,
            cost: CostVal::ZERO,
            ..self.clone()
        }
    }

    fn add_cost(&self, c: CostVal) -> Self {
        Self {
            cost: self.cost.add(c),
            ..self.clone()
        }
    }
}

fn opt_u64_le(a: Option<u64>, b: Option<u64>) -> bool {
    match (a, b) {
        (None, _) => true,
        (Some(_), None) => false,
        (Some(x), Some(y)) => x <= y,
    }
}

enum TaintedMeasure {
    MergeTainted {
        tm1: Rc<TaintedMeasure>,
        tm2: Rc<TaintedMeasure>,
        max_nl: Option<u64>,
    },
    TaintedAppend {
        tm1: Rc<TaintedMeasure>,
        d2: FmtDoc,
        indent: usize,
        non_cum: usize,
        fullness: u8,
        max_nl: Option<u64>,
    },
    AppendTainted {
        m1: Measure,
        tm2: Rc<TaintedMeasure>,
        max_nl: Option<u64>,
    },
    SetPending {
        tm: Rc<TaintedMeasure>,
        pending_non_cum: usize,
        max_nl: Option<u64>,
    },
    AddTag {
        tm: Rc<TaintedMeasure>,
        tag: u64,
        max_nl: Option<u64>,
    },
    AddCost {
        tm: Rc<TaintedMeasure>,
        cost: CostVal,
        max_nl: Option<u64>,
    },
    ResolveTainted {
        d: FmtDoc,
        col: usize,
        indent: usize,
        non_cum: usize,
        fullness: u8,
        max_nl: Option<u64>,
    },
}

impl TaintedMeasure {
    fn max_nl(&self) -> Option<u64> {
        match self {
            Self::MergeTainted { max_nl, .. }
            | Self::TaintedAppend { max_nl, .. }
            | Self::AppendTainted { max_nl, .. }
            | Self::SetPending { max_nl, .. }
            | Self::AddTag { max_nl, .. }
            | Self::AddCost { max_nl, .. }
            | Self::ResolveTainted { max_nl, .. } => *max_nl,
        }
    }

    fn merge(tm1: Rc<Self>, tm2: Rc<Self>, prunable: bool) -> Rc<Self> {
        let (tm1, tm2) = if opt_u64_le(tm2.max_nl(), tm1.max_nl()) {
            (tm1, tm2)
        } else {
            (tm2, tm1)
        };
        if prunable {
            tm1
        } else {
            let max_nl = tm1.max_nl();
            Rc::new(Self::MergeTainted { tm1, tm2, max_nl })
        }
    }
}

fn doc_max_nl_u64(d: &FmtDoc) -> Option<u64> {
    cb::doc_meta(d)
        .max_newline_count
        .map(|n| n.to_u64().unwrap_or(u64::MAX))
}

fn merge_same_pending(s1: Vec<Measure>, s2: Vec<Measure>) -> Vec<Measure> {
    let mut acc: Vec<Measure> = Vec::with_capacity(s1.len() + s2.len());
    let push = |acc: &mut Vec<Measure>, m: Measure| {
        while let Some(top) = acc.last() {
            if top.dominates(&m) {
                return;
            } else if m.dominates(top) {
                acc.pop();
            } else {
                break;
            }
        }
        acc.push(m);
    };
    let mut it1 = s1.into_iter().peekable();
    let mut it2 = s2.into_iter().peekable();
    loop {
        match (it1.peek(), it2.peek()) {
            (None, None) => break,
            (None, Some(_)) => push(&mut acc, it2.next().unwrap()),
            (Some(_), None) => push(&mut acc, it1.next().unwrap()),
            (Some(m1), Some(m2)) => {
                if m1.last_line_len >= m2.last_line_len {
                    push(&mut acc, it1.next().unwrap());
                } else {
                    push(&mut acc, it2.next().unwrap());
                }
            }
        }
    }
    // `acc` was built largest-`last_line_len` first (same order as Lean's `go ... [].reverse`).
    acc
}

fn combine_and_prune(ts: Vec<Measure>, fs: Vec<Measure>) -> Vec<Measure> {
    let mut out = Vec::with_capacity(ts.len() + fs.len());
    let mut ti = ts.into_iter().peekable();
    let mut fi = fs.into_iter().peekable();
    loop {
        match (ti.peek(), fi.peek()) {
            (None, None) => break,
            (None, Some(_)) => {
                out.extend(fi);
                break;
            }
            (Some(_), None) => {
                out.extend(ti);
                break;
            }
            (Some(t), Some(f)) => {
                if t.dominates(f) {
                    if t.last_line_len == f.last_line_len {
                        out.push(ti.next().unwrap());
                        fi.next();
                    } else {
                        fi.next();
                    }
                } else if t.last_line_len >= f.last_line_len {
                    out.push(ti.next().unwrap());
                } else {
                    out.push(fi.next().unwrap());
                }
            }
        }
    }
    out
}

fn merge_sets(ms1: Vec<Measure>, ms2: Vec<Measure>) -> Vec<Measure> {
    let (ts1, fs1): (Vec<_>, Vec<_>) = ms1.into_iter().partition(|m| m.has_pending_non_cum);
    let (ts2, fs2): (Vec<_>, Vec<_>) = ms2.into_iter().partition(|m| m.has_pending_non_cum);
    combine_and_prune(merge_same_pending(ts1, ts2), merge_same_pending(fs1, fs2))
}

fn dedup_set(ms: Vec<Measure>) -> Vec<Measure> {
    merge_sets(ms, Vec::new())
}

#[derive(Clone)]
enum MeasureSet {
    Tainted(Rc<TaintedMeasure>),
    Set(Vec<Measure>),
}

impl MeasureSet {
    fn empty() -> Self {
        Self::Set(Vec::new())
    }

    fn merge(self, other: Self, prunable: bool) -> Self {
        match (self, other) {
            (a, Self::Set(b)) if b.is_empty() => a,
            (Self::Set(a), b) if a.is_empty() => b,
            (Self::Tainted(t1), Self::Tainted(t2)) => {
                Self::Tainted(TaintedMeasure::merge(t1, t2, prunable))
            }
            (a, Self::Tainted(_)) => a,
            (Self::Tainted(_), b) => b,
            (Self::Set(a), Self::Set(b)) => Self::Set(merge_sets(a, b)),
        }
    }

    fn set_pending(self, pending_non_cum: usize) -> Self {
        match self {
            Self::Set(ms) => Self::Set(dedup_set(
                ms.into_iter()
                    .map(|m| m.set_pending(pending_non_cum))
                    .collect(),
            )),
            Self::Tainted(tm) => {
                let max_nl = tm.max_nl();
                Self::Tainted(Rc::new(TaintedMeasure::SetPending {
                    tm,
                    pending_non_cum,
                    max_nl,
                }))
            }
        }
    }

    fn add_tag(self, tag: u64) -> Self {
        match self {
            Self::Set(ms) => Self::Set(ms.into_iter().map(|m| m.add_tag(tag)).collect()),
            Self::Tainted(tm) => {
                let max_nl = tm.max_nl();
                Self::Tainted(Rc::new(TaintedMeasure::AddTag { tm, tag, max_nl }))
            }
        }
    }

    fn add_cost(self, cost: CostVal) -> Self {
        match self {
            Self::Set(ms) => Self::Set(dedup_set(
                ms.into_iter().map(|m| m.add_cost(cost)).collect(),
            )),
            Self::Tainted(tm) => {
                let max_nl = tm.max_nl();
                Self::Tainted(Rc::new(TaintedMeasure::AddCost { tm, cost, max_nl }))
            }
        }
    }
}

// ---- Memoized Resolver ----

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct SetCacheKey {
    doc_addr: usize,
    col: usize,
    indent: usize,
    non_cum: usize,
    fullness: u8,
}

struct Resolver {
    soft_width: usize,
    cutoff_width: usize,
    keep_docs: Vec<FmtDoc>,
    keep_tainted: Vec<Rc<TaintedMeasure>>,
    set_cache: HashMap<SetCacheKey, MeasureSet>,
    tainted_cache: HashMap<usize, Option<Measure>>,
}

fn doc_is_cheap_to_resolve(d: &FmtDoc) -> bool {
    match d.as_obj().tag() {
        Some(1 | 2 | 3 | 6 | 7 | 8 | 11 | 12 | 13) => true,
        _ => false,
    }
}

impl Resolver {
    fn new(soft_width: usize, cutoff_width: usize) -> Self {
        Self {
            soft_width,
            cutoff_width,
            keep_docs: Vec::new(),
            keep_tainted: Vec::new(),
            set_cache: HashMap::new(),
            tainted_cache: HashMap::new(),
        }
    }

    fn resolve(
        &mut self,
        d: &FmtDoc,
        col: usize,
        indent: usize,
        non_cum: usize,
        fullness: u8,
    ) -> MeasureSet {
        if cb::doc_is_failure(d, fullness) {
            return MeasureSet::empty();
        }
        let meta = cb::doc_meta(d);
        let no_nl = meta
            .max_newline_count
            .as_ref()
            .map(|n| n.is_zero())
            .unwrap_or(true);
        let (indent, non_cum) = if no_nl && !meta.contains_guarded {
            (0, non_cum.min(1))
        } else {
            (indent, non_cum)
        };
        let skip_memo =
            doc_is_cheap_to_resolve(d) || col > self.cutoff_width || indent > self.cutoff_width;
        if !skip_memo {
            let key = SetCacheKey {
                doc_addr: d.as_obj().addr(),
                col,
                indent,
                non_cum,
                fullness,
            };
            if let Some(cached) = self.set_cache.get(&key) {
                return cached.clone();
            }
            let res = self.resolve_taint_check(d, col, indent, non_cum, fullness);
            self.keep_docs.push(d.clone());
            self.set_cache.insert(key, res.clone());
            res
        } else {
            self.resolve_taint_check(d, col, indent, non_cum, fullness)
        }
    }

    fn resolve_taint_check(
        &mut self,
        d: &FmtDoc,
        col: usize,
        indent: usize,
        non_cum: usize,
        fullness: u8,
    ) -> MeasureSet {
        let col_after = if d.as_obj().tag() == Some(2) {
            let s = LString::cast_ref(d.as_obj().ctor().unwrap().field(1));
            col + s.as_str().chars().count()
        } else {
            col
        };
        if col_after > self.cutoff_width || indent + non_cum > self.cutoff_width {
            return MeasureSet::Tainted(Rc::new(TaintedMeasure::ResolveTainted {
                d: d.clone(),
                col,
                indent,
                non_cum,
                fullness,
                max_nl: doc_max_nl_u64(d),
            }));
        }
        self.resolve_core(d, col, indent, non_cum, fullness)
    }

    fn resolve_core(
        &mut self,
        d: &FmtDoc,
        col: usize,
        indent: usize,
        non_cum: usize,
        fullness: u8,
    ) -> MeasureSet {
        let o = d.as_obj();
        if o.unbox() == Some(0) {
            return MeasureSet::empty();
        }
        let c = o.ctor().expect("Doc");
        match c.tag() {
            1 => {
                // newline
                let line_indent = indent + non_cum;
                MeasureSet::Set(vec![Measure {
                    last_line_len: line_indent,
                    cost: CostVal::newline_cost(),
                    has_pending_non_cum: false,
                    output: Rc::new(OutputOp::Newline(line_indent)),
                }])
            }
            2 => {
                // text s
                let s = LString::cast_ref(c.field(1)).clone();
                let len = s.as_str().chars().count();
                MeasureSet::Set(vec![Measure {
                    last_line_len: col + len,
                    cost: CostVal::text_cost(self.soft_width, col, len),
                    has_pending_non_cum: non_cum > 0,
                    output: Rc::new(OutputOp::Text(s)),
                }])
            }
            3 => {
                // tagged id inner
                let tag = Nat::cast_ref(c.field(1)).to_u64().unwrap_or(0);
                let inner = FmtDoc::from_obj(c.field(2).clone());
                self.resolve(&inner, col, indent, non_cum, fullness)
                    .add_tag(tag)
            }
            4 | 5 => panic!("Doc.preprocess should have eliminated flattened/unflattenable"),
            6 => {
                // indented n is_cumulative inner
                let n = Nat::cast_ref(c.field(1)).to_u64().unwrap_or(0) as usize;
                let cum = c.u8(8) != 0;
                let inner = FmtDoc::from_obj(c.field(2).clone());
                if cum {
                    self.resolve(&inner, col, indent + n, non_cum, fullness)
                } else {
                    self.resolve(&inner, col, indent, n, fullness)
                        .set_pending(non_cum)
                }
            }
            7 => {
                // aligned inner
                let inner = FmtDoc::from_obj(c.field(1).clone());
                self.resolve(&inner, col, col, 0, fullness)
                    .set_pending(non_cum)
            }
            8 => {
                // unindented only_non_cumulative inner
                let onc = c.u8(8) != 0;
                let inner = FmtDoc::from_obj(c.field(1).clone());
                let new_indent = if onc { indent } else { 0 };
                self.resolve(&inner, col, new_indent, 0, fullness)
                    .set_pending(non_cum)
            }
            9 => {
                // final inner
                let inner = FmtDoc::from_obj(c.field(1).clone());
                let s1 = self.resolve(
                    &inner,
                    col,
                    indent,
                    non_cum,
                    cb::fs_set_full_after(fullness, false),
                );
                let s2 = self.resolve(
                    &inner,
                    col,
                    indent,
                    non_cum,
                    cb::fs_set_full_after(fullness, true),
                );
                s1.merge(s2, false)
            }
            10 => {
                // initial inner
                let inner = FmtDoc::from_obj(c.field(1).clone());
                let s1 = self.resolve(
                    &inner,
                    col,
                    indent,
                    non_cum,
                    cb::fs_set_initial_before(fullness, false),
                );
                let s2 = self.resolve(
                    &inner,
                    col,
                    indent,
                    non_cum,
                    cb::fs_set_initial_before(fullness, true),
                );
                s1.merge(s2, false)
            }
            11 => {
                // free inner
                let inner = FmtDoc::from_obj(c.field(1).clone());
                let set = self.resolve(&inner, col, indent, non_cum, fullness);
                match self.extract_at_most_one(set, true) {
                    Ok(m) => MeasureSet::Set(vec![m.make_free_at(col)]),
                    Err(_) => MeasureSet::empty(),
                }
            }
            12 => {
                // guarded p inner
                let p = Assertion::cast_ref(c.field(1));
                let pred = lean_obj::closure::Closure::from_obj(p.assertion().clone());
                let ok = pred
                    .apply(vec![
                        Nat::from_u64(col as u64).into_obj(),
                        Nat::from_u64(indent as u64).into_obj(),
                        Nat::from_u64(non_cum as u64).into_obj(),
                    ])
                    .unbox()
                    == Some(1);
                if !ok {
                    return MeasureSet::empty();
                }
                let inner = FmtDoc::from_obj(c.field(2).clone());
                self.resolve(&inner, col, indent, non_cum, fullness)
            }
            13 => {
                // costing cost inner
                let cost = CostVal::from_lean(DefaultCost::cast_ref(c.field(1)));
                let inner = FmtDoc::from_obj(c.field(2).clone());
                self.resolve(&inner, col, indent, non_cum, fullness)
                    .add_cost(cost)
            }
            14 => {
                // either d1 d2
                let d1 = FmtDoc::from_obj(c.field(1).clone());
                let d2 = FmtDoc::from_obj(c.field(2).clone());
                let s1 = self.resolve(&d1, col, indent, non_cum, fullness);
                let s2 = self.resolve(&d2, col, indent, non_cum, fullness);
                s1.merge(s2, false)
            }
            15 => {
                // append d1 d2
                let d1 = FmtDoc::from_obj(c.field(1).clone());
                let d2 = FmtDoc::from_obj(c.field(2).clone());
                let max_nl = doc_max_nl_u64(d);
                let s1 = self.analyze_append(
                    max_nl, &d1, &d2, col, indent, non_cum, fullness, false, false,
                );
                let s2 = self.analyze_append(
                    max_nl, &d1, &d2, col, indent, non_cum, fullness, false, true,
                );
                let s3 = self.analyze_append(
                    max_nl, &d1, &d2, col, indent, non_cum, fullness, true, false,
                );
                let s4 = self
                    .analyze_append(max_nl, &d1, &d2, col, indent, non_cum, fullness, true, true);
                s1.merge(s2, false).merge(s3.merge(s4, false), false)
            }
            _ => unreachable!("Doc tag out of range"),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn analyze_append(
        &mut self,
        max_nl: Option<u64>,
        d1: &FmtDoc,
        d2: &FmtDoc,
        col: usize,
        indent: usize,
        non_cum: usize,
        fullness: u8,
        mid_full: bool,
        mid_init: bool,
    ) -> MeasureSet {
        let f1 = cb::fs_set_initial_after(cb::fs_set_full_after(fullness, mid_full), mid_init);
        let f2 = cb::fs_set_initial_before(cb::fs_set_full_before(fullness, mid_full), mid_init);
        if cb::doc_is_failure(d2, f2) {
            return MeasureSet::empty();
        }
        let set1 = self.resolve(d1, col, indent, non_cum, f1);
        match set1 {
            MeasureSet::Tainted(tm1) => {
                MeasureSet::Tainted(Rc::new(TaintedMeasure::TaintedAppend {
                    tm1,
                    d2: d2.clone(),
                    indent,
                    non_cum,
                    fullness: f2,
                    max_nl,
                }))
            }
            MeasureSet::Set(ms1) => {
                let prunable = !cb::doc_has_context_dependent_failure(d2, f2);
                let mut acc = MeasureSet::empty();
                // Exact `foldrM` order (right-to-left) preserves equal-cost tie breaking!
                for m1 in ms1.into_iter().rev() {
                    let (indent2, non_cum2) = if m1.has_pending_non_cum {
                        (indent, non_cum)
                    } else {
                        (indent + non_cum, 0)
                    };
                    let set2 = self.resolve(d2, m1.last_line_len, indent2, non_cum2, f2);
                    let m1_res = match set2 {
                        MeasureSet::Tainted(tm2) => {
                            MeasureSet::Tainted(Rc::new(TaintedMeasure::AppendTainted {
                                m1,
                                tm2,
                                max_nl,
                            }))
                        }
                        MeasureSet::Set(ms2) if ms2.is_empty() => MeasureSet::empty(),
                        MeasureSet::Set(ms2) => MeasureSet::Set(dedup_set(
                            ms2.into_iter().map(|m2| m1.append(&m2)).collect(),
                        )),
                    };
                    acc = m1_res.merge(acc, prunable);
                }
                acc
            }
        }
    }

    fn resolve_tainted(&mut self, tm: &Rc<TaintedMeasure>) -> Option<Measure> {
        let key = Rc::as_ptr(tm) as usize;
        if let Some(cached) = self.tainted_cache.get(&key) {
            return cached.clone();
        }
        let res = match tm.as_ref() {
            TaintedMeasure::MergeTainted { tm1, tm2, .. } => self
                .resolve_tainted(tm1)
                .or_else(|| self.resolve_tainted(tm2)),
            TaintedMeasure::TaintedAppend {
                tm1,
                d2,
                indent,
                non_cum,
                fullness,
                ..
            } => {
                let m1 = self.resolve_tainted(tm1)?;
                let (indent2, non_cum2) = if m1.has_pending_non_cum {
                    (*indent, *non_cum)
                } else {
                    (indent + non_cum, 0)
                };
                let ms2 = self.resolve(d2, m1.last_line_len, indent2, non_cum2, *fullness);
                let m2 = self.extract_at_most_one(ms2, true).ok()?;
                Some(m1.append(&m2))
            }
            TaintedMeasure::AppendTainted { m1, tm2, .. } => {
                let m2 = self.resolve_tainted(tm2)?;
                Some(m1.append(&m2))
            }
            TaintedMeasure::SetPending {
                tm,
                pending_non_cum,
                ..
            } => self
                .resolve_tainted(tm)
                .map(|m| m.set_pending(*pending_non_cum)),
            TaintedMeasure::AddTag { tm, tag, .. } => {
                self.resolve_tainted(tm).map(|m| m.add_tag(*tag))
            }
            TaintedMeasure::AddCost { tm, cost, .. } => {
                self.resolve_tainted(tm).map(|m| m.add_cost(*cost))
            }
            TaintedMeasure::ResolveTainted {
                d,
                col,
                indent,
                non_cum,
                fullness,
                ..
            } => {
                let ms = self.resolve_core(d, *col, *indent, *non_cum, *fullness);
                self.extract_at_most_one(ms, true).ok()
            }
        };
        self.keep_tainted.push(tm.clone());
        self.tainted_cache.insert(key, res.clone());
        res
    }

    fn extract_at_most_one(
        &mut self,
        ms: MeasureSet,
        tainted_resolution: bool,
    ) -> Result<Measure, FormattingError> {
        match ms {
            MeasureSet::Tainted(tm) => {
                if !tainted_resolution {
                    return Err(FormattingError::Tainted);
                }
                self.resolve_tainted(&tm).ok_or(FormattingError::Failure)
            }
            MeasureSet::Set(ms) => {
                let mut best: Option<Measure> = None;
                for m in ms {
                    best = match best {
                        None => Some(m),
                        Some(b) => {
                            if !b.cost.le(m.cost) {
                                Some(m)
                            } else if !m.cost.le(b.cost) {
                                Some(b)
                            } else if m.last_line_len < b.last_line_len {
                                Some(m)
                            } else {
                                Some(b)
                            }
                        }
                    };
                }
                best.ok_or(FormattingError::Failure)
            }
        }
    }
}

/// Core `format?` returning Rust-native `RustOutput` (string + tag ranges).
pub fn format_rust(
    soft_width: usize,
    cutoff_width: usize,
    doc: FmtDoc,
    tainted_resolution: bool,
    offset: usize,
) -> Result<RustOutput, FormattingError> {
    let preprocessed = preprocess(doc, cutoff_width);
    let mut resolver = Resolver::new(soft_width, cutoff_width);
    let resolve_at = |r: &mut Resolver, full_after: bool, init_before: bool| {
        let fullness = cb::fs_set_initial_before(cb::fs_set_full_after(0, full_after), init_before);
        r.resolve(&preprocessed, offset, 0, 0, fullness)
    };
    let s1 = resolve_at(&mut resolver, false, false);
    let s2 = resolve_at(&mut resolver, false, true);
    let s3 = resolve_at(&mut resolver, true, false);
    let s4 = resolve_at(&mut resolver, true, true);
    let ms = s1.merge(s2, false).merge(s3.merge(s4, false), false);
    let best = resolver.extract_at_most_one(ms, tainted_resolution)?;
    let mut out = RustOutput::default();
    replay_output(&best.output, &mut out);
    Ok(out)
}
/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, s};
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instInhabitedInternalOutput.default", module = "Lean.Fmt.Core.Formatter")] pub c_l_lean_fmt_instinhabitedinternaloutput_default "Lean.Fmt.instInhabitedInternalOutput.default" = {
        let x_1 = c_l_lean_fmt_instinhabitedinternaloutput_default_closed_1();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instinhabitedinternaloutput_default_closed_0 "Lean.Fmt.instInhabitedInternalOutput.default._closed_0" = {
        let x_1 = s("");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instinhabitedinternaloutput_default_closed_1 "Lean.Fmt.instInhabitedInternalOutput.default._closed_1" = {
        let x_1 = boxed(1);
        let x_2 = c_l_lean_fmt_instinhabitedinternaloutput_default_closed_0();
        let x_3 = ctor(0, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instInhabitedOutput", module = "Lean.Fmt.Core.Formatter")] pub c_l_lean_fmt_instinhabitedoutput "Lean.Fmt.instInhabitedOutput" = {
        let x_1 = c_l_lean_fmt_instinhabitedoutput_default();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instInhabitedOutput.default", module = "Lean.Fmt.Core.Formatter")] pub c_l_lean_fmt_instinhabitedoutput_default "Lean.Fmt.instInhabitedOutput.default" = {
        let x_1 = c_l_lean_fmt_instinhabitedoutput_default_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instinhabitedoutput_default_closed_0 "Lean.Fmt.instInhabitedOutput.default._closed_0" = {
        let x_1 = boxed(1);
        let x_2 = c_l_lean_fmt_instinhabitedinternaloutput_default_closed_0();
        let x_3 = ctor(0, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
}
