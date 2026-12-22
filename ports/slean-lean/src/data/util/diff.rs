//! Lean/Util/Diff.lean: the histogram diff of `#guard_msgs` (`lcs`, `diff`, `matchPrefix`,
//! `matchSuffix`, the histogram, `linesToString`), over the caller's `BEq` and `Hashable`.
//! A `Subarray` is its `SubarrayData` at runtime: `array`, `start`, `stop`.

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::data::to_string::basic::ToString as LToString;
use lean_types::init::prelude::{BEq, Fin, Hashable, Inhabited};
use lean_types::lean::util::diff::Action;
use lean_types::prelude::*;
use lean_types::{Boxed, Prod};
use slean_rt::containers::hash_map::raw;
use slean_rt::containers::key::Instances;

#[derive(Clone)]
struct Sub {
    arr: LArray<Obj>,
    start: usize,
    stop: usize,
}
/// A `Subarray`'s bound or an index into one: its proofs keep it within the array.
fn nat_usize(o: &Obj) -> usize {
    Nat::cast_ref(o).to_u64().unwrap_or(u64::MAX) as usize
}
impl Sub {
    fn of(o: &Obj) -> Sub {
        let c = o.ctor().expect("a Subarray");
        Sub {
            arr: LArray::cast_ref(c.field(0)).clone(),
            start: nat_usize(c.field(1)),
            stop: nat_usize(c.field(2)),
        }
    }
    fn obj(&self) -> Obj {
        Obj::new_ctor(
            0,
            [
                self.arr.clone().into_obj(),
                Nat::from_u64(self.start as u64).into_obj(),
                Nat::from_u64(self.stop as u64).into_obj(),
            ],
            0,
        )
        .finish()
    }
    fn size(&self) -> usize {
        self.stop - self.start
    }
    fn get(&self, i: usize) -> &Obj {
        self.arr.get(self.start + i).expect("a Subarray index")
    }
    fn drop(&self, i: usize) -> Sub {
        Sub {
            arr: self.arr.clone(),
            start: (self.start + i).min(self.stop),
            stop: self.stop,
        }
    }
    fn take(&self, i: usize) -> Sub {
        Sub {
            arr: self.arr.clone(),
            start: self.start,
            stop: (self.start + i).min(self.stop),
        }
    }
    fn to_vec(&self) -> Vec<Obj> {
        (0..self.size()).map(|i| self.get(i).clone()).collect()
    }
}

struct Ops<'a> {
    inst: Instances<'a>,
    beq: &'a Closure,
}
impl Ops<'_> {
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        self.beq.apply2(a.clone(), b.clone()).unbox() == Some(1)
    }
}

/// `Diff.Action.linePrefix a`.
#[lean_obj::lean_export("Lean.Diff.Action.linePrefix", boxed, repr(x0 = u8))]
pub fn line_prefix(a: Action) -> LString {
    LString::new(match a {
        Action::Delete => "-",
        Action::Insert => "+",
        Action::Skip => " ",
    })
}
fn some_nat(n: &Nat) -> Obj {
    lean_types::Option::some(n.clone()).into_obj()
}
fn entry(lc: Obj, li: Obj, rc: Obj, ri: Obj) -> Obj {
    Obj::new_ctor(0, [lc, li, rc, ri], 0).finish()
}
fn add_left_u(ops: &Ops, hist: Obj, index: &Nat, val: &Obj) -> Obj {
    let e = match raw::find_entry(&ops.inst, &hist, val) {
        None => entry(
            Nat::small(1).into_obj(),
            some_nat(index),
            Nat::small(0).into_obj(),
            lean_types::Option::<Nat>::none().into_obj(),
        ),
        Some((_, x)) => {
            let c = x.ctor().expect("a histogram entry");
            let lc = Nat::cast_ref(c.field(0)).add(&Nat::small(1));
            entry(
                lc.into_obj(),
                some_nat(index),
                c.field(2).clone(),
                c.field(3).clone(),
            )
        }
    };
    raw::insert(&ops.inst, hist, val.clone(), e, true)
}
fn add_right_u(ops: &Ops, hist: Obj, index: &Nat, val: &Obj) -> Obj {
    let e = match raw::find_entry(&ops.inst, &hist, val) {
        None => entry(
            Nat::small(0).into_obj(),
            lean_types::Option::<Nat>::none().into_obj(),
            Nat::small(1).into_obj(),
            some_nat(index),
        ),
        Some((_, x)) => {
            let c = x.ctor().expect("a histogram entry");
            // As Lean's: the right count from the left one.
            let rc = Nat::cast_ref(c.field(0)).add(&Nat::small(1));
            entry(
                c.field(0).clone(),
                c.field(1).clone(),
                rc.into_obj(),
                some_nat(index),
            )
        }
    };
    raw::insert(&ops.inst, hist, val.clone(), e, true)
}
fn mk_ops<'a>(beq: &'a BEq<Obj>, hash: &'a Hashable<Obj>, f: &'a Closure) -> Ops<'a> {
    Ops {
        inst: Instances {
            beq: beq.as_obj(),
            hash: hash.as_obj(),
        },
        beq: f,
    }
}
/// `Histogram.addLeft histogram index val`.
#[lean_obj::lean_export("Lean.Diff.Histogram.addLeft", erased = [0], boxed, red_arg(x1, x2, x5, x6, x7))]
pub fn histogram_add_left(
    beq: BEq<Obj>,
    hash: Hashable<Obj>,
    _lsize: &Nat,
    _rsize: &Nat,
    hist: Obj,
    index: Fin,
    val: Obj,
) -> Obj {
    let f = Closure::cast_ref(beq.as_obj()).clone();
    let ops = mk_ops(&beq, &hash, &f);
    add_left_u(&ops, hist, Nat::cast_ref(index.as_obj()), &val)
}
/// `Histogram.addRight histogram index val` (its right count comes from the left count, as in
/// Lean).
#[lean_obj::lean_export("Lean.Diff.Histogram.addRight", erased = [0], boxed, red_arg(x1, x2, x5, x6, x7))]
pub fn histogram_add_right(
    beq: BEq<Obj>,
    hash: Hashable<Obj>,
    _lsize: &Nat,
    _rsize: &Nat,
    hist: Obj,
    index: Fin,
    val: Obj,
) -> Obj {
    let f = Closure::cast_ref(beq.as_obj()).clone();
    let ops = mk_ops(&beq, &hash, &f);
    add_right_u(&ops, hist, Nat::cast_ref(index.as_obj()), &val)
}
fn match_prefix_u(ops: &Ops, left: &Sub, right: &Sub) -> (Vec<Obj>, Sub, Sub) {
    let mut pref = Vec::new();
    loop {
        let i = pref.len();
        if i < left.size() && i < right.size() && ops.eq(left.get(i), right.get(i)) {
            pref.push(left.get(i).clone());
        } else {
            return (pref.clone(), left.drop(pref.len()), right.drop(pref.len()));
        }
    }
}
fn match_suffix_u(ops: &Ops, left: &Sub, right: &Sub) -> (Sub, Sub, Vec<Obj>) {
    let mut i = 0;
    while i < left.size()
        && i < right.size()
        && ops.eq(
            left.get(left.size() - i - 1),
            right.get(right.size() - i - 1),
        )
    {
        i += 1;
    }
    (
        left.take(left.size() - i),
        right.take(right.size() - i),
        left.drop(left.size() - i).to_vec(),
    )
}
fn arr(v: Vec<Obj>) -> LArray<Obj> {
    LArray::from_vec(v)
}
fn prod3(a: Obj, b: Obj, c: Obj) -> Obj {
    lean_types::Prod::new(a, lean_types::Prod::new(b, c).into_obj()).into_obj()
}
/// `Diff.matchPrefix left right`.
#[lean_obj::lean_export("Lean.Diff.matchPrefix", erased = [0], red_arg(x1, x2, x3))]
pub fn match_prefix(beq: BEq<Obj>, left: Obj, right: Obj) -> Prod<LArray<Obj>, Prod<Obj, Obj>> {
    let f = Closure::cast_ref(beq.as_obj()).clone();
    let b = beq.as_obj();
    let ops = Ops {
        inst: Instances { beq: b, hash: b },
        beq: &f,
    };
    let (p, l, r) = match_prefix_u(&ops, &Sub::of(&left), &Sub::of(&right));
    Prod::from_obj(prod3(arr(p).into_obj(), l.obj(), r.obj()))
}
/// `Diff.matchSuffix left right`.
#[lean_obj::lean_export("Lean.Diff.matchSuffix", erased = [0], red_arg(x1, x2, x3))]
pub fn match_suffix(beq: BEq<Obj>, left: Obj, right: Obj) -> Prod<Obj, Prod<Obj, LArray<Obj>>> {
    let f = Closure::cast_ref(beq.as_obj()).clone();
    let b = beq.as_obj();
    let ops = Ops {
        inst: Instances { beq: b, hash: b },
        beq: &f,
    };
    let (l, r, s) = match_suffix_u(&ops, &Sub::of(&left), &Sub::of(&right));
    Prod::from_obj(prod3(l.obj(), r.obj(), arr(s).into_obj()))
}
fn lcs_u(ops: &Ops, left: &Sub, right: &Sub) -> Vec<Obj> {
    let (pref, left, right) = match_prefix_u(ops, left, right);
    let (left, right, suff) = match_suffix_u(ops, &left, &right);
    let mut hist = raw::empty(8);
    for i in 0..left.size() {
        hist = add_left_u(ops, hist, &Nat::small(i), left.get(i));
    }
    for i in 0..right.size() {
        hist = add_right_u(ops, hist, &Nat::small(i), right.get(i));
    }
    // `hist.toList` (`foldRev` consing each entry): the fold's own order.
    let pairs: Vec<(Obj, Obj)> = raw::fold(&hist, Vec::new(), |mut v, k, x| {
        v.push((k.clone(), x.clone()));
        v
    });
    let mut best: Option<(Nat, Obj, usize, usize)> = None;
    for (k, x) in &pairs {
        let c = x.ctor().expect("a histogram entry");
        let (li, ri) = (
            lean_types::Option::<Nat>::cast_ref(c.field(1))
                .get()
                .cloned(),
            lean_types::Option::<Nat>::cast_ref(c.field(3))
                .get()
                .cloned(),
        );
        if let (Some(li), Some(ri)) = (li, ri) {
            let total = Nat::cast_ref(c.field(0)).add(Nat::cast_ref(c.field(2)));
            let better = match &best {
                None => true,
                Some((count, ..)) => total < *count,
            };
            if better {
                best = Some((
                    total,
                    k.clone(),
                    nat_usize(li.as_obj()),
                    nat_usize(ri.as_obj()),
                ));
            }
        }
    }
    let mut out = pref;
    match best {
        None => {}
        Some((_, v, li, ri)) => {
            out.extend(lcs_u(ops, &left.take(li), &right.take(ri)));
            out.push(v);
            out.extend(lcs_u(ops, &left.drop(li).drop(1), &right.drop(ri).drop(1)));
        }
    }
    out.extend(suff);
    out
}
/// `Diff.lcs left right`.
#[lean_obj::lean_export("Lean.Diff.lcs", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn lcs(beq: BEq<Obj>, hash: Hashable<Obj>, left: Obj, right: Obj) -> LArray<Obj> {
    let f = Closure::cast_ref(beq.as_obj()).clone();
    let ops = mk_ops(&beq, &hash, &f);
    arr(lcs_u(&ops, &Sub::of(&left), &Sub::of(&right)))
}
fn action(a: u8, x: Obj) -> Obj {
    lean_types::Prod::new(Obj::boxed(a as usize), x).into_obj()
}
/// `Diff.diff original edited`: the edit script through `lcs` (insert = 0, delete = 1, skip = 2).
#[lean_obj::lean_export("Lean.Diff.diff", erased = [0], red_arg(x1, x2, x3, x4, x5))]
pub fn diff(
    beq: BEq<Obj>,
    hash: Hashable<Obj>,
    _inst: Inhabited<Obj>,
    original: LArray<Obj>,
    edited: LArray<Obj>,
) -> LArray<Prod<Boxed<Action>, Obj>> {
    let (original, edited) = (&original, &edited);
    if original.is_empty() {
        return LArray::from_obj(
            arr(edited.iter().map(|x| action(0, x.clone())).collect()).into_obj(),
        );
    }
    if edited.is_empty() {
        return LArray::from_obj(
            arr(original.iter().map(|x| action(1, x.clone())).collect()).into_obj(),
        );
    }
    let f = Closure::cast_ref(beq.as_obj()).clone();
    let ops = mk_ops(&beq, &hash, &f);
    let whole = |a: &LArray<Obj>| Sub {
        arr: a.clone(),
        start: 0,
        stop: a.len(),
    };
    let ds = lcs_u(&ops, &whole(original), &whole(edited));
    let (o, e) = (original, edited);
    let mut out = Vec::new();
    let (mut i, mut j) = (0usize, 0usize);
    for d in &ds {
        while i < o.len() && !ops.eq(o.get(i).unwrap(), d) {
            out.push(action(1, o.get(i).unwrap().clone()));
            i += 1;
        }
        while j < e.len() && !ops.eq(e.get(j).unwrap(), d) {
            out.push(action(0, e.get(j).unwrap().clone()));
            j += 1;
        }
        out.push(action(2, d.clone()));
        i += 1;
        j += 1;
    }
    while i < o.len() {
        out.push(action(1, o.get(i).unwrap().clone()));
        i += 1;
    }
    while j < e.len() {
        out.push(action(0, e.get(j).unwrap().clone()));
        j += 1;
    }
    LArray::from_obj(arr(out).into_obj())
}
/// `Diff.linesToString lines`: each line after its action's prefix.
#[lean_obj::lean_export("Lean.Diff.linesToString", erased = [0], red_arg(x1, x2))]
pub fn lines_to_string(
    to_string: LToString<Obj>,
    lines: LArray<Prod<Boxed<Action>, Obj>>,
) -> LString {
    let f = Closure::cast_ref(to_string.as_obj());
    let mut out = String::new();
    for l in lines.iter() {
        let p = lean_types::Prod::<Obj, Obj>::cast_ref(l.as_obj());
        let a = match p.fst().unbox() {
            Some(0) => Action::Insert,
            Some(1) => Action::Delete,
            _ => Action::Skip,
        };
        let s = LString::from_obj(f.apply1(p.snd().clone()));
        let pre = line_prefix(a);
        if s.as_str().is_empty() {
            out.push_str(&format!("{}\n", pre.as_str()));
        } else {
            out.push_str(&format!("{} {}\n", pre.as_str(), s.as_str()));
        }
    }
    LString::new(&out)
}

lean_obj::import! {
    pap fn action_to_string_lam_0_pap() -> Closure = "l_Lean_Diff_instToStringAction___lam__0___boxed" / 1;
}

/// `instance : ToString Action`'s `toString` (`_lam_0`): `insert`, `delete`, `skip`.
#[lean_obj::lean_export("Lean.Diff.instToStringAction._lam_0", boxed)]
pub fn action_to_string_lam_0(a: u8) -> LString {
    LString::new(match a {
        0 => "insert",
        1 => "delete",
        _ => "skip",
    })
}

/// `instance : ToString Action`: its `toString`'s closure.
#[lean_obj::lean_export("Lean.Diff.instToStringAction", module = "Lean.Util.Diff")]
pub fn inst_to_string_action() -> Obj {
    action_to_string_lam_0_pap().into_obj()
}
