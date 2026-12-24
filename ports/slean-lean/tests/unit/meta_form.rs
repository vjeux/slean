//! spec 027 FR66: the two forms of a term, read and built through one trait (`slean_term::form`).

use lean_obj::Nat;
use lean_types::init::prelude::{Name, NameApi as _, NameView as LName};
use lean_types::lean::data::kv_map::KVMap;
use lean_types::lean::data::kv_map::KVMapApi as _;
use lean_types::{List, ListApi as _};
use slean_base::random::Random;
use slean_leanobj::form::{Kept, Objects};
use slean_term::BinderInfo;
use slean_term::form::{
    Form, LevelView, NameView, View, ctor_weight, level_norm_lt, level_norm_lt_aux, literal_lt,
    name_cmp,
};
use slean_term::{FVarId, KVMap as Map, Natural, Store, Terms as _, TermsMut as _};
use std::cmp::Ordering;
use std::collections::HashMap;

/// What a seed makes in a form: names, levels and terms, each of those before it.
struct Made<F: Form> {
    names: Vec<F::Name>,
    levels: Vec<F::Level>,
    terms: Vec<F::Expr>,
}

/// 0, 1, and two numbers from 2^64 on whose low 64 bits are these.
fn name_number(i: usize) -> Natural {
    let low = Natural::from(i as u64 % 2);
    match i {
        0 | 1 => low,
        _ => Natural::from(u64::MAX) + Natural::from(1u64) + low,
    }
}

fn make<F: Form>(f: &mut F, seed: u64, fvars: &[F::FVar], big: F::Nat, mdata: F::MData) -> Made<F> {
    let d = &mut Random::new(seed);
    let mut names = vec![f.mk_name(NameView::Anonymous)];
    for _ in 0..60 {
        let p = *d.pick(&names);
        let v = if d.below(3) == 0 {
            NameView::Num(p, f.mk_name_number(&name_number(d.below(4))))
        } else {
            NameView::Str(p, f.mk_str(*d.pick(&["a", "b", "ab", "é", ""])))
        };
        names.push(f.mk_name(v));
    }
    let mut levels = vec![f.mk_level(LevelView::Zero)];
    for _ in 0..60 {
        let (a, b, n) = (*d.pick(&levels), *d.pick(&levels), *d.pick(&names));
        levels.push(f.mk_level(match d.below(5) {
            0 => LevelView::Succ(a),
            1 => LevelView::Max(a, b),
            2 => LevelView::IMax(a, b),
            3 => LevelView::Param(n),
            _ => LevelView::MVar(n),
        }));
    }
    let infos = [
        BinderInfo::Default,
        BinderInfo::Implicit,
        BinderInfo::StrictImplicit,
        BinderInfo::InstImplicit,
    ];
    let mut terms = vec![f.mk(View::Sort(levels[0]))];
    for _ in 0..400 {
        let (a, b, c) = (*d.pick(&terms), *d.pick(&terms), *d.pick(&terms));
        let (n, bi) = (*d.pick(&names), *d.pick(&infos));
        let v = match d.below(14) {
            0 => View::BVar(f.mk_index(d.below(4) as u32)),
            1 => View::FVar(*d.pick(fvars)),
            2 => View::MVar(n),
            3 => View::Sort(*d.pick(&levels)),
            4 => {
                let us: Vec<_> = (0..d.below(3)).map(|_| *d.pick(&levels)).collect();
                View::Const(n, f.mk_levels(&us))
            }
            5 => View::Lam(n, a, b, bi),
            6 => View::Pi(n, a, b, bi),
            7 => View::Let(n, a, b, c, d.below(2) == 0),
            8 => View::Nat(f.mk_nat([0, 1, 7, u64::MAX][d.below(4)])),
            9 => View::Nat(big),
            10 => View::Str(f.mk_str(*d.pick(&["", "a", "b", "é"]))),
            11 => View::MData(mdata, a),
            12 => View::Proj(n, f.mk_index(d.below(3) as u32), a),
            _ => View::App(a, b),
        };
        terms.push(f.mk(v));
    }
    Made {
        names,
        levels,
        terms,
    }
}

/// The same number for the same term, level or name, whatever its form.
#[derive(Default)]
struct Numbers(HashMap<String, usize>);

impl Numbers {
    fn of(&mut self, node: String) -> usize {
        let n = self.0.len();
        *self.0.entry(node).or_insert(n)
    }

    fn name<F: Form>(&mut self, f: &mut F, n: F::Name) -> usize {
        let node = match f.name_view(n) {
            NameView::Anonymous => "anonymous".into(),
            NameView::Str(p, s) => format!("{}.str {:?}", self.name(f, p), f.bytes(s)),
            NameView::Num(p, i) => {
                let same = |f: &mut F, k| {
                    let k = f.mk_name_number(&name_number(k));
                    f.cmp_name_number(i, k).is_eq()
                };
                let i = (0..4).find(|&k| same(f, k));
                format!("{}.num {i:?}", self.name(f, p))
            }
        };
        self.of(node)
    }

    fn level<F: Form>(&mut self, f: &mut F, l: F::Level) -> usize {
        let node = match f.level_view(l) {
            LevelView::Zero => "zero".into(),
            LevelView::Succ(a) => format!("succ {}", self.level(f, a)),
            LevelView::Max(a, b) => format!("max {} {}", self.level(f, a), self.level(f, b)),
            LevelView::IMax(a, b) => format!("imax {} {}", self.level(f, a), self.level(f, b)),
            LevelView::Param(n) => format!("param {}", self.name(f, n)),
            LevelView::MVar(n) => format!("mvar {}", self.name(f, n)),
        };
        self.of(node)
    }

    /// Each of `terms`, whose parts are among those before it.
    fn terms<F: Form>(&mut self, f: &mut F, m: &Made<F>, fvars: &[F::FVar]) -> Vec<usize> {
        let mut known: HashMap<F::Expr, usize> = HashMap::new();
        let mut numbers = Vec::new();
        for &e in &m.terms {
            let index = |f: &mut F, i: F::Index| (0..4).find(|&k| f.mk_index(k) == i);
            let node = match f.view(e) {
                View::BVar(i) => format!("bvar {:?}", index(f, i)),
                View::FVar(x) => format!("fvar {:?}", fvars.iter().position(|&y| y == x)),
                View::MVar(n) => format!("mvar {}", self.name(f, n)),
                View::Sort(l) => format!("sort {}", self.level(f, l)),
                View::Const(n, us) => {
                    let us: Vec<_> = f.levels(us).collect();
                    let us: Vec<_> = us.into_iter().map(|l| self.level(f, l)).collect();
                    format!("const {} {us:?}", self.name(f, n))
                }
                View::App(a, b) => format!("app {} {}", known[&a], known[&b]),
                View::Lam(n, a, b, bi) => {
                    format!("lam {} {} {} {bi:?}", self.name(f, n), known[&a], known[&b])
                }
                View::Pi(n, a, b, bi) => {
                    format!("pi {} {} {} {bi:?}", self.name(f, n), known[&a], known[&b])
                }
                View::Let(n, a, b, c, nondep) => format!(
                    "let {} {} {} {} {nondep}",
                    self.name(f, n),
                    known[&a],
                    known[&b],
                    known[&c]
                ),
                View::Nat(n) => format!("nat {:?}", f.small_nat(n)),
                View::Str(s) => format!("str {:?}", f.bytes(s)),
                View::MData(_, a) => format!("mdata {}", known[&a]),
                View::Proj(n, i, a) => {
                    format!("proj {} {:?} {}", self.name(f, n), index(f, i), known[&a])
                }
            };
            let n = self.of(node);
            known.insert(e, n);
            numbers.push(n);
        }
        numbers
    }
}

/// What a form says of its terms: the facts, how applications come apart, and Lean's orders.
fn facts<F: Form>(f: &F, m: &Made<F>) -> Vec<String> {
    let mut out = Vec::new();
    for &e in &m.terms {
        let (h, args) = f.spine(e);
        assert!(
            f.head(e) == (h, args.len()),
            "the head, and how many arguments"
        );
        out.push(format!(
            "{} {} {} {} {} {} {}",
            f.loose_bvar_range(e),
            f.has_fvar(e),
            f.has_expr_mvar(e),
            f.has_level_mvar(e),
            f.has_level_param(e),
            f.spine(e).1.len(),
            ctor_weight(f, e),
        ));
        for &g in &m.terms[..40] {
            out.push(format!("{}", literal_lt(f, f.view(e), f.view(g))));
        }
    }
    for &a in &m.names {
        for &b in &m.names {
            out.push(format!("{:?}", name_cmp(f, a, b)));
        }
    }
    for &a in &m.levels {
        for &b in &m.levels {
            out.push(format!("{}", level_norm_lt(f, a, b)));
            out.push(format!("{}", level_norm_lt_aux(f, a, b, |m, n| m + 2 < n)));
        }
    }
    out
}

/// `Name.cmp` as Lean's source has it.
fn lean_name_cmp(a: &Name, b: &Name) -> Ordering {
    match (a.view(), b.view()) {
        (LName::Anonymous, LName::Anonymous) => Ordering::Equal,
        (LName::Anonymous, _) => Ordering::Less,
        (_, LName::Anonymous) => Ordering::Greater,
        (LName::Num { pre: p, i }, LName::Num { pre: q, i: j }) => match lean_name_cmp(p, q) {
            Ordering::Equal => i.cmp(j),
            o => o,
        },
        (LName::Num { .. }, LName::Str { .. }) => Ordering::Less,
        (LName::Str { .. }, LName::Num { .. }) => Ordering::Greater,
        (LName::Str { pre: p, str: s }, LName::Str { pre: q, str: t }) => {
            match lean_name_cmp(p, q) {
                Ordering::Equal => s.as_str().cmp(t.as_str()),
                o => o,
            }
        }
    }
}

/// spec 027 FR66: what a seed makes in a store and in Lean's objects is the same term by term, and
/// so are the facts and orders that each form gives.
#[test]
fn both_forms_have_the_same_terms() {
    let big = Nat::from_limbs(&[0, 0, 1]);
    let mut kept = Kept::default();
    let mut names = Objects::new(&mut kept);
    let (x, y) = (
        names.known(slean_base::name!("x.1")),
        names.known(slean_base::name!("y")),
    );
    let (mdata, store) = (KVMap::mk(List::nil()), Store::new());
    for seed in 1..40 {
        let mut st = store.builder();
        let id = st.intern_big_nat(slean_term::Natural::from_limbs(vec![0, 0, 1]));
        let ids = [FVarId(3), FVarId(4)];
        let big_id = slean_term::NatValue::Big(id);
        let no_data = st.intern_mdata(Map::default());
        let in_store = make(&mut st, seed, &ids, big_id, no_data);
        let mut kept = Kept::default();
        let mut objects = Objects::new(&mut kept);
        let made = make(&mut objects, seed, &[x, y], &big, &mdata);

        let mut numbers = Numbers::default();
        let a = numbers.terms(&mut st, &in_store, &ids);
        assert_eq!(a, numbers.terms(&mut objects, &made, &[x, y]));
        assert_eq!(facts(&st, &in_store), facts(&objects, &made));
        // (By a name's hash a constant's key is looked for in Lean's trees.)
        for (&n, &o) in in_store.names.iter().zip(&made.names) {
            assert_eq!(st.name_hash(n), o.hash(), "{o:?}");
        }
        for a in &made.names {
            for b in &made.names {
                assert_eq!(
                    slean_leanobj::form::name_cmp(a, b),
                    lean_name_cmp(a, b),
                    "{a:?} {b:?}"
                );
            }
        }
    }
}

/// spec 027 FR66: a million kept terms go without a deep stack, and a name's parts that are numbers
/// are numbers.
#[test]
fn many_are_kept() {
    let mut kept = Kept::default();
    let mut f = Objects::new(&mut kept);
    let n = f.known(slean_base::name!("a._hyg.7"));
    assert!(matches!(f.name_view(n), NameView::Num(_, i) if f.small_nat(i) == Some(7)));
    assert!(std::ptr::eq(n, f.known(slean_base::name!("a._hyg.7"))));
    for i in 0..1_000_000 {
        f.mk_nat(i);
    }
}
