//! Whether two terms are the same, by the rows that they're made of. An import asks that of each name that two modules have; asked of the objects, that would have the
//! pages of both made, and nobody else reads most of them.

#![forbid(unsafe_code)]

use slean_base::hash::table::FxHashSet;
use slean_pack::raw::Error;
use slean_pack::terms::TermTables;
use slean_term::{
    ExprId, ExprView as E, LevelId, LevelView as L, LevelsId, NameNumber, NameView as N, NatValue,
};

type Result<T> = std::result::Result<T, Error>;

/// The rows of two files, or of one twice.
pub(crate) struct Two<'a> {
    a: &'a TermTables<'a>,
    b: &'a TermTables<'a>,
    /// Whether that's one file: then a row is the same as itself.
    one: bool,
    /// The names that were found to be the same.
    names: FxHashSet<(u32, u32)>,
}

impl<'a> Two<'a> {
    pub(crate) fn new(a: &'a TermTables<'a>, b: &'a TermTables<'a>) -> Two<'a> {
        Two {
            a,
            b,
            one: std::ptr::eq(a, b),
            names: FxHashSet::default(),
        }
    }

    /// Whether expression `a` of the first is expression `b` of the second, as Lean's `Expr.eqv` says: binders' names and infos don't count, all else does. `None`: both
    /// have metadata at one place, which is compared as objects.
    pub(crate) fn exprs(&mut self, a: u32, b: u32) -> Result<Option<bool>> {
        // (what's left to be compared: all of it has to be the same, in whatever order. A pair is looked at once: a term may be there many times)
        let (mut left, mut seen) = (vec![(ExprId(a), ExprId(b))], FxHashSet::default());
        while let Some((a, b)) = left.pop() {
            if (self.one && a == b) || !seen.insert((a.0, b.0)) {
                continue;
            }
            let same = match (self.a.expr(a.0)?, self.b.expr(b.0)?) {
                (E::BVar(i), E::BVar(j)) => i == j,
                (E::FVar(n), E::FVar(m)) => self.names(n.0, m.0)?,
                (E::MVar(n), E::MVar(m)) => self.names(n.0, m.0)?,
                (E::Sort(u), E::Sort(v)) => self.levels(u, v)?,
                (E::Const(n, us), E::Const(m, vs)) => {
                    self.names(n.0, m.0)? && self.level_lists(us, vs)?
                }
                (E::App(f, x), E::App(g, y)) => {
                    left.extend([(f, g), (x, y)]);
                    true
                }
                (E::Lam(_, t, x, _), E::Lam(_, u, y, _))
                | (E::Pi(_, t, x, _), E::Pi(_, u, y, _)) => {
                    left.extend([(x, y), (t, u)]);
                    true
                }
                (E::Let(_, t, v, x, nondep), E::Let(_, u, w, y, other)) => {
                    left.extend([(x, y), (v, w), (t, u)]);
                    nondep == other
                }
                (E::Nat(n), E::Nat(m)) => match (n, m) {
                    (NatValue::Small(n), NatValue::Small(m)) => n == m,
                    (NatValue::Big(n), NatValue::Big(m)) => self.a.nat(n.0)? == self.b.nat(m.0)?,
                    // (a big one is from 2^64 on)
                    _ => false,
                },
                (E::Str(s), E::Str(t)) => self.a.str(s.0)? == self.b.str(t.0)?,
                (E::Proj(n, i, x), E::Proj(m, j, y)) => {
                    left.push((x, y));
                    i == j && self.names(n.0, m.0)?
                }
                (E::MData(..), E::MData(..)) => return Ok(None),
                _ => false,
            };
            if !same {
                return Ok(Some(false));
            }
        }
        Ok(Some(true))
    }

    /// Whether these are the same names, from their last parts on.
    fn names(&mut self, a: u32, b: u32) -> Result<bool> {
        if (self.one && a == b) || self.names.contains(&(a, b)) {
            return Ok(true);
        }
        let mut at = (a, b);
        loop {
            at = match (self.a.name(at.0)?, self.b.name(at.1)?) {
                (N::Anonymous, N::Anonymous) => break,
                (N::Str(p, s), N::Str(q, t)) if self.a.str(s.0)? == self.b.str(t.0)? => (p.0, q.0),
                (N::Num(p, n), N::Num(q, m)) if self.numbers(n, m)? => (p.0, q.0),
                _ => return Ok(false),
            };
        }
        self.names.insert((a, b));
        Ok(true)
    }

    fn numbers(&self, a: NameNumber, b: NameNumber) -> Result<bool> {
        Ok(match (a, b) {
            (NameNumber::Small(a), NameNumber::Small(b)) => a == b,
            _ => self.a.name_number_digits(a)? == self.b.name_number_digits(b)?,
        })
    }

    fn levels(&mut self, a: LevelId, b: LevelId) -> Result<bool> {
        let mut left = vec![(a, b)];
        while let Some((a, b)) = left.pop() {
            if self.one && a == b {
                continue;
            }
            let same = match (self.a.level(a.0)?, self.b.level(b.0)?) {
                (L::Zero, L::Zero) => true,
                (L::Succ(u), L::Succ(v)) => {
                    left.push((u, v));
                    true
                }
                (L::Max(u, x), L::Max(v, y)) | (L::IMax(u, x), L::IMax(v, y)) => {
                    left.extend([(u, v), (x, y)]);
                    true
                }
                (L::Param(n), L::Param(m)) | (L::MVar(n), L::MVar(m)) => self.names(n.0, m.0)?,
                _ => false,
            };
            if !same {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn level_lists(&mut self, a: LevelsId, b: LevelsId) -> Result<bool> {
        if self.one && a == b {
            return Ok(true);
        }
        let (a, b) = (self.a.levels(a.0)?, self.b.levels(b.0)?);
        if a.len() != b.len() {
            return Ok(false);
        }
        for (a, b) in a.into_iter().zip(b) {
            if !self.levels(a, b)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use slean_pack::form::changed::ByHand;
    use slean_pack::raw::Pack;
    use slean_term::{BinderInfo, FVarId, KVMap, NameId, TermsMut};

    /// Terms of which no two are the same: each kind of them, and with each only one thing of it is another. `x` and `info`: every binder's.
    fn all_other(t: &mut impl TermsMut, x: &str, info: BinderInfo) -> Vec<ExprId> {
        let (x, top) = (t.mk_name_str(NameId::ANONYMOUS, x), NameId::ANONYMOUS);
        let u = t.mk_name_str(top, "u");
        let (v, uu, u1) = (
            t.mk_name_str(top, "v"),
            t.mk_name_str(u, "u"),
            t.mk_name_num(u, 1),
        );
        let digits = ["18446744073709551616", "18446744073709551617"];
        let big = digits.map(|digits| t.mk_name_num_of_digits(u, digits));
        let names = [u, v, uu, u1, big[0], big[1]];
        let (zero, pu, pv) = (LevelId::ZERO, t.mk_param(u), t.mk_param(v));
        let one = t.mk_succ(zero);
        let levels = [
            zero,
            one,
            pu,
            pv,
            t.mk_succ(one),
            t.mk_max(pu, pv),
            t.mk_max(pv, pu),
            t.mk_imax(pu, pv),
            t.mk_level_mvar(u),
        ];
        let lists = [&[][..], &[pu], &[pv], &[pu, pv], &[pv, pu]].map(|ls| t.intern_levels(ls));
        let mut all = vec![t.mk_bvar(0), t.mk_bvar(1)];
        for n in names {
            all.extend([
                t.mk_fvar(FVarId(n.0)),
                t.mk_mvar(n),
                t.mk_const(n, lists[0]),
            ]);
        }
        all.extend(levels.map(|l| t.mk_sort(l)));
        all.extend(lists[1..].iter().map(|ls| t.mk_const(u, *ls)));
        let (b, c) = (all[0], all[1]);
        all.extend([t.mk_app(b, c), t.mk_app(c, b), t.mk_app(b, b)]);
        for (d, e) in [(b, c), (c, b)] {
            all.extend([t.mk_lam(x, d, e, info), t.mk_pi(x, d, e, info)]);
            for nondep in [true, false] {
                all.extend(
                    [(b, d, e), (c, d, e)].map(|(ty, v, body)| t.mk_let(x, ty, v, body, nondep)),
                );
            }
        }
        all.extend([1, 2, u64::MAX].map(|n| t.mk_nat_small(n)));
        // (2^64 and the next one: nine bytes, the lowest first)
        let numbers = [0, 1].map(|lowest| [lowest, 0, 0, 0, 0, 0, 0, 0, 1]);
        let numbers = numbers.map(|b| slean_base::number::Natural::from_le_bytes(&b).unwrap());
        all.extend(numbers.iter().map(|n| t.mk_nat_lit(n)));
        all.extend(["", "1", "a"].map(|s| t.mk_str_lit(s)));
        for (of, i, of_what) in [(u, 0, b), (u, 1, b), (v, 0, b), (u, 0, c)] {
            all.push(t.mk_proj(of, i, of_what));
        }
        // (deep down, and twice at one place)
        let deep = |t: &mut _, e| (0..40).fold(e, |e, _| TermsMut::mk_app(t, e, e));
        all.extend([deep(t, b), deep(t, c)]);
        all
    }

    /// A file with the terms that `make` makes.
    fn file<T>(make: impl FnOnce(&mut slean_term::Builder<'_>) -> T) -> (Pack, T) {
        let (file, made) = ByHand::default().file(make).unwrap();
        (Pack::of_bytes(file).unwrap(), made)
    }

    /// spec 011 FR32: whether two constants of one name have the same type, asked of the rows: only binders' names and infos may be others. In two files, whose numbers for
    /// the same term are others, and in one.
    #[test]
    fn terms_are_the_same_by_their_rows() {
        let (one, a) = file(|t| {
            let a = all_other(t, "x", BinderInfo::Default);
            (a, all_other(t, "y", BinderInfo::Implicit))
        });
        let (other, b) = file(|t| {
            for i in 0..9 {
                let n = t.mk_name_num(NameId::ANONYMOUS, i);
                let ty = t.mk_bvar(i as u32);
                t.mk_mvar(n);
                t.mk_lam(n, ty, ty, BinderInfo::Default);
            }
            all_other(t, "z", BinderInfo::StrictImplicit)
        });
        let [one, other] = [&one, &other].map(|pack| TermTables::of(pack).unwrap());
        let all = |two: &mut Two<'_>, a: &[ExprId], b: &[ExprId]| {
            for (i, a) in a.iter().enumerate() {
                for (j, b) in b.iter().enumerate() {
                    let same = two.exprs(a.0, b.0).unwrap();
                    assert_eq!(
                        same,
                        Some(i == j),
                        "the terms {i} and {j}: {:?}, {:?}",
                        a,
                        b
                    );
                }
            }
        };
        assert!(a.0.len() > 60 && a.0.iter().zip(&b).any(|(a, b)| a != b));
        all(&mut Two::new(&one, &other), &a.0, &b);
        all(&mut Two::new(&other, &one), &b, &a.1);
        all(&mut Two::new(&one, &one), &a.0, &a.1);
        all(&mut Two::new(&one, &one), &a.0, &a.0);
    }

    /// Of metadata the rows say nothing: that's asked of the objects.
    #[test]
    fn metadata_is_not_asked_of_the_rows() {
        let (pack, [e, with, other]) = file(|t| {
            let e = t.mk_bvar(0);
            let none = t.intern_mdata(KVMap(vec![]));
            let some = (NameId::ANONYMOUS, slean_term::DataValue::Bool(true));
            let some = t.intern_mdata(KVMap(vec![some]));
            [e, t.mk_mdata(none, e), t.mk_mdata(some, e)]
        });
        let t = TermTables::of(&pack).unwrap();
        let two = &mut Two::new(&t, &t);
        assert_eq!(two.exprs(with.0, other.0).unwrap(), None);
        assert_eq!(two.exprs(with.0, e.0).unwrap(), Some(false));
        assert_eq!(two.exprs(with.0, with.0).unwrap(), Some(true));
    }
}
