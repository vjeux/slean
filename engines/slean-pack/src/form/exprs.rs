//! A library's expressions while its file is made: each once, in the order in which they came, a row's parts before the row. A library has a hundred million of them, so
//! a row is 13 bytes, and what finds one again goes before the file is written ([`Exprs::is_whole`]).

use super::layout::expr;
use crate::format::SectionKind;
use crate::raw::Error;
use crate::tables::ByContent;
use slean_base::hash::{FNV1A_OFFSET, fold};
use slean_term::{
    BinderInfo, ExprId, ExprView, FVarId, LevelId, LevelsId, MDataId, NameId, NatId, NatValue,
    StrId,
};

pub(crate) struct Exprs {
    /// What each is: a kind of [`expr`], and one of those that have no kind of their own there behind [`expr::OTHER`].
    what: Vec<u8>,
    rows: Vec<[u32; 3]>,
    /// The values and the bodies of the `let`s, which have a number too many: a `let`'s last one says its place here.
    lets: Vec<[u32; 2]>,
    /// What their numbers stay below.
    most: u32,
    by_content: ByContent,
}

/// What `v` is, and its numbers, 0 for those that it doesn't have.
fn says(v: &ExprView) -> (u8, [u32; 4]) {
    let other = |which| expr::OTHER + which;
    match *v {
        ExprView::App(f, a) => (expr::APP, [f.0, a.0, 0, 0]),
        ExprView::Lam(x, t, b, bi) => (expr::LAM + bi as u8, [x.0, t.0, b.0, 0]),
        ExprView::Pi(x, t, b, bi) => (expr::PI + bi as u8, [x.0, t.0, b.0, 0]),
        ExprView::Let(x, t, v, b, false) => (expr::LET, [x.0, t.0, v.0, b.0]),
        ExprView::Let(x, t, v, b, true) => (expr::HAVE, [x.0, t.0, v.0, b.0]),
        ExprView::Const(c, ls) => (expr::CONST, [c.0, ls.0, 0, 0]),
        ExprView::Proj(st, k, x) => (expr::PROJ, [st.0, k, x.0, 0]),
        ExprView::MData(d, x) => (expr::MDATA, [d.0, x.0, 0, 0]),
        ExprView::BVar(k) => (other(expr::BVAR), [k, 0, 0, 0]),
        ExprView::Sort(l) => (other(expr::SORT), [l.0, 0, 0, 0]),
        ExprView::Nat(NatValue::Small(n)) => (other(expr::NAT), [n as u32, (n >> 32) as u32, 0, 0]),
        ExprView::Nat(NatValue::Big(n)) => (other(expr::BIG_NAT), [n.0, 0, 0, 0]),
        ExprView::Str(s) => (other(expr::STR), [s.0, 0, 0, 0]),
        ExprView::FVar(f) => (other(expr::FVAR), [f.0, 0, 0, 0]),
        ExprView::MVar(x) => (other(expr::MVAR), [x.0, 0, 0, 0]),
    }
}

fn hash((what, its): (u8, [u32; 4])) -> u64 {
    let two = |a: u32, b: u32| u64::from(a) | u64::from(b) << 32;
    let h = fold(fold(FNV1A_OFFSET, u64::from(what)), two(its[0], its[1]));
    fold(h, two(its[2], its[3]))
}

impl Exprs {
    /// None yet; there will be no more than `most`.
    pub fn below(most: u32) -> Exprs {
        Exprs {
            what: Vec::new(),
            rows: Vec::new(),
            lets: Vec::new(),
            most,
            by_content: ByContent::default(),
        }
    }

    pub fn len(&self) -> usize {
        self.rows.len()
    }

    /// What the row `r` says, its numbers as [`says`] has them.
    fn said(&self, r: u32) -> Option<(u8, [u32; 4])> {
        let (what, [a, b, c]) = (*self.what.get(r as usize)?, *self.rows.get(r as usize)?);
        Some(match what {
            expr::LET | expr::HAVE => {
                let [value, body] = self.lets[c as usize];
                (what, [a, b, value, body])
            }
            _ => (what, [a, b, c, 0]),
        })
    }

    /// The expression `r`; `None` where there's none.
    pub fn view(&self, r: u32) -> Option<ExprView> {
        let (what, [a, b, c, d]) = self.said(r)?;
        let binder = |first: u8| BinderInfo::from_u8(what - first).expect("one of four");
        let name = NameId(a);
        Some(match what {
            expr::APP => ExprView::App(ExprId(a), ExprId(b)),
            expr::LAM..expr::PI => ExprView::Lam(name, ExprId(b), ExprId(c), binder(expr::LAM)),
            expr::PI..expr::LET => ExprView::Pi(name, ExprId(b), ExprId(c), binder(expr::PI)),
            expr::LET | expr::HAVE => {
                ExprView::Let(name, ExprId(b), ExprId(c), ExprId(d), what == expr::HAVE)
            }
            expr::CONST => ExprView::Const(name, LevelsId(b)),
            expr::PROJ => ExprView::Proj(name, b, ExprId(c)),
            expr::MDATA => ExprView::MData(MDataId(a), ExprId(b)),
            _ => match what - expr::OTHER {
                expr::BVAR => ExprView::BVar(a),
                expr::SORT => ExprView::Sort(LevelId(a)),
                expr::NAT => ExprView::Nat(NatValue::Small(u64::from(a) | u64::from(b) << 32)),
                expr::BIG_NAT => ExprView::Nat(NatValue::Big(NatId(a))),
                expr::STR => ExprView::Str(StrId(a)),
                expr::FVAR => ExprView::FVar(FVarId(a)),
                _ => ExprView::MVar(name),
            },
        })
    }

    /// The row of `v`, whose parts are here.
    pub fn intern(&mut self, v: &ExprView) -> Result<ExprId, Error> {
        let its = says(v);
        let of = hash(its);
        if let Some(r) = self.by_content.find(of, |r| self.said(r) == Some(its)) {
            return Ok(ExprId(r));
        }
        let r = crate::tables::number(SectionKind::Expr, self.rows.len(), self.most)?;
        let (what, [a, b, c, d]) = its;
        let last = match what {
            expr::LET | expr::HAVE => {
                self.lets.push([c, d]);
                (self.lets.len() - 1) as u32
            }
            _ => c,
        };
        self.what.push(what);
        self.rows.push([a, b, last]);
        let mut by_content = std::mem::take(&mut self.by_content);
        by_content.add(of, r, |r| hash(self.said(r).expect("one of them")));
        self.by_content = by_content;
        Ok(ExprId(r))
    }

    /// No other one comes: what finds one by its contents goes.
    pub fn is_whole(&mut self) {
        self.by_content = ByContent::default();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use slean_base::random::Random;

    /// spec 017 FR53: an expression of any kind comes back as it was, equal ones have one row, and no two others, however often the index has grown.
    #[test]
    fn an_expression_has_one_row_which_says_it() {
        let mut r = Random::new(1);
        let mut all = Exprs::below(crate::format::NONE);
        let mut rows: Vec<ExprView> = Vec::new();
        for i in 0..200_000u32 {
            let mut some = |most: u32| r.below(most);
            // (small numbers, so that many are the same, and the largest)
            let mut any = || match some(8) {
                0 => u32::MAX - some(3),
                _ => some(12),
            };
            let (a, b, c, d) = (any(), any(), any(), any());
            let (e, n) = (ExprId, NameId(a));
            let bi = BinderInfo::from_u8((b % 4) as u8).unwrap();
            let v = match i % 17 {
                0 => ExprView::App(e(a), e(b)),
                1 => ExprView::Lam(n, e(b), e(c), bi),
                2 => ExprView::Pi(n, e(b), e(c), bi),
                3 => ExprView::Let(n, e(b), e(c), e(d), false),
                4 => ExprView::Let(n, e(b), e(c), e(d), true),
                5 => ExprView::Const(n, LevelsId(b)),
                6 => ExprView::Proj(n, b, e(c)),
                7 => ExprView::MData(MDataId(a), e(b)),
                8 => ExprView::BVar(a),
                9 => ExprView::Sort(LevelId(a)),
                10 => ExprView::Nat(NatValue::Small(u64::from(a) << 32 | u64::from(b))),
                11 => ExprView::Nat(NatValue::Big(NatId(a))),
                12 => ExprView::Str(StrId(a)),
                13 => ExprView::FVar(FVarId(a)),
                14 => ExprView::MVar(n),
                15 => ExprView::App(e(i), e(b)),
                _ => ExprView::Let(n, e(i), e(c), e(d), i % 2 == 0),
            };
            let row = all.intern(&v).unwrap().0 as usize;
            match rows.get(row) {
                Some(was) => assert_eq!(*was, v, "{i}"),
                None => {
                    assert_eq!(row, rows.len(), "{i}");
                    rows.push(v);
                }
            }
        }
        assert!(
            rows.len() > 20_000 && rows.len() < 100_000,
            "{}",
            rows.len()
        );
        let once: std::collections::HashSet<String> =
            rows.iter().map(|v| format!("{v:?}")).collect();
        assert_eq!((once.len(), all.len()), (rows.len(), rows.len()));
        all.is_whole();
        for (r, v) in (0..).zip(&rows) {
            assert_eq!(all.view(r), Some(*v));
        }
        assert_eq!(all.view(rows.len() as u32), None);
    }
}
