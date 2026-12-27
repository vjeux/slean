//! spec 048 FR19: what is known of a word: the least and the greatest number that it may be, and whether it's odd. Each rule is the one of the
//! same name in `proofs/known/Facts.lean`, where it's proved.

/// What is known of a number (`Known.Fact`). (A word has 64 bits at the most; a bound may be one more than the greatest.)
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct Fact {
    pub lo: u128,
    pub hi: u128,
    pub odd: Option<bool>,
}

/// Of any word of `w` bits.
pub(super) fn any(w: u32) -> Fact {
    let hi = 1u128.checked_shl(w).map_or(u128::MAX, |n| n - 1);
    Fact {
        lo: 0,
        hi,
        odd: None,
    }
}

/// The number `k` alone.
pub(super) fn exact(k: u128) -> Fact {
    Fact {
        lo: k,
        hi: k,
        odd: Some(k % 2 == 1),
    }
}

/// A word of `w` bits that is odd, or is even.
pub(super) fn parity(w: u32, odd: bool) -> Fact {
    let odd = Some(odd);
    Fact { odd, ..any(w) }
}

impl Fact {
    /// Whether all that `less` says is so by this.
    pub fn says(&self, less: &Fact) -> bool {
        less.lo <= self.lo && self.hi <= less.hi && (less.odd.is_none() || less.odd == self.odd)
    }

    /// Whether some number of `w` bits may be as this says, by its bounds, and these are such numbers. (Where that is so of two facts, a sum of
    /// their bounds has 65 bits at the most.)
    pub fn within(&self, w: u32) -> bool {
        self.lo <= self.hi && self.hi <= any(w).hi
    }

    fn fit(self) -> Fact {
        let Some(odd) = self.odd else {
            return self;
        };
        let is = |n: u128| n % 2 == u128::from(odd);
        Fact {
            lo: if is(self.lo) { self.lo } else { self.lo + 1 },
            hi: if is(self.hi) {
                self.hi
            } else {
                self.hi.saturating_sub(1)
            },
            ..self
        }
    }

    /// What this says, as narrow as it is by itself.
    pub fn tidy(self) -> Fact {
        match self.fit() {
            f if f.lo == f.hi => exact(f.lo),
            f => f,
        }
    }

    /// Of a number that is as this and as `other` says.
    pub fn both(&self, other: &Fact) -> Fact {
        let both = Fact {
            lo: self.lo.max(other.lo),
            hi: self.hi.min(other.hi),
            odd: self.odd.or(other.odd),
        };
        both.tidy()
    }

    /// Whether no number is so.
    pub fn none(&self) -> bool {
        self.hi < self.lo
    }

    /// Of a number that is as this or as `other` says.
    pub fn either(&self, other: &Fact) -> Fact {
        Fact {
            lo: self.lo.min(other.lo),
            hi: self.hi.max(other.hi),
            odd: self.odd.filter(|_| self.odd == other.odd),
        }
    }
}

fn apart(f: &Fact, g: &Fact) -> Option<bool> {
    Some(f.odd? != g.odd?)
}

/// What a sum is, and whether it had no room in `w` bits.
pub(super) fn sum(w: u32, f: &Fact, g: &Fact) -> (Fact, Option<bool>) {
    let odd = apart(f, g);
    let (lo, hi, all) = (f.lo + g.lo, f.hi + g.hi, 1 << w);
    if hi < all {
        return (Fact { lo, hi, odd }, Some(false));
    }
    let odd = odd.filter(|_| w > 0);
    if all <= lo {
        let (lo, hi) = (lo - all, hi - all);
        (Fact { lo, hi, odd }, Some(true))
    } else {
        (Fact { odd, ..any(w) }, None)
    }
}

/// What a difference is, and whether it's below 0.
pub(super) fn less(w: u32, f: &Fact, g: &Fact) -> (Fact, Option<bool>) {
    let odd = apart(f, g).filter(|_| w > 0);
    if g.hi <= f.lo {
        // (a natural number's, as Lean's: of a fact that no number is as, like a planted one, it might be below 0)
        let (lo, hi) = (f.lo - g.hi, f.hi.saturating_sub(g.lo));
        (Fact { lo, hi, odd }, Some(false))
    } else {
        (Fact { odd, ..any(w) }, (f.hi < g.lo).then_some(true))
    }
}

pub(super) fn and(f: &Fact, g: &Fact) -> Fact {
    let odd = match (f.odd, g.odd) {
        (Some(a), Some(b)) => Some(a && b),
        (Some(false), _) | (_, Some(false)) => Some(false),
        _ => None,
    };
    let hi = f.hi.min(g.hi);
    Fact { lo: 0, hi, odd }
}

pub(super) fn shr(f: &Fact, k: u32) -> Fact {
    Fact {
        lo: f.lo >> k,
        hi: f.hi >> k,
        odd: f.odd.filter(|_| k == 0),
    }
}

/// What the lowest `r` bits of a number are.
pub(super) fn reduce(r: u32, f: &Fact) -> Fact {
    match f.hi < 1 << r {
        true => *f,
        false => {
            let odd = f.odd.filter(|_| r > 0);
            Fact { odd, ..any(r) }
        }
    }
}

pub(super) fn eq(f: &Fact, g: &Fact) -> Option<bool> {
    if f.hi < g.lo || g.hi < f.lo || apart(f, g) == Some(true) {
        Some(false)
    } else {
        (f.lo == f.hi && g.lo == g.hi && f.lo == g.lo).then_some(true)
    }
}

pub(super) fn lt(f: &Fact, g: &Fact) -> Option<bool> {
    if f.hi < g.lo {
        Some(true)
    } else {
        (g.hi <= f.lo).then_some(false)
    }
}

/// What is known of a byte that a comparison gives.
pub(super) fn bit(b: Option<bool>) -> Fact {
    match b {
        Some(b) => exact(b.into()),
        None => Fact {
            lo: 0,
            hi: 1,
            odd: None,
        },
    }
}

/// What is known of two numbers more where they are equal, or aren't.
pub(super) fn when_eq(f: &Fact, g: &Fact, yes: bool) -> (Fact, Fact) {
    if yes {
        return (f.both(g), f.both(g));
    }
    let but = |f: &Fact, g: &Fact| {
        if g.lo != g.hi {
            *f
        } else if f.lo == g.lo {
            let lo = f.lo + 1;
            f.both(&Fact { lo, ..*f })
        } else if f.hi == g.lo {
            let hi = f.hi.saturating_sub(1);
            f.both(&Fact { hi, ..*f })
        } else {
            *f
        }
    };
    (but(f, g), but(g, f))
}

/// What is known of two numbers more where the first is below the second, or isn't.
pub(super) fn when_lt(f: &Fact, g: &Fact, yes: bool) -> (Fact, Fact) {
    let ((lo, hi), of_g) = match yes {
        true => ((f.lo, g.hi.saturating_sub(1)), (f.lo + 1, g.hi)),
        false => ((g.lo, f.hi), (g.lo, f.hi)),
    };
    let f = f.both(&Fact { lo, hi, ..*f });
    let (lo, hi) = of_g;
    (f, g.both(&Fact { lo, hi, ..*g }))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// How many bits the words have here: few enough to look at all of them.
    const W: u32 = 3;

    impl Fact {
        fn is_of(&self, n: u128) -> bool {
            self.lo <= n && n <= self.hi && self.odd.is_none_or(|odd| (n % 2 == 1) == odd)
        }
    }

    fn every_fact() -> Vec<Fact> {
        let all = 1 << W;
        let bounds = (0..all).flat_map(|lo| (0..all).map(move |hi| (lo, hi)));
        let odd = [None, Some(false), Some(true)];
        let facts = bounds.flat_map(|(lo, hi)| odd.map(|odd| Fact { lo, hi, odd }));
        facts.collect()
    }

    /// spec 048 FR19: what a rule says is so of every number that it's said of: each rule beside what the instruction gives, for all facts and
    /// all words of three bits. (Lean's proof is of its version. This is of ours.)
    #[test]
    fn what_a_rule_says_is_so() {
        let (all, facts) = (1u128 << W, every_fact());
        for f in &facts {
            for n in (0..all).filter(|n| f.is_of(*n)) {
                assert!(f.tidy().is_of(n) && !f.none(), "{f:?} {n}");
                for k in 0..W {
                    assert!(shr(f, k).is_of(n >> k), "{f:?} {n} >> {k}");
                    assert!(reduce(k, f).is_of(n % (1 << k)), "{f:?} {n} to {k} bits");
                }
            }
            for g in &facts {
                let ((s, over), (d, below)) = (sum(W, f, g), less(W, f, g));
                let (both, either) = (f.both(g), f.either(g));
                for m in (0..all).filter(|m| f.is_of(*m)) {
                    assert!(either.is_of(m), "{f:?} or {g:?}: {m}");
                    assert!(!g.is_of(m) || both.is_of(m), "{f:?} and {g:?}: {m}");
                    assert!(!f.says(g) || g.is_of(m), "{f:?} says {g:?}: {m}");
                    for n in (0..all).filter(|n| g.is_of(*n)) {
                        let said = format!("{f:?} {m}, {g:?} {n}");
                        let is = |b: Option<bool>, is: bool| b.is_none_or(|b| b == is);
                        assert!(s.is_of((m + n) % all) && is(over, m + n >= all), "{said}");
                        assert!(d.is_of((all + m - n) % all) && is(below, m < n), "{said}");
                        assert!(and(f, g).is_of(m & n), "{said}");
                        assert!(is(eq(f, g), m == n) && is(lt(f, g), m < n), "{said}");
                        assert!(bit(eq(f, g)).is_of(u128::from(m == n)), "{said}");
                        let (a, b) = when_eq(f, g, m == n);
                        assert!(a.is_of(m) && b.is_of(n), "{said}");
                        let (a, b) = when_lt(f, g, m < n);
                        assert!(a.is_of(m) && b.is_of(n), "{said}");
                    }
                }
            }
        }
    }

    /// The rules know something: what a number's tag and a comparison say of `n - 1`.
    #[test]
    fn a_number_that_is_not_0_has_one_to_take_away() {
        let small = parity(64, true).tidy();
        let (n, _) = when_eq(&small, &exact(1), false);
        assert_eq!((n.lo, n.odd), (3, Some(true)));
        assert_eq!(less(64, &n, &exact(2)).1, Some(false));
        assert_eq!(less(64, &small, &exact(2)).1, None);
        assert_eq!(any(64).hi, u128::from(u64::MAX));
    }
}
