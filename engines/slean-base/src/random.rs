//! **Numbers at random** (spec 004 FR85), for tests, fuzzers and samples: the same for a seed on every machine, so that
//! what fails can be run again.

/// SplitMix64 (Steele, Lea and Flood, 2014). Any seed will do, 0 too.
#[derive(Clone, Debug)]
pub struct Random(u64);

impl Random {
    pub fn new(seed: u64) -> Random {
        Random(seed)
    }

    /// The one for case `i` of the many of a seed. (A seed that is a multiple of the generator's own step away from another
    /// gives the other's numbers, some later.)
    pub fn of_case(seed: u64, i: u64) -> Random {
        Random(Random(seed ^ Random(i).bits()).bits())
    }

    /// 64 bits.
    pub fn bits(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// A number below `n`, or 0 where there is none.
    pub fn below<N: TryFrom<u64>>(&mut self, n: N) -> N
    where
        u64: TryFrom<N>,
    {
        let Ok(n) = u64::try_from(n) else {
            panic!("nothing is below a number below 0")
        };
        let Ok(x) = N::try_from(self.bits() % n.max(1)) else {
            unreachable!("it's below `n`")
        };
        x
    }

    /// Whether something happens that does `k` times in `n`.
    pub fn chance(&mut self, k: u64, n: u64) -> bool {
        self.below(n) < k
    }

    /// One of `xs`, which aren't none.
    pub fn pick<'a, T>(&mut self, xs: &'a [T]) -> &'a T {
        &xs[self.below(xs.len())]
    }

    /// Puts `xs` in another order, each as likely as any other (Fisher and Yates).
    pub fn shuffle<T>(&mut self, xs: &mut [T]) {
        for i in (1..xs.len()).rev() {
            xs.swap(i, self.below(i + 1));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR85: the generator is SplitMix64, whose first numbers for the seed 1234567 are published with the
    /// reference implementation, and what's drawn is within its bounds.
    #[test]
    fn a_seed_s_numbers_are_the_same_everywhere() {
        let mut r = Random::new(1_234_567);
        let first = [(); 5].map(|()| r.bits());
        let published = [
            6_457_827_717_110_365_317,
            3_203_168_211_198_807_973,
            9_817_491_932_198_370_423,
            4_593_380_528_125_082_431,
            16_408_922_859_458_223_821,
        ];
        assert_eq!(first, published);
        assert_eq!((r.below(0_usize), r.below(1_u32)), (0, 0));
        // no case has another's numbers, moved by some
        let cases = (0..3).flat_map(|seed| (0..200).map(move |i| Random::of_case(seed, i)));
        let mut all: Vec<u64> = cases
            .flat_map(|mut r| [(); 20].map(|()| r.bits()))
            .collect();
        all.sort_unstable();
        assert!(all.windows(2).all(|w| w[0] != w[1]));
        let mut all: Vec<usize> = (0..100).collect();
        r.shuffle(&mut all);
        assert!(!all.is_sorted());
        all.sort_unstable();
        assert!(all.into_iter().eq(0..100));
        let often = (0..10_000).filter(|_| r.chance(3, 10)).count();
        assert!((2_800..3_200).contains(&often), "{often}");
    }
}
