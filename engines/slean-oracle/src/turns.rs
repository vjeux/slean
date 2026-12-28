//! Several sides measured by turns (spec 004 FR46): in which order each round asks them, and what the rounds say together.

/// The sides of round `round`, by their numbers, in the order in which they run: as given in the first round, and turned by one in each after it. After
/// as many rounds as there are sides, or a multiple, each has had each place equally often. (A later run is quicker, by 1% for the second of two and
/// more for a third. Dec 27: 1.24.0 always ran before 1.23.0, and three programs that took as long as before were called slower. An order that's
/// reversed every other round leaves the middle one of three in the middle.)
pub fn order(sides: usize, round: usize) -> Vec<usize> {
    (0..sides).map(|place| (place + round) % sides).collect()
}

/// `rounds`, or a few more, so that each of `sides` sides gets each place equally often.
pub fn whole(rounds: usize, sides: usize) -> usize {
    rounds.max(1).next_multiple_of(sides.max(1))
}

/// The middle one of `of`, or what lies between the middle two.
pub fn median(mut of: Vec<f64>) -> Option<f64> {
    of.sort_by(f64::total_cmp);
    let n = of.len();
    (n > 0).then(|| (of[(n - 1) / 2] + of[n / 2]) / 2.0)
}

/// What the rounds say of how long one side takes by another one's time: the middle one of `quotients`, one for each round, and what the true middle lies
/// between, at 95 to 100, where there are rounds enough to say so. (Whatever way the times are spread, a round's quotient is above the true middle or below
/// it like a coin's sides: so it's outside the `k` smallest and the `k` largest of `n` where fewer than `k` of `n` coins fall on one side.)
pub fn middle(quotients: Vec<f64>) -> Option<(f64, Option<(f64, f64)>)> {
    let n = quotients.len();
    let mut sorted = quotients.clone();
    sorted.sort_by(f64::total_cmp);
    // (`chance`: that `k` coins of `n` fall on one side; `outside`: that at most `k` do, on one or the other)
    let (mut k, mut chance, mut outside) = (0, 0.5f64.powi(n as i32), 0.0);
    while k < n {
        outside += 2.0 * chance;
        if outside > 0.05 {
            break;
        }
        chance *= (n - k) as f64 / (k + 1) as f64;
        k += 1;
    }
    let between = (k > 0).then(|| (sorted[k - 1], sorted[n - k]));
    Some((median(quotients)?, between))
}

/// [`middle`], as a report says it: `1.059 (1.042 to 1.079)`, and whether that's a difference.
pub fn said(quotients: Vec<f64>) -> String {
    match middle(quotients) {
        None => "no round".into(),
        Some((middle, None)) => {
            format!("{middle:.3} (too few rounds to say more: six at least)")
        }
        Some((middle, Some((from, to)))) => {
            let is = match (from > 1.0, to < 1.0) {
                (true, _) => "longer",
                (_, true) => "shorter",
                _ => "no difference that shows",
            };
            format!("{middle:.3} ({from:.3} to {to:.3}): {is}")
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR46: each side gets each place equally often, by as many rounds as there are sides or a multiple; the order starts as it was given.
    #[test]
    fn each_side_gets_each_place() {
        assert_eq!(order(3, 0), [0, 1, 2]);
        assert_eq!(order(3, 1), [1, 2, 0]);
        assert_eq!(order(2, 3), [1, 0]);
        assert_eq!(order(0, 5), [0; 0]);
        for sides in 1..6 {
            let rounds = whole(7, sides);
            assert!(rounds >= 7 && rounds < 7 + sides);
            for side in 0..sides {
                let mut places = vec![0; sides];
                for round in 0..rounds {
                    let at = order(sides, round).iter().position(|s| *s == side);
                    places[at.unwrap()] += 1;
                }
                assert_eq!(places, vec![rounds / sides; sides]);
            }
        }
    }

    /// spec 004 FR46: the range of the true middle, worked out by hand: of six coins all fall on one side once in 32 times, so six rounds' smallest and
    /// largest are 97% (five's 94%, which is too little); of twelve at most two on one side 158 times in 4,096, so the third ones are 96%.
    #[test]
    fn the_range_of_a_middle_is_the_coins() {
        let rounds = |n: u32| (1..=n).map(f64::from).collect::<Vec<_>>();
        assert_eq!(middle(rounds(5)), Some((3.0, None)));
        assert_eq!(middle(rounds(6)), Some((3.5, Some((1.0, 6.0)))));
        assert_eq!(middle(rounds(8)), Some((4.5, Some((1.0, 8.0)))));
        assert_eq!(middle(rounds(12)), Some((6.5, Some((3.0, 10.0)))));
        assert_eq!(middle(vec![]), None);
        assert_eq!(median(vec![3.0, 1.0, 2.0]), Some(2.0));
        // (`cb-channel`'s twelve rounds of Dec 27, 1.24.0's time by 1.23.0's)
        let longer = [
            1.06, 1.07, 1.09, 1.05, 1.07, 1.10, 1.04, 1.04, 1.06, 1.07, 1.09, 1.07,
        ];
        assert_eq!(said(longer.to_vec()), "1.070 (1.050 to 1.090): longer");
        let same = [0.99, 1.02, 0.98, 1.01, 1.0, 1.03];
        assert!(said(same.to_vec()).ends_with(": no difference that shows"));
    }
}
