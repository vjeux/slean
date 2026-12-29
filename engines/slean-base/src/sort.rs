//! Lean's sorts, one copy each: every port that sorts as Lean does sorts here (spec 002 FR39).
//!
//! `Array.qsort` isn't stable, and all of them are given comparisons that say nothing of some elements (a strict one to
//! `List.mergeSort` among them). Where those end then follows from the steps alone, and is part of what a program
//! prints, of the terms a tactic builds and of what a definition computes, so the steps are Lean's (Lean 4, Apache 2.0),
//! the same in every version from 4.33 to 4.37.

/// `Array.qsort as lt` (Init/Data/Array/QSort/Basic.lean).
pub fn qsort<T>(v: &mut [T], lt: impl FnMut(&T, &T) -> bool) {
    qsort_partitions(v, lt);
}

/// [`qsort`], and how often it called `qpartition`: Lean's makes a pair each time.
pub fn qsort_partitions<T>(v: &mut [T], mut lt: impl FnMut(&T, &T) -> bool) -> usize {
    let mut lt = |a: &T, b: &T| Ok::<bool, std::convert::Infallible>(lt(a, b));
    match try_qsort_between(v, 0, v.len().saturating_sub(1), &mut lt) {
        Ok(n) => n,
        Err(e) => match e {},
    }
}

/// `Array.qsort as lt lo hi`: `v[lo..=hi]` sorted. As `Array.qsort` does, it takes the array's last index for one
/// that is past it, and `lo` for a `hi` that is before it.
pub fn qsort_between<T>(v: &mut [T], lo: usize, hi: usize, mut lt: impl FnMut(&T, &T) -> bool) {
    let mut lt = |a: &T, b: &T| Ok::<bool, std::convert::Infallible>(lt(a, b));
    match try_qsort_between(v, lo, hi, &mut lt) {
        Ok(_) => {}
        Err(e) => match e {},
    }
}

/// [`qsort`] by a comparison that can fail, at which the sort ends, its elements in some order.
pub fn try_qsort<T, E>(
    v: &mut [T],
    mut lt: impl FnMut(&T, &T) -> Result<bool, E>,
) -> Result<(), E> {
    try_qsort_between(v, 0, v.len().saturating_sub(1), &mut lt).map(drop)
}

fn try_qsort_between<T, E>(
    v: &mut [T],
    lo: usize,
    hi: usize,
    lt: &mut impl FnMut(&T, &T) -> Result<bool, E>,
) -> Result<usize, E> {
    let Some(last) = v.len().checked_sub(1) else {
        return Ok(0);
    };
    let lo = lo.min(last);
    sort(v, lo, lo.max(hi.min(last)), lt)
}

/// `qsort.sort`: what is right of the pivot is a tail call, so a loop. How often it partitioned.
fn sort<T, E>(
    v: &mut [T],
    mut lo: usize,
    hi: usize,
    lt: &mut impl FnMut(&T, &T) -> Result<bool, E>,
) -> Result<usize, E> {
    let mut partitions = 0;
    while lo < hi {
        partitions += 1;
        let mid = qpartition(v, lo, hi, lt)?;
        if mid >= hi {
            break;
        }
        partitions += sort(v, lo, mid, lt)?;
        lo = mid + 1;
    }
    Ok(partitions)
}

/// `qpartition as lt lo hi`: the median of the first, the middle and the last element goes to `hi`, and is the
/// pivot; the ones less than it go before the others, and it goes between. Where it is then.
fn qpartition<T, E>(
    v: &mut [T],
    lo: usize,
    hi: usize,
    lt: &mut impl FnMut(&T, &T) -> Result<bool, E>,
) -> Result<usize, E> {
    let mid = (lo + hi) / 2;
    if lt(&v[mid], &v[lo])? {
        v.swap(lo, mid);
    }
    if lt(&v[hi], &v[lo])? {
        v.swap(lo, hi);
    }
    if lt(&v[mid], &v[hi])? {
        v.swap(mid, hi);
    }
    // (the pivot stays at `hi` while the others are looked at: every swap is of two before it)
    let mut i = lo;
    for k in lo..hi {
        if lt(&v[k], &v[hi])? {
            v.swap(i, k);
            i += 1;
        }
    }
    v.swap(i, hi);
    Ok(i)
}

/// `List.mergeSort xs le` (Init/Data/List/Sort/Basic.lean): the first half, rounded up, and the second are sorted, and
/// merged, the left one's next where `le` holds of the two.
pub fn merge_sort<T>(v: Vec<T>, mut le: impl FnMut(&T, &T) -> bool) -> Vec<T> {
    fn go<T>(mut left: Vec<T>, le: &mut impl FnMut(&T, &T) -> bool) -> Vec<T> {
        if left.len() < 2 {
            return left;
        }
        let right = left.split_off(left.len().div_ceil(2));
        let mut out = Vec::with_capacity(left.len() + right.len());
        let mut left = go(left, le).into_iter().peekable();
        let mut right = go(right, le).into_iter().peekable();
        while let (Some(a), Some(b)) = (left.peek(), right.peek()) {
            let next = if le(a, b) { &mut left } else { &mut right };
            out.extend(next.next());
        }
        out.extend(left);
        out.extend(right);
        out
    }
    go(v, &mut le)
}

/// `Array.insertionSort xs lt` (Init/Data/Array/InsertionSort.lean): each element changes places with the one before it
/// for as long as it is less than that one.
pub fn insertion_sort<T>(v: &mut [T], mut lt: impl FnMut(&T, &T) -> bool) {
    for i in 1..v.len() {
        let mut j = i;
        while j > 0 && lt(&v[j], &v[j - 1]) {
            v.swap(j, j - 1);
            j -= 1;
        }
    }
}

/// `Array.binInsert lt xs k` (Init/Data/Array/BinSearch.lean): `k` in its place, or in the place of the one that is
/// neither less nor greater, which is looked for first at both ends and then in the middle.
pub fn bin_insert<T>(v: &mut Vec<T>, k: T, mut lt: impl FnMut(&T, &T) -> bool) {
    let Some(last) = v.len().checked_sub(1) else {
        return v.push(k);
    };
    if lt(&k, &v[0]) {
        v.insert(0, k);
    } else if !lt(&v[0], &k) {
        v[0] = k;
    } else if lt(&v[last], &k) {
        v.push(k);
    } else if !lt(&k, &v[last]) {
        v[last] = k;
    } else {
        // `binInsertAux`: `v[lo]` is less than `k`
        let (mut lo, mut hi) = (0, last);
        loop {
            let mid = (lo + hi) / 2;
            if lt(&v[mid], &k) {
                if mid == lo {
                    return v.insert(lo + 1, k);
                }
                lo = mid;
            } else if lt(&k, &v[mid]) {
                hi = mid;
            } else {
                v[mid] = k;
                return;
            }
        }
    }
}

/// `Array.getMax? xs lt` (Init/Data/Array/Basic.lean): the first of those that are the greatest.
pub fn get_max<T>(v: impl IntoIterator<Item = T>, mut lt: impl FnMut(&T, &T) -> bool) -> Option<T> {
    v.into_iter()
        .reduce(|best, a| if lt(&best, &a) { a } else { best })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 002 FR39: an `n` past the end and a `lo` past `hi` are taken as `Array.qsort` takes them, and an empty
    /// array is left alone. The answers are stock Lean 4.36.0's, of `#[5, 3, 9, 1, 7].qsort (· < ·) lo hi`.
    #[test]
    fn bounds_are_taken_as_lean_takes_them() {
        for (lo, hi, sorted) in [
            (0, 4, [1, 3, 5, 7, 9]),
            (0, 99, [1, 3, 5, 7, 9]),
            (1, 3, [5, 1, 3, 9, 7]),
            (3, 1, [5, 3, 9, 1, 7]),
            (2, 99, [5, 3, 1, 7, 9]),
            (99, 99, [5, 3, 9, 1, 7]),
        ] {
            let mut v = [5, 3, 9, 1, 7];
            qsort_between(&mut v, lo, hi, |a, b| a < b);
            assert_eq!(v, sorted, "{lo} {hi}");
        }
        qsort(&mut [] as &mut [u8], |_, _| unreachable!());
        assert_eq!(merge_sort(Vec::<u8>::new(), |_, _| unreachable!()), []);
    }

    /// `xs.foldl (fun h x => (h ^^^ x.toUInt64) * 0x100000001b3) h`
    fn mix(h: u64, xs: impl IntoIterator<Item = usize>) -> u64 {
        xs.into_iter()
            .fold(h, |h, x| (h ^ x as u64).wrapping_mul(0x100_0000_01b3))
    }
    const START: u64 = 0xcbf2_9ce4_8422_2325;

    /// `n` numbers, of which about every third is there twice or more:
    /// `(List.range n).map fun i => (i * 7919 + n) % (n * 2 / 3 + 1)`.
    fn numbers(n: usize) -> Vec<usize> {
        (0..n).map(|i| (i * 7919 + n) % (n * 2 / 3 + 1)).collect()
    }

    /// `(numbers n).zipIdx.map fun (x, i) => (x / 3, i)`: sorted by the first, and told apart by the second.
    fn tagged(n: usize) -> Vec<(usize, usize)> {
        numbers(n).into_iter().map(|x| x / 3).zip(0..).collect()
    }

    /// `let h := a.toUInt64 * 1442695040888963407 + …; ((h ^^^ (h >>> 29)) * 0xbf58476d1ce4e5b9) >>> 63 == 1`
    fn noise(seed: usize, a: usize, b: usize) -> bool {
        let h = (seed as u64)
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add((a as u64).wrapping_mul(1_442_695_040_888_963_407))
            .wrapping_add((b as u64).wrapping_mul(4_354_685_564_936_845_319));
        (h ^ (h >> 29)).wrapping_mul(0xbf58_476d_1ce4_e5b9) >> 63 == 1
    }

    /// Both sorts of `v`, each mixed into its number of `h`.
    fn both<T: Clone>(
        h: &mut [u64; 2],
        v: Vec<T>,
        lt: impl Fn(&T, &T) -> bool,
        shown: impl Fn(&T) -> usize,
    ) {
        let mut q = v.clone();
        qsort(&mut q, &lt);
        h[0] = mix(h[0], q.iter().map(&shown));
        h[1] = mix(h[1], merge_sort(v, &lt).iter().map(&shown));
    }

    /// spec 002 FR39: every relation there is on four numbers, so the ones that are no order too. The answers are stock
    /// Lean 4.36.0's: `(List.range 65536).foldl (fun h r => mix h (#[0, 1, 2, 3].qsort (rel r)).toList) start` with
    /// `rel r a b := r.testBit (a * 4 + b)`, and the same of `[0, 1, 2, 3].mergeSort (rel r)`.
    #[test]
    fn any_relation_on_four_numbers_sorts_as_in_lean() {
        let mut h = [START; 2];
        for r in 0..1usize << 16 {
            both(
                &mut h,
                vec![0, 1, 2, 3],
                |a, b| r >> (a * 4 + b) & 1 == 1,
                |x| *x,
            );
        }
        assert_eq!(h, [16_207_357_965_077_030_885, 13_591_291_958_972_785_445]);
    }

    /// spec 002 FR39: up to 99 numbers by relations without rhyme or reason, and where equal elements end by strict
    /// orders and others. The answers are stock Lean 4.36.0's, of the same loops.
    #[test]
    fn longer_lists_and_equal_elements_sort_as_in_lean() {
        let mut h = [START; 2];
        for n in 0..100 {
            for s in n * 100..n * 100 + 20 {
                both(&mut h, numbers(n), |a, b| noise(s, *a, *b), |x| *x);
            }
        }
        assert_eq!(h, [18_091_398_408_739_073_085, 7_017_691_351_289_265_405]);

        let (mut strict, mut other) = ([START; 2], [START; 2]);
        for n in 0..100 {
            both(&mut strict, tagged(n), |a, b| a.0 < b.0, |x| x.1);
            both(&mut other, tagged(n), |a, b| a.0 <= b.0, |x| x.1);
        }
        assert_eq!(
            strict,
            [3_285_909_445_613_848_751, 17_377_766_082_701_792_823]
        );
        assert_eq!(
            other,
            [16_495_821_931_004_016_585, 9_235_705_988_153_233_015]
        );
    }

    /// spec 002 FR39: insertion, one element into a sorted array, and the greatest, by every relation there is on four numbers, by relations
    /// without rhyme or reason, and where equal elements are told apart by another part. The answers are stock Lean 4.36.0's, of the
    /// same loops: `(List.range 100).foldl (fun h n => mix h (((tagged n).foldl (fun as x => as.binInsert (fun a b => a.1 < b.1) x)
    /// #[]).toList.map (·.2))) start` for the one that inserts, and so on.
    #[test]
    fn insertion_and_the_greatest_are_as_in_lean() {
        let rel = |r: usize| move |a: &usize, b: &usize| r >> (a * 4 + b) & 1 == 1;
        let (mut sorted, mut into4, mut into6, mut greatest) = (START, START, START, START);
        for r in 0..1usize << 16 {
            let mut v = [0, 1, 2, 3];
            insertion_sort(&mut v, rel(r));
            sorted = mix(sorted, v);
            for (h, at_first) in [
                (&mut into4, vec![0, 1, 2, 3]),
                (&mut into6, vec![0, 1, 2, 3, 0, 1]),
            ] {
                let mut v = at_first;
                bin_insert(&mut v, r % 4, rel(r));
                *h = mix(*h, v);
            }
            greatest = mix(greatest, get_max([0, 1, 2, 3], rel(r)));
        }
        assert_eq!(sorted, 6_364_106_455_571_356_453);
        assert_eq!(
            [into4, into6],
            [3_756_595_838_017_424_421, 7_016_864_496_938_270_661]
        );
        assert_eq!(greatest, 1_513_155_165_814_014_757);

        let mut by_noise = START;
        for n in 0..40 {
            for s in n * 100..n * 100 + 20 {
                let mut v = numbers(n);
                insertion_sort(&mut v, |a, b| noise(s, *a, *b));
                by_noise = mix(by_noise, v);
            }
        }
        assert_eq!(by_noise, 14_379_804_890_501_325_345);

        let (mut sorted, mut inserted, mut greatest) = (START, START, START);
        for n in 0..100 {
            let mut v = tagged(n);
            let mut into = Vec::new();
            v.iter()
                .for_each(|x| bin_insert(&mut into, *x, |a, b| a.0 < b.0));
            inserted = mix(inserted, into.iter().map(|x| x.1));
            greatest = mix(greatest, get_max(&v, |a, b| a.0 < b.0).map(|x| x.1));
            insertion_sort(&mut v, |a, b| a.0 < b.0);
            sorted = mix(sorted, v.iter().map(|x| x.1));
        }
        assert_eq!(sorted, 9_235_705_988_153_233_015);
        assert_eq!(inserted, 10_638_326_770_830_189_999);
        assert_eq!(greatest, 8_933_965_374_881_275_100);
    }

    /// spec 002 FR39: many equal elements take no stack, and a comparison that fails ends the sort.
    #[test]
    fn equal_elements_take_no_stack_and_an_error_ends_it() {
        let mut v = vec![0u8; 20_000];
        crate::thread::Builder::new()
            .stack_size(64 << 10)
            .spawn(move || qsort(&mut v, |a, b| a < b))
            .unwrap()
            .join()
            .unwrap();
        let mut asked = 0;
        let r = try_qsort(&mut [3, 1, 2], |a, b| {
            asked += 1;
            if asked == 3 { Err("stop") } else { Ok(a < b) }
        });
        assert_eq!((r, asked), (Err("stop"), 3));
    }
}
