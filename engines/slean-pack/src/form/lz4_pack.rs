//! LZ4's block format, written (spec 017 DEC-15). [`best`] looks for the shortest block, for a file that's written once and read by many; [`quick`] takes the
//! first match that it finds, for a module's own file.
//!
//! A block is sequences: a byte whose upper half is how many bytes stand for themselves and whose lower half is how long the match behind them is, less 4 (15:
//! more follow, bytes of 255 and one below); those bytes; how far back the match begins (two bytes, the lower one first). The last sequence has no match, and
//! at least the last 5 bytes stand for themselves; no match begins in the last 12.

/// The shortest match.
const SHORTEST: usize = 4;
/// How far back a match can begin.
const FARTHEST: usize = 65_535;
/// How many bytes at the end no match has, and in how many none begins.
const END: usize = 5;
const NO_START: usize = 12;

fn four(b: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(b[at..at + 4].try_into().expect("4 bytes"))
}

/// How many bytes from `a` and from `b` on are the same, before `end`.
fn same(bytes: &[u8], mut a: usize, mut b: usize, end: usize) -> usize {
    let from = b;
    while b + 8 <= end {
        let word = |at: usize| u64::from_le_bytes(bytes[at..at + 8].try_into().expect("8 bytes"));
        let differ = word(a) ^ word(b);
        if differ != 0 {
            return b - from + (differ.trailing_zeros() / 8) as usize;
        }
        (a, b) = (a + 8, b + 8);
    }
    while b < end && bytes[a] == bytes[b] {
        (a, b) = (a + 1, b + 1);
    }
    b - from
}

/// How many bytes more a length `n` takes than its half of the first byte.
fn more(n: usize) -> usize {
    if n < 15 { 0 } else { 1 + (n - 15) / 255 }
}

fn put_length(out: &mut Vec<u8>, n: usize) {
    if n >= 15 {
        let mut n = n - 15;
        while n >= 255 {
            out.push(255);
            n -= 255;
        }
        out.push(n as u8);
    }
}

/// Appends a sequence: `plain`, then the match that begins `back` before and is `length` long (none: the last one).
fn put(out: &mut Vec<u8>, plain: &[u8], matched: Option<(usize, usize)>) {
    let half = |n: usize| n.min(15) as u8;
    let length = matched.map_or(0, |(_, length)| length - SHORTEST);
    out.push(half(plain.len()) << 4 | half(length));
    put_length(out, plain.len());
    out.extend_from_slice(plain);
    if let Some((back, _)) = matched {
        out.extend_from_slice(&(back as u16).to_le_bytes());
        put_length(out, length);
    }
}

/// `b` as a block, as short as this can make it: of each place the longest match is looked for, and then which of them to take is worked out from the end.
pub fn best(b: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(b.len() / 2 + 16);
    if b.len() <= NO_START {
        put(&mut out, b, None);
        return out;
    }
    let (end, starts) = (b.len() - END, b.len() - NO_START);
    // The places with the same first four bytes, as far as a hash tells them apart: the last one, and of each the one before.
    const BITS: u32 = 16;
    let hash = |at: usize| (four(b, at).wrapping_mul(2_654_435_761) >> (32 - BITS)) as usize;
    let mut last = vec![u32::MAX; 1 << BITS];
    let mut before = vec![u32::MAX; starts];
    // Of each place its longest match: how far back, how long.
    let mut longest = vec![(0u32, 0u32); starts];
    for at in 0..starts {
        let h = hash(at);
        let mut from = last[h];
        before[at] = from;
        last[h] = at as u32;
        // (a run of one byte: the place before has a match one longer, at the same distance)
        let mut found = match at.checked_sub(1).map(|p| longest[p]) {
            Some((back, length)) if length as usize > SHORTEST => (back, length - 1),
            _ => (0, 0),
        };
        let mut looks = 512;
        while from != u32::MAX && looks > 0 && (found.1 as usize) < end - at {
            let p = from as usize;
            if at - p > FARTHEST {
                break;
            }
            let have = found.1 as usize;
            if b[p + have] == b[at + have] {
                let length = same(b, p, at, end);
                if length >= SHORTEST && length > have {
                    found = ((at - p) as u32, length as u32);
                }
            }
            from = before[p];
            looks -= 1;
        }
        longest[at] = found;
    }
    // From the end: what the rest from each place on takes at least, how many bytes stand for themselves there first, and how long a match to take (0: none).
    let mut cost = vec![0u32; b.len() + 1];
    let mut plain = vec![0u32; b.len() + 1];
    let mut take = vec![0u32; b.len()];
    for at in (0..b.len()).rev() {
        let run = plain[at + 1] as usize;
        cost[at] = cost[at + 1] + 1 + (more(run + 1) - more(run)) as u32;
        plain[at] = run as u32 + 1;
        if at >= starts {
            continue;
        }
        let length = longest[at].1 as usize;
        let mut try_one = |n: usize| {
            let with = cost[at + n] + 3 + more(n - SHORTEST) as u32;
            // (at the same cost too: what comes before it can then begin its own count of plain bytes)
            if with <= cost[at] {
                (cost[at], plain[at], take[at]) = (with, 0, n as u32);
            }
        };
        if length >= SHORTEST {
            try_one(length);
            (SHORTEST..length.min(40)).rev().for_each(try_one);
        }
    }
    let (mut at, mut from) = (0, 0);
    while at < b.len() {
        let n = take[at] as usize;
        if n == 0 {
            at += 1;
            continue;
        }
        put(&mut out, &b[from..at], Some((longest[at].0 as usize, n)));
        at += n;
        from = at;
    }
    put(&mut out, &b[from..], None);
    out
}

/// `b` as a block, made in one pass: each place takes the last one with the same first four bytes, as far as a small table knows it.
pub fn quick(b: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(b.len() / 2 + 16);
    if b.len() <= NO_START {
        put(&mut out, b, None);
        return out;
    }
    let (end, starts) = (b.len() - END, b.len() - NO_START);
    const BITS: u32 = 13;
    let hash = |at: usize| (four(b, at).wrapping_mul(2_654_435_761) >> (32 - BITS)) as usize;
    let mut last = vec![u32::MAX; 1 << BITS];
    let (mut at, mut from) = (0, 0);
    while at < starts {
        let known = std::mem::replace(&mut last[hash(at)], at as u32) as usize;
        if known >= at || at - known > FARTHEST || four(b, known) != four(b, at) {
            // (where nothing repeats it goes faster and faster)
            at += 1 + (at - from) / 64;
            continue;
        }
        let (mut a, mut start) = (known, at);
        while start > from && a > 0 && b[a - 1] == b[start - 1] {
            (a, start) = (a - 1, start - 1);
        }
        let length = at - start + same(b, known, at, end);
        put(&mut out, &b[from..start], Some((start - a, length)));
        at = start + length;
        from = at;
        if at < starts {
            last[hash(at - 2)] = at as u32 - 2;
        }
    }
    put(&mut out, &b[from..], None);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What the block `b` says, by the format's description alone.
    fn read(b: &[u8]) -> Vec<u8> {
        let (mut out, mut at) = (Vec::new(), 0);
        let length = |at: &mut usize, mut n: usize| {
            if n == 15 {
                loop {
                    let more = b[*at];
                    *at += 1;
                    n += usize::from(more);
                    if more < 255 {
                        break;
                    }
                }
            }
            n
        };
        loop {
            let token = usize::from(b[at]);
            at += 1;
            let plain = length(&mut at, token >> 4);
            out.extend_from_slice(&b[at..at + plain]);
            at += plain;
            if at == b.len() {
                return out;
            }
            let back = usize::from(u16::from_le_bytes([b[at], b[at + 1]]));
            at += 2;
            let n = length(&mut at, token & 15) + SHORTEST;
            assert!(back > 0 && back <= out.len());
            for _ in 0..n {
                out.push(out[out.len() - back]);
            }
        }
    }

    /// spec 017 DEC-15: both ways to write a block say what they were given, of every length around the format's own, of bytes that repeat near, far and not.
    #[test]
    fn a_block_says_what_it_was_made_of() {
        let mut numbers = slean_base::random::Random::new(1);
        let mut random = move |below: u64| numbers.below(below);
        let mut samples: Vec<Vec<u8>> = vec![
            vec![7; 100_000],
            (0..70_000).map(|i| (i / 300) as u8).collect(),
        ];
        for n in (0..40).chain([
            254, 255, 256, 269, 270, 271, 525, 5_000, 65_535, 65_536, 65_537, 200_000,
        ]) {
            for kinds in [1, 3, 256] {
                samples.push((0..n).map(|_| random(kinds) as u8).collect());
            }
            let words: Vec<Vec<u8>> = (0..50)
                .map(|_| (0..random(30)).map(|_| random(256) as u8).collect())
                .collect();
            let mut text = Vec::new();
            while text.len() < n {
                text.extend_from_slice(&words[random(50) as usize]);
            }
            samples.push(text);
        }
        for b in samples {
            for made in [best(&b), quick(&b)] {
                assert!(read(&made) == b, "{} bytes", b.len());
            }
            assert!(best(&b).len() <= quick(&b).len(), "{} bytes", b.len());
        }
    }
}
