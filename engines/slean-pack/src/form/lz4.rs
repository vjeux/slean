//! What's packed in a piece is one block of LZ4 (`lz4_Block_format.md`), unpacked in the place where it was read: the packed bytes lie at
//! the end of the room for the unpacked ones and [`margin`] more, and are overwritten as the writing comes up behind the reading. So
//! nothing else is needed than that room, which a signal's handler can't ask the heap for.
//!
//! Whatever the bytes are, nothing outside the room is read or written: at worst something else is unpacked, and its checksum says so.

/// How much longer than what's unpacked the room is for `packed` bytes: with that much between them the writing never reaches what hasn't been
/// read yet (`LZ4_DECOMPRESS_INPLACE_MARGIN`).
pub const fn margin(packed: usize) -> usize {
    (packed >> 8) + 32
}

/// The shortest match; a sequence says how much longer it is.
const SHORTEST: usize = 4;
/// How many bytes are copied at once.
const STEP: usize = 16;

/// Unpacks the last `packed` bytes of `room` to its first `to`: whether they are just that many.
pub fn unpack(room: &mut [u8], packed: usize, to: usize) -> bool {
    unpacked(room, packed, to).is_some()
}

fn unpacked(room: &mut [u8], packed: usize, to: usize) -> Option<()> {
    let end = room.len();
    let (mut at, mut out) = (end.checked_sub(packed)?, 0);
    if to > end {
        return None;
    }
    loop {
        let token = *room.get(at)?;
        at += 1;
        let literals = length(room, &mut at, token >> 4)?;
        let (from, behind) = (at, out + literals);
        at += literals;
        if at > end || behind > to {
            return None;
        }
        // (what's copied too far lies in what was read, or will be written)
        if literals <= STEP && out + STEP <= from && from + STEP <= end {
            step(room, from, out);
        } else {
            room.copy_within(from..at, out);
        }
        out = behind;
        // (the last sequence has literals alone)
        if at == end {
            return (out == to).then_some(());
        }
        let back = usize::from(u16::from_le_bytes([*room.get(at)?, *room.get(at + 1)?]));
        at += 2;
        let n = length(room, &mut at, token & 15)? + SHORTEST;
        let from = out.checked_sub(back)?;
        let behind = out + n;
        if back == 0 || behind > to {
            return None;
        }
        if back >= STEP && behind + STEP <= at {
            let mut done = 0;
            while done < n {
                step(room, from + done, out + done);
                done += STEP;
            }
        } else if back >= n {
            room.copy_within(from..from + n, out);
        } else {
            // (what repeats itself: each byte may be one that was just written)
            for i in 0..n {
                room[out + i] = room[from + i];
            }
        }
        out = behind;
    }
}

/// [`STEP`] bytes from `from` to `to`.
#[inline(always)]
fn step(room: &mut [u8], from: usize, to: usize) {
    let bytes: [u8; STEP] = room[from..from + STEP].try_into().expect("so many");
    room[to..to + STEP].copy_from_slice(&bytes);
}

/// A length of which the token has said `first`: after 15 more bytes say how much is to be added, up to the first that isn't 255.
#[inline(always)]
fn length(room: &[u8], at: &mut usize, first: u8) -> Option<usize> {
    let mut n = usize::from(first);
    if first == 15 {
        loop {
            let more = *room.get(*at)?;
            *at += 1;
            n += usize::from(more);
            if more != 255 {
                break;
            }
        }
    }
    Some(n)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// One block that says `bytes`: at each place the longest match among the last ones that began with the same four bytes.
    fn packed(bytes: &[u8]) -> Vec<u8> {
        let mut out = Vec::new();
        let (mut last, mut at) = (std::collections::HashMap::new(), 0);
        let mut begun = 0;
        let long = |out: &mut Vec<u8>, mut n: usize| {
            while n >= 255 {
                out.push(255);
                n -= 255;
            }
            out.push(n as u8);
        };
        let mut say = |literals: &[u8], found: Option<(usize, usize)>| {
            let n = found.map_or(0, |(_, n)| n - SHORTEST);
            out.push((literals.len().min(15) as u8) << 4 | n.min(15) as u8);
            if literals.len() >= 15 {
                long(&mut out, literals.len() - 15);
            }
            out.extend_from_slice(literals);
            if let Some((back, _)) = found {
                out.extend_from_slice(&(back as u16).to_le_bytes());
                if n >= 15 {
                    long(&mut out, n - 15);
                }
            }
        };
        while at + 12 < bytes.len() {
            let key = &bytes[at..at + 4];
            let found = last.insert(key, at).filter(|from| at - from < 1 << 16);
            let Some(from) = found else {
                at += 1;
                continue;
            };
            let same = |n: &usize| bytes[from + n] == bytes[at + n];
            let n = (0..bytes.len() - at - 5).take_while(same).count();
            if n < SHORTEST {
                at += 1;
                continue;
            }
            say(&bytes[begun..at], Some((at - from, n)));
            at += n;
            begun = at;
        }
        say(&bytes[begun..], None);
        out
    }

    fn back(packed: &[u8], to: usize) -> Option<Vec<u8>> {
        let mut room = vec![0xAA; to + margin(packed.len())];
        let at = room.len().checked_sub(packed.len())?;
        room[at..].copy_from_slice(packed);
        unpack(&mut room, packed.len(), to).then(|| room[..to].to_vec())
    }

    /// Texts of `n` bytes, by a number: random bytes of few or many kinds, and runs of what stood before.
    fn text(random: &mut slean_base::random::Random, n: usize) -> Vec<u8> {
        let kinds = 1 + random.below(255);
        let mut text: Vec<u8> = Vec::new();
        while text.len() < n {
            match random.below(3) {
                0 => text.extend(
                    (0..random.below(40))
                        .map(|_| random.below(kinds) as u8)
                        .collect::<Vec<_>>(),
                ),
                _ if text.is_empty() => text.push(7),
                _ => {
                    let from = random.below(text.len() as u64) as usize;
                    for i in 0..random.below(400) as usize {
                        text.push(text[from + i]);
                    }
                }
            }
        }
        text.truncate(n);
        text
    }

    /// What was packed comes back, in the room that [`margin`] says, whatever its length.
    #[test]
    fn what_was_packed_comes_back() {
        let mut random = slean_base::random::Random::new(1);
        for i in 0..3000 {
            let n = random.below(if i % 10 == 0 { 60_000 } else { 700 }) as usize;
            let text = text(&mut random, n);
            let packed = packed(&text);
            assert_eq!(back(&packed, n).as_deref(), Some(&text[..]), "text {i}");
            assert_eq!(back(&packed, n + 1), None);
            if n > 0 {
                assert_eq!(back(&packed, n - 1), None);
            }
        }
    }

    /// Bytes that are no block, or were one, are refused or give something else: nothing panics.
    #[test]
    fn damaged_bytes_do_no_harm() {
        let mut random = slean_base::random::Random::new(2);
        for _ in 0..20_000 {
            let n = random.below(2000) as usize;
            let mut bytes = packed(&text(&mut random, n));
            for _ in 0..1 + random.below(4) {
                let at = random.below(bytes.len() as u64) as usize;
                match random.below(3) {
                    0 => bytes[at] = random.below(256) as u8,
                    1 => bytes[at] = 255,
                    _ => bytes.truncate(at.max(1)),
                }
            }
            let _ = back(&bytes, n);
            // (and in a room that's too short for it)
            let mut room = bytes.clone();
            let all = room.len();
            let _ = unpack(&mut room, all, random.below(all as u64 + 1) as usize);
        }
        assert!(!unpack(&mut [], 0, 0) && !unpack(&mut [0; 4], 5, 0) && !unpack(&mut [0; 4], 1, 5));
        assert!(unpack(&mut [0], 1, 0));
    }
}
