//! **What a table in memory goes by** (spec 010 FR81): [`FxHashMap`] and [`FxHashSet`], the standard library's with
//! [`FxHasher`]. It's quick, and for keys that nobody picks to make it slow: addresses, our own numbers, names. Nothing
//! that outlives the process has one of its hashes, nobody takes two contents for the same because theirs are, and what
//! slean says or writes doesn't depend on a table's order ([`by_key`]).

use std::hash::{BuildHasher, Hasher};

pub type FxHashMap<K, V> = std::collections::HashMap<K, V, FxBuildHasher>;
pub type FxHashSet<K> = std::collections::HashSet<K, FxBuildHasher>;

/// The entries of `table`, by their keys: for wherever it can be seen which one comes first. The table's own order is the
/// hash's, which another version of slean may change.
pub fn by_key<K: Ord, V, S>(table: &std::collections::HashMap<K, V, S>) -> Vec<(&K, &V)> {
    let mut all: Vec<(&K, &V)> = table.iter().collect();
    all.sort_unstable_by(|a, b| a.0.cmp(b.0));
    all
}

/// [`FxHasher`]s, one for each key.
#[derive(Default, Clone, Copy)]
pub struct FxBuildHasher;

impl BuildHasher for FxBuildHasher {
    type Hasher = FxHasher;
    #[inline]
    fn build_hasher(&self) -> FxHasher {
        FxHasher::default()
    }
}

/// Multiplies each word of a key and puts the product's two halves together, so that every bit of the key is in every bit
/// of the hash: a table takes the lowest for an entry's place and the highest to tell the entries of one place apart.
///
/// (rustc's hash, which gave the name, takes the product's low half and turns it by 26 bits instead. From 2^27 places on,
/// at 59 million entries, the highest bits of a place are the product's lowest then, which are 0 for an address: all
/// entries began in the first half, one more took a thousand steps to a free place, and on Lean 4.37 a `lake build` whose
/// modules import all of Mathlib stood still.)
#[derive(Default, Clone, Copy)]
pub struct FxHasher(u64);

/// (One of wyhash's numbers: half of its bits are set, and addresses at any distance spread well by it.)
const ODD: u64 = 0x2d35_8dcc_aa6c_78a5;

/// (And another, for the first of two words that are multiplied with each other: a first word that is what the hash is
/// so far would make 0 of any second one, and after a slice's length two words and two others often gave one product.)
const FIRST: u64 = 0x8bb8_4b93_962e_acc9;

impl FxHasher {
    #[inline]
    fn add(&mut self, word: u64) {
        self.multiply(word, ODD);
    }

    #[inline]
    fn multiply(&mut self, word: u64, by: u64) {
        let product = u128::from(self.0 ^ word) * u128::from(by);
        self.0 = product as u64 ^ (product >> 64) as u64;
    }
}

impl Hasher for FxHasher {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        let (words, rest) = bytes.as_chunks::<8>();
        let (pairs, one) = words.as_chunks::<2>();
        for [a, b] in pairs {
            self.multiply(FIRST ^ u64::from_le_bytes(*a), ODD ^ u64::from_le_bytes(*b));
        }
        for word in one {
            self.add(u64::from_le_bytes(*word));
        }
        if !rest.is_empty() {
            // the last bytes under their number, put together in a register: a copy to a buffer called `memcpy` for each
            // text (spec 015 FR34)
            let last = rest.iter().rev();
            self.add(last.fold(rest.len() as u64, |w, &b| w << 8 | u64::from(b)));
        }
    }

    #[inline]
    fn write_u8(&mut self, n: u8) {
        self.add(n.into());
    }

    #[inline]
    fn write_u16(&mut self, n: u16) {
        self.add(n.into());
    }

    #[inline]
    fn write_u32(&mut self, n: u32) {
        self.add(n.into());
    }

    #[inline]
    fn write_u64(&mut self, n: u64) {
        self.add(n);
    }

    #[inline]
    fn write_usize(&mut self, n: usize) {
        self.add(n as u64);
    }

    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 010 FR81: what is said or written of a table's entries goes by their keys, not by the table's order.
    #[test]
    fn a_tables_entries_come_by_their_keys() {
        let all: FxHashMap<u32, u32> = (0..100).rev().map(|k| (k, 2 * k)).collect();
        assert!(!all.keys().is_sorted(), "the table's own order is another");
        let sorted: Vec<(u32, u32)> = by_key(&all).into_iter().map(|(k, v)| (*k, *v)).collect();
        assert_eq!(sorted, (0..100).map(|k| (k, 2 * k)).collect::<Vec<_>>());
    }

    /// The hashes of `keys`, each with a hasher of its own.
    fn hashes<K: std::hash::Hash>(keys: impl IntoIterator<Item = K>) -> Vec<u64> {
        keys.into_iter()
            .map(|k| FxBuildHasher.hash_one(k))
            .collect()
    }

    /// spec 010 FR81: a table of any size uses all of its places, and an entry's tag is as good as any other's: each bit of
    /// the hash is set for about half of the keys, of addresses however far apart, of numbers one after the other, of pairs
    /// of them and of texts, and as many places have an entry as by chance. (With the turn by 26 bits, those from the 27th
    /// on were 0 for every address.)
    #[test]
    fn every_bit_of_a_key_is_in_every_bit_of_its_hash() {
        let n = 1_usize << 14;
        let at = |start: usize, apart: usize| hashes((0..n).map(move |i| start + i * apart));
        let mut keys: Vec<(String, Vec<u64>)> = Vec::new();
        for apart in [8, 16, 24, 32, 40, 48, 56, 64, 80, 96, 128, 4096, 2 << 20] {
            keys.push((format!("{apart} apart"), at(0x7f4a_0000_1000, apart)));
        }
        let pairs = (0..n as u32).map(|i| (i & 127, i >> 7));
        let texts = (0..n).map(|i| format!("l_Lean_Meta_whnf_{i}"));
        let small = (0..n).map(|i| [i & 127, i >> 7]);
        let smaller = (0..n as u32).map(|i| [i & 7, i >> 3 & 7, i >> 6 & 15, i >> 10]);
        let words = (0..n).map(|i| {
            [
                0x7f4a_0000_1000 + 48 * (i & 127),
                0x7f4a_0000_1000 + 48 * (i >> 7),
            ]
        });
        keys.push(("numbers".into(), at(0, 1)));
        keys.push(("pairs".into(), hashes(pairs)));
        keys.push(("texts".into(), hashes(texts)));
        // sixteen bytes at a time
        keys.push(("two words".into(), hashes(small)));
        keys.push(("four half words".into(), hashes(smaller)));
        keys.push(("two addresses".into(), hashes(words)));
        keys.push((
            "low halves of 0".into(),
            hashes((0..n).map(|i| (i as u128) << 64)),
        ));
        keys.push(("high halves of 0".into(), hashes((0..n).map(|i| i as u128))));
        for (what, hashes) in keys {
            for bit in 0..64 {
                let set = hashes.iter().filter(|&h| h >> bit & 1 == 1).count();
                let half = n * 2 / 5..n * 3 / 5;
                assert!(half.contains(&set), "{what}, bit {bit}: {set} of {n}");
            }
            for size in [15, 20, 28, 32] {
                let mut places: Vec<u64> = hashes.iter().map(|h| h % (1 << size)).collect();
                places.sort_unstable();
                places.dedup();
                let share = n as f64 / f64::from(size).exp2();
                let by_chance = n as f64 / share * (1.0 - (-share).exp());
                let found = places.len() as f64 / by_chance;
                assert!(found > 0.85, "{what}, 2^{size} places: {found:.2}");
            }
        }
    }

    /// spec 010 FR81: a text is hashed whole, whatever its length, and its length with it.
    #[test]
    fn texts_that_differ_in_one_byte_or_in_length_have_other_hashes() {
        let mut all = Vec::new();
        for n in 0..40 {
            let text = vec![b'a'; n];
            all.push(text.clone());
            all.push([&text[..], &[0]].concat());
            all.extend((0..n).map(|i| {
                let mut other = text.clone();
                other[i] = b'b';
                other
            }));
        }
        let texts = all.len();
        let mut all: Vec<u64> = all
            .iter()
            .map(|text| {
                let mut h = FxHasher::default();
                h.write(text);
                h.finish()
            })
            .collect();
        all.sort_unstable();
        all.dedup();
        assert_eq!(all.len(), texts);
    }
}
