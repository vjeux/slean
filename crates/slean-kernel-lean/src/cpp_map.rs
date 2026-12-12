//! Hash containers that compare keys in the order libstdc++'s `std::unordered_map` and
//! `std::unordered_set` do, for the type checker's caches.
//!
//! Comparing two expressions charges heartbeats (`expr_eq_fn` counts the nodes it visits), so
//! which stored keys a lookup compares is observable. libstdc++ caches each key's hash code (the
//! kernel's hashers are not `noexcept`) and compares a key only with stored keys of the same
//! code, walking its bucket from the front: a new key is put at the front of its bucket, and a
//! rehash moves every key to the front of its new bucket in list order, which reverses the order
//! of keys that share a code. This container keeps, per code, the keys in libstdc++'s order, and
//! replays libstdc++'s `_Prime_rehash_policy` (maximum load factor 1) to know when it rehashes.

use rustc_hash::FxHashMap;

/// A key with libstdc++'s hash code and equality.
pub trait CppKey {
    /// The hasher's value, as libstdc++ stores it (`size_t`).
    fn code(&self) -> u64;
    /// The `KeyEqual` predicate.
    fn key_eq(&self, other: &Self) -> bool;
}

/// libstdc++'s `__prime_list` (64-bit), without its sentinel.
const PRIMES: [u64; 304] = [
    2,
    3,
    5,
    7,
    11,
    13,
    17,
    19,
    23,
    29,
    31,
    37,
    41,
    43,
    47,
    53,
    59,
    61,
    67,
    71,
    73,
    79,
    83,
    89,
    97,
    103,
    109,
    113,
    127,
    137,
    139,
    149,
    157,
    167,
    179,
    193,
    199,
    211,
    227,
    241,
    257,
    277,
    293,
    313,
    337,
    359,
    383,
    409,
    439,
    467,
    503,
    541,
    577,
    619,
    661,
    709,
    761,
    823,
    887,
    953,
    1031,
    1109,
    1193,
    1289,
    1381,
    1493,
    1613,
    1741,
    1879,
    2029,
    2179,
    2357,
    2549,
    2753,
    2971,
    3209,
    3469,
    3739,
    4027,
    4349,
    4703,
    5087,
    5503,
    5953,
    6427,
    6949,
    7517,
    8123,
    8783,
    9497,
    10273,
    11113,
    12011,
    12983,
    14033,
    15173,
    16411,
    17749,
    19183,
    20753,
    22447,
    24281,
    26267,
    28411,
    30727,
    33223,
    35933,
    38873,
    42043,
    45481,
    49201,
    53201,
    57557,
    62233,
    67307,
    72817,
    78779,
    85229,
    92203,
    99733,
    107897,
    116731,
    126271,
    136607,
    147793,
    159871,
    172933,
    187091,
    202409,
    218971,
    236897,
    256279,
    277261,
    299951,
    324503,
    351061,
    379787,
    410857,
    444487,
    480881,
    520241,
    562841,
    608903,
    658753,
    712697,
    771049,
    834181,
    902483,
    976369,
    1056323,
    1142821,
    1236397,
    1337629,
    1447153,
    1565659,
    1693859,
    1832561,
    1982627,
    2144977,
    2320627,
    2510653,
    2716249,
    2938679,
    3179303,
    3439651,
    3721303,
    4026031,
    4355707,
    4712381,
    5098259,
    5515729,
    5967347,
    6456007,
    6984629,
    7556579,
    8175383,
    8844859,
    9569143,
    10352717,
    11200489,
    12117689,
    13109983,
    14183539,
    15345007,
    16601593,
    17961079,
    19431899,
    21023161,
    22744717,
    24607243,
    26622317,
    28802401,
    31160981,
    33712729,
    36473443,
    39460231,
    42691603,
    46187573,
    49969847,
    54061849,
    58488943,
    63278561,
    68460391,
    74066549,
    80131819,
    86693767,
    93793069,
    101473717,
    109783337,
    118773397,
    128499677,
    139022417,
    150406843,
    162723577,
    176048909,
    190465427,
    206062531,
    222936881,
    241193053,
    260944219,
    282312799,
    305431229,
    330442829,
    357502601,
    386778277,
    418451333,
    452718089,
    489790921,
    529899637,
    573292817,
    620239453,
    671030513,
    725980837,
    785430967,
    849749479,
    919334987,
    994618837,
    1076067617,
    1164186217,
    1259520799,
    1362662261,
    1474249943,
    1594975441,
    1725587117,
    1866894511,
    2019773507,
    2185171673,
    2364114217,
    2557710269,
    2767159799,
    2993761039,
    3238918481,
    3504151727,
    3791104843,
    4101556399,
    4294967291,
    6442450933,
    8589934583,
    12884901857,
    17179869143,
    25769803693,
    34359738337,
    51539607367,
    68719476731,
    103079215087,
    137438953447,
    206158430123,
    274877906899,
    412316860387,
    549755813881,
    824633720731,
    1099511627689,
    1649267441579,
    2199023255531,
    3298534883309,
    4398046511093,
    6597069766607,
    8796093022151,
    13194139533241,
    17592186044399,
    26388279066581,
    35184372088777,
    52776558133177,
    70368744177643,
    105553116266399,
    140737488355213,
    211106232532861,
    281474976710597,
    562949953421231,
    1125899906842597,
    2251799813685119,
    4503599627370449,
    9007199254740881,
    18014398509481951,
    36028797018963913,
    72057594037927931,
    144115188075855859,
    288230376151711717,
    576460752303423433,
    1152921504606846883,
    2305843009213693951,
    4611686018427387847,
    9223372036854775783,
    18446744073709551557,
];

/// libstdc++'s `_Prime_rehash_policy` with the default maximum load factor (1).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PrimeRehashPolicy {
    next_resize: u64,
}

/// `__builtin_floor(x)` stored in a `size_t`, as the policy's `double` arithmetic does.
fn floor_size(x: f64) -> u64 {
    x.floor() as u64
}

impl PrimeRehashPolicy {
    /// `_M_next_bkt`: a bucket count no smaller than `n`.
    pub fn next_bkt(&mut self, n: u64) -> u64 {
        const FAST_BKT: [u8; 14] = [2, 2, 2, 3, 5, 5, 7, 7, 11, 11, 11, 11, 13, 13];
        if n < FAST_BKT.len() as u64 {
            if n == 0 {
                return 1;
            }
            let b = u64::from(FAST_BKT[n as usize]);
            self.next_resize = floor_size(b as f64);
            return b;
        }
        // `lower_bound(__prime_list + 6, __last_prime, n)`, the last prime excluded.
        let last = PRIMES.len() - 1;
        let i = 6 + PRIMES[6..last].partition_point(|&p| p < n);
        self.next_resize = if i == last {
            u64::MAX
        } else {
            floor_size(PRIMES[i] as f64)
        };
        PRIMES[i]
    }

    /// `_M_need_rehash(n_bkt, n_elt, n_ins)`: the new bucket count, if inserting `n_ins`
    /// elements into a table of `n_bkt` buckets holding `n_elt` needs a rehash.
    pub fn need_rehash(&mut self, n_bkt: u64, n_elt: u64, n_ins: u64) -> Option<u64> {
        if n_elt + n_ins > self.next_resize {
            let min_bkts = (n_elt + n_ins).max(if self.next_resize != 0 { 0 } else { 11 }) as f64;
            if min_bkts >= n_bkt as f64 {
                return Some(self.next_bkt((floor_size(min_bkts) + 1).max(n_bkt * 2)));
            }
            self.next_resize = floor_size(n_bkt as f64);
        }
        None
    }
}

/// The keys of one hash code, in libstdc++'s order (newest first, reversed by each rehash).
/// Almost every code has one key, which is kept inline: no allocation per entry.
enum Chain<K, V> {
    One(K, V),
    Many(Vec<(K, V)>),
}

impl<K, V> Chain<K, V> {
    /// The keys and values, in order.
    fn iter(&self) -> impl Iterator<Item = (&K, &V)> {
        let (one, many) = match self {
            Chain::One(k, v) => (Some((k, v)), &[][..]),
            Chain::Many(kvs) => (None, &kvs[..]),
        };
        one.into_iter().chain(many.iter().map(|(k, v)| (k, v)))
    }
}

/// `std::unordered_map<K, V>` as far as which keys its lookups compare (see the module
/// documentation). `std::unordered_set<K>` is `CppMap<K, ()>`.
pub struct CppMap<K, V> {
    chains: FxHashMap<u64, Chain<K, V>>,
    /// The chains with more than one key (only those change order at a rehash).
    many: usize,
    len: u64,
    bkt_count: u64,
    policy: PrimeRehashPolicy,
}

impl<K: CppKey, V> Default for CppMap<K, V> {
    fn default() -> Self {
        CppMap {
            chains: FxHashMap::default(),
            many: 0,
            len: 0,
            bkt_count: 1,
            policy: PrimeRehashPolicy::default(),
        }
    }
}

impl<K: CppKey, V> CppMap<K, V> {
    /// `find` by a hash code and an equality test with the stored keys (`eq(stored)`), for
    /// probing without building a key.
    pub fn find_by(&self, code: u64, mut eq: impl FnMut(&K) -> bool) -> Option<(&K, &V)> {
        self.chains.get(&code)?.iter().find(|(k2, _)| eq(k2))
    }

    /// `find`: the stored key and value equal to `k`.
    pub fn get_key_value(&self, k: &K) -> Option<(&K, &V)> {
        self.find_by(k.code(), |k2| k.key_eq(k2))
    }

    /// `find`'s value.
    pub fn get(&self, k: &K) -> Option<&V> {
        self.get_key_value(k).map(|(_, v)| v)
    }

    /// `find(k) != end()`.
    pub fn contains(&self, k: &K) -> bool {
        self.get_key_value(k).is_some()
    }

    /// `insert`: adds `(k, v)` unless a key equal to `k` is stored (that entry is kept).
    /// Returns whether it was added.
    pub fn insert(&mut self, k: K, v: V) -> bool {
        let code = k.code();
        if let Some(chain) = self.chains.get(&code)
            && chain.iter().any(|(k2, _)| k.key_eq(k2))
        {
            return false;
        }
        if let Some(n) = self.policy.need_rehash(self.bkt_count, self.len, 1) {
            self.bkt_count = n;
            if self.many > 0 {
                for chain in self.chains.values_mut() {
                    if let Chain::Many(kvs) = chain {
                        kvs.reverse();
                    }
                }
            }
        }
        match self.chains.entry(code) {
            std::collections::hash_map::Entry::Vacant(e) => {
                e.insert(Chain::One(k, v));
            }
            std::collections::hash_map::Entry::Occupied(mut e) => {
                let chain = e.get_mut();
                match std::mem::replace(chain, Chain::Many(Vec::new())) {
                    Chain::One(k0, v0) => {
                        *chain = Chain::Many(vec![(k, v), (k0, v0)]);
                        self.many += 1;
                    }
                    Chain::Many(mut kvs) => {
                        kvs.insert(0, (k, v));
                        *chain = Chain::Many(kvs);
                    }
                }
            }
        }
        self.len += 1;
        true
    }

    /// `size()`.
    pub fn len(&self) -> usize {
        self.len as usize
    }

    /// `empty()`.
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 013 FR6: the bucket counts libstdc++ goes through as a default-constructed table grows.
    #[test]
    fn rehash_points() {
        let mut p = PrimeRehashPolicy::default();
        let mut bkt = 1;
        let mut points = Vec::new();
        for n in 0..1000 {
            if let Some(b) = p.need_rehash(bkt, n, 1) {
                points.push((n, b));
                bkt = b;
            }
        }
        assert_eq!(
            points,
            vec![
                (0, 13),
                (13, 29),
                (29, 59),
                (59, 127),
                (127, 257),
                (257, 541),
                (541, 1109)
            ]
        );
    }

    /// spec 013 FR6: the policy against libstdc++'s own `_Prime_rehash_policy` (from
    /// `libstdc++.so.6`, when the machine has it).
    #[test]
    fn matches_libstdcxx() {
        #[repr(C)]
        struct Policy {
            max_load_factor: f32,
            next_resize: usize,
        }
        #[repr(C)]
        struct Pair {
            first: bool,
            second: usize,
        }
        type NextBkt = unsafe extern "C" fn(*const Policy, usize) -> usize;
        type NeedRehash = unsafe extern "C" fn(*const Policy, usize, usize, usize) -> Pair;
        let h = unsafe { libc::dlopen(c"libstdc++.so.6".as_ptr(), libc::RTLD_NOW) };
        if h.is_null() {
            eprintln!("note: no libstdc++.so.6 on this machine; the comparison did not run");
            return;
        }
        let sym = |name: &std::ffi::CStr| {
            let p = unsafe { libc::dlsym(h, name.as_ptr()) };
            assert!(!p.is_null(), "{name:?}");
            p
        };
        let next_bkt: NextBkt = unsafe {
            std::mem::transmute(sym(c"_ZNKSt8__detail20_Prime_rehash_policy11_M_next_bktEm"))
        };
        let need_rehash: NeedRehash = unsafe {
            std::mem::transmute(sym(
                c"_ZNKSt8__detail20_Prime_rehash_policy14_M_need_rehashEmmm",
            ))
        };
        for n in (0..5000u64).chain([1 << 20, 1 << 33, u64::MAX / 4]) {
            let mut theirs = Policy {
                max_load_factor: 1.0,
                next_resize: 0,
            };
            let b = unsafe { next_bkt(std::ptr::addr_of_mut!(theirs), n as usize) } as u64;
            let mut ours = PrimeRehashPolicy::default();
            assert_eq!(ours.next_bkt(n), b, "next_bkt({n})");
            assert_eq!(
                ours.next_resize, theirs.next_resize as u64,
                "next_bkt({n}) resize"
            );
        }
        // A table growing one element at a time, from each starting state.
        for start in [0u64, 13, 29] {
            let mut theirs = Policy {
                max_load_factor: 1.0,
                next_resize: start as usize,
            };
            let mut ours = PrimeRehashPolicy { next_resize: start };
            let mut bkt = if start == 0 { 1 } else { start };
            for n in 0..3000u64 {
                let r = unsafe {
                    need_rehash(std::ptr::addr_of_mut!(theirs), bkt as usize, n as usize, 1)
                };
                let o = ours.need_rehash(bkt, n, 1);
                assert_eq!(
                    o,
                    r.first.then_some(r.second as u64),
                    "need_rehash({bkt}, {n}, 1)"
                );
                assert_eq!(
                    ours.next_resize, theirs.next_resize as u64,
                    "need_rehash({bkt}, {n}, 1) resize"
                );
                if let Some(b) = o {
                    bkt = b;
                }
            }
        }
    }

    struct K(u64, u32);
    impl CppKey for K {
        fn code(&self) -> u64 {
            self.0
        }
        fn key_eq(&self, o: &Self) -> bool {
            self.1 == o.1
        }
    }

    /// spec 013 FR6: keys sharing a code come newest first, reversed by each rehash.
    #[test]
    fn chain_order() {
        let mut m: CppMap<K, ()> = CppMap::default();
        m.insert(K(7, 1), ());
        m.insert(K(7, 2), ());
        assert_eq!(
            m.chains[&7].iter().map(|(k, _)| k.1).collect::<Vec<_>>(),
            vec![2, 1]
        );
        for i in 0..11 {
            m.insert(K(100 + i, 0), ());
        }
        // The 14th insertion rehashes (13 -> 29 buckets) before adding its key.
        m.insert(K(7, 3), ());
        assert_eq!(
            m.chains[&7].iter().map(|(k, _)| k.1).collect::<Vec<_>>(),
            vec![3, 1, 2]
        );
        assert!(!m.insert(K(7, 1), ()));
        assert_eq!(m.len(), 14);
    }
}
