//! The word `data` that Lean keeps in each universe level and each expression: a hash, how deep the term is, whether
//! it holds free variables, metavariables and universe parameters, and how far its loose bound variables reach. Ported
//! from Lean 4's `src/Lean/Level.lean`, `src/Lean/Expr.lean`, `src/kernel/level.cpp` and `src/kernel/expr.cpp`
//! (Copyright Microsoft Corporation, Apache 2.0).
//!
//! Whatever makes such a word calls these functions: Lean's constructors (`lean_types::computed`), the C functions
//! `lean_level_mk_data`, `lean_expr_mk_data` and `lean_expr_mk_app_data`, the writer of `.olean` files
//! (`slean_olean::encode`) and leantar's archives. A wrong word is a wrong answer: `instantiate` leaves a term as it is
//! whose word says that no bound variable is loose in it. So an import makes every word anew, and `leanchecker`
//! compares them with the file's (`slean_olean::agree`).
//!
//! A level or an expression is given by its word here, a name or a literal by its hash.

use crate::hash::{mix_hash, mix_hash32};

/// What Lean says as it ends: the word has no room for the term's depth, or for how far its bound variables reach.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TooBig(pub &'static str);

/// A term's hash, a level's or an expression's: its word's low 32 bits.
#[inline]
pub const fn hash(word: u64) -> u64 {
    word as u32 as u64
}

// Levels: the hash, the two flags, six bits of nothing, the depth.

const LEVEL_HAS_MVAR: u64 = 1 << 32;
const LEVEL_HAS_PARAM: u64 = 1 << 33;
const LEVEL_DEPTH: u32 = 40;
/// How deep a level may be.
pub const LEVEL_MAX_DEPTH: u64 = (1 << 24) - 1;

/// `Level.zero`'s word, `Level.mkData 2221 0 false false`. No object holds it: `Level.zero` is a scalar.
pub const LEVEL_ZERO: u64 = 2221;

#[inline]
pub const fn level_depth(u: u64) -> u64 {
    u >> LEVEL_DEPTH
}

#[inline]
pub const fn level_has_mvar(u: u64) -> bool {
    u & LEVEL_HAS_MVAR != 0
}

#[inline]
pub const fn level_has_param(u: u64) -> bool {
    u & LEVEL_HAS_PARAM != 0
}

#[inline]
fn level_word(hash: u64, depth: u64, flags: u64) -> Result<u64, TooBig> {
    if depth > LEVEL_MAX_DEPTH {
        return Err(TooBig("universe level depth is too big"));
    }
    Ok(hash as u32 as u64 | flags & (LEVEL_HAS_MVAR | LEVEL_HAS_PARAM) | depth << LEVEL_DEPTH)
}

/// `Level.mkData hash depth hasMVar hasParam` (`lean_level_mk_data`).
#[inline]
pub fn level(hash: u64, depth: u64, has_mvar: bool, has_param: bool) -> Result<u64, TooBig> {
    let flags = u64::from(has_mvar) * LEVEL_HAS_MVAR | u64::from(has_param) * LEVEL_HAS_PARAM;
    level_word(hash, depth, flags)
}

/// `Level.succ u`.
#[inline]
pub fn level_succ(u: u64) -> Result<u64, TooBig> {
    level_word(mix_hash(2243, hash(u)), level_depth(u) + 1, u)
}

#[inline]
fn level_of_two(seed: u64, u: u64, v: u64) -> Result<u64, TooBig> {
    let h = mix_hash(seed, mix_hash(hash(u), hash(v)));
    level_word(h, level_depth(u).max(level_depth(v)) + 1, u | v)
}

/// `Level.max u v`.
#[inline]
pub fn level_max(u: u64, v: u64) -> Result<u64, TooBig> {
    level_of_two(2251, u, v)
}

/// `Level.imax u v`.
#[inline]
pub fn level_imax(u: u64, v: u64) -> Result<u64, TooBig> {
    level_of_two(2267, u, v)
}

/// `Level.param name`.
#[inline]
pub const fn level_param(name: u64) -> u64 {
    hash(mix_hash(2239, name)) | LEVEL_HAS_PARAM
}

/// `Level.mvar ⟨name⟩`; the hash of a structure with one field is `mixHash 0` of the field's.
#[inline]
pub const fn level_mvar(name: u64) -> u64 {
    hash(mix_hash(2237, mix_hash(0, name))) | LEVEL_HAS_MVAR
}

// Expressions: the hash, the depth up to 255, the four flags, the range of the loose bound variables.

const EXPR_DEPTH: u32 = 32;
const EXPR_HAS_FVAR: u64 = 1 << 40;
const EXPR_HAS_EXPR_MVAR: u64 = 1 << 41;
const EXPR_HAS_LEVEL_MVAR: u64 = 1 << 42;
const EXPR_HAS_LEVEL_PARAM: u64 = 1 << 43;
const EXPR_FLAGS: u64 = 15 << 40;
const EXPR_RANGE: u32 = 44;
const EXPR_MAX_RANGE: u64 = (1 << 20) - 1;

/// How deep the expression is, 255 for everything deeper (`Expr.approxDepth`).
#[inline]
pub const fn expr_depth(e: u64) -> u64 {
    e >> EXPR_DEPTH & 255
}

/// One more than the largest index of a loose bound variable, 0 if there is none (`Expr.looseBVarRange`).
#[inline]
pub const fn expr_range(e: u64) -> u64 {
    e >> EXPR_RANGE
}

#[inline]
pub const fn expr_has_fvar(e: u64) -> bool {
    e & EXPR_HAS_FVAR != 0
}

#[inline]
pub const fn expr_has_expr_mvar(e: u64) -> bool {
    e & EXPR_HAS_EXPR_MVAR != 0
}

#[inline]
pub const fn expr_has_level_mvar(e: u64) -> bool {
    e & EXPR_HAS_LEVEL_MVAR != 0
}

/// Whether there's a metavariable in the expression, of either kind.
#[inline]
pub const fn expr_has_mvar(e: u64) -> bool {
    e & (EXPR_HAS_EXPR_MVAR | EXPR_HAS_LEVEL_MVAR) != 0
}

#[inline]
pub const fn expr_has_level_param(e: u64) -> bool {
    e & EXPR_HAS_LEVEL_PARAM != 0
}

/// The word of these parts: `range` is one that fits, and only the four flags are taken of `flags`.
#[inline(always)]
fn expr_word(hash: u64, range: u64, depth: u64, flags: u64) -> u64 {
    hash as u32 as u64 | depth.min(255) << EXPR_DEPTH | flags & EXPR_FLAGS | range << EXPR_RANGE
}

/// `Expr.mkData hash looseBVarRange approxDepth hasFVar hasExprMVar hasLevelMVar hasLevelParam` (`lean_expr_mk_data`).
#[inline]
pub fn expr(
    hash: u64,
    range: u64,
    depth: u32,
    has_fvar: bool,
    has_expr_mvar: bool,
    has_level_mvar: bool,
    has_level_param: bool,
) -> Result<u64, TooBig> {
    if range > EXPR_MAX_RANGE {
        return Err(TooBig("too many bound variables"));
    }
    let flags = u64::from(has_fvar) * EXPR_HAS_FVAR
        | u64::from(has_expr_mvar) * EXPR_HAS_EXPR_MVAR
        | u64::from(has_level_mvar) * EXPR_HAS_LEVEL_MVAR
        | u64::from(has_level_param) * EXPR_HAS_LEVEL_PARAM;
    Ok(expr_word(hash, range, u64::from(depth), flags))
}

/// `Expr.bvar index`. (Every index from 2^20 - 1 on is too big, so any number stands for one past 64 bits.)
#[inline]
pub fn expr_bvar(index: u64) -> Result<u64, TooBig> {
    let h = mix_hash(7, index);
    expr(h, index.saturating_add(1), 0, false, false, false, false)
}

/// `Expr.fvar ⟨name⟩`.
#[inline]
pub fn expr_fvar(name: u64) -> u64 {
    expr_word(mix_hash(13, mix_hash(0, name)), 0, 0, EXPR_HAS_FVAR)
}

/// `Expr.mvar ⟨name⟩`.
#[inline]
pub fn expr_mvar(name: u64) -> u64 {
    expr_word(mix_hash(17, mix_hash(0, name)), 0, 0, EXPR_HAS_EXPR_MVAR)
}

/// The flags of an expression right above levels with the flags of `u`.
#[inline]
const fn flags_above(u: u64) -> u64 {
    // (both flags in the levels' order)
    (u & (LEVEL_HAS_MVAR | LEVEL_HAS_PARAM)) << 10
}

/// `Expr.sort u`.
#[inline]
pub fn expr_sort(u: u64) -> u64 {
    expr_word(mix_hash(11, hash(u)), 0, 0, flags_above(u))
}

/// What a constant's universe arguments bring into its word.
#[derive(Clone, Copy, Debug)]
pub struct Levels {
    /// `us.foldl (fun h u => mixHash h (hash u)) 7`.
    hash: u64,
    /// Their words, or-ed.
    any: u64,
}

impl Levels {
    pub const NONE: Levels = Levels { hash: 7, any: 0 };

    /// These, and `u` after them.
    #[inline]
    pub const fn and(self, u: u64) -> Levels {
        Levels {
            hash: mix_hash(self.hash, hash(u)),
            any: self.any | u,
        }
    }
}

/// `Expr.const name us`.
#[inline]
pub fn expr_const(name: u64, us: Levels) -> u64 {
    let h = mix_hash(5, mix_hash(name, us.hash));
    expr_word(h, 0, 0, flags_above(us.any))
}

/// `Expr.app f a` (`Expr.mkAppData`, `lean_expr_mk_app_data`).
#[inline]
pub fn expr_app(f: u64, a: u64) -> u64 {
    let range = expr_range(f).max(expr_range(a));
    let depth = expr_depth(f).max(expr_depth(a)) + 1;
    expr_word(mix(f as u32, a), range, depth, f | a)
}

/// `mixHash32 h (hash e)`.
#[inline]
fn mix(h: u32, e: u64) -> u64 {
    mix_hash32(h, e as u32) as u64
}

/// `Expr.lam _ t b _`.
#[inline]
pub fn expr_lam(t: u64, b: u64) -> u64 {
    expr_binder(29, t, b)
}

/// `Expr.forallE _ t b _`.
#[inline]
pub fn expr_forall(t: u64, b: u64) -> u64 {
    expr_binder(31, t, b)
}

#[inline(always)]
fn expr_binder(seed: u32, t: u64, b: u64) -> u64 {
    let depth = expr_depth(t).max(expr_depth(b)) + 1;
    let h = mix(mix(seed, t) as u32, b);
    expr_word(h, expr_range(t).max(below_binder(b)), depth, t | b)
}

/// `Expr.letE _ t v b nondep`.
#[inline]
pub fn expr_let(t: u64, v: u64, b: u64, nondep: bool) -> u64 {
    let depth = expr_depth(t).max(expr_depth(v)).max(expr_depth(b)) + 1;
    let seed = if nondep { 41 } else { 37 };
    let h = mix(mix(mix(seed, t) as u32, v) as u32, b);
    let range = expr_range(t).max(expr_range(v)).max(below_binder(b));
    expr_word(h, range, depth, t | v | b)
}

/// `Expr.lit l`, of the literal's hash.
#[inline]
pub fn expr_lit(literal: u64) -> u64 {
    expr_word(mix_hash(3, literal), 0, 0, 0)
}

/// `Expr.mdata _ e`.
#[inline]
pub fn expr_mdata(e: u64) -> u64 {
    expr_word(mix(19, e), expr_range(e), expr_depth(e) + 1, e)
}

/// `Expr.proj structure index e`, `index` the number's hash.
#[inline]
pub fn expr_proj(structure: u64, index: u64, e: u64) -> u64 {
    let h = mix(mix_hash(23, mix_hash(structure, index)) as u32, e);
    expr_word(h, expr_range(e), expr_depth(e) + 1, e)
}

/// The hash of the natural number with these 64-bit digits, the lowest first, where it's no literal: `UInt64.ofNat`, the lowest one.
#[inline]
pub fn nat_hash(digits: &[u64]) -> u64 {
    digits.first().copied().unwrap_or(0)
}

/// The hash of a natural number literal with these 64-bit digits, the lowest first: `Literal.natHash`
/// (`lean_nat_big_hash`, src/runtime/mpz.cpp's `hash_digits`), the lowest one with each further one mixed in, zeros at the
/// end left out.
#[inline]
pub fn nat_literal(digits: &[u64]) -> u64 {
    literal_of(digits.iter().copied())
}

/// The same of digits that lie somewhere else than in an array.
#[inline]
pub fn literal_of(digits: impl ExactSizeIterator<Item = u64> + DoubleEndedIterator + Clone) -> u64 {
    let used = digits.clone().rposition(|d| d != 0).map_or(0, |i| i + 1);
    digits.take(used).reduce(mix_hash).unwrap_or(0)
}

/// The range that `b` has under a binder.
#[inline]
const fn below_binder(b: u64) -> u64 {
    expr_range(b).saturating_sub(1)
}

/// The words that Lean gave before v4.37, where they are others: leantar unpacks the archives of those releases too.
pub mod before_v4_37 {
    use super::{below_binder, expr_depth, expr_range, expr_word, hash, mix_hash};

    /// `Expr.app f a`.
    #[inline]
    pub fn expr_app(f: u64, a: u64) -> u64 {
        let range = expr_range(f).max(expr_range(a));
        let depth = expr_depth(f).max(expr_depth(a)) + 1;
        // (the hash of the whole words, not of their hashes)
        expr_word(mix_hash(f, a), range, depth, f | a)
    }

    /// `Expr.lam _ t b _` and `Expr.forallE _ t b _`.
    #[inline]
    pub fn expr_binder(t: u64, b: u64) -> u64 {
        let depth = expr_depth(t).max(expr_depth(b)) + 1;
        let h = mix_hash(depth, mix_hash(hash(t), hash(b)));
        expr_word(h, expr_range(t).max(below_binder(b)), depth, t | b)
    }

    /// `Expr.letE _ t v b _`.
    #[inline]
    pub fn expr_let(t: u64, v: u64, b: u64) -> u64 {
        let depth = expr_depth(t).max(expr_depth(v)).max(expr_depth(b)) + 1;
        let h = mix_hash(depth, mix_hash(hash(t), mix_hash(hash(v), hash(b))));
        let range = expr_range(t).max(expr_range(v)).max(below_binder(b));
        expr_word(h, range, depth, t | v | b)
    }

    /// `Expr.mdata _ e`.
    #[inline]
    pub fn expr_mdata(e: u64) -> u64 {
        let depth = expr_depth(e) + 1;
        expr_word(mix_hash(depth, hash(e)), expr_range(e), depth, e)
    }

    /// `Expr.proj structure index e`.
    #[inline]
    pub fn expr_proj(structure: u64, index: u64, e: u64) -> u64 {
        let depth = expr_depth(e) + 1;
        let h = mix_hash(depth, mix_hash(structure, mix_hash(index, hash(e))));
        expr_word(h, expr_range(e), depth, e)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 001 FR3, spec 036 FR3: each constructor's word is the one that stock Lean 4.37.0 says (`#eval` of
    /// `(show UInt64 from (Expr.app x y).data).toNat` and so on; the names' hashes are its too).
    #[test]
    fn each_word_is_stock_lean_s() {
        // `Name.hash` of `u`, `m`, `f`, `g`, `c` and `S`, and `String.hash` of "Lean"
        const U: u64 = 12_562_556_307_207_860_968;
        const M: u64 = 9_694_982_152_043_229_093;
        const F: u64 = 1_707_590_486_618_227_741;
        const G: u64 = 2_090_554_241_476_529_182;
        const C: u64 = 388_469_914_488_256_294;
        const S: u64 = 6_617_729_982_999_610_174;
        const LEAN: u64 = 3_906_330_254_519_511_063;

        let (u, m) = (level_param(U), level_mvar(M));
        let above_m = level_succ(m).unwrap();
        let max = level_max(u, above_m).unwrap();
        let imax = level_imax(above_m, u).unwrap();
        let x = expr_bvar(3).unwrap();
        let (f, g) = (expr_fvar(F), expr_fvar(G));
        let y = expr_app(f, expr_bvar(0).unwrap());
        // `y` under that many `mdata`
        let under = |n: usize| (0..n).fold(y, |e, _| expr_mdata(e));
        let of_two = Levels::NONE.and(u).and(above_m);
        let words = [
            ("zero", LEVEL_ZERO, 2221),
            ("succ u", level_succ(u).unwrap(), 1110372928580),
            ("max u (succ m)", max, 2216047091038),
            ("imax (succ m) u", imax, 2215089723308),
            ("param u", u, 11190167828),
            ("mvar m", m, 8094469022),
            ("bvar 3 (x)", x, 70369649708846),
            ("fvar f", f, 1099721682777),
            ("mvar m", expr_mvar(M), 2201134701778),
            ("sort (max u (succ m))", expr_sort(max), 13194915335828),
            ("const c [u, succ m]", expr_const(C, of_two), 13198111837878),
            ("app x y", expr_app(x, y), 71477916782435),
            ("lam y x", expr_lam(y, x), 53885043173041),
            ("forallE y x", expr_forall(y, x), 53887056438961),
            ("let y g x", expr_let(y, g, x, false), 53887814449085),
            ("have y g x", expr_let(y, g, x, true), 53887814989245),
            ("lit 7", expr_lit(nat_literal(&[7])), 2256147412),
            (
                "lit (2^130 + 5*2^64 + 3)",
                expr_lit(nat_literal(&[3, 5, 4])),
                2334243046,
            ),
            ("lit (2^64)", expr_lit(nat_literal(&[0, 1])), 3378433110),
            ("lit (2^63)", expr_lit(nat_literal(&[1 << 63])), 2594667086),
            ("lit \"Lean\"", expr_lit(LEAN), 238523086),
            ("mdata x", expr_mdata(x), 70375747829968),
            ("proj S 2 x", expr_proj(S, 2, x), 70373897525412),
            ("254 deep", expr_app(under(254), x), 72567554332909),
            ("300 deep", expr_lam(x, under(300)), 72565812611296),
        ];
        for (what, word, stock) in words {
            assert_eq!(word, stock, "{what}");
        }

        // and what stock Lean 4.36.0 says, where that is another word
        use before_v4_37 as before;
        let y = before::expr_app(f, expr_bvar(0).unwrap());
        let under = |n: usize| (0..n).fold(y, |e, _| before::expr_mdata(e));
        let words = [
            ("app x y", before::expr_app(x, y), 71477084925067),
            ("lam y x", before::expr_binder(y, x), 53887155832401),
            ("letE y g x", before::expr_let(y, g, x), 53887405227132),
            ("mdata x", before::expr_mdata(x), 70374695750820),
            ("proj S 2 x", before::expr_proj(S, 2, x), 70376686800317),
            ("254 deep", before::expr_app(under(254), x), 72565922093031),
            (
                "300 deep",
                before::expr_binder(x, under(300)),
                72563490590426,
            ),
        ];
        for (what, word, stock) in words {
            assert_eq!(word, stock, "{what} before v4.37");
        }
    }

    /// spec 001 FR3: each field lies where Lean's `Level.mkData` and `Expr.mkData` put it (`src/kernel/level.cpp`,
    /// `src/kernel/expr.cpp`), the depth of an expression ends at 255, and what doesn't fit is refused, with what Lean
    /// says then.
    #[test]
    fn the_fields_lie_where_lean_puts_them() {
        let u = level(0xffff_ffff_0000_0042, 7, true, true).unwrap();
        assert_eq!(u, 0x42 | 3 << 32 | 7 << 40);
        assert_eq!((hash(u), level_depth(u)), (0x42, 7));
        assert!(level_has_mvar(u) && level_has_param(u));
        let u = level(1, (1 << 24) - 1, true, false).unwrap();
        assert!(level_has_mvar(u) && !level_has_param(u));
        let deep = TooBig("universe level depth is too big");
        assert_eq!(level(0, 1 << 24, false, false), Err(deep));
        assert_eq!(level_succ(u), Err(deep));
        assert_eq!(level_max(u, LEVEL_ZERO), Err(deep));
        assert_eq!(level_imax(LEVEL_ZERO, u), Err(deep));

        let e = expr(0x1234_5678_9abc_def0, 3, 300, true, false, true, false).unwrap();
        assert_eq!(e, 0x9abc_def0 | 255 << 32 | 0b0101 << 40 | 3 << 44);
        assert_eq!(
            (hash(e), expr_depth(e), expr_range(e)),
            (0x9abc_def0, 255, 3)
        );
        assert!(expr_has_fvar(e) && !expr_has_expr_mvar(e));
        assert!(expr_has_level_mvar(e) && !expr_has_level_param(e));
        let wide = TooBig("too many bound variables");
        let most = (1 << 20) - 1;
        assert!(expr(0, most, 0, false, false, false, false).is_ok());
        assert_eq!(expr(0, most + 1, 0, false, false, false, false), Err(wide));
        assert!(expr_bvar(most - 1).is_ok());
        for index in [most, 1 << 32, u64::MAX] {
            assert_eq!(expr_bvar(index), Err(wide), "{index}");
        }
    }

    /// spec 001 FR3: a term's depth, flags and range follow from its parts', by hand: a binder takes one off its body's
    /// range and none off its type's.
    #[test]
    fn a_term_s_fields_follow_from_its_parts() {
        let (x, y) = (expr_bvar(4).unwrap(), expr_bvar(1).unwrap());
        let (free, meta) = (expr_fvar(1723), expr_mvar(1723));
        let fields = |e: u64| {
            assert_eq!(expr_has_mvar(e), expr_has_expr_mvar(e));
            let flags = [expr_has_fvar(e), expr_has_expr_mvar(e)];
            (expr_range(e), expr_depth(e), flags)
        };
        assert_eq!(fields(expr_app(x, y)), (5, 1, [false, false]));
        assert_eq!(fields(expr_app(y, free)), (2, 1, [true, false]));
        assert_eq!(fields(expr_lam(y, x)), (4, 1, [false, false]));
        assert_eq!(fields(expr_forall(x, y)), (5, 1, [false, false]));
        assert_eq!(fields(expr_lam(free, meta)), (0, 1, [true, true]));
        assert_eq!(fields(expr_let(y, meta, x, false)), (4, 1, [false, true]));
        assert_eq!(fields(expr_let(y, x, free, false)), (5, 1, [true, false]));
        assert_eq!(fields(expr_mdata(x)), (5, 1, [false, false]));
        assert_eq!(fields(expr_proj(9, 0, x)), (5, 1, [false, false]));
        let mut deep = x;
        for i in 1..300 {
            deep = expr_mdata(deep);
            assert_eq!(expr_depth(deep), i.min(255));
        }
        let (p, m) = (level_param(1723), level_mvar(1723));
        for (u, flags) in [
            (LEVEL_ZERO, [false; 2]),
            (p, [false, true]),
            (m, [true, false]),
        ] {
            let both = level_max(u, level_succ(LEVEL_ZERO).unwrap()).unwrap();
            assert_eq!(level_depth(both), 2);
            for u in [u, both] {
                assert_eq!([level_has_mvar(u), level_has_param(u)], flags);
                for e in [
                    expr_sort(u),
                    expr_const(1723, Levels::NONE.and(LEVEL_ZERO).and(u)),
                ] {
                    assert_eq!([expr_has_level_mvar(e), expr_has_level_param(e)], flags);
                    assert_eq!((expr_range(e), expr_depth(e)), (0, 0));
                    assert!(!expr_has_fvar(e) && !expr_has_expr_mvar(e));
                    assert_eq!(expr_has_mvar(e), flags[0]);
                }
            }
        }
    }
}
