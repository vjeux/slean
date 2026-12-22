//! The constructors of `Lean.Name`, `Lean.Expr` and `Lean.Level` (Init/Prelude.lean, Lean/Expr.lean,
//! Lean/Level.lean, Copyright Microsoft Corporation, Apache 2.0), built in place with their computed
//! field (`Name.hash`, `Expr.data`, `Level.data`), as the compiled `<T>.<c>._override`s do, and the `Expr.Data`/`Level.Data`
//! packing of the runtime's `lean_expr_mk_data`, `lean_expr_mk_app_data` and `lean_level_mk_data`
//! (src/kernel/expr.cpp, level.cpp): spec 016. Their modules are ported, so lean-types builds
//! them itself instead of calling the exported `_override`s through lean-glue (a C call per
//! constructor). slean-data's exports of those `_override`s, which compiled code calls, are these
//! functions too: one implementation of each formula.
//!
//! An `Expr` constructor object holds its fields, then the `data` word at scalar offset 0, then a
//! binder's `BinderInfo` or a `let`'s `nondep` byte at offset 8; a `Level`'s, its fields and the
//! `data` word. `Level.zero` is the boxed scalar 0, whose `data` is `mkData 2221 0 false false`.

use crate::ListApi;
use crate::hash_eq::mix_hash;
use crate::init::prelude::Name;
use crate::lean::data::kv_map::KVMap;
use crate::lean::expr::{BinderInfo, Expr, ExprApi, FVarId, Literal, MVarId};
use crate::lean::level::{Level, LevelMVarId};
use lean_obj::{Nat, Obj, Value};
/// `mixHash32` (`lean_uint32_mix_hash`, lean.h): `Expr.Data`'s hash mixes children with it.
use slean_rt::lean::lean_uint32_mix_hash as mix_hash32;

/// The largest loose bound variable range `Expr.Data` holds (20 bits, `Expr.mkData`'s assertion).
const MAX_LOOSE_BVAR_RANGE: u64 = (1 << 20) - 1;

/// The largest depth `Level.Data` holds (24 bits, `Level.mkData`'s assertion).
const MAX_LEVEL_DEPTH: u64 = (1 << 24) - 1;

/// `Level.zero`'s `data`: `Level.mkData 2221 0 false false`.
pub const LEVEL_ZERO_DATA: u64 = 2221;

/// `Expr.mkData h looseBVarRange approxDepth hasFVar hasExprMVar hasLevelMVar hasLevelParam`
/// (`lean_expr_mk_data`): the hash's low 32 bits, the depth (saturated at 255) at bit 32, the four
/// flags at bits 40 to 43, the loose bound variable range from bit 44. A range past 2^20 - 1 is the
/// runtime's internal panic, as in Lean.
#[allow(clippy::too_many_arguments)]
#[inline]
pub fn expr_mk_data(
    h: u64,
    loose_bvar_range: u64,
    approx_depth: u32,
    has_fvar: bool,
    has_expr_mvar: bool,
    has_level_mvar: bool,
    has_level_param: bool,
) -> u64 {
    if loose_bvar_range > MAX_LOOSE_BVAR_RANGE {
        slean_rt::object::internal_panic(b"too many bound variables");
    }
    (h as u32 as u64)
        + ((approx_depth.min(255) as u64) << 32)
        + ((has_fvar as u64) << 40)
        + ((has_expr_mvar as u64) << 41)
        + ((has_level_mvar as u64) << 42)
        + ((has_level_param as u64) << 43)
        + (loose_bvar_range << 44)
}

/// `Expr.mkAppData fData aData` (`lean_expr_mk_app_data`): the depth one more than the deeper
/// child's (saturated at 255), the wider range, the flags of either, `mixHash32` of the two
/// hashes (Lean/Expr.lean, src/kernel/expr.cpp).
#[inline]
pub fn expr_mk_app_data(f: u64, a: u64) -> u64 {
    let depth = (((f >> 32) & 255).max((a >> 32) & 255) + 1).min(255);
    let range = (f >> 44).max(a >> 44);
    let h = mix_hash32(f as u32, a as u32);
    ((f | a) & (15 << 40)) | (h as u64) | (depth << 32) | (range << 44)
}

/// `Level.mkData h depth hasMVar hasParam` (`lean_level_mk_data`): the hash's low 32 bits, the
/// flags at bits 32 and 33, the depth from bit 40. A depth past 2^24 - 1 is the runtime's internal
/// panic, as in Lean.
#[inline]
pub fn level_mk_data(h: u64, depth: u64, has_mvar: bool, has_param: bool) -> u64 {
    if depth > MAX_LEVEL_DEPTH {
        slean_rt::object::internal_panic(b"universe level depth is too big");
    }
    (h as u32 as u64) + ((has_mvar as u64) << 32) + ((has_param as u64) << 33) + (depth << 40)
}

/// `Name.hash n`: the cached hash at scalar offset 0 (the anonymous name, `box(0)`, hashes to 1723).
#[inline]
fn name_hash(n: &Name) -> u64 {
    n.as_obj().ctor().map_or(1723, |c| c.u64(0))
}

/// The derived `Hashable` of a one-field structure over a `Name` (`FVarId`, `MVarId`,
/// `LevelMVarId`, represented as the name): `mixHash 0 (hash name)`.
#[inline]
fn name_id_hash(o: &Obj) -> u64 {
    mix_hash(0, o.ctor().map_or(1723, |c| c.u64(0)))
}

/// `UInt64.ofNat n` (`hash n`): the low 64 bits.
#[inline]
fn nat_low_u64(n: &Nat) -> u64 {
    match n.to_u64() {
        Some(v) => v,
        None => n.limbs().and_then(|l| l.first().copied()).unwrap_or(0),
    }
}

/// `Level.data u`: the word at scalar offset 0, or `zero`'s.
#[inline]
pub fn level_data(u: &Level) -> u64 {
    u.as_obj().ctor().map_or(LEVEL_ZERO_DATA, |c| c.u64(0))
}

/// `Level.data._override` for the boxed constructor (`zero`), the accessor lean-types' views call
/// when the object is a scalar.
#[inline]
pub fn level_data_of_scalar(_u: &Obj) -> u64 {
    LEVEL_ZERO_DATA
}

#[inline]
fn level_hash(d: u64) -> u64 {
    d as u32 as u64
}

#[inline]
fn level_depth(d: u64) -> u64 {
    d >> 40
}

#[inline]
fn level_has_mvar(d: u64) -> bool {
    (d >> 32) & 1 == 1
}

#[inline]
fn level_has_param(d: u64) -> bool {
    (d >> 33) & 1 == 1
}

#[inline]
fn ctor_expr<const N: usize>(tag: u8, fields: [Obj; N], data: u64) -> Expr {
    Expr::from_obj(Obj::new_ctor(tag, fields, 8).u64(0, data).finish())
}

#[inline]
fn ctor_expr_byte<const N: usize>(tag: u8, fields: [Obj; N], data: u64, b: u8) -> Expr {
    Expr::from_obj(Obj::new_ctor(tag, fields, 9).u64(0, data).u8(8, b).finish())
}

#[inline]
fn ctor_level<const N: usize>(tag: u8, fields: [Obj; N], data: u64) -> Level {
    Level::from_obj(Obj::new_ctor(tag, fields, 8).u64(0, data).finish())
}

/// `Expr.bvar deBruijnIndex`: `mkData (mixHash 7 (hash idx)) (idx + 1)`.
pub fn expr_bvar(idx: Nat) -> Expr {
    let h = mix_hash(7, nat_low_u64(&idx));
    let range = match idx.to_u64() {
        Some(i) if i < MAX_LOOSE_BVAR_RANGE => i + 1,
        // `idx + 1` past the range, so `Expr.mkData`'s panic.
        _ => u64::MAX,
    };
    let d = expr_mk_data(h, range, 0, false, false, false, false);
    ctor_expr(0, [idx.into_obj()], d)
}

/// `Expr.fvar fvarId`: `mkData (mixHash 13 (hash fvarId)) 0 0 true`.
pub fn expr_fvar(id: FVarId) -> Expr {
    let h = mix_hash(13, name_id_hash(id.as_obj()));
    let d = expr_mk_data(h, 0, 0, true, false, false, false);
    ctor_expr(1, [id.into_obj()], d)
}

/// `Expr.mvar mvarId`: `mkData (mixHash 17 (hash mvarId)) 0 0 false true`.
pub fn expr_mvar(id: MVarId) -> Expr {
    let h = mix_hash(17, name_id_hash(id.as_obj()));
    let d = expr_mk_data(h, 0, 0, false, true, false, false);
    ctor_expr(2, [id.into_obj()], d)
}

/// `Expr.sort u`: `mkData (mixHash 11 (hash u)) 0 0 false false u.hasMVar u.hasParam`.
pub fn expr_sort(u: Level) -> Expr {
    let du = level_data(&u);
    let h = mix_hash(11, level_hash(du));
    let d = expr_mk_data(
        h,
        0,
        0,
        false,
        false,
        level_has_mvar(du),
        level_has_param(du),
    );
    ctor_expr(3, [u.into_obj()], d)
}

/// `Expr.const declName us`: `mkData (mixHash 5 (mixHash (hash declName) (hash us))) 0 0 false
/// false (us.any hasMVar) (us.any hasParam)`, `hash us` being `us.foldl (mixHash · <| hash ·) 7`.
pub fn expr_const(n: Name, us: crate::List<Level>) -> Expr {
    let (mut hl, mut lm, mut lp) = (7u64, false, false);
    for u in us.iter() {
        let du = level_data(u);
        hl = mix_hash(hl, level_hash(du));
        lm |= level_has_mvar(du);
        lp |= level_has_param(du);
    }
    let h = mix_hash(5, mix_hash(name_hash(&n), hl));
    let d = expr_mk_data(h, 0, 0, false, false, lm, lp);
    ctor_expr(4, [n.into_obj(), us.into_obj()], d)
}

/// `Expr.app f a`: `mkAppData f.data a.data`.
#[inline]
pub fn expr_app(f: Expr, a: Expr) -> Expr {
    let d = expr_mk_app_data(f.data(), a.data());
    ctor_expr(5, [f.into_obj(), a.into_obj()], d)
}

/// An `Expr.Data`'s approximate depth.
#[inline]
fn depth(d: u64) -> u64 {
    (d >> 32) & 255
}

/// An `Expr.Data`'s loose bound variable range.
#[inline]
fn range(d: u64) -> u64 {
    d >> 44
}

/// [`expr_mk_data`] of a node whose flags are those of `flags`, an `Expr.Data` (its children's
/// data or-ed): its children's data read once each, where each of their fields read by itself
/// reads the word again.
#[inline]
fn node_data(h: u64, loose_bvar_range: u64, approx_depth: u64, flags: u64) -> u64 {
    if loose_bvar_range > MAX_LOOSE_BVAR_RANGE {
        slean_rt::object::internal_panic(b"too many bound variables");
    }
    (h as u32 as u64)
        | (approx_depth.min(255) << 32)
        | (flags & (15 << 40))
        | (loose_bvar_range << 44)
}

/// The data of a binder over `t` and `b` (`mkDataForBinder`): depth one more than the deeper,
<<<<<<< branch
/// `mixHash32 (mixHash32 seed t.hash) b.hash` (`seed` 29 for `lam`, 31 for `forallE`), the range of
/// `t` or `b` under one more binder.
fn binder_data(seed: u32, t: &Expr, b: &Expr) -> u64 {
    let d = (t.approx_depth() as u32).max(b.approx_depth() as u32) + 1;
    let h = mix_hash32(mix_hash32(seed, t.hash() as u32), b.hash() as u32) as u64;
    let range = (t.loose_bvar_range() as u64).max((b.loose_bvar_range() as u64).saturating_sub(1));
    expr_mk_data(
        h,
        range,
        d,
        t.has_fvar() || b.has_fvar(),
        t.has_expr_mvar() || b.has_expr_mvar(),
        t.has_level_mvar() || b.has_level_mvar(),
        t.has_level_param() || b.has_level_param(),
    )
||||||| base
/// `mixHash depth (mixHash t.hash b.hash)`, the range of `t` or `b` under one more binder.
fn binder_data(_seed: u32, t: &Expr, b: &Expr) -> u64 {
    let d = (t.approx_depth() as u32).max(b.approx_depth() as u32) + 1;
    let h = mix_hash(d as u64, mix_hash(t.hash(), b.hash()));
    let range = (t.loose_bvar_range() as u64).max((b.loose_bvar_range() as u64).saturating_sub(1));
    expr_mk_data(
        h,
        range,
        d,
        t.has_fvar() || b.has_fvar(),
        t.has_expr_mvar() || b.has_expr_mvar(),
        t.has_level_mvar() || b.has_level_mvar(),
        t.has_level_param() || b.has_level_param(),
    )
=======
/// `mixHash depth (mixHash t.hash b.hash)`, the range of `t` or `b` under one more binder.
#[inline]
fn binder_data(t: &Expr, b: &Expr) -> u64 {
    let (t, b) = (t.data(), b.data());
    let d = depth(t).max(depth(b)) + 1;
    let h = mix_hash(d, mix_hash(t as u32 as u64, b as u32 as u64));
    node_data(h, range(t).max(range(b).saturating_sub(1)), d, t | b)
>>>>>>> main
}

/// `Expr.lam binderName binderType body binderInfo`.
pub fn expr_lam(n: Name, t: Expr, b: Expr, bi: BinderInfo) -> Expr {
    let d = binder_data(&t, &b);
    ctor_expr_byte(6, [n.into_obj(), t.into_obj(), b.into_obj()], d, bi as u8)
}

/// `Expr.forallE binderName binderType body binderInfo`.
pub fn expr_forall_e(n: Name, t: Expr, b: Expr, bi: BinderInfo) -> Expr {
    let d = binder_data(&t, &b);
    ctor_expr_byte(7, [n.into_obj(), t.into_obj(), b.into_obj()], d, bi as u8)
}

/// `Expr.letE declName type value body nondep` (`mkDataForLet`): `mixHash32 (mixHash32 (mixHash32
/// seed type.hash) value.hash) body.hash`, `seed` 41 when `nondep`, else 37.
pub fn expr_let_e(n: Name, t: Expr, v: Expr, b: Expr, nondep: bool) -> Expr {
<<<<<<< branch
    let d = (t.approx_depth() as u32)
        .max(v.approx_depth() as u32)
        .max(b.approx_depth() as u32)
        + 1;
    let seed = if nondep { 41 } else { 37 };
    let h = mix_hash32(
        mix_hash32(mix_hash32(seed, t.hash() as u32), v.hash() as u32),
        b.hash() as u32,
    ) as u64;
    let range = (t.loose_bvar_range() as u64)
        .max(v.loose_bvar_range() as u64)
        .max((b.loose_bvar_range() as u64).saturating_sub(1));
    let data = expr_mk_data(
        h,
        range,
||||||| base
    let d = (t.approx_depth() as u32)
        .max(v.approx_depth() as u32)
        .max(b.approx_depth() as u32)
        + 1;
    let h = mix_hash(d as u64, mix_hash(t.hash(), mix_hash(v.hash(), b.hash())));
    let range = (t.loose_bvar_range() as u64)
        .max(v.loose_bvar_range() as u64)
        .max((b.loose_bvar_range() as u64).saturating_sub(1));
    let data = expr_mk_data(
        h,
        range,
=======
    let (dt, dv, db) = (t.data(), v.data(), b.data());
    let d = depth(dt).max(depth(dv)).max(depth(db)) + 1;
    let h = mix_hash(
>>>>>>> main
        d,
        mix_hash(
            dt as u32 as u64,
            mix_hash(dv as u32 as u64, db as u32 as u64),
        ),
    );
    let range = range(dt).max(range(dv)).max(range(db).saturating_sub(1));
    let data = node_data(h, range, d, dt | dv | db);
    ctor_expr_byte(
        8,
        [n.into_obj(), t.into_obj(), v.into_obj(), b.into_obj()],
        data,
        nondep as u8,
    )
}

/// `Expr.lit l`: `mkData (mixHash 3 (hash l))`.
pub fn expr_lit(l: Literal) -> Expr {
    let h = mix_hash(3, crate::derive::Hashable::hash(&l));
    let d = expr_mk_data(h, 0, 0, false, false, false, false);
    ctor_expr(9, [l.into_obj()], d)
}

/// `Expr.mdata data expr`: depth one more than `expr`'s, `mixHash32 19 expr.hash`, its range and
/// flags.
pub fn expr_mdata(m: KVMap, e: Expr) -> Expr {
<<<<<<< branch
    let d = e.approx_depth() as u32 + 1;
    let h = mix_hash32(19, e.hash() as u32) as u64;
    let data = expr_mk_data(
        h,
        e.loose_bvar_range() as u64,
        d,
        e.has_fvar(),
        e.has_expr_mvar(),
        e.has_level_mvar(),
        e.has_level_param(),
    );
||||||| base
    let d = e.approx_depth() as u32 + 1;
    let h = mix_hash(d as u64, e.hash());
    let data = expr_mk_data(
        h,
        e.loose_bvar_range() as u64,
        d,
        e.has_fvar(),
        e.has_expr_mvar(),
        e.has_level_mvar(),
        e.has_level_param(),
    );
=======
    let de = e.data();
    let d = depth(de) + 1;
    let data = node_data(mix_hash(d, de as u32 as u64), range(de), d, de);
>>>>>>> main
    ctor_expr(10, [m.into_obj(), e.into_obj()], data)
}

/// `Expr.proj typeName idx struct`: depth one more than `struct`'s, `mixHash32 (mixHash 23 (mixHash
/// (hash typeName) (hash idx))).toUInt32 struct.hash`, its range and flags.
pub fn expr_proj(s: Name, i: Nat, e: Expr) -> Expr {
<<<<<<< branch
    let d = e.approx_depth() as u32 + 1;
    let si = mix_hash(23, mix_hash(name_hash(&s), nat_low_u64(&i)));
    let h = mix_hash32(si as u32, e.hash() as u32) as u64;
    let data = expr_mk_data(
        h,
        e.loose_bvar_range() as u64,
||||||| base
    let d = e.approx_depth() as u32 + 1;
    let h = mix_hash(
        d as u64,
        mix_hash(name_hash(&s), mix_hash(nat_low_u64(&i), e.hash())),
    );
    let data = expr_mk_data(
        h,
        e.loose_bvar_range() as u64,
=======
    let de = e.data();
    let d = depth(de) + 1;
    let h = mix_hash(
>>>>>>> main
        d,
        mix_hash(name_hash(&s), mix_hash(nat_low_u64(&i), de as u32 as u64)),
    );
    let data = node_data(h, range(de), d, de);
    ctor_expr(11, [s.into_obj(), i.into_obj(), e.into_obj()], data)
}

/// `Name.anonymous`: the boxed scalar 0.
#[inline]
pub fn name_anonymous() -> Name {
    Name::from_obj(Obj::boxed(0))
}

/// `Name.hash._override` for the boxed constructor (`anonymous`): 1723.
#[inline]
pub fn name_hash_of_scalar(_n: &Obj) -> u64 {
    1723
}

/// `Name.str pre s`: `hash := mixHash pre.hash s.hash` (Init/Prelude.lean's computed field; `s.hash`
/// is `String.hash`, MurmurHash64A over the bytes with seed 11).
#[inline]
pub fn name_str(pre: Name, s: lean_obj::LString) -> Name {
    let h = mix_hash(
        name_hash(&pre),
        crate::derive::string_hash(s.as_str().as_bytes()),
    );
    Name::from_obj(
        Obj::new_ctor(1, [pre.into_obj(), s.into_obj()], 8)
            .u64(0, h)
            .finish(),
    )
}

/// `Name.num pre i`: `hash := mixHash pre.hash (if i < UInt64.size then i.toUInt64 else 17)`.
#[inline]
pub fn name_num(pre: Name, i: Nat) -> Name {
    let h = mix_hash(name_hash(&pre), i.to_u64().unwrap_or(17));
    Name::from_obj(
        Obj::new_ctor(2, [pre.into_obj(), i.into_obj()], 8)
            .u64(0, h)
            .finish(),
    )
}

/// `Level.zero`: the boxed scalar 0.
#[inline]
pub fn level_zero() -> Level {
    Level::from_obj(Obj::boxed(0))
}

/// `Level.succ u`: `mkData (mixHash 2243 (hash u)) (u.depth + 1) u.hasMVar u.hasParam`.
pub fn level_succ(u: Level) -> Level {
    let d = level_data(&u);
    let data = level_mk_data(
        mix_hash(2243, level_hash(d)),
        level_depth(d) + 1,
        level_has_mvar(d),
        level_has_param(d),
    );
    ctor_level(1, [u.into_obj()], data)
}

/// The data of `Level.max`/`imax` over `a` and `b` with `salt` (2251, 2267).
fn max_data(salt: u64, a: &Level, b: &Level) -> u64 {
    let (da, db) = (level_data(a), level_data(b));
    level_mk_data(
        mix_hash(salt, mix_hash(level_hash(da), level_hash(db))),
        level_depth(da).max(level_depth(db)) + 1,
        level_has_mvar(da) || level_has_mvar(db),
        level_has_param(da) || level_has_param(db),
    )
}

/// `Level.max u v`.
pub fn level_max(a: Level, b: Level) -> Level {
    let data = max_data(2251, &a, &b);
    ctor_level(2, [a.into_obj(), b.into_obj()], data)
}

/// `Level.imax u v`.
pub fn level_imax(a: Level, b: Level) -> Level {
    let data = max_data(2267, &a, &b);
    ctor_level(3, [a.into_obj(), b.into_obj()], data)
}

/// `Level.param name`: `mkData (mixHash 2239 (hash name)) 0 false true`.
pub fn level_param(n: Name) -> Level {
    let data = level_mk_data(mix_hash(2239, name_hash(&n)), 0, false, true);
    ctor_level(4, [n.into_obj()], data)
}

/// `Level.mvar mvarId`: `mkData (mixHash 2237 (hash mvarId)) 0 true false`.
pub fn level_mvar(id: LevelMVarId) -> Level {
    let data = level_mk_data(mix_hash(2237, name_id_hash(id.as_obj())), 0, true, false);
    ctor_level(5, [id.into_obj()], data)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lean::level::LevelApi;
    // The runtime's big-number C entries, which lean-obj's `Nat` calls, linked into the test binary.
    use slean_rt_full as _;

    /// The anonymous name, `box(0)`, built without Init's compiled `Name.anonymous` (a unit-test
    /// binary links no Lean library).
    fn anon() -> Name {
        Name::from_obj(Obj::boxed(0))
    }

    /// spec 016: the constructors' `data` words follow Lean/Expr.lean's and Lean/Level.lean's
    /// computed fields: hash in the low 32 bits, the depth (saturated at 255), the flags, the loose
    /// bound variable range.
    #[test]
    fn computed_data_follows_leans_formulas() {
        let b3 = expr_bvar(Nat::from_u64(3));
        let d = b3.data();
        assert_eq!(d & 0xffff_ffff, mix_hash(7, 3) as u32 as u64, "bvar's hash");
        assert_eq!(d >> 44, 4, "bvar 3's range is 4");
        assert_eq!((d >> 32) & 255, 0, "a bvar has depth 0");
        let app = expr_app(b3.clone(), b3.clone());
        assert_eq!(app.data(), expr_mk_app_data(d, d));
        assert_eq!((app.data() >> 32) & 255, 1, "an app is one deeper");
        assert_eq!(app.data() >> 44, 4, "an app keeps the wider range");
        let lam = expr_lam(anon(), app.clone(), b3.clone(), BinderInfo::Default);
        assert_eq!(lam.data() >> 44, 4, "max(4, 4 - 1)");
        assert_eq!((lam.data() >> 32) & 255, 2);
        assert_eq!(
            lam.as_obj().ctor().expect("a constructor").u8(8),
            BinderInfo::Default as u8,
            "the binder info byte after the data word"
        );
        assert_eq!(
            expr_mk_data(0, 0, 300, false, false, false, false) >> 32,
            255,
            "the depth saturates at 255"
        );
        let zero = level_zero();
        assert_eq!(
            zero.data(),
            LEVEL_ZERO_DATA,
            "Level.zero's data is mkData 2221"
        );
        let one = level_succ(zero.clone());
        let d1 = one.data();
        assert_eq!(d1 & 0xffff_ffff, mix_hash(2243, 2221) as u32 as u64);
        assert_eq!(d1 >> 40, 1, "succ is one deeper");
        let m = level_max(one.clone(), zero.clone());
        assert_eq!(m.data() >> 40, 2);
        let p = level_param(anon());
        assert_eq!((p.data() >> 33) & 1, 1, "a param has a parameter");
        assert_eq!((p.data() >> 32) & 1, 0, "and no metavariable");
        let s = expr_sort(p.clone());
        assert_eq!((s.data() >> 43) & 1, 1, "Sort u has a level parameter");
        let c = expr_const(anon(), crate::List::cons(p, crate::List::nil()));
        assert_eq!(
            (c.data() >> 43) & 1,
            1,
            "a constant over u has a level parameter"
        );
    }

    /// spec 036 FR3: the composite constructors mix their children with `mixHash32`, each seeded with
    /// its constructor's number, as v4.37's Lean/Expr.lean and src/kernel/expr.cpp do (every
    /// expression of v4.37.0-rc2's modules checked by slean-olean-abi's
    /// `expression_data_recomputes_exactly`); v4.36's depth-seeded `mixHash` is wrong here.
    #[test]
    fn composite_hashes_follow_v4_37() {
        let anon = || Name::from_obj(Obj::boxed(0));
        let b3 = expr_bvar(Nat::from_u64(3));
        let b5 = expr_bvar(Nat::from_u64(5));
        let (d3, d5) = (b3.data(), b5.data());
        let app = expr_app(b3.clone(), b5.clone()).data() as u32;
        let lam = expr_lam(anon(), b3.clone(), b5.clone(), BinderInfo::Default).data() as u32;
        let mdata = expr_mdata(KVMap::from_obj(Obj::boxed(0)), b3.clone()).data() as u32;
        assert_eq!(app, mix_hash32(d3 as u32, d5 as u32));
        assert_eq!(lam, mix_hash32(mix_hash32(29, d3 as u32), d5 as u32));
        assert_eq!(mdata, mix_hash32(19, d3 as u32));
        // the positive control: v4.36's formula gives another hash
        assert_ne!(app, mix_hash(d3, d5) as u32);
    }

    /// spec 016: `Name.hash` follows Init/Prelude.lean's computed field: 1723 for `anonymous`,
    /// `mixHash pre.hash s.hash` for `str` (`String.hash`), `mixHash pre.hash i` for `num` (17 past
    /// `UInt64.size`).
    #[test]
    fn name_hash_follows_init() {
        use crate::init::prelude::NameApi;
        let a = name_anonymous();
        assert_eq!(a.hash(), 1723);
        let s = name_str(a.clone(), lean_obj::LString::new("x"));
        assert_eq!(
            s.hash(),
            mix_hash(1723, crate::derive::string_hash(b"x")),
            "str"
        );
        let n = name_num(s.clone(), Nat::from_u64(5));
        assert_eq!(n.hash(), mix_hash(s.hash(), 5), "num");
        let big = Nat::from_u64(u64::MAX).add(&Nat::from_u64(1));
        let nb = name_num(s.clone(), big);
        assert_eq!(
            nb.hash(),
            mix_hash(s.hash(), 17),
            "num past UInt64.size hashes 17"
        );
    }
}
