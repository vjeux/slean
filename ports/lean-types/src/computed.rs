//! The constructors of `Lean.Name`, `Lean.Expr` and `Lean.Level` (Init/Prelude.lean, Lean/Expr.lean,
//! Lean/Level.lean, Copyright Microsoft Corporation, Apache 2.0), built in place with their computed
//! field (`Name.hash`, `Expr.data`, `Level.data`), as the compiled `<T>.<c>._override`s do: spec 016. Their
//! modules are ported, so lean-types builds them itself instead of calling the exported `_override`s through
//! lean-glue (a C call per constructor). slean-data's exports of those `_override`s, which compiled code calls,
//! are these functions too. Which constructor has which fields, and what the word `data` is made of, [`slean_base::term_objects`] says.
//!
//! An `Expr` constructor object holds its fields, then the `data` word at scalar offset 0, then a
//! binder's `BinderInfo` or a `let`'s `nondep` byte at offset 8; a `Level`'s, its fields and the
//! `data` word. `Level.zero` is the boxed scalar 0.

use crate::ListApi;
use crate::init::prelude::Name;
use crate::lean::data::kv_map::KVMap;
use crate::lean::expr::{BinderInfo, Expr, ExprApi, ExprView, FVarId, Literal, MVarId};
use crate::lean::level::{Level, LevelMVarId, LevelView};
use lean_obj::{Nat, Obj, Value};
use slean_base::term_data::{self, Levels, TooBig};
use slean_base::term_objects as objects;

/// What was made, or the end of the process where the term is too big for its word, as in Lean.
#[inline]
fn fits<T>(made: Result<T, TooBig>) -> T {
    match made {
        Ok(made) => made,
        Err(TooBig(why)) => slean_rt::object::internal_panic(why.as_bytes()),
    }
}

/// `Name.hash n`: the cached hash at scalar offset 0, or that of the anonymous name, `box(0)`.
#[inline]
pub fn name_hash(n: &Obj) -> u64 {
    n.ctor()
        .map_or(slean_base::names::ANONYMOUS_HASH, |c| c.u64(0))
}

/// `Level.data u`: the word at scalar offset 0, or `zero`'s.
#[inline]
pub fn level_data(u: &Level) -> u64 {
    level_data_of(u.as_obj())
}

#[inline]
fn level_data_of(u: &Obj) -> u64 {
    u.ctor().map_or(term_data::LEVEL_ZERO, |c| c.u64(0))
}

/// `Level.data._override` for the boxed constructor (`zero`), the accessor lean-types' views call
/// when the object is a scalar.
#[inline]
pub fn level_data_of_scalar(_u: &Obj) -> u64 {
    term_data::LEVEL_ZERO
}

/// spec 014 FR119: whether the word beside the level `l` is the one that its parts make, theirs taken as they are. Lean goes by that word and doesn't look at the parts: a level that says
/// that it has no parameter stays as it is where its parameter is given. Only `unsafe` code makes one that says something else than its parts do.
pub fn level_is_as_it_says(l: &Level) -> bool {
    let of = |n: &Obj| name_hash(n);
    let made = match l.view() {
        LevelView::Zero => return true,
        LevelView::Succ { a0 } => objects::level_succ((), level_data(a0)).map(|made| made.word),
        LevelView::Max { a0, a1 } => {
            objects::level_max((), (), level_data(a0), level_data(a1)).map(|made| made.word)
        }
        LevelView::Imax { a0, a1 } => {
            objects::level_imax((), (), level_data(a0), level_data(a1)).map(|made| made.word)
        }
        LevelView::Param { a0 } => Ok(objects::level_param((), of(a0.as_obj())).word),
        LevelView::Mvar { a0 } => Ok(objects::level_mvar((), of(a0.as_obj())).word),
    };
    made == Ok(Some(level_data(l)))
}

/// spec 014 FR119: the same of the expression `e` ([`level_is_as_it_says`]).
pub fn expr_is_as_it_says(e: &Expr) -> bool {
    let of = |e: &Expr| e.data();
    let hash = |n: &Obj| name_hash(n);
    let made = match e.view() {
        // (none is past every count)
        ExprView::Bvar { de_bruijn_index: i } => {
            let made = |i: u64| objects::expr_bvar((), i).ok()?.word;
            i.to_u64().and_then(made)
        }
        ExprView::Fvar { fvar_id: x } => objects::expr_fvar((), hash(x.as_obj())).word,
        ExprView::Mvar { mvar_id: m } => objects::expr_mvar((), hash(m.as_obj())).word,
        ExprView::Sort { u } => objects::expr_sort((), level_data(u)).word,
        ExprView::Const { decl_name: n, us } => {
            let levels = us.iter().fold(Levels::NONE, |l, u| l.and(level_data(u)));
            objects::expr_const((), (), hash(n.as_obj()), levels).word
        }
        ExprView::App { r#fn: f, arg: a } => objects::expr_app((), (), of(f), of(a)).word,
        ExprView::Lam {
            binder_type: t,
            body: b,
            ..
        } => objects::expr_lam((), (), (), 0, of(t), of(b)).word,
        ExprView::ForallE {
            binder_type: t,
            body: b,
            ..
        } => objects::expr_forall((), (), (), 0, of(t), of(b)).word,
        ExprView::LetE {
            r#type: t,
            value: v,
            body: b,
            nondep,
            ..
        } => objects::expr_let((), [(); 3], nondep, [of(t), of(v), of(b)]).word,
        ExprView::Lit { a0 } => objects::expr_lit((), crate::derive::hash(a0)).word,
        ExprView::Mdata { expr, .. } => objects::expr_mdata((), (), of(expr)).word,
        ExprView::Proj {
            type_name: s,
            idx,
            r#struct: e,
        } => objects::expr_proj((), (), (), [hash(s.as_obj()), idx.low_u64(), of(e)]).word,
    };
    made == Some(e.data())
}

/// `Expr.bvar deBruijnIndex`.
pub fn expr_bvar(idx: Nat) -> Expr {
    let of = idx.to_u64().unwrap_or(u64::MAX);
    Expr::from_obj(Obj::of_ctor(fits(objects::expr_bvar(idx.into_obj(), of))))
}

/// `Expr.fvar fvarId`.
pub fn expr_fvar(id: FVarId) -> Expr {
    let of = name_hash(id.as_obj());
    Expr::from_obj(Obj::of_ctor(objects::expr_fvar(id.into_obj(), of)))
}

/// `Expr.mvar mvarId`.
pub fn expr_mvar(id: MVarId) -> Expr {
    let of = name_hash(id.as_obj());
    Expr::from_obj(Obj::of_ctor(objects::expr_mvar(id.into_obj(), of)))
}

/// `Expr.sort u`.
pub fn expr_sort(u: Level) -> Expr {
    let of = level_data(&u);
    Expr::from_obj(Obj::of_ctor(objects::expr_sort(u.into_obj(), of)))
}

/// `Expr.const declName us`.
pub fn expr_const(n: Name, us: crate::List<Level>) -> Expr {
    let levels = us.iter().fold(Levels::NONE, |l, u| l.and(level_data(u)));
    let of = name_hash(n.as_obj());
    let made = objects::expr_const(n.into_obj(), us.into_obj(), of, levels);
    Expr::from_obj(Obj::of_ctor(made))
}

/// `Expr.app f a`.
#[inline]
pub fn expr_app(f: Expr, a: Expr) -> Expr {
    let (of_f, of_a) = (f.data(), a.data());
    Expr::from_obj(Obj::of_ctor(objects::expr_app(
        f.into_obj(),
        a.into_obj(),
        of_f,
        of_a,
    )))
}

/// `Expr.lam binderName binderType body binderInfo`.
pub fn expr_lam(n: Name, t: Expr, b: Expr, bi: BinderInfo) -> Expr {
    let (of_t, of_b) = (t.data(), b.data());
    let [n, t, b] = [n.into_obj(), t.into_obj(), b.into_obj()];
    Expr::from_obj(Obj::of_ctor(objects::expr_lam(
        n, t, b, bi as u8, of_t, of_b,
    )))
}

/// `Expr.forallE binderName binderType body binderInfo`.
pub fn expr_forall_e(n: Name, t: Expr, b: Expr, bi: BinderInfo) -> Expr {
    let (of_t, of_b) = (t.data(), b.data());
    let [n, t, b] = [n.into_obj(), t.into_obj(), b.into_obj()];
    Expr::from_obj(Obj::of_ctor(objects::expr_forall(
        n, t, b, bi as u8, of_t, of_b,
    )))
}

/// `Expr.letE declName type value body nondep`.
pub fn expr_let_e(n: Name, t: Expr, v: Expr, b: Expr, nondep: bool) -> Expr {
    let of = [t.data(), v.data(), b.data()];
    let parts = [t.into_obj(), v.into_obj(), b.into_obj()];
    Expr::from_obj(Obj::of_ctor(objects::expr_let(
        n.into_obj(),
        parts,
        nondep,
        of,
    )))
}

/// `Expr.lit l`.
pub fn expr_lit(l: Literal) -> Expr {
    let of = crate::derive::hash(&l);
    Expr::from_obj(Obj::of_ctor(objects::expr_lit(l.into_obj(), of)))
}

/// `Expr.mdata data expr`.
pub fn expr_mdata(m: KVMap, e: Expr) -> Expr {
    let of = e.data();
    Expr::from_obj(Obj::of_ctor(objects::expr_mdata(
        m.into_obj(),
        e.into_obj(),
        of,
    )))
}

/// `Expr.proj typeName idx struct`.
pub fn expr_proj(s: Name, i: Nat, e: Expr) -> Expr {
    let of = [name_hash(s.as_obj()), i.low_u64(), e.data()];
    let [s, i, e] = [s.into_obj(), i.into_obj(), e.into_obj()];
    Expr::from_obj(Obj::of_ctor(objects::expr_proj(s, i, e, of)))
}

/// `Name.anonymous`: the boxed scalar 0.
#[inline]
pub fn name_anonymous() -> Name {
    Name::from_obj(Obj::boxed(0))
}

/// `Name.hash._override` for the boxed constructor (`anonymous`).
#[inline]
pub fn name_hash_of_scalar(_n: &Obj) -> u64 {
    slean_base::names::ANONYMOUS_HASH
}

/// `Name.str pre s`: `hash := mixHash pre.hash s.hash` (Init/Prelude.lean's computed field; `s.hash`
/// is `String.hash`, MurmurHash64A over the bytes with seed 11).
#[inline]
pub fn name_str(pre: Name, s: lean_obj::LString) -> Name {
    let of_prefix = name_hash(pre.as_obj());
    let of_text = crate::derive::string_hash(s.as_bytes());
    let made = objects::name_str(pre.into_obj(), s.into_obj(), of_prefix, of_text);
    Name::from_obj(Obj::of_ctor(made))
}

/// What `Name.num` takes for the number `i`: `if i < UInt64.size then i.toUInt64 else 17` ([`slean_base::names::number_hash`]).
#[inline]
pub fn number_hash(i: &Nat) -> u64 {
    match i.parts() {
        // (a scalar: the number itself)
        None => i.low_u64(),
        Some((below_zero, limbs)) => slean_base::names::number_hash(below_zero, limbs),
    }
}

/// `Name.num pre i`: `hash := mixHash pre.hash (if i < UInt64.size then i.toUInt64 else 17)`.
#[inline]
pub fn name_num(pre: Name, i: Nat) -> Name {
    let number = number_hash(&i);
    let of_prefix = name_hash(pre.as_obj());
    let made = objects::name_num(pre.into_obj(), i.into_obj(), of_prefix, number);
    Name::from_obj(Obj::of_ctor(made))
}

/// `Level.zero`: the boxed scalar 0.
#[inline]
pub fn level_zero() -> Level {
    Level::from_obj(Obj::boxed(0))
}

/// `Level.succ u`.
pub fn level_succ(u: Level) -> Level {
    let of = level_data(&u);
    Level::from_obj(Obj::of_ctor(fits(objects::level_succ(u.into_obj(), of))))
}

/// `Level.max u v`.
pub fn level_max(a: Level, b: Level) -> Level {
    let (of_a, of_b) = (level_data(&a), level_data(&b));
    let made = objects::level_max(a.into_obj(), b.into_obj(), of_a, of_b);
    Level::from_obj(Obj::of_ctor(fits(made)))
}

/// `Level.imax u v`.
pub fn level_imax(a: Level, b: Level) -> Level {
    let (of_a, of_b) = (level_data(&a), level_data(&b));
    let made = objects::level_imax(a.into_obj(), b.into_obj(), of_a, of_b);
    Level::from_obj(Obj::of_ctor(fits(made)))
}

/// `Level.param name`.
pub fn level_param(n: Name) -> Level {
    let of = name_hash(n.as_obj());
    Level::from_obj(Obj::of_ctor(objects::level_param(n.into_obj(), of)))
}

/// `Level.mvar mvarId`.
pub fn level_mvar(id: LevelMVarId) -> Level {
    let of = name_hash(id.as_obj());
    Level::from_obj(Obj::of_ctor(objects::level_mvar(id.into_obj(), of)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hash_eq::mix_hash;
    // The runtime's big-number C entries, which lean-obj's `Nat` calls, linked into the test binary.
    use slean_rt_full as _;

    /// spec 016: each constructor puts the word made of its own fields, each in its place, after them. (What the
    /// word says is `slean_base::term_data`'s, tested against stock Lean there, and here in a build with Lean's
    /// modules by slean-olean-abi's `expression_data_recomputes_exactly`.)
    #[test]
    fn each_constructor_holds_the_word_of_its_fields() {
        use crate::lean::expr::{FVarIdApi, LiteralApi, MVarIdApi};
        use crate::lean::level::{LevelApi, LevelMVarIdApi};
        let word = |e: &Expr| e.as_obj().ctor().expect("a constructor").u64(0);
        let name = |s: &str| name_str(name_anonymous(), lean_obj::LString::new(s));
        let hash = |s: &str| mix_hash(1723, crate::derive::string_hash(s.as_bytes()));

        let (u, m) = (
            level_param(name("u")),
            level_mvar(LevelMVarId::mk(name("m"))),
        );
        let (du, dm) = (
            term_data::level_param(hash("u")),
            term_data::level_mvar(hash("m")),
        );
        let above = term_data::level_succ(du).unwrap();
        for (level, is) in [
            (level_zero(), term_data::LEVEL_ZERO),
            (u.clone(), du),
            (m.clone(), dm),
            (level_succ(u.clone()), above),
            (
                level_max(u.clone(), m.clone()),
                term_data::level_max(du, dm).unwrap(),
            ),
            (
                level_imax(u.clone(), m.clone()),
                term_data::level_imax(du, dm).unwrap(),
            ),
        ] {
            assert_eq!((level_data(&level), level.data()), (is, is));
        }

        let x = expr_bvar(Nat::from_u64(3));
        let f = expr_fvar(FVarId::mk(name("f")));
        let y = expr_mvar(MVarId::mk(name("y")));
        let (dx, df, dy) = (
            term_data::expr_bvar(3).unwrap(),
            term_data::expr_fvar(hash("f")),
            term_data::expr_mvar(hash("y")),
        );
        let us = crate::List::cons(u.clone(), crate::List::cons(m, crate::List::nil()));
        let levels = Levels::NONE.and(du).and(dm);
        let info = BinderInfo::Implicit;
        let large = Nat::from_u64(u64::MAX).add(&Nat::from_u64(6));
        for (e, is) in [
            (x.clone(), dx),
            (f.clone(), df),
            (y.clone(), dy),
            (expr_sort(u), term_data::expr_sort(du)),
            (
                expr_const(name("c"), us),
                term_data::expr_const(hash("c"), levels),
            ),
            (expr_app(x.clone(), f.clone()), term_data::expr_app(dx, df)),
            (
                expr_lam(name("n"), f.clone(), x.clone(), info),
                term_data::expr_lam(df, dx),
            ),
            (
                expr_forall_e(name("n"), f.clone(), x.clone(), info),
                term_data::expr_forall(df, dx),
            ),
            (
                expr_let_e(name("n"), f.clone(), y.clone(), x.clone(), true),
                term_data::expr_let(df, dy, dx, true),
            ),
            (
                expr_lit(Literal::str_val(lean_obj::LString::new("s"))),
                term_data::expr_lit(crate::derive::string_hash(b"s")),
            ),
            (
                expr_lit(Literal::nat_val(large)),
                term_data::expr_lit(term_data::nat_literal(&[5, 1])),
            ),
            (
                expr_mdata(KVMap::from_obj(Obj::boxed(0)), x.clone()),
                term_data::expr_mdata(dx),
            ),
            (
                expr_proj(name("S"), Nat::from_u64(2), x.clone()),
                term_data::expr_proj(hash("S"), 2, dx),
            ),
        ] {
            assert_eq!((word(&e), e.data()), (is, is));
        }
        let byte = |e: Expr| e.as_obj().ctor().expect("a constructor").u8(8);
        let lam = expr_lam(name("n"), f.clone(), x.clone(), info);
        assert_eq!(byte(lam), info as u8, "the binder's byte is after the word");
        let have = expr_let_e(name("n"), f, y, x, true);
        assert_eq!(byte(have), 1, "and `nondep` too");
    }

    /// spec 014 FR119: each level and each expression says of itself what its parts make of it, and with another word in its place it's found to say something else, whichever bit of it is
    /// another one; also where that is what its parts would make, had they another word themselves.
    #[test]
    fn a_word_that_its_parts_dont_make_is_found() {
        use crate::lean::expr::{FVarIdApi, LiteralApi, MVarIdApi};
        use crate::lean::level::{LevelApi, LevelMVarIdApi};
        let with = |o: &Obj, word: u64| {
            let c = o.ctor().expect("a constructor");
            let mut scalars: Vec<u8> = (0..c.scalar_size()).map(|i| c.u8(i)).collect();
            scalars[..8].copy_from_slice(&word.to_le_bytes());
            Obj::new_ctor_from(c.tag(), c.fields().to_vec(), &scalars)
        };
        let name = |s: &str| name_str(name_anonymous(), lean_obj::LString::new(s));
        let (u, m) = (
            level_param(name("u")),
            level_mvar(LevelMVarId::mk(name("m"))),
        );
        let levels = [
            u.clone(),
            m.clone(),
            level_succ(u.clone()),
            level_max(u.clone(), m.clone()),
            level_imax(m.clone(), u.clone()),
        ];
        assert!(level_is_as_it_says(&level_zero()));
        for l in &levels {
            assert!(level_is_as_it_says(l));
            for bit in 0..64 {
                let odd = Level::from_obj(with(l.as_obj(), l.data() ^ 1 << bit));
                assert!(!level_is_as_it_says(&odd), "bit {bit}");
            }
        }
        let (x, f) = (
            expr_bvar(Nat::from_u64(3)),
            expr_fvar(FVarId::mk(name("f"))),
        );
        let y = expr_mvar(MVarId::mk(name("y")));
        let us = crate::List::cons(u.clone(), crate::List::cons(m, crate::List::nil()));
        let info = BinderInfo::Default;
        let long = Nat::from_u64(u64::MAX).add(&Nat::from_u64(6));
        let terms = [
            x.clone(),
            f.clone(),
            y.clone(),
            expr_sort(u.clone()),
            expr_const(name("c"), us),
            expr_app(x.clone(), f.clone()),
            expr_lam(name("n"), f.clone(), x.clone(), info),
            expr_forall_e(name("n"), f.clone(), x.clone(), info),
            expr_let_e(name("n"), f.clone(), y.clone(), x.clone(), true),
            expr_lit(Literal::str_val(lean_obj::LString::new("s"))),
            expr_lit(Literal::nat_val(long)),
            expr_mdata(KVMap::from_obj(Obj::boxed(0)), x.clone()),
            expr_proj(name("S"), Nat::from_u64(2), x.clone()),
        ];
        for (i, e) in terms.iter().enumerate() {
            assert!(expr_is_as_it_says(e), "{i}");
            for bit in 0..64 {
                let odd = Expr::from_obj(with(e.as_obj(), e.data() ^ 1 << bit));
                assert!(!expr_is_as_it_says(&odd), "{i}, bit {bit}");
            }
        }
        // (a level that says that it has no parameter: what's made of it by Lean says the same, and is as its parts say; itself it isn't)
        let odd = Level::from_obj(with(u.as_obj(), term_data::hash(u.data())));
        let above = [expr_sort(odd.clone()), expr_sort(level_succ(odd.clone()))];
        assert!(above.iter().all(expr_is_as_it_says) && !level_is_as_it_says(&odd));
        assert!(!above[0].data().eq(&expr_sort(u).data()));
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
