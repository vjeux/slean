//! spec 026 FR8: `Name.beq` (the `HashEq` of `Name` keys) and `Name.quickCmpAux`/`quickCmp`, read
//! from the constructors' fields directly, agree with the view-based definitions they replaced on
//! sample names: equal names that are distinct objects, shared prefixes, numeric components small
//! and big, and names whose cached hashes collide. On slean-rt alone (names built from their
//! constructors, hashes chosen by the test).

use lean_containers::name::{quick_cmp, quick_cmp_aux};
use lean_obj::{HashEq, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, NameApi, NameView, kinds};
use std::cmp::Ordering;

// Init is not linked: the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
pub extern "C" fn lean_io_eprintln(
    _s: *mut slean_rt::lean::lean_object,
) -> *mut slean_rt::lean::lean_object {
    slean_rt::lean::lean_box(0)
}

// Nor is `Name.hash`'s accessor, which `NameApi::hash` calls only for `anonymous` (1723).
#[unsafe(no_mangle)]
pub extern "C" fn l_Lean_Name_hash___override(_x: *mut slean_rt::lean::lean_object) -> u64 {
    1723
}

#[derive(Clone)]
enum C {
    S(&'static str),
    N(u64),
    /// A number above `u64::MAX`: `u64::MAX * k` (an mpz object).
    Big(u64),
}

fn comp_hash(h: u64, c: &C) -> u64 {
    let k = match c {
        C::S(s) => s.bytes().fold(0xcbf2_9ce4_8422_2325u64, |a, b| {
            (a ^ b as u64).wrapping_mul(0x100_0000_01b3)
        }),
        C::N(n) => *n,
        C::Big(k) => k.wrapping_mul(31).wrapping_add(7),
    };
    (h ^ k).wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(17)
}

/// The name `comps` (root first), each level a fresh object; its cached hash `forge` when given
/// (for collisions), else one computed from the components.
fn mk(comps: &[C], forge: Option<u64>) -> Name {
    let mut o = Obj::boxed(0);
    let mut h = 1723u64;
    for (i, c) in comps.iter().enumerate() {
        h = comp_hash(h, c);
        let hash = if i + 1 == comps.len() {
            forge.unwrap_or(h)
        } else {
            h
        };
        let (tag, field) = match c {
            C::S(s) => (1, LString::new(s).into_obj()),
            C::N(n) => (2, Nat::from_u64(*n).into_obj()),
            C::Big(k) => (
                2,
                Nat::from_u64(u64::MAX).mul(&Nat::from_u64(*k)).into_obj(),
            ),
        };
        o = Obj::new_ctor(tag, [o, field], 8).u64(0, hash).finish();
    }
    Name::from_obj(o)
}

/// The view-based `Name.beq` this replaced.
fn beq_by_views(a: &Name, b: &Name) -> bool {
    if a.ptr_eq(b) {
        return true;
    }
    if a.obj().is_scalar() || b.obj().is_scalar() {
        return a.obj().unbox().is_some() && a.obj().unbox() == b.obj().unbox();
    }
    if a.hash() != b.hash() {
        return false;
    }
    match (a.view(), b.view()) {
        (NameView::Str { pre: p1, str: s1 }, NameView::Str { pre: p2, str: s2 }) => {
            s1.as_str() == s2.as_str() && beq_by_views(p1, p2)
        }
        (NameView::Num { pre: p1, i: n1 }, NameView::Num { pre: p2, i: n2 }) => {
            n1 == n2 && beq_by_views(p1, p2)
        }
        _ => false,
    }
}

/// The view-based `Name.quickCmpAux` this replaced.
fn quick_cmp_aux_by_views(a: &Name, b: &Name) -> Ordering {
    match (a.view(), b.view()) {
        (NameView::Anonymous, NameView::Anonymous) => Ordering::Equal,
        (NameView::Anonymous, _) => Ordering::Less,
        (_, NameView::Anonymous) => Ordering::Greater,
        (NameView::Num { pre: p1, i: i1 }, NameView::Num { pre: p2, i: i2 }) => {
            i1.cmp(i2).then_with(|| quick_cmp_aux_by_views(p1, p2))
        }
        (NameView::Num { .. }, NameView::Str { .. }) => Ordering::Less,
        (NameView::Str { .. }, NameView::Num { .. }) => Ordering::Greater,
        (NameView::Str { pre: p1, str: s1 }, NameView::Str { pre: p2, str: s2 }) => s1
            .as_str()
            .cmp(s2.as_str())
            .then_with(|| quick_cmp_aux_by_views(p1, p2)),
    }
}

fn samples() -> Vec<Name> {
    use C::*;
    let shapes: Vec<Vec<C>> = vec![
        vec![],
        vec![S("Lean")],
        vec![S("Lean"), S("Meta")],
        vec![S("Lean"), S("Meta"), S("simp")],
        vec![S("Lean"), S("Meta"), S("simq")],
        vec![S("Lean"), S("Elab"), S("simp")],
        vec![S("Lean"), N(0)],
        vec![S("Lean"), N(7)],
        vec![S("Lean"), N(7), S("x")],
        vec![N(3)],
        vec![S("_private"), S("Lean"), N(0), S("f")],
        vec![S("a"), Big(2)],
        vec![S("a"), Big(3)],
        vec![S("a"), Big(2), S("b")],
        vec![S("é"), S("ß")],
        vec![S("e"), S("ß")],
        vec![S(""), S("")],
    ];
    let mut out = Vec::new();
    for s in &shapes {
        // Twice: equal names that are distinct objects.
        out.push(mk(s, None));
        out.push(mk(s, None));
    }
    // A shared prefix: one object under two names.
    let pre = mk(&[S("Std"), S("HashMap")], None);
    for last in ["insert", "erase"] {
        let h = comp_hash(pre.hash(), &S(last));
        let o = Obj::new_ctor(
            1,
            [pre.clone().into_obj(), LString::new(last).into_obj()],
            8,
        )
        .u64(0, h)
        .finish();
        out.push(Name::from_obj(o));
    }
    // Colliding hashes: different names, one cached hash (and an equal pair under it).
    for s in [
        vec![S("x")],
        vec![S("y")],
        vec![S("x"), S("y")],
        vec![N(1)],
        vec![S("a"), Big(2)],
        vec![S("a"), Big(5)],
    ] {
        out.push(mk(&s, Some(42)));
    }
    out.push(mk(&[S("x")], Some(42)));
    out
}

#[test]
fn name_beq_matches_the_view_based_definition() {
    let names = samples();
    let mut equal_distinct = 0;
    for a in &names {
        for b in &names {
            let got = <kinds::Name as HashEq>::lean_beq(a.obj(), b.obj());
            assert_eq!(got, beq_by_views(a, b), "beq {a:?} {b:?}");
            if got && !a.ptr_eq(b) {
                equal_distinct += 1;
            }
        }
    }
    // The pairs this is about: equal names that are distinct objects.
    assert!(equal_distinct >= 30, "{equal_distinct}");
}

#[test]
fn quick_cmp_matches_the_view_based_definition() {
    let names = samples();
    for a in &names {
        for b in &names {
            assert_eq!(
                quick_cmp_aux(a, b),
                quick_cmp_aux_by_views(a, b),
                "quickCmpAux {a:?} {b:?}"
            );
            let by_views = if a.ptr_eq(b) {
                Ordering::Equal
            } else {
                a.hash()
                    .cmp(&b.hash())
                    .then_with(|| quick_cmp_aux_by_views(a, b))
            };
            assert_eq!(quick_cmp(a, b), by_views, "quickCmp {a:?} {b:?}");
        }
    }
}
