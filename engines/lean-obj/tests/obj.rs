//! Tests of lean-obj's checked core (SAFETY.md section 3), on slean-rt alone.

// The runtime functions on the safe API, whose C entries the inline arithmetic calls.
use lean_obj::{LArray, LString, Nat, Obj, Value};
use slean_rt_full as _;

// Init is not linked: the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
pub extern "C" fn lean_io_eprintln(
    _s: *mut slean_rt::lean::lean_object,
) -> *mut slean_rt::lean::lean_object {
    slean_rt::lean::lean_box(0)
}

#[test]
fn ctor_fields_and_scalars_are_checked() {
    let a = LString::new("a").into_obj();
    let b = Obj::boxed(7);
    let o = Obj::new_ctor(3, [a, b], 9)
        .u8(8, 42)
        .u64(0, 1 << 40)
        .finish();
    let c = o.ctor().expect("a constructor");
    assert_eq!((c.tag(), c.num_objs()), (3, 2));
    assert!(c.has_shape(2, 9));
    assert!(c.has_shape(1, 0) && !c.has_shape(1, 1) && !c.has_shape(3, 0));
    assert_eq!(LString::cast_ref(c.field(0)).as_str(), "a");
    assert_eq!(c.field(1).unbox(), Some(7));
    assert_eq!((c.u8(8), c.u64(0)), (42, 1 << 40));
    assert!(Obj::boxed(1).ctor().is_none());
}

/// spec 016 FR17, FR18: `ctor_of` gives the constructor that is asked for, and one with more fields where its type has no scalars,
/// and nothing else; `structure` does whatever number the object says. The view has the type's fields. `is_exactly` is only true of
/// the constructor itself.
#[test]
fn one_comparison_tells_a_constructor_from_all_others() {
    let made = |tag, fields, scalars| {
        Obj::new_ctor_from(tag, vec![Obj::boxed(1); fields], &vec![7; scalars])
    };
    let mut all: Vec<Obj> = vec![
        Obj::boxed(0),
        LString::new("abcdefgh").into_obj(),
        LArray::<Obj>::replicate(2, Obj::boxed(3)).into_obj(),
        Nat::from_u64(u64::MAX).into_obj(),
    ];
    // (the tags above the last constructor's are the other objects')
    const LAST: u8 = slean_rt::lean::LeanMaxCtorTag;
    let mut parts = vec![None; all.len()];
    for tag in [0, 1, 2, LAST] {
        for fields in [0, 1, 2, 3, 255] {
            all.extend([0, 1, 8, 20].map(|scalars| made(tag, fields, scalars)));
            // (an object's size is a multiple of 8)
            parts.extend([0, 8, 8, 24].map(|bytes| Some((tag, fields, bytes))));
        }
    }
    let mut found = 0;
    for (o, parts) in all.iter().zip(parts) {
        for (tag, fields) in [
            (0, 0),
            (0, 2),
            (1, 2),
            (2, 1),
            (LAST, 255),
            (LAST + 1, 0),
            (u8::MAX, 0),
        ] {
            for scalars in [0, 1, 8, 9, 24, 25] {
                let type_s = fields as usize;
                // what the object has behind the type's fields, if it is one of the type
                let behind = parts.and_then(|(_, has, bytes)| match scalars {
                    0 => (has >= type_s).then(|| 8 * (has - type_s) + bytes),
                    _ => (has == type_s && bytes >= scalars).then_some(bytes),
                });
                let of_its_number = behind.filter(|_| parts.is_some_and(|p| p.0 == tag));
                let seen = |c: lean_obj::obj::Ctor<'_>| {
                    let own = c.fields().iter().all(|f| f.unbox() == Some(1));
                    (
                        c.tag(),
                        c.num_objs(),
                        c.scalar_size(),
                        c.fields().len(),
                        own,
                    )
                };
                let got = o.ctor_of(tag, fields, scalars).map(seen);
                let want = of_its_number.map(|n| (tag, type_s, n, type_s, true));
                assert_eq!(got, want, "{o:?} as {tag} with {fields}, {scalars}");
                let got = o.structure(fields, scalars).map(seen);
                let want = behind.map(|n| (0, type_s, n, type_s, true));
                assert_eq!(got, want, "{o:?} as a structure with {fields}, {scalars}");
                let want = parts == Some((tag, type_s, behind.unwrap_or(0))) && behind.is_some();
                let got = o.is_exactly(tag, fields, scalars);
                assert_eq!(got, want, "{o:?} exactly {tag} with {fields}, {scalars}");
                found += of_its_number.is_some() as usize;
            }
        }
    }
    assert!(found > 20, "{found}");
}

/// spec 016 FR17: an array's last element comes out in place, and a part of an array is one of its own.
#[test]
fn arrays_give_their_last_element_and_a_part() {
    let word = |i: usize| LString::new(&format!("word {i}"));
    let mut a: LArray<LString> = (0..5).map(word).collect();
    let part = LArray::from_slice(&a.as_slice()[1..4]);
    let none = LArray::<LString>::from_slice(&[]);
    let at = a.as_objs().as_obj().addr();
    for i in (0..5).rev() {
        let last = a.make_mut().pop().expect("an element");
        assert_eq!(last.as_str(), format!("word {i}"));
        // (nobody else has it: the array let go of it)
        assert_eq!(last.as_obj().is_exclusive(), !(1..4).contains(&i));
        assert_eq!((a.len(), a.as_objs().as_obj().addr()), (i, at));
    }
    assert!(a.make_mut().pop().is_none() && none.is_empty());
    let words: Vec<&str> = part.iter().map(|x| x.as_str()).collect();
    assert_eq!(words, ["word 1", "word 2", "word 3"]);
    assert!(part.iter().all(|x| x.as_obj().is_exclusive()));
}

#[test]
#[should_panic(expected = "field 2 of a constructor with 2 fields")]
fn out_of_range_fields_panic() {
    let o = Obj::new_ctor(0, [Obj::boxed(1), Obj::boxed(2)], 0).finish();
    let _ = o.ctor().unwrap().field(2);
}

#[test]
#[should_panic(expected = "scalar bytes")]
fn out_of_range_scalars_panic() {
    let o = Obj::new_ctor(0, [], 8).finish();
    let _ = o.ctor().unwrap().u64(8);
}

/// spec 003 FR4: constructors take exactly their arguments' references; make_mut copies a shared
/// object and leaves the other holder's value unchanged.
#[test]
fn make_mut_copies_shared_objects() {
    let s = LString::new("x").into_obj();
    let mut o = Obj::new_ctor(1, [s.clone(), Obj::boxed(0)], 0).finish();
    let shared = o.clone();
    o.make_mut().unwrap().set(1, Obj::boxed(5));
    assert_eq!(o.ctor().unwrap().field(1).unbox(), Some(5));
    assert_eq!(shared.ctor().unwrap().field(1).unbox(), Some(0));
    assert!(!o.ptr_eq(&shared));
    drop(shared);
    // Now exclusive: updated in place.
    let before = o.addr();
    o.make_mut().unwrap().set(1, Obj::boxed(6));
    assert_eq!(o.addr(), before);
    assert_eq!(LString::cast_ref(o.ctor().unwrap().field(0)).as_str(), "x");
    drop(o);
    // The string is still alive through `s`.
    assert_eq!(LString::cast_ref(&s).as_str(), "x");
}

/// `ArrayMut::insert` is `Array.insertIdx`: at the front, in the middle and at the end, on an
/// exclusive array and on a shared one (which `make_mut` copies first, leaving the original as it
/// was).
#[test]
fn array_insert_moves_slots_up() {
    use lean_obj::{LArray, Nat};
    let elems =
        |a: &LArray<Nat>| -> Vec<usize> { a.iter().map(|n| n.to_small().unwrap()).collect() };
    let mut a = LArray::from_vec(vec![Nat::small(1), Nat::small(2), Nat::small(3)]);
    a.make_mut().insert(0, Nat::small(0));
    assert_eq!(elems(&a), [0, 1, 2, 3]);
    a.make_mut().insert(2, Nat::small(9));
    assert_eq!(elems(&a), [0, 1, 9, 2, 3]);
    a.make_mut().insert(5, Nat::small(7));
    assert_eq!(elems(&a), [0, 1, 9, 2, 3, 7]);
    let shared = a.clone();
    a.make_mut().insert(1, Nat::small(5));
    assert_eq!(elems(&a), [0, 5, 1, 9, 2, 3, 7]);
    assert_eq!(elems(&shared), [0, 1, 9, 2, 3, 7]);
}

/// `ArrayMut::insert` and `as_mut_slice` move heap elements' references, never duplicating or
/// dropping one: each element's reference count is what it was, and a slice write releases the
/// element it replaces.
#[test]
fn array_insert_moves_references_once() {
    let s: Vec<LString> = ["a", "b", "c"].iter().map(|x| LString::new(x)).collect();
    let mut a = LArray::from_vec(s.clone());
    let rc = |x: &LString| x.as_obj().rc();
    let before: Vec<_> = s.iter().map(rc).collect();
    a.make_mut().insert(1, LString::new("v"));
    let got: Vec<String> = a.iter().map(|x| x.as_str().to_string()).collect();
    assert_eq!(got, ["a", "v", "b", "c"]);
    assert_eq!(s.iter().map(rc).collect::<Vec<_>>(), before);
    let keep = s[2].clone();
    a.make_mut().as_mut_slice()[3] = LString::new("w");
    assert_eq!(rc(&keep), before[2], "the replaced element was released");
    assert_eq!(a.get(3).unwrap().as_str(), "w");
}

#[test]
#[should_panic(expected = "insert at 4 into an array of 3 elements")]
fn array_insert_out_of_bounds_panics() {
    use lean_obj::{LArray, Nat};
    let mut a = LArray::from_vec(vec![Nat::small(1), Nat::small(2), Nat::small(3)]);
    a.make_mut().insert(4, Nat::small(0));
}

/// spec 003 FR4: `CtorMut::field_mut` gives the field's own slot: a chain of cells is gone down and
/// changed in place, each reference held once.
#[test]
fn a_field_is_updated_in_its_slot() {
    let s = LString::new("x");
    let cell = |tail: Obj| Obj::new_ctor(1, [s.clone().into_obj(), tail], 0).finish();
    let mut l = cell(cell(cell(Obj::boxed(0))));
    let last = {
        let mut at = &mut l;
        while !at.is_scalar() {
            at = at.make_mut().unwrap().field_mut(1);
        }
        *at = Obj::boxed(9);
        at.unbox()
    };
    assert_eq!(last, Some(9));
    let tail = |o: &Obj| o.ctor().unwrap().field(1).clone();
    assert_eq!(tail(&tail(&tail(&l))).unbox(), Some(9));
    assert_eq!(s.as_obj().rc(), 4);
    drop(l);
    assert_eq!(s.as_obj().rc(), 1);
}

#[test]
#[should_panic(expected = "field 2 of a constructor with 2 fields")]
fn an_out_of_range_slot_panics() {
    let mut o = Obj::new_ctor(0, [Obj::boxed(1), Obj::boxed(2)], 0).finish();
    let _ = o.make_mut().unwrap().field_mut(2);
}

/// spec 010 FR11: `String`'s set and extract, over every character of a string by one of every width,
/// in place when the string is exclusive and the widths agree, else in another string: text, length and
/// linear mark as Lean's, another holder's string as it was.
#[test]
fn a_character_is_set_and_a_part_taken() {
    let text = "aé€𝔸z";
    for (i, old) in text.char_indices() {
        for c in ['b', 'ö', '₤', '𝔹'] {
            let want = format!("{}{c}{}", &text[..i], &text[i + old.len_utf8()..]);
            for (shared, linear) in [(false, false), (true, false), (false, true)] {
                let s = LString::new(text);
                let s = if linear { s.mark_linear() } else { s };
                let held = shared.then(|| s.clone());
                let at = s.as_obj().addr();
                let r = s.set_char(i, c.encode_utf8(&mut [0; 4]).as_bytes(), true);
                assert_eq!((r.as_str(), r.utf8_len()), (want.as_str(), 5));
                assert_eq!(r.is_marked_linear(), linear);
                if !shared && c.len_utf8() == old.len_utf8() {
                    assert_eq!(r.as_obj().addr(), at, "in place");
                }
                assert!(held.is_none_or(|h| h.as_str() == text && h.as_obj().rc() == 1));
            }
        }
    }
    for text in ["", "abc", text] {
        let s = LString::new(text);
        let ends: Vec<usize> = (0..=text.len())
            .filter(|&i| text.is_char_boundary(i))
            .collect();
        for &b in &ends {
            for &e in ends.iter().filter(|&&e| e >= b) {
                let p = s.part(b, e);
                assert_eq!(
                    (p.as_str(), p.utf8_len()),
                    (&text[b..e], text[b..e].chars().count())
                );
            }
        }
        // appended to a string with room, without, and to one another holds
        for start in ["", "é", "0123456789"] {
            for room in [0, 100] {
                let a = LString::new(start).reserve(room);
                let held = a.clone();
                for a in [
                    a.append_string(&s),
                    LString::new(start).reserve(room).append_string(&s),
                ] {
                    assert_eq!(a.as_str(), format!("{start}{text}"));
                    assert_eq!(a.utf8_len(), a.as_str().chars().count());
                }
                assert_eq!(held.as_str(), start);
            }
        }
    }
}

#[test]
#[should_panic(expected = "a character")]
fn no_character_starts_at_the_end() {
    let _ = LString::new("ab").set_char(2, b"c", true);
}

/// spec 010 FR84: a string whose bytes are no text keeps them, whatever is done with it, and is read as a text of the same
/// length, with an `A` for each byte that belongs to no character. One that is a text again isn't marked for ever, nor
/// is one of a text's parts.
#[test]
fn a_string_that_is_no_text_keeps_its_bytes() {
    let bad = LString::from_bytes(b"a\xff\xe2\x82b");
    let is = |s: &LString, bytes: &[u8], text: &str, len: usize| {
        assert_eq!((s.as_bytes(), s.as_str(), s.utf8_len()), (bytes, text, len));
        assert_eq!(s.is_text(), bytes == text.as_bytes());
        // (the same text each time, not one more for each look)
        assert_eq!(s.as_str().as_ptr(), s.clone().as_str().as_ptr());
    };
    // (counted as Lean does, by what each first byte says of its character: the third takes the `b` along)
    is(&bad, b"a\xff\xe2\x82b", "aAAAb", 3);
    is(
        &LString::from_bytes("aé".as_bytes()),
        "aé".as_bytes(),
        "aé",
        2,
    );
    // in place, and as a copy
    let shared = bad.clone();
    is(
        &shared.clone().push('é'),
        b"a\xff\xe2\x82b\xc3\xa9",
        "aAAAbé",
        4,
    );
    is(&shared.append("é"), b"a\xff\xe2\x82b\xc3\xa9", "aAAAbé", 4);
    is(
        &LString::new("x").append_string(&bad),
        b"xa\xff\xe2\x82b",
        "xaAAAb",
        4,
    );
    is(
        &LString::new("x").push_bytes(b"\xed\xa0\x80", false),
        b"x\xed\xa0\x80",
        "xAAA",
        2,
    );
    is(
        &bad.clone().set_char(0, b"z", true),
        b"z\xff\xe2\x82b",
        "zAAAb",
        3,
    );
    is(&bad.clone().mark_linear(), b"a\xff\xe2\x82b", "aAAAb", 3);
    is(
        &LString::new("xyz").set_char(1, b"\x80", false),
        b"x\x80z",
        "xAz",
        3,
    );
    is(&bad.part(0, 1), b"a", "a", 1);
    is(&bad.part(4, 5), b"b", "b", 1);
    is(&bad.part(1, 4), b"\xff\xe2\x82", "AAA", 2);
    // two halves of a character make one
    let whole = LString::from_bytes(b"\xc3").append_string(&LString::from_bytes(b"\xa9"));
    assert_eq!(
        (whole.as_bytes(), whole.as_str(), whole.is_text()),
        ("é".as_bytes(), "é", true)
    );
    // it's another string than the text that it's read as
    let text = LString::new(bad.as_str());
    assert_ne!(
        slean_rt_full::string::hash(&bad),
        slean_rt_full::string::hash(&text)
    );
    assert!(!slean_rt_full::string::eq(&bad, &text));
}

#[test]
fn arrays_push_and_iterate() {
    let a: LArray<LString> = LArray::from_vec(vec![LString::new("p"), LString::new("q")]);
    assert_eq!(a.len(), 2);
    let v: Vec<&str> = a.iter().map(|s| s.as_str()).collect();
    assert_eq!(v, ["p", "q"]);
    assert!(a.get(2).is_none());
}

#[test]
fn nat_and_int_arithmetic() {
    use lean_obj::{Int, Nat};
    let a = Nat::from_u64(u64::MAX);
    let b = Nat::from_u64(2);
    let big = a.mul(&b);
    assert_eq!(big.to_u64(), None);
    assert_eq!(big.div(&b), a);
    assert_eq!(a.add(&b).sub(&b), a);
    assert_eq!(Nat::small(12).gcd(&Nat::small(18)).to_small(), Some(6));
    assert!(Nat::small(3) < Nat::small(4));
    let m = Int::from_i64(-7);
    let d = Int::from_i64(2);
    assert_eq!(m.ediv(&d).to_i64(), Some(-4));
    assert_eq!(m.emod(&d).to_i64(), Some(1));
    assert_eq!(m.div(&d).to_i64(), Some(-3));
    assert_eq!(m.neg().to_i64(), Some(7));
    assert_eq!(m.nat_abs().to_small(), Some(7));
    assert_eq!(m.to_nat().to_small(), Some(0));
    let huge = Int::of_nat(&big).neg();
    assert_eq!(huge.to_i64(), None);
    assert!(huge < m);
    assert_eq!(Int::from_i64(i64::MIN).to_i64(), Some(i64::MIN));
    assert_eq!(
        Int::from_i64(12).gcd(&Int::from_i64(-18)).to_small(),
        Some(6)
    );
}

#[test]
fn ptr_maps_key_by_identity() {
    let mut m = lean_obj::PtrMap::new();
    let a = LString::new("k");
    let b = LString::new("k");
    m.insert(a.clone(), 1);
    assert_eq!(m.get(&a), Some(&1));
    assert_eq!(m.get(&b), None);
}

#[test]
fn numbers_print_in_decimal() {
    use lean_obj::{Int, Nat};
    assert_eq!(Nat::small(0).to_string(), "0");
    assert_eq!(Nat::from_u64(u64::MAX).to_string(), "18446744073709551615");
    let big = Nat::from_u64(u64::MAX).mul(&Nat::from_u64(u64::MAX));
    assert_eq!(big.to_string(), "340282366920938463426481119284349108225");
    let ten18 = Nat::from_u64(1_000_000_000_000_000_000);
    assert_eq!(
        ten18.mul(&ten18).to_string(),
        "1000000000000000000000000000000000000"
    );
    assert_eq!(Int::from_i64(-42).to_string(), "-42");
    assert_eq!(
        Int::of_nat(&big).neg().to_string(),
        "-340282366920938463426481119284349108225"
    );
}

/// spec 003 FR12: a runtime function that consumes its argument gets an owned reference of its
/// own, so converting a big number leaves the original alive and shared, not freed twice.
#[test]
fn conversions_give_consuming_runtime_functions_their_own_reference() {
    use lean_obj::{Int, Nat};
    let big = Nat::from_u64(u64::MAX).mul(&Nat::from_u64(u64::MAX));
    let i = big.to_int();
    // A non-negative big integer is the big number itself: two owners now.
    assert!(!big.as_obj().is_exclusive() || !i.as_obj().ptr_eq(big.as_obj()));
    let n = i.to_nat();
    assert!(!i.as_obj().is_exclusive() || !n.as_obj().ptr_eq(i.as_obj()));
    drop(i);
    drop(n);
    assert!(big.as_obj().is_exclusive());
    assert_eq!(big.to_string(), "340282366920938463426481119284349108225");
    let _ = Int::from_i64(1);
}

/// spec 003 FR4: `replicate` holds one reference per slot; `make_mut` copies a shared array
/// (retaining its elements) and leaves the other holder's array unchanged.
#[test]
fn arrays_update_in_place_or_copy() {
    let s = LString::new("e");
    let a: LArray<LString> = LArray::replicate(3, s.clone());
    assert_eq!(a.len(), 3);
    assert!(a.iter().all(|x| x.as_str() == "e"));
    let shared = a.clone();
    let mut b = a;
    {
        let mut m = b.make_mut();
        m.set(1, LString::new("x"));
        let taken = m.take(2);
        assert_eq!(taken.as_str(), "e");
        m.set(2, LString::new("y"));
        m.push(LString::new("z"));
        assert_eq!(m.len(), 4);
        assert_eq!(m.pop().map(|z| z.as_str().to_string()), Some("z".into()));
    }
    let got: Vec<&str> = b.iter().map(|x| x.as_str()).collect();
    assert_eq!(got, ["e", "x", "y"]);
    let kept: Vec<&str> = shared.iter().map(|x| x.as_str()).collect();
    assert_eq!(kept, ["e", "e", "e"]);
    // An exclusive array is updated in place: same object, no copy.
    let addr = b.as_objs().as_obj().addr();
    let b = b.set(0, LString::new("w"));
    assert_eq!(b.as_objs().as_obj().addr(), addr);
    assert_eq!(b.get(0).unwrap().as_str(), "w");
    let empty: LArray<LString> = LArray::replicate(0, s);
    assert!(empty.is_empty());
}

/// spec 003 FR5: an array read as untyped objects and back checks each element's shape at its
/// typed read; out-of-bounds updates panic instead of writing.
#[test]
#[should_panic(expected = "index 3 of an array of 3 elements")]
fn array_updates_are_bounds_checked() {
    let a: LArray<Obj> = LArray::replicate(3, Obj::boxed(5));
    let mut a: LArray<Obj> = a.as_objs().clone().assume_elems::<Obj>();
    assert_eq!(a.get(2).and_then(|o| o.unbox()), Some(5));
    a.make_mut().set(3, Obj::boxed(1));
}

/// spec 003 FR5: string bytes and lengths; pushes and appends update an exclusive string in
/// place and copy a shared one, leaving the other holder's value alone.
#[test]
fn strings_grow_in_place_or_by_copy() {
    let s = LString::new("héllo");
    assert_eq!(s.as_bytes(), "héllo".as_bytes());
    assert_eq!(s.utf8_len(), 5);
    let shared = s.clone();
    let t = s.push('!').append(" wörld");
    assert_eq!(t.as_str(), "héllo! wörld");
    assert_eq!(t.utf8_len(), 12);
    assert_eq!(shared.as_str(), "héllo");
    let mut u = LString::with_capacity(64);
    let p = u.as_obj().addr();
    for c in "abc".chars() {
        u = u.push(c);
    }
    assert_eq!(u.as_str(), "abc");
    assert_eq!(
        u.as_obj().addr(),
        p,
        "pushes within capacity reuse the exclusive string"
    );
    assert_eq!(LString::new("").append("").as_str(), "");
}

/// spec 003 FR5: scalar arrays: contents, pushes past capacity, copy-on-shared updates.
#[test]
fn scalar_arrays() {
    use lean_obj::{LByteArray, LFloatArray};
    let a = LByteArray::from_slice(&[1, 2, 3]);
    let b = a.clone().push(4).push(5);
    assert_eq!(a.as_slice(), &[1, 2, 3]);
    assert_eq!(b.as_slice(), &[1, 2, 3, 4, 5]);
    let mut c = b.clone();
    c.make_mut()[0] = 9;
    assert_eq!(c.as_slice(), &[9, 2, 3, 4, 5]);
    assert_eq!(b.as_slice(), &[1, 2, 3, 4, 5]);
    // (one that's read back from storage, whatever its numbers are: spec 017 DEC-9)
    let stored = LByteArray::from_obj(Obj::new_sarray_from(1, &[1, 2, 3]));
    assert_eq!(stored.as_slice(), a.as_slice());
    let bytes = [1.5f64, -2.0].map(f64::to_le_bytes).concat();
    let stored = LFloatArray::from_obj(Obj::new_sarray_from(8, &bytes));
    assert_eq!(stored.as_slice(), [1.5, -2.0]);
    assert!(LFloatArray::from_obj(Obj::new_sarray_from(8, &[])).is_empty());
    let f = LFloatArray::new().push(1.5).push(-2.0);
    assert_eq!(f.as_slice(), &[1.5, -2.0]);
    assert_eq!(f.len(), 2);
}

/// spec 003 FR5: big numbers by their limbs, small ones boxed, agreeing with the runtime's
/// arithmetic.
#[test]
fn nat_limbs_round_trip() {
    use lean_obj::Nat;
    assert_eq!(Nat::from_limbs(&[5, 0, 0]).as_obj().unbox(), Some(5));
    assert!(Nat::from_limbs(&[]).is_zero());
    assert_eq!(Nat::small(7).limbs(), None);
    let two64 = Nat::from_limbs(&[0, 1]);
    assert_eq!(two64, Nat::from_u64(u64::MAX).add(&Nat::small(1)));
    assert_eq!(two64.limbs(), Some(&[0u64, 1][..]));
    let big = Nat::from_u64(u64::MAX).mul(&Nat::from_u64(u64::MAX));
    let again = Nat::from_limbs(big.limbs().unwrap());
    assert_eq!(again, big);
    assert_eq!(again.to_string(), "340282366920938463426481119284349108225");
    assert_eq!(
        Nat::from_limbs(&[u64::MAX]).to_string(),
        "18446744073709551615"
    );
}

/// spec 010 FR2: what a number is in bits, in decimal and in hexadecimal, small, just past a boxed one's
/// largest and of several limbs; and modulo `2^64`.
#[test]
fn nat_bits_and_digits() {
    use lean_obj::Nat;
    let many = Nat::from_limbs(&[5, 1, 0, 1 << 8]);
    let digits = "1606938044258990275541962092341162602522221440526866544852997";
    let hex = "100000000000000000000000000000000010000000000000005";
    for (n, bits, ones, low, decimal, hexadecimal) in [
        (Nat::small(0), 0, 0, 0, "0", "0"),
        (Nat::small(10), 4, 2, 10, "10", "a"),
        (
            Nat::from_u64(1 << 63),
            64,
            1,
            1 << 63,
            "9223372036854775808",
            "8000000000000000",
        ),
        (
            Nat::from_limbs(&[0, 1]),
            65,
            1,
            0,
            "18446744073709551616",
            "10000000000000000",
        ),
        (many, 201, 4, 5, digits, hex),
    ] {
        assert_eq!((n.bits(), n.count_ones(), n.low_u64()), (bits, ones, low));
        assert_eq!(n.log2(), Nat::from_u64(bits.saturating_sub(1)));
        assert_eq!(
            (n.to_string(), format!("{n:x}")),
            (decimal.into(), hexadecimal.into())
        );
        assert_eq!(Nat::from_decimal(decimal.as_bytes()), Some(n));
    }
    for other in ["", "-1", "1_0", "1 "] {
        assert_eq!(Nat::from_decimal(other.as_bytes()), None, "{other}");
    }
}

/// spec 003 FR4: fixed-arity applications consume exactly their arguments and keep the closure.
#[test]
fn fixed_arity_applications() {
    use lean_obj::closure::Closure;
    let cat = Closure::from_fn(2, |args: Vec<Obj>| {
        let a = LString::cast_ref(&args[0]).as_str().to_string();
        let b = LString::cast_ref(&args[1]).as_str().to_string();
        LString::new(&(a + &b)).into_obj()
    });
    let x = LString::new("x");
    let r = cat.apply2(x.clone().into_obj(), LString::new("y").into_obj());
    assert_eq!(LString::cast_ref(&r).as_str(), "xy");
    assert!(
        x.as_obj().is_exclusive(),
        "the argument's reference was consumed, the caller's kept"
    );
    let partial = cat.apply1(LString::new("p").into_obj());
    let partial = lean_obj::closure::Closure::from_obj(partial);
    let r = partial.apply1(LString::new("q").into_obj());
    assert_eq!(LString::cast_ref(&r).as_str(), "pq");
    let r = cat.apply2(LString::new("a").into_obj(), LString::new("b").into_obj());
    assert_eq!(LString::cast_ref(&r).as_str(), "ab");
}

/// spec 003 FR5: Lean's string growth: a shared string is copied with capacity
/// `(size + extra) * 2`, an exclusive one without room grows to `capacity + size + extra`, and
/// an ASCII byte is set in place when exclusive.
#[test]
fn strings_follow_leans_growth_rules() {
    let s = LString::new("ab");
    let shared = s.clone();
    let t = s.append("cd");
    assert_eq!(t.as_str(), "abcd");
    assert_eq!(shared.as_str(), "ab");
    let u = LString::new("xyz").reserve(10);
    assert!(u.as_obj().is_exclusive());
    let p = u.as_obj().addr();
    let u = u.append("0123456789");
    assert_eq!(u.as_obj().addr(), p, "the reserved room is used in place");
    assert_eq!(u.as_str(), "xyz0123456789");
    let v = u.set_ascii_byte(0, b'X');
    assert_eq!(v.as_str(), "Xyz0123456789");
    assert_eq!(v.as_obj().addr(), p);
    let w = v.clone().set_ascii_byte(1, b'Y');
    assert_eq!(w.as_str(), "XYz0123456789");
    assert_eq!(v.as_str(), "Xyz0123456789");
    assert!(!w.is_marked_linear());
    let x = LString::new("é").push('ü').push('!');
    assert_eq!((x.as_str(), x.utf8_len()), ("éü!", 3));
}

/// spec 003 FR5: `Int::to_i64` read off a big integer's limbs: the values past Lean's 32-bit
/// small range up to `i64`'s ends, and `None` one past them and beyond.
#[test]
fn int_to_i64_reads_big_integers_to_the_ends_of_i64() {
    use lean_obj::{Int, Nat};
    let pow = |e: u32| Int::of_nat(&Nat::small(1)).mul(&Int::of_nat(&Nat::from_u64(1u64 << e)));
    assert_eq!(pow(31).to_i64(), Some(1 << 31));
    assert_eq!(pow(31).neg().to_i64(), Some(-(1 << 31)));
    assert_eq!(Int::from_i64(i64::MAX).to_i64(), Some(i64::MAX));
    assert_eq!(Int::from_i64(i64::MIN).to_i64(), Some(i64::MIN));
    let one = Int::from_i64(1);
    assert_eq!(Int::from_i64(i64::MAX).add(&one).to_i64(), None);
    assert_eq!(Int::from_i64(i64::MIN).sub(&one).to_i64(), None);
    let two64 = Int::of_nat(&Nat::from_u64(u64::MAX)).add(&one);
    assert_eq!(two64.to_i64(), None);
    assert_eq!(two64.neg().to_i64(), None);
    assert_eq!(two64.sub(&two64.sub(&one)).to_i64(), Some(1));
}

/// spec 003 FR5: big integers by sign and magnitude, small ones boxed, zero unsigned,
/// agreeing with the runtime's arithmetic.
#[test]
fn int_parts_round_trip() {
    use lean_obj::{Int, Nat};
    assert_eq!(Int::from_parts(true, &[5]).to_i64(), Some(-5));
    assert_eq!(Int::from_parts(true, &[0, 0]).to_i64(), Some(0));
    assert_eq!(Int::from_parts(true, &[0]).parts(), None);
    assert_eq!(Int::from_i64(-7).parts(), None);
    let big = Int::of_nat(&Nat::from_u64(u64::MAX).mul(&Nat::from_u64(3))).neg();
    let (neg, mag) = big.parts().unwrap();
    assert!(neg);
    let again = Int::from_parts(neg, mag);
    assert_eq!(again, big);
    assert_eq!(again.to_string(), "-55340232221128654845");
    assert_eq!(Int::from_parts(false, &[1 << 40]).to_i64(), Some(1 << 40));
    assert_eq!(
        Int::from_parts(false, &[1 << 40]).parts(),
        Some((false, &[1u64 << 40][..]))
    );
}

/// spec 003 FR5: a task's value is read through a checked handle: `Task.pure` gives a finished
/// task whose value `get` borrows; a non-task object panics instead of being read as one.
#[test]
fn tasks_pure_and_get() {
    use lean_obj::LTask;
    let t = LTask::pure(LString::new("done"));
    assert_eq!(t.get().as_str(), "done");
    // Finished: `try_get` has its value too, without waiting (slean-env reads a checked
    // environment's extension states only this way when recording a write: lean4#13705).
    assert_eq!(t.try_get().map(|s| s.as_str()), Some("done"));
    let shared = t.clone();
    assert_eq!(shared.get().as_str(), "done");
}

#[test]
#[should_panic(expected = "not a task")]
fn a_non_task_is_not_read_as_a_task() {
    use lean_obj::LTask;
    let t = LTask::<LString>::from_obj(LString::new("x").into_obj());
    let _ = t.get();
}

/// spec 003 FR5: String.markLinear sets the linear bit in place when exclusive, on a copy when
/// shared (the other holder's string stays unmarked), and copies keep it.
#[test]
fn strings_marked_linear() {
    let s = LString::new("abc");
    let shared = s.clone();
    let m = s.mark_linear();
    assert!(m.is_marked_linear());
    assert!(!shared.is_marked_linear());
    let grown = m.append("def");
    assert!(grown.is_marked_linear(), "growth keeps the mark");
    assert_eq!(grown.as_str(), "abcdef");
}

/// spec 010 FR119: a string that grows to 3 MB, whose block moves with what's in it once it's a large one, has all of its bytes and characters, and stays
/// what it is: marked as linear, or as no text. One that somebody else has too is copied, and stays as it was for him.
#[test]
fn a_long_string_grows_as_a_short_one() {
    let grown = |mut s: LString, part: &str| {
        for _ in 0..200_000 {
            s = s.append(part);
        }
        s
    };
    let part = "schön is five letters";
    let s = grown(LString::new("").mark_linear(), part);
    assert!(s.is_marked_linear());
    assert_eq!(s.as_str(), part.repeat(200_000));
    assert_eq!(s.utf8_len(), 21 * 200_000);

    let s = grown(LString::from_bytes(b"\xff"), part);
    assert!(!s.is_text());
    assert_eq!(s.as_bytes()[0], 0xff);
    assert_eq!(&s.as_bytes()[1..], part.repeat(200_000).as_bytes());

    let shared = s.clone();
    let more = s.append(&part.repeat(200_000));
    assert_eq!(shared.as_bytes().len(), 1 + 22 * 200_000);
    assert_eq!(more.as_bytes().len(), 1 + 2 * 22 * 200_000);
    assert_eq!(&more.as_bytes()[1..], part.repeat(400_000).as_bytes());
}

/// spec 003 FR5: pushes onto shared copies of a scalar array grow its capacity from its size, as
/// the runtime's `lean_byte_array_push` does: 200 pushes, each onto a copy whose original stays
/// alive, used to double the capacity every time (out of memory by the 60th).
#[test]
fn scalar_array_shared_pushes_grow_from_the_size() {
    use lean_obj::LByteArray;
    let mut kept = Vec::new();
    let mut a = LByteArray::from_slice(&[0, 1]);
    for i in 0..200u8 {
        kept.push(a.clone());
        a = a.push(i);
    }
    assert_eq!(a.len(), 202);
    assert_eq!(a.as_slice()[201], 199);
    assert_eq!(kept[100].len(), 102);
}

static mut FORCED_SLOT: *mut lean_obj::ffi::lean_object = std::ptr::null_mut();

fn forced_slot() -> &'static *mut lean_obj::ffi::lean_object {
    // SAFETY: the test's own 'static slot, written only by `force_slot`, before this read.
    unsafe { &*core::ptr::addr_of!(FORCED_SLOT) }
}

fn force_slot() {
    // SAFETY: the test's own slot; a boxed scalar (5) is a valid persistent object.
    unsafe { FORCED_SLOT = lean_obj::ffi::into_raw(lean_obj::Nat::small(5)) }
}

/// spec 002 FR5: a global defined in Rust that Rust code reads before its module's initializer
/// stored it (Parser.Basic's `epsilonInfo`, read by the ported `mkAtomicInfo` that a compiled
/// closed term calls during the compiled initializer) is computed by its registered forcer
/// instead of panicking.
#[test]
fn a_rust_global_read_before_its_store_is_forced() {
    use lean_obj::ffi::{Global, register_global_forcer};
    static G: Global<lean_obj::Nat> = Global::new(forced_slot);
    register_global_forcer(core::ptr::addr_of!(FORCED_SLOT), force_slot);
    assert_eq!(*G.get(), lean_obj::Nat::small(5));
}

/// The 18 arguments of [`a_pap_of_more_than_16_parameters_takes_an_args_array`]'s closure, as
/// compiled Lean's `___boxed` form takes them above 16: one array of owned boxed objects.
unsafe extern "C" fn sum18(
    args: *mut *mut lean_obj::ffi::lean_object,
) -> *mut lean_obj::ffi::lean_object {
    // SAFETY: the closure's apply passes its 18 boxed scalars as an array.
    let s: usize = (0..18).map(|i| unsafe { *args.add(i) } as usize >> 1).sum();
    ((s << 1) | 1) as *mut lean_obj::ffi::lean_object
}

/// spec 016: an `import!` `pap` of more than 16 parameters (grind's 18-parameter MonadMkVar
/// lambdas) is a closure whose function takes its arguments as one array, as compiled Lean's
/// `___boxed` form for such a function does; it used to panic at its construction.
#[test]
fn a_pap_of_more_than_16_parameters_takes_an_args_array() {
    // SAFETY: `sum18` takes all 18 arguments, boxed scalars, as one array.
    let c = unsafe {
        lean_obj::closure::Closure::pap(sum18 as *const core::ffi::c_void, 18, vec![Obj::boxed(1)])
    };
    let r = c.apply((2..=18).map(Obj::boxed).collect());
    assert_eq!(r.unbox(), Some((1..=18).sum()));
}

/// `a * 100 + b * 10 + c` over three boxed scalars, owned: the function of
/// [`a_pap_over_an_array_fixes_its_arguments_in_order`]'s closures.
unsafe extern "C" fn digits3(
    a: *mut lean_obj::ffi::lean_object,
    b: *mut lean_obj::ffi::lean_object,
    c: *mut lean_obj::ffi::lean_object,
) -> *mut lean_obj::ffi::lean_object {
    let v = |o: *mut lean_obj::ffi::lean_object| o as usize >> 1;
    (((v(a) * 100 + v(b) * 10 + v(c)) << 1) | 1) as *mut lean_obj::ffi::lean_object
}

/// spec 016: a `pap` over an array of fixed arguments (what `import!`'s `pap` items pass,
/// with no heap buffer in between) or a vector of them is the closure compiled code builds: its
/// fixed arguments first, in order, then the ones it is applied to.
#[test]
fn a_pap_over_an_array_fixes_its_arguments_in_order() {
    let f = digits3 as *const core::ffi::c_void;
    // SAFETY: `digits3` takes its 3 arguments, boxed scalars, owned.
    let (two, one, vec) = unsafe {
        (
            lean_obj::closure::Closure::pap(f, 3, [Obj::boxed(1), Obj::boxed(2)]),
            lean_obj::closure::Closure::pap(f, 3, [Obj::boxed(4)]),
            lean_obj::closure::Closure::pap(f, 3, vec![Obj::boxed(7), Obj::boxed(8)]),
        )
    };
    assert_eq!(two.apply(vec![Obj::boxed(3)]).unbox(), Some(123));
    assert_eq!(
        one.apply(vec![Obj::boxed(5), Obj::boxed(6)]).unbox(),
        Some(456)
    );
    assert_eq!(vec.apply(vec![Obj::boxed(9)]).unbox(), Some(789));
}

/// An external value whose drop panics (a finalizer that unwinds).
struct Unwinds;
impl Drop for Unwinds {
    fn drop(&mut self) {
        panic!("a finalizer unwinds");
    }
}
impl lean_obj::external::ExternalValue for Unwinds {}

/// spec 003 FR5: replacing an array element or a constructor field stores the new value before
/// releasing the old one: when that release unwinds (the old value's finalizer panics), the slot
/// holds the new value, which the object releases once, never the released one again.
#[test]
fn a_replaced_element_whose_release_unwinds_leaves_the_new_one() {
    let class = lean_obj::external::ExternalClass::<Unwinds>::of();
    let mut a = LArray::from_vec(vec![class.wrap(Unwinds), Obj::boxed(2)]);
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        a.make_mut().set(0, Obj::boxed(1));
    }));
    assert!(r.is_err(), "the release unwound");
    assert_eq!(
        a.get(0).unwrap().unbox(),
        Some(1),
        "the array holds the new element"
    );
    drop(a);
    let mut c = Obj::new_ctor(0, [class.wrap(Unwinds), Obj::boxed(2)], 0).finish();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        c.make_mut().unwrap().set(0, Obj::boxed(1));
    }));
    assert!(r.is_err(), "the release unwound");
    assert_eq!(
        c.ctor().unwrap().field(0).unbox(),
        Some(1),
        "the constructor holds the new field"
    );
}

/// spec 010 FR2: a number below 0, an `Int` that unsafe code cast to `Nat`, has no `u64`, though its low word is that of a
/// small number, and it is told apart from the number of the same digits.
#[test]
fn a_number_below_zero_is_no_u64() {
    use lean_obj::{Int, Nat, Value};
    let below = |digits: &[u64]| Nat::from_obj(Int::from_parts(true, digits).into_obj());
    let word = below(&[u64::MAX]);
    assert_eq!((word.low_u64(), word.to_u64()), (1, None));
    assert!(word.cut() == usize::MAX);
    assert!(word.is_below_zero() && word != Nat::from_u64(u64::MAX));
    let long = below(&[0, 64]);
    let digits = Nat::from_limbs(&[0, 64]);
    assert_eq!((long.to_u64(), digits.to_u64()), (None, None));
    assert!(long.is_below_zero() && !digits.is_below_zero() && !Nat::small(3).is_below_zero());
    assert!(long < digits && digits > long && long != digits && long == below(&[0, 64]));
    assert!(below(&[0, 65]) < long && long < word);
    for n in [0, 1, 1 << 63, u64::MAX] {
        assert_eq!(Nat::from_u64(n).to_u64(), Some(n));
    }
}

/// spec 014 FR78: a scalar and an object are two numbers to Lean, whatever their digits say, and so are two objects of which one has zeros above its digits (`lean_nat_eq`): two are
/// one exactly where form and limbs are the same.
#[test]
fn a_number_in_another_form_is_another_number() {
    use lean_obj::Nat;
    use slean_base::number::NatForm;
    let objects = [
        &[][..],
        &[0],
        &[5],
        &[5, 0],
        &[5, 0, 0],
        &[1 << 63],
        &[1 << 63, 0],
        &[0, 1],
        &[0, 1, 0],
    ];
    let all = || {
        let scalars = [0, 5].map(Nat::from_u64).into_iter();
        let signs = [false, true].into_iter();
        let objects = signs.flat_map(|below| {
            objects
                .iter()
                .map(move |limbs| Nat::object_with(below, limbs))
        });
        scalars.chain(objects).collect::<Vec<Nat>>()
    };
    // (each of them is made twice: an object is equal to itself whatever it is)
    let (here, there) = (all(), all());
    for (i, a) in here.iter().enumerate() {
        for (j, b) in there.iter().enumerate() {
            // (a number without a limb has no sign)
            let same = i == j || [i, j].iter().all(|k| [2, 11].contains(k));
            assert_eq!(a == b, same, "{i} and {j}");
        }
    }
    let leans: Vec<usize> = (0..here.len())
        .filter(|i| here[*i].form() == NatForm::Leans)
        .collect();
    assert_eq!(leans, [0, 1, 7, 9]);
    for n in [0, 5, (1 << 63) - 1, 1 << 63, u64::MAX] {
        assert_eq!(Nat::from_u64(n).form(), NatForm::Leans);
    }
    assert_eq!(Nat::from_limbs(&[0, 1]).form(), NatForm::Leans);
}

/// spec 016: `Nat.add` promotes past the small range exactly as `lean_nat_add` does (2^63 − 1 + 1 and 2^64 − 1 + 1).
#[test]
fn a_sum_past_the_small_range_is_a_big_number() {
    let one = Nat::from_u64(1);
    let small = Nat::from_u64((1 << 63) - 1).add(&one);
    assert_eq!(small.to_u64(), Some(1 << 63));
    let past = Nat::from_u64(u64::MAX).add(&one);
    assert_eq!(past.to_u64(), None);
    assert_eq!(
        past.add(&Nat::from_u64(0)).to_string(),
        "18446744073709551616"
    );
    assert_eq!(Nat::from_u64(2).add(&Nat::from_u64(3)).to_u64(), Some(5));
}

/// spec 016: `Nat.mul`, `Nat.shiftRight`, `Nat.div`, `Nat.mod` and `Int.ofNat` past the small range and by zero: a quotient by
/// zero is zero, a remainder the dividend.
#[test]
fn products_shifts_and_quotients_past_the_small_range() {
    let n = Nat::from_u64;
    let big = n(1 << 32).mul(&n(1 << 32));
    assert_eq!(big.to_string(), "18446744073709551616");
    assert_eq!(big.shiftr(&n(32)).to_u64(), Some(1 << 32));
    assert_eq!(big.shiftr(&n(200)).to_u64(), Some(0));
    assert_eq!(n(5).to_int().to_i64(), Some(5));
    assert_eq!(big.to_int().to_i64(), None);
    for (a, b, quotient, rest) in [
        (n(7), n(0), 0, 7),
        (n(17), n(5), 3, 2),
        (big.clone(), n(1 << 32), 1 << 32, 0),
        (big.clone(), n(3), 6_148_914_691_236_517_205, 1),
        (n(5), big.clone(), 0, 5),
        (big.clone(), big.clone(), 1, 0),
    ] {
        assert_eq!(a.div(&b).to_u64(), Some(quotient), "{a} / {b}");
        assert_eq!(a.modulo(&b).to_u64(), Some(rest), "{a} % {b}");
    }
    assert_eq!(big.div(&n(0)).to_u64(), Some(0));
    assert_eq!(big.modulo(&n(0)).to_string(), "18446744073709551616");
}

/// spec 017 FR59: only an array made to be filled later, and not filled yet, may wait for its elements: no empty one that somebody made
/// without room, nor one that has elements.
#[test]
fn only_an_array_that_is_to_be_filled_may_wait() {
    let waits = LArray::<Obj>::to_fill(2);
    assert!(waits.may_wait() && !waits.filled() && waits.is_empty());
    for other in [
        LArray::<Obj>::new(),
        LArray::<Obj>::with_capacity(0),
        LArray::from_vec(Vec::<Obj>::new()),
        LArray::<Obj>::to_fill(0),
        LArray::from_vec(vec![Obj::boxed(1)]),
    ] {
        assert!(!other.may_wait());
    }
    waits.fill(&[7, 8].map(|n| lean_obj::Persistent::of(&Obj::boxed(n)).unwrap()));
    assert!(waits.filled() && !waits.may_wait() && waits.len() == 2);
}
