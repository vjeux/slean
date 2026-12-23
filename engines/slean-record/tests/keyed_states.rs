//! The typed recording of the safe API's extension writes (`slean_record::keyed`), on slean-rt
//! alone.
#![cfg(feature = "keyed")]

use lean_obj::{LArray, LString, Obj, Value};
use slean_record::{Read, keyed, recording};

// Init is not linked: the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
pub extern "C" fn lean_io_eprintln(
    _s: *mut slean_rt::lean::lean_object,
) -> *mut slean_rt::lean::lean_object {
    slean_rt::lean::lean_box(0)
}

/// The test environments are arrays of extension states.
fn state_at(env: &Obj, idx: usize) -> Option<Obj> {
    LArray::<Obj>::cast_ref(env).get(idx).cloned()
}

fn env_of(states: Vec<Obj>) -> Obj {
    LArray::from_vec(states).into_obj()
}

/// spec 031 FR90: a command whose typed state writes leave the state structurally as it was (a
/// scope pushed and popped) is a net no-op: its write is dropped. A changed state counts like an
/// added entry, by content: the same change gives the same digest.
#[test]
fn typed_state_writes_version_by_content() {
    keyed::set_state_fn(state_at);
    let leaf = LString::new("leaf").into_obj();
    let state = |n: usize| Obj::new_ctor(0, [leaf.clone(), Obj::boxed(n)], 0).finish();
    let before = state(1);
    // A rebuilt but structurally equal state (same children): no difference.
    let ((), mut rec) = recording(|| {
        keyed::write_state(40, 0, before.clone());
        keyed::write_state(40, 0, before.clone());
    });
    assert_eq!(rec.writes, vec![Read::Ext { ext: 40 }]);
    let same = env_of(vec![state(1)]);
    assert_eq!(keyed::drop_noop_states(&mut rec, 1, &same), 1);
    assert!(rec.writes.is_empty());
    // A changed state: the write stays, versioned by the difference.
    let digest = |after: usize| {
        let ((), mut rec) = recording(|| keyed::write_state(41, 0, before.clone()));
        let env = env_of(vec![state(after)]);
        assert_eq!(keyed::drop_noop_states(&mut rec, 1, &env), 0);
        assert_eq!(rec.writes, vec![Read::Ext { ext: 41 }]);
        assert!(!rec.opaque.contains(&41));
        rec.entries
            .iter()
            .find(|e| e.0 == 41)
            .map(|e| e.1)
            .expect("a content version")
    };
    assert_eq!(digest(2), digest(2));
    assert_ne!(digest(2), digest(3));
}

/// spec 031 FR90: an entry written through the typed API versions its extension by the entry's
/// structure, the same for equal entries.
#[test]
fn typed_entry_writes_version_by_content() {
    let entry = |s: &str| Obj::new_ctor(0, [LString::new(s).into_obj(), Obj::boxed(3)], 0).finish();
    let fp = |s: &str| {
        let ((), rec) = recording(|| keyed::write_entry(42, &entry(s)));
        assert_eq!(rec.writes, vec![Read::Ext { ext: 42 }]);
        rec.entries[0]
    };
    assert_eq!(fp("a"), fp("a"));
    assert_ne!(fp("a"), fp("b"));
}

/// A closure's code for the tests (never called).
extern "C" fn test_handler(
    a: *mut slean_rt::lean::lean_object,
    _b: *mut slean_rt::lean::lean_object,
) -> *mut slean_rt::lean::lean_object {
    a
}

/// spec 031 FR89: a state holding closures (an attribute's handler table) compares by each
/// closure's function and captured arguments: a command that rebuilds an equal table is a net
/// no-op (its write dropped, not an opaque write with a fresh version), and a changed capture
/// versions the state by content.
#[test]
fn typed_states_with_closures_compare_by_contents() {
    keyed::set_state_fn(state_at);
    let handler = |captured: &str| {
        // SAFETY: `test_handler` takes two objects and returns one; the closure captures one of
        // its two arguments.
        unsafe {
            lean_obj::closure::Closure::pap(
                test_handler as *const std::ffi::c_void,
                2,
                vec![LString::new(captured).into_obj()],
            )
        }
        .into_obj()
    };
    let table = |captured: &str| Obj::new_ctor(0, [handler(captured), Obj::boxed(7)], 0).finish();
    let before = table("macro");
    let ((), mut rec) = recording(|| keyed::write_state(43, 0, before.clone()));
    assert_eq!(
        keyed::drop_noop_states(&mut rec, 1, &env_of(vec![table("macro")])),
        1
    );
    assert!(rec.writes.is_empty());
    let ((), mut rec) = recording(|| keyed::write_state(44, 0, before.clone()));
    assert_eq!(
        keyed::drop_noop_states(&mut rec, 1, &env_of(vec![table("other")])),
        0
    );
    assert_eq!(rec.writes, vec![Read::Ext { ext: 44 }]);
    assert!(rec.entries.iter().any(|e| e.0 == 44));
}

/// spec 031 FR90: an entry holding a closure (a `macro_rules` or `syntax` declaration's attribute
/// entry) versions the extension by the closure's function and captured arguments, not as an
/// opaque write of the whole extension.
#[test]
fn typed_entries_with_closures_version_by_contents() {
    let handler = |captured: &str| {
        // SAFETY: `test_handler` takes two objects and returns one; the closure captures one of
        // its two arguments.
        unsafe {
            lean_obj::closure::Closure::pap(
                test_handler as *const std::ffi::c_void,
                2,
                vec![LString::new(captured).into_obj()],
            )
        }
        .into_obj()
    };
    let entry = |s: &str| Obj::new_ctor(0, [handler(s), Obj::boxed(3)], 0).finish();
    let fp = |s: &str| {
        let ((), rec) = recording(|| keyed::write_entry(45, &entry(s)));
        assert_eq!(rec.writes, vec![Read::Ext { ext: 45 }]);
        assert!(rec.opaque.is_empty(), "an opaque write: {:?}", rec.opaque);
        rec.entries[0]
    };
    assert_eq!(fp("a"), fp("a"));
    assert_ne!(fp("a"), fp("b"));
}

/// A thunk's code for the tests: the table `[1, 2, 3]` (the before-state's table with one entry
/// more).
extern "C" fn table3(_unit: *mut slean_rt::lean::lean_object) -> *mut slean_rt::lean::lean_object {
    lean_obj::ffi::into_raw(table(&[1, 2, 3]))
}

/// A thunk's code for the tests: the table `[1, 2]`, equal to the before-state's.
extern "C" fn table2(_unit: *mut slean_rt::lean::lean_object) -> *mut slean_rt::lean::lean_object {
    lean_obj::ffi::into_raw(table(&[1, 2]))
}

fn table(xs: &[usize]) -> Obj {
    LArray::from_vec(xs.iter().map(|&x| Obj::boxed(x)).collect()).into_obj()
}

/// An unevaluated thunk running `code`.
fn lazy(
    code: extern "C" fn(*mut slean_rt::lean::lean_object) -> *mut slean_rt::lean::lean_object,
) -> Obj {
    // SAFETY: `code` takes the unit argument and returns an owned object; the closure (arity 1,
    // nothing captured) is owned by the new thunk.
    unsafe {
        let c = lean_obj::closure::Closure::pap(code as *const std::ffi::c_void, 1, vec![]);
        lean_obj::ffi::from_raw::<Obj>(slean_rt::lean::lean_mk_thunk(lean_obj::ffi::into_raw(
            c.into_obj(),
        )))
    }
}

/// spec 031 FR90: a state built lazily (Batteries' NameMapExtension: a `Thunk (NameMap α)` that
/// each entry changes with `Thunk.map`) versions by its value: the after-state's thunk is
/// computed and compared with the before-state's by content, a rebuilt equal value being a net
/// no-op and a new entry a content diff, not an opaque write.
#[test]
fn typed_thunk_states_version_by_value() {
    keyed::set_state_fn(state_at);
    // SAFETY: `lean_thunk_pure` takes the value it holds.
    let before = unsafe {
        lean_obj::ffi::from_raw::<Obj>(slean_rt::lean::lean_thunk_pure(lean_obj::ffi::into_raw(
            table(&[1, 2]),
        )))
    };
    let ((), mut rec) = recording(|| keyed::write_state(46, 0, before.clone()));
    assert_eq!(
        keyed::drop_noop_states(&mut rec, 1, &env_of(vec![lazy(table2)])),
        1
    );
    assert!(rec.writes.is_empty());
    let ((), mut rec) = recording(|| keyed::write_state(47, 0, before.clone()));
    assert_eq!(
        keyed::drop_noop_states(&mut rec, 1, &env_of(vec![lazy(table3)])),
        0
    );
    assert_eq!(rec.writes, vec![Read::Ext { ext: 47 }]);
    assert!(
        rec.entries.iter().any(|e| e.0 == 47),
        "not versioned by content"
    );
}

/// spec 031 FR94: outside a recording, keyed reads and writes compute no extension fingerprint
/// (each is a blake3 hash of the extension's name).
#[test]
fn lazy_keys_compute_nothing_outside_a_recording() {
    // `Name.anonymous`, built without compiled Lean.
    let key = <lean_types::init::prelude::Name as Value>::from_obj(Obj::boxed(0));
    // No frame on this thread: the read computes nothing.
    keyed::read_lazy(|| panic!("a fingerprint computed outside a frame"), &key);
    // Recording off on this thread (other tests may turn the process's recording on).
    slean_record::unrecorded(|| {
        keyed::write_lazy(
            || panic!("a fingerprint computed with recording off"),
            &key,
            key.as_obj(),
        )
    });
}

/// spec 031 FR94: an extension's recording key is its name's fingerprint, memoized: the same name
/// again, or an equal name in another object, gets the same key, and another name with the same
/// hash its own.
#[test]
fn extension_keys_are_their_names_fingerprints_memoized() {
    use lean_types::init::prelude::Name;
    let mk = |pre: Obj, s: &str, h: u64| {
        Name::from_obj(
            Obj::new_ctor(1, [pre, LString::new(s).into_obj()], 8)
                .u64(0, h)
                .finish(),
        )
    };
    let lean = || mk(Obj::boxed(0), "Lean", 1).into_obj();
    let a = mk(lean(), "declRangeExt", 2);
    let a_again = mk(lean(), "declRangeExt", 2);
    let b = mk(lean(), "docStringExt", 3);
    let same_hash = mk(lean(), "other", 2);
    assert_eq!(keyed::ext_fp(&a), keyed::name_fp(&a));
    assert_eq!(keyed::ext_fp(&a), keyed::ext_fp(&a));
    assert_eq!(keyed::ext_fp(&a_again), keyed::ext_fp(&a));
    assert_eq!(keyed::ext_fp(&b), keyed::name_fp(&b));
    assert_ne!(keyed::ext_fp(&a), keyed::ext_fp(&b));
    assert_eq!(keyed::ext_fp(&same_hash), keyed::name_fp(&same_hash));
    assert_ne!(keyed::ext_fp(&same_hash), keyed::ext_fp(&a));
}

/// spec 031 FR90: the safe API versions an entry exactly as the raw path does (`entry_fp`, behind
/// the patched Lean's entry writes): one in-memory digest for both, whatever the entry holds
/// (shared children, scalars, arrays, strings).
#[test]
fn safe_and_raw_entry_versions_agree() {
    let leaf = LString::new("leaf").into_obj();
    let inner = Obj::new_ctor(1, [leaf.clone(), Obj::boxed(3)], 8)
        .u64(0, 7)
        .finish();
    let entry = Obj::new_ctor(
        0,
        [
            inner.clone(),
            inner,
            LArray::from_vec(vec![leaf, Obj::boxed(9)]).into_obj(),
        ],
        0,
    )
    .finish();
    let ((), rec) = recording(|| keyed::write_entry(41, &entry));
    let safe = rec
        .entries
        .iter()
        .find(|(e, _)| *e == 41)
        .map(|(_, fp)| *fp);
    // SAFETY: `entry` is a live Lean object, kept alive by its handle for the call.
    let raw = unsafe { slean_record::entry_fp(lean_obj::ffi::as_raw(&entry) as *const u8) };
    assert!(raw.is_some());
    assert_eq!(safe, raw);
}

/// spec 014 FR78: names whose last numbers differ past 64 bits alone have fingerprints of their own, by which a
/// recording keeps what a declaration read: they are constants of their own.
#[test]
fn names_with_long_numbers_have_fingerprints_of_their_own() {
    use lean_obj::Nat;
    use lean_types::init::prelude::Name;
    let mk = |last: Obj, tag: u8, h: u64| {
        let f = Obj::new_ctor(1, [Obj::boxed(0), LString::new("F").into_obj()], 8);
        let f = f.u64(0, 7).finish();
        Name::from_obj(Obj::new_ctor(tag, [f, last], 8).u64(0, h).finish())
    };
    let limbs: [&[u64]; 6] = [&[0], &[1], &[0, 1], &[0, 2], &[1, 1], &[0, 0, 1]];
    // (one hash for all: the memo tells them apart by their parts)
    let mut names: Vec<Name> = limbs
        .iter()
        .map(|l| mk(Nat::from_limbs(l).into_obj(), 2, 5))
        .collect();
    names.push(mk(LString::new("18446744073709551616").into_obj(), 1, 5));
    let fps: std::collections::HashSet<_> = names.iter().map(keyed::name_fp).collect();
    assert_eq!(fps.len(), names.len());
    assert!(names.iter().all(|n| fps.contains(&keyed::name_fp(n))));
}
