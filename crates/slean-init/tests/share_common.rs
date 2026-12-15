//! `Init.ShareCommon`'s ports (slean-init's system lane) on slean-rt alone: the state factory
//! `StateFactory.mkImpl` builds from a builder, and `withShareCommon`.

use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value as _};
use slean_init::system::init::share_common;
use std::cell::RefCell;
use std::rc::Rc;

// Init is not linked: the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
pub extern "C" fn lean_io_eprintln(
    _s: *mut slean_rt::lean::lean_object,
) -> *mut slean_rt::lean::lean_object {
    slean_rt::lean::lean_box(0)
}

fn init() {
    static INIT: std::sync::Once = std::sync::Once::new();
    // SAFETY: initializes slean-rt once for the test process, before any test uses it.
    INIT.call_once(|| unsafe { slean_rt::lean::lean_initialize_runtime_module() });
}

fn ctor(tag: u8, fields: Vec<Obj>) -> Obj {
    match fields.len() {
        1 => Obj::new_ctor(tag, [fields[0].clone()], 0).finish(),
        2 => Obj::new_ctor(tag, [fields[0].clone(), fields[1].clone()], 0).finish(),
        n => panic!("{n} fields"),
    }
}

fn field(o: &Obj, i: usize) -> Obj {
    o.ctor().expect("a constructor").field(i).clone()
}

fn as_bool(o: Obj) -> bool {
    o.unbox() == Some(1)
}

/// A builder operation that records its arguments and returns a tagged result.
fn recorder(name: &'static str, arity: usize, log: &Rc<RefCell<Vec<(String, Vec<Obj>)>>>) -> Obj {
    let log = log.clone();
    Closure::from_fn_local(arity, move |args| {
        log.borrow_mut().push((name.to_string(), args));
        ctor(0, vec![lean_obj::LString::new(name).into_obj()])
    })
    .into_obj()
}

/// spec 002 FR29: `ShareCommon.StateFactory.mkImpl` as Init/ShareCommon.lean defines it: the
/// factory's map is keyed by pointer (`Object.ptrEq`, `Object.ptrHash`), its set by structure
/// (`Object.eq`, `Object.hash`), both made with capacity 1024 by its `mkState`; and
/// `withShareCommon` applies the instance to the value.
#[test]
fn share_common_factories_key_maps_by_pointer_and_sets_by_structure() {
    init();
    let log = Rc::new(RefCell::new(Vec::new()));
    // `StateFactoryBuilder`: mkMap, mapFind?, mapInsert, mkSet, setFind?, setInsert
    let ops = [
        recorder("mkMap", 5, &log),
        recorder("mapFind?", 4, &log),
        recorder("mapInsert", 4, &log),
        recorder("mkSet", 4, &log),
        recorder("setFind?", 3, &log),
        recorder("setInsert", 3, &log),
    ];
    let builder = Obj::new_ctor(0, ops, 0).finish();
    let factory = share_common::state_factory_mk_impl(lean_obj::Value::from_obj(builder));
    let name = |o: &Obj| {
        Some(
            lean_obj::LString::cast_ref(&field(o, 0))
                .as_str()
                .to_string(),
        )
    };
    // StateFactoryImpl: mkState, mapFind?, mapInsert, setFind?, setInsert
    for (i, op) in [
        (1, "mapFind?"),
        (2, "mapInsert"),
        (3, "setFind?"),
        (4, "setInsert"),
    ] {
        assert_eq!(name(&field(&factory, i)).as_deref(), Some(op));
    }
    let state = share_common::mk_state_impl(factory);
    assert_eq!(name(&field(&state, 0)).as_deref(), Some("mkMap"));
    assert_eq!(name(&field(&state, 1)).as_deref(), Some("mkSet"));
    let calls = log.borrow().clone();
    let args = |op: &str| {
        calls
            .iter()
            .find(|(n, _)| n == op)
            .unwrap_or_else(|| panic!("{op} not called"))
            .1
            .clone()
    };
    let (a, b) = (
        ctor(0, vec![Nat::small(7).into_obj()]),
        ctor(0, vec![Nat::small(7).into_obj()]),
    );
    let call2 =
        |f: &Obj, x: &Obj, y: &Obj| as_bool(Closure::cast_ref(f).apply(vec![x.clone(), y.clone()]));
    let call1 = |f: &Obj, x: &Obj| Closure::cast_ref(f).apply(vec![x.clone()]);
    for op in ["mkMap", "mapFind?", "mapInsert"] {
        let args = args(op);
        let (eq, hash) = (&args[2], &args[3]);
        assert!(call2(eq, &a, &a), "{op}: the map's keys compare by pointer");
        assert!(!call2(eq, &a, &b), "{op}: equal objects are distinct keys");
        let h = call1(hash, &a);
        assert_eq!(
            <u64 as lean_obj::ffi::FromBoxed>::from_boxed(h),
            a.addr() as u64,
            "{op}: the map hashes the pointer"
        );
    }
    assert_eq!(args("mkMap")[4].unbox(), Some(1024));
    for op in ["mkSet", "setFind?", "setInsert"] {
        let args = args(op);
        let (eq, hash) = (&args[1], &args[2]);
        assert!(call2(eq, &a, &b), "{op}: the set compares by structure");
        let (ha, hb) = (call1(hash, &a), call1(hash, &b));
        assert_eq!(
            <u64 as lean_obj::ffi::FromBoxed>::from_boxed(ha),
            <u64 as lean_obj::ffi::FromBoxed>::from_boxed(hb),
            "{op}: equal objects hash alike"
        );
    }
    assert_eq!(args("mkSet")[3].unbox(), Some(1024));
    // `withShareCommon a` = the instance applied to (the erased type, a)
    let inst = Closure::from_fn(2, |args| args[1].clone()).into_obj();
    let r = share_common::with_share_common(inst, a.clone());
    assert!(r.ptr_eq(&a));
}
