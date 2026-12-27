//! Unit tests of `slean_lean::env::session_base`'s walk of a base's extension states (spec 044
//! FR19), on states made here.

use lean_obj::closure::Closure;
use lean_obj::graph::Node;
use lean_obj::{LArray, Obj, Value};
use slean_lean::env::session_base::slots_to_refresh;
use std::collections::HashSet;
use std::sync::atomic::{AtomicUsize, Ordering};

lean_obj::import! {
    /// `Thunk.mk fn` (the boxed form: the erased type first).
    fn thunk_mk_boxed(alpha: Obj, f: Obj) -> Obj = "l_Thunk_mk___boxed";
}

fn cell(v: Obj) -> Obj {
    lean_types::externs::init::system::st::prim_mk_ref::<Obj, Obj>(v).into_obj()
}

fn arr(xs: Vec<Obj>) -> Obj {
    LArray::from_vec(xs).into_obj()
}

fn refreshed(states: &[Obj]) -> Vec<(usize, &'static str)> {
    slots_to_refresh(&[states], &[], &|_| false, false).0
}

fn slots(states: &[Obj]) -> Vec<usize> {
    refreshed(states).into_iter().map(|(i, _)| i).collect()
}

/// spec 044 FR19: every slot whose state reaches a cell the maker made is refreshed, also one that
/// reaches it through an object another slot's walk read first: the walk's one record of what it
/// read passed the second slot over, and a session taking the base kept the maker's cell there.
#[test]
fn every_slot_reaching_a_cell_is_refreshed() {
    let shared = arr(vec![cell(Obj::boxed(1)), Obj::boxed(2)]);
    let states = [
        arr(vec![shared.clone()]),
        arr(vec![Obj::boxed(3)]),
        arr(vec![Obj::boxed(4), shared]),
    ];
    assert_eq!(slots(&states), [0, 2]);
}

/// spec 044 FR19: the public view of an import's environment has the states that the extensions began with. A cell that one of those
/// holds is the maker's, also where the private view's state, made of the imported entries, holds none.
#[test]
fn a_cell_in_the_public_view_alone_is_found() {
    let whole = |n: usize| arr(vec![Obj::boxed(n)]);
    let private = [whole(1), arr(vec![cell(Obj::boxed(1))]), whole(3)];
    let public = [whole(4), whole(5), arr(vec![cell(Obj::boxed(2))])];
    let found = |views: &[&[Obj]]| slots_to_refresh(views, &[], &|_| false, false).0;
    let is = |idx| (idx, "a reference cell");
    assert_eq!(found(&[&private]), [is(1)]);
    assert_eq!(found(&[&private, &public]), [is(1), is(2)]);
}

/// spec 044 FR19: a slot whose state is a cell is refreshed, and so is a slot whose state captures
/// that same cell: refreshing the first one alone left the second one the maker's cell.
#[test]
fn a_slot_capturing_another_slots_cell_is_refreshed() {
    let c = cell(Obj::boxed(1));
    let states = [c.clone(), arr(vec![Obj::boxed(2)]), arr(vec![c])];
    assert_eq!(
        refreshed(&states),
        [
            (0, "a reference cell"),
            (2, "another slot's reference cell")
        ]
    );
}

/// spec 044 FR19: a thunk without a value is each session's own, whatever its closure holds: its code may give the cell of an `initialize` block, of
/// which whoever asks has his own, and hold nothing. One that has its value is as that is.
#[test]
fn a_thunk_without_a_value_is_each_sessions_own() {
    let over_cell = Closure::from_fn_with(vec![cell(Obj::boxed(1))], 1, |caps, _| caps[0].clone());
    let pure = Closure::from_fn_with(vec![Obj::boxed(7)], 1, |caps, _| caps[0].clone());
    let thunk = |c: &Closure| thunk_mk_boxed(Obj::boxed(0), c.clone().into_obj());
    let (asked, asked_for_a_cell) = (thunk(&pure), thunk(&over_cell));
    for t in [&asked, &asked_for_a_cell] {
        lean_obj::LThunk::<Obj>::cast_ref(t).get();
    }
    let states = [thunk(&over_cell), thunk(&pure), asked, asked_for_a_cell];
    assert_eq!(
        refreshed(&states),
        [
            (0, "a thunk without a value"),
            (1, "a thunk without a value"),
            (3, "a reference cell")
        ]
    );
}

/// spec 044 FR19: an imported parser that nobody has used yet is each session's, without a look into the environment it
/// holds, which reaches the code of every function that the module imports. One that was used is what it was made of.
#[test]
fn an_unused_parser_is_each_sessions() {
    use slean_lean::parser::safe::extension::mk_lazy_imported_parser;
    let environment = arr((0..100).map(|i| arr(vec![Obj::boxed(i)])).collect());
    let parser = mk_lazy_imported_parser(
        Value::from_obj(environment.clone()),
        Value::from_obj(Obj::boxed(0)),
        Obj::boxed(0),
        Value::from_obj(Obj::boxed(0)),
        Value::from_obj(Obj::boxed(0)),
        Value::from_obj(Obj::boxed(0)),
    );
    let states = [arr(vec![parser.into_obj()]), arr(vec![environment])];
    let (found, read) = slots_to_refresh(&[&states[..1]], &[], &|_| false, false);
    assert_eq!(found, [(0, "a thunk without a value")]);
    assert!(read < 20, "{read}");
    assert_eq!(slots(&states), [0], "the environment itself has no cell");
}

/// spec 044 FR19: the walk leaves out the constant maps, the extra constants and the header of the environment, and,
/// since a map keyed by declarations holds the imported constants by themselves, the tree of these: not their cache,
/// which makes such a map each session's.
#[test]
fn the_imported_constants_are_not_walked() {
    use lean_types::lean::environment::{
        KernelEnvironment, KernelEnvironmentApi as _, LeanEnvironment, LeanEnvironmentApi as _,
        VisibilityMap, VisibilityMapApi as _,
    };
    use slean_rt::containers::const_map::{self, ConstMapExt as _};
    let any = || Obj::boxed(0);
    let consts = const_map::empty();
    let (extra, header) = (const_map::empty_const_mod_idx(), arr(vec![]));
    let kenv = KernelEnvironment::mk(
        consts.clone(),
        false,
        Value::from_obj(any()),
        extra.clone(),
        LArray::new(),
        LArray::new(),
        LArray::new(),
        lean_obj::Nat::from_u64(0),
        Value::from_obj(header.clone()),
    );
    let env = LeanEnvironment::mk(
        VisibilityMap::mk(kenv.clone(), kenv),
        LArray::new(),
        Value::from_obj(any()),
        Value::from_obj(any()),
        lean_types::OptionApi::none(),
        lean_types::OptionApi::none(),
        any(),
        Value::from_obj(any()),
        false,
        false,
        lean_types::OptionApi::none(),
        Value::from_obj(any()),
        lean_obj::Nat::from_u64(0),
        any(),
        lean_obj::Nat::from_u64(0),
    );
    let left_out = slean_lean::env::session_base::without_cells(&env);
    let imported = consts.imported_obj();
    let tree = |c: &Obj| c.ctor().unwrap().field(1).addr();
    for a in [
        consts.as_obj().addr(),
        extra.as_obj().addr(),
        header.addr(),
        tree(imported),
        tree(extra.as_obj()),
    ] {
        assert!(left_out.contains(&a));
    }
    assert!(!left_out.contains(&imported.addr()));
}

/// spec 044 FR19: an external object (a mutex's here) makes the slot reaching it refreshed; the
/// function of a Rust closure does not.
#[test]
fn an_external_object_is_each_sessions_own() {
    let mutex = lean_types::externs::lean_std::sync::mutex::base_mutex_new();
    let k = 5usize;
    let shared = Closure::from_fn_with(vec![Obj::boxed(1)], 1, move |caps, _| {
        let _ = k;
        caps[0].clone()
    });
    let states = [arr(vec![mutex]), arr(vec![shared.into_obj()])];
    assert_eq!(refreshed(&states), [(0, "an external object")]);
}

/// The function of the closures standing for interpreter stubs in
/// [`an_interpreter_stubs_context_is_not_walked`].
static STUB: AtomicUsize = AtomicUsize::new(0);

fn is_stub(f: usize) -> bool {
    f != 0 && f == STUB.load(Ordering::Relaxed)
}

/// spec 044 FR19: an interpreter stub's context (its first three fixed arguments: the environment
/// and options its declaration is looked up in, the declaration) is not what its code receives,
/// and a cell reached only through it leaves the slot shared; a cell among the arguments its code
/// receives does not. (Closures of one shape stand for stubs here: four captures after the two
/// arguments of a zero-sized Rust closure.)
#[test]
fn an_interpreter_stubs_context_is_not_walked() {
    let c = cell(Obj::boxed(1));
    let z = || Obj::boxed(0);
    let in_context =
        Closure::from_fn_with(vec![c.clone(), z(), z(), z()], 1, |caps, _| caps[0].clone());
    let received = Closure::from_fn_with(vec![z(), c, z(), z()], 1, |caps, _| caps[0].clone());
    let fun = |cl: &Closure| match lean_obj::graph::node(cl.as_obj()) {
        Node::Closure { fun, .. } => fun,
        _ => unreachable!("a closure"),
    };
    assert_eq!(fun(&in_context), fun(&received), "one shape");
    STUB.store(fun(&in_context), Ordering::Relaxed);
    lean_obj::states::set_stub_test(is_stub);
    let states = [
        arr(vec![in_context.into_obj()]),
        arr(vec![received.into_obj()]),
    ];
    assert_eq!(slots(&states), [1]);
}

/// spec 044 FR19: a taken base's refreshed slots are fresh in its public view too, an array of its
/// own refreshed at the same slots (or shared with the private view's): the public view kept the
/// maker's states, whose cells a taking session exporting read.
#[test]
fn a_taken_bases_public_view_is_refreshed_too() {
    use slean_lean::env::session_base::refreshed_states;
    let (a, b, c, c2) = (
        cell(Obj::boxed(1)),
        arr(vec![]),
        cell(Obj::boxed(3)),
        cell(Obj::boxed(4)),
    );
    let fresh =
        |idx: usize| -> Result<Option<Obj>, ()> { Ok((idx != 0).then(|| Obj::boxed(100 + idx))) };
    let (private, public) = refreshed_states(
        &[a.clone(), b.clone(), c],
        Some(&[a.clone(), b.clone(), c2]),
        &[2],
        fresh,
    )
    .unwrap();
    let words = |v: &[Obj]| v.iter().map(|o| o.addr()).collect::<Vec<_>>();
    assert_eq!(
        words(&private),
        [a.addr(), b.addr(), Obj::boxed(102).addr()]
    );
    assert_eq!(
        words(&public.unwrap()),
        [a.addr(), b.addr(), Obj::boxed(102).addr()]
    );
    let (private, public) = refreshed_states(&[a.clone(), b], None, &[0, 1], fresh).unwrap();
    assert_eq!(
        words(&private),
        [a.addr(), Obj::boxed(101).addr()],
        "a slot given none kept"
    );
    assert!(
        public.is_none(),
        "a shared array is refreshed with the private one"
    );
}

/// spec 044 FR52: two sessions that take a base have a copy each of a state that's a constructor object, in both views:
/// equal to the base's, down to its scalars, and what it holds is the same object. A state of another kind, and one whose
/// references nobody counts, is the base's.
#[test]
fn a_taken_bases_states_are_the_sessions_own() {
    let held = arr(vec![Obj::boxed(1)]);
    let state = |n: u8| Obj::new_ctor_from(3, [held.clone(), Obj::boxed(7)], &[n; 8]);
    let uncounted = Obj::new_ctor_from(0, [Obj::boxed(5)], &[]);
    uncounted.mark_persistent();
    let base = [
        state(1),
        held.clone(),
        state(2),
        cell(held.clone()),
        uncounted,
        Obj::boxed(6),
    ];
    let take = || {
        let none = |_| Ok::<_, ()>(None);
        slean_lean::env::session_base::refreshed_states(&base, Some(&base), &[], none).unwrap()
    };
    let ((a, a_public), (b, b_public)) = (take(), take());
    let all = [&base[..], &a, &a_public.unwrap(), &b, &b_public.unwrap()];
    for (i, state) in base.iter().enumerate() {
        let addresses: HashSet<usize> = all.iter().map(|states| states[i].addr()).collect();
        assert_eq!(
            addresses.len(),
            if i == 0 || i == 2 { 5 } else { 1 },
            "state {i}"
        );
        for states in all {
            match (
                lean_obj::graph::node(state),
                lean_obj::graph::node(&states[i]),
            ) {
                (
                    Node::Ctor {
                        tag,
                        fields,
                        scalars,
                    },
                    Node::Ctor {
                        tag: t,
                        fields: f,
                        scalars: s,
                    },
                ) => {
                    assert_eq!((tag, scalars), (t, s));
                    assert!(
                        fields.len() == f.len() && fields.iter().zip(f).all(|(x, y)| x.ptr_eq(y))
                    );
                }
                _ => assert!(state.ptr_eq(&states[i])),
            }
        }
    }
}

/// spec 044 FR19: the realization context a session's import gets runs realizations in that
/// import's own environment (as `finalizeImport` makes it: one with no context of its own), with a
/// map of its own: a taken base's kept the maker's environment, unrefreshed, and its map.
#[test]
fn a_fresh_realization_context_is_the_importers() {
    use lean_types::init::core::NonScalar;
    use lean_types::lean::environment::{
        LeanEnvironment, LeanEnvironmentApi as _, RealizationContext, RealizationContextApi as _,
    };
    use lean_types::{Option as LOption, OptionApi as _};
    let any = || Obj::boxed(0);
    let maker = arr(vec![Obj::boxed(9)]);
    let map = cell(any());
    let ctx = RealizationContext::mk(
        NonScalar::from_obj(maker.clone()),
        Value::from_obj(any()),
        map.clone(),
    );
    let env = LeanEnvironment::mk(
        Value::from_obj(any()),
        LArray::from_vec(vec![]),
        Value::from_obj(any()),
        Value::from_obj(any()),
        LOption::none(),
        LOption::some(ctx),
        any(),
        Value::from_obj(any()),
        false,
        false,
        LOption::none(),
        Value::from_obj(any()),
        lean_obj::Nat::from_u64(0),
        any(),
        lean_obj::Nat::from_u64(0),
    );
    let env = slean_lean::elab::import::fresh_realizations(env);
    let ctx = env
        .import_realization_ctx_q()
        .get()
        .cloned()
        .expect("a context");
    assert!(
        !ctx.env().as_obj().ptr_eq(&maker),
        "not the maker's environment"
    );
    let own = LeanEnvironment::cast_ref(ctx.env().as_obj());
    assert!(
        own.import_realization_ctx_q().get().is_none(),
        "one with no context of its own"
    );
    assert!(!ctx.realize_map_ref().ptr_eq(&map), "a map of its own");
}

/// spec 044 FR19: the file ranges a base's walk leaves out (objects in mapped module files hold no
/// cell) come from the process's maps: this test's own code is in one of them, its heap in none.
#[test]
fn the_file_ranges_hold_the_code_and_not_the_heap() {
    let ranges = slean_lean::env::import_census::mapped_file_ranges();
    let inside = |a: usize| ranges.iter().any(|&(lo, hi)| lo <= a && a < hi);
    let code = the_file_ranges_hold_the_code_and_not_the_heap as fn() as usize;
    assert!(inside(code), "this function's code is mapped from a file");
    let heap = Box::new(0u64);
    assert!(
        !inside(&*heap as *const u64 as usize),
        "a heap allocation is in no file's range"
    );
}
