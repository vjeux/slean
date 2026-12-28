//! spec 012 FR17, FR18: what the maps of constants of a session's import are made with stays for others, and what they lie in goes once nobody has a
//! map or an entry any more. (Tests of a process of their own, which take turns: who asks for maps to go asks for all of the process, and how many
//! regions were freed is the whole process's.)
#![cfg(unix)]

use lean_obj::{LString, Obj};
use lean_types::init::prelude::{Name, NameApi as _};
use slean_base::buckets::Buckets;
use slean_base::sync::Mutex;
use slean_olean_abi::import::{ConstMaps, Life, build_maps, let_go_of_maps};
// Lean's Init ports: what the runtime takes from Init.
use slean_init as _;
use slean_rt::alloc::Pages;
use slean_rt::containers::regions::note_freed;
use slean_rt::lean::*;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Once, OnceLock};

type Object = *mut lean_object;

static TURN: Mutex<()> = Mutex::new(());

/// How many constants the module of these tests has.
const MANY: usize = 1000;

/// The runtime is begun, once.
fn begin() {
    static ONCE: Once = Once::new();
    // SAFETY: as it says.
    ONCE.call_once(|| unsafe { lean_initialize_runtime_module() });
}

/// The name `s`, and its hash, which it has with it.
fn name(s: &str) -> (Object, u64) {
    let n: Obj = Name::str(Name::anonymous(), LString::new(s)).into_obj();
    let hash = n.ctor().unwrap().u64(0);
    (lean_obj::ffi::into_raw(n), hash)
}

/// The data of a module by hand, which stays, by where it lies: constants with these names.
fn module(names: &[Object]) -> usize {
    let array = |its: &[Object]| {
        // SAFETY: a new array, whose places are all filled.
        unsafe {
            let a = lean_alloc_array(its.len(), its.len());
            let places = its.iter().enumerate();
            places.for_each(|(i, o)| *lean_array_cptr(a).add(i) = *o);
            a
        }
    };
    // `ModuleData`: imports, constNames, constants (which nobody reads here), extraConstNames, entries, isModule.
    // SAFETY: a new object, whose fields are all filled.
    unsafe {
        let data = lean_alloc_ctor(0, 5, 1);
        let constants = vec![lean_box(0); names.len()];
        let fields = [&[], names, &constants[..], &[], &[]].map(array);
        (0..)
            .zip(fields)
            .for_each(|(i, f)| lean_ctor_set(data, i, f));
        lean_ctor_set_uint8(data, (5 * size_of::<Object>()) as u32, 0);
        lean_mark_persistent(data);
        data.addr()
    }
}

/// A module of `MANY` constants whose names all go into the first bucket, and its names, in their order.
fn module_of_one_list() -> &'static (usize, Vec<usize>) {
    static MODULE: OnceLock<(usize, Vec<usize>)> = OnceLock::new();
    MODULE.get_or_init(|| {
        begin();
        let buckets = Buckets::for_capacity(MANY).unwrap();
        let all = (0..).map(|i| name(&format!("n{i}")));
        let first = all.filter(|(_, hash)| buckets.index(*hash) == 0);
        let names: Vec<Object> = first.map(|(n, _)| n).take(MANY).collect();
        (module(&names), names.iter().map(|n| n.addr()).collect())
    })
}

/// The maps of a session's import: of a file that runs beside others, and of one that has nobody beside it.
const OF_SESSIONS: [Life; 2] = [
    Life::Shared { with_others: true },
    Life::Shared { with_others: false },
];

/// A session's import of these modules.
fn import(data: &[usize], life: Life) -> [Object; 3] {
    let data: Vec<Object> = data.iter().map(|d| *d as Object).collect();
    // SAFETY: modules' data, which stays.
    let made = unsafe { build_maps(&data, &[], None, &[], life) };
    let ConstMaps {
        private,
        const2mod,
        public,
        ..
    } = made.expect("no constant twice");
    [private, const2mod, public]
}

fn let_go(maps: [Object; 3]) {
    // SAFETY: the test's own references.
    maps.into_iter().for_each(|m| unsafe { lean_dec(m) });
}

/// The array of a map's lists.
fn lists(map: Object) -> Object {
    // SAFETY: a live map: its size, and that array.
    unsafe { lean_ctor_get(map, 1) }
}

/// Where the memory of these maps lies: from the first one's array to the end of the last one's, which has no entries.
fn memory(maps: [Object; 3]) -> (usize, usize) {
    let [first, _, last] = maps.map(lists);
    // SAFETY: a live array.
    let end = unsafe { lean_array_cptr(last).add(lean_array_size(last)) };
    (first.addr(), end.addr())
}

/// Whether all of this memory is there.
fn is_there((from, to): (usize, usize)) -> bool {
    let page = slean_os::page_size();
    let from = from / page * page;
    // SAFETY: a question about addresses: nothing is written.
    unsafe { libc::msync(from as *mut libc::c_void, to - from, libc::MS_ASYNC) == 0 }
}

/// spec 012 FR18: a session's maps stay, all three, as long as somebody has one of them, or the rest of a list, or has said that one is there for good;
/// then they go in one piece.
#[test]
fn a_sessions_maps_go_together_once_nobody_has_an_entry() {
    let _turn = TURN.lock().unwrap_or_else(|e| e.into_inner());
    OF_SESSIONS.into_iter().for_each(go_together);
}

fn go_together(life: Life) {
    let (data, names) = module_of_one_list();
    let import = |data: &[usize]| import(data, life);
    for i in 0..3 {
        let maps = import(&[*data]);
        let at = memory(maps);
        // SAFETY: the test's own references to a live map.
        unsafe {
            lean_inc(maps[i]);
            let_go(maps);
            let_go_of_maps();
            assert!(is_there(at), "somebody has map {i}");
            lean_dec(maps[i]);
        }
        let_go_of_maps();
        assert!(!is_there(at), "nobody has any of it: {i}");
    }
    for i in 0..2 {
        let maps = import(&[*data]);
        let at = memory(maps);
        // SAFETY: a live map, whose list is the test's from its second cell on: the last name but one is there, then those before it.
        unsafe {
            let list = lean_array_get_core(lists(maps[i]), 0);
            // (an array has the memory's own reference besides its map's, a cell its list's alone)
            assert_eq!([(*lists(maps[i])).m_rc, (*list).m_rc], [-2, -1]);
            let rest = lean_ctor_get(list, 2);
            lean_inc(rest);
            let_go(maps);
            let_go_of_maps();
            assert!(is_there(at), "somebody has the rest of a list of map {i}");
            let mut l = rest;
            for n in names[..MANY - 1].iter().rev() {
                assert_eq!(lean_ctor_get(l, 0).addr(), *n);
                l = lean_ctor_get(l, 2);
            }
            assert!(lean_is_scalar(l));
            lean_dec(rest);
        }
        let_go_of_maps();
        assert!(!is_there(at), "nobody has any of it: a list of map {i}");
    }
    // (who imports again asks as well, so that a file that does so time and again has one import's maps)
    let maps = import(&[*data]);
    let at = memory(maps);
    let_go(maps);
    let_go(import(&[]));
    assert!(!is_there(at), "another import asks, too");
    let maps = import(&[*data]);
    let at = memory(maps);
    // SAFETY: the test's own reference to a live map, the one without entries.
    unsafe { lean_mark_persistent(maps[2]) };
    let_go(maps);
    let_go_of_maps();
    assert!(is_there(at), "one of them is there for good");
}

/// spec 012 FR18: a cell is enough for all of a session's maps to stay, whichever of the import's parts it's in: of an import with more names than a thread
/// takes at a time.
#[test]
fn a_cell_of_any_part_keeps_all_of_a_sessions_maps() {
    let _turn = TURN.lock().unwrap_or_else(|e| e.into_inner());
    begin();
    let names: Vec<Object> = (0..150_000).map(|i| name(&format!("m{i}")).0).collect();
    let data = module(&names);
    // SAFETY: live maps; the cells are the test's own references.
    unsafe {
        for part in 0..16 {
            let maps = import(&[data], Life::Shared { with_others: false });
            let (at, of) = (memory(maps), lists(maps[part % 2]));
            let all = lean_array_size(of);
            let mut its = (all / 16 * part..all).map(|b| lean_array_get_core(of, b));
            let cell = its.find(|l| !lean_is_scalar(*l)).expect("an entry");
            lean_inc(cell);
            let_go(maps);
            let_go_of_maps();
            assert!(
                is_there(at),
                "somebody has a cell from {part} sixteenths on"
            );
            lean_dec(cell);
            let_go_of_maps();
            assert!(!is_there(at), "nobody has any of it: {part}");
        }
    }
}

/// spec 012 FR18: whoever goes through a list while other sessions end, with one cell at a time, finds all of them there. (Red with the cells looked at from
/// the first one made to the last: he goes on to one that was looked at already, and has let go of his by the time that it's looked at.)
#[test]
fn a_list_stays_while_somebody_goes_through_it() {
    let _turn = TURN.lock().unwrap_or_else(|e| e.into_inner());
    let (data, names) = module_of_one_list();
    let done = AtomicBool::new(false);
    /// The others end, too, where a check here fails.
    struct Done<'a>(&'a AtomicBool);
    impl Drop for Done<'_> {
        fn drop(&mut self) {
            self.0.store(true, Ordering::Relaxed);
        }
    }
    std::thread::scope(|s| {
        s.spawn(|| {
            lean_initialize_thread();
            while !done.load(Ordering::Relaxed) {
                let_go_of_maps();
            }
            lean_finalize_thread();
        });
        let _done = Done(&done);
        for i in 0..500 {
            let maps = import(&[*data], OF_SESSIONS[i % 2]);
            // SAFETY: a live map's list, then this thread's own reference to one cell of it after the other.
            unsafe {
                let mut l = lean_array_get_core(lists(maps[0]), 0);
                lean_inc(l);
                let_go(maps);
                for n in names.iter().rev() {
                    assert_eq!(lean_ctor_get(l, 0).addr(), *n);
                    let next = lean_ctor_get(l, 2);
                    lean_inc(next);
                    lean_dec(l);
                    l = next;
                }
                assert!(lean_is_scalar(l));
            }
        }
    });
}

/// spec 012 FR17, spec 003 FR17: what's known of the names of a module that a program has freed isn't read again, though another module has one of them.
#[test]
fn a_freed_modules_names_arent_read() {
    let _turn = TURN.lock().unwrap_or_else(|e| e.into_inner());
    begin();
    let ((first, _), (second, _)) = (name("a.name.of.two"), name("a.name.of.two"));
    // SAFETY: the first module's name lies in a page that goes: a copy of an object that stays. Nobody has it by then but what's known of names.
    unsafe {
        lean_mark_persistent(first);
        let size = lean_object_byte_size(first);
        let mut pages = Pages::new(size);
        let copy = pages.take(size);
        copy.copy_from_nonoverlapping(first.cast(), size);
        let_go(import(&[module(&[copy.cast()])], OF_SESSIONS[0]));
        note_freed();
        pages.free();
    }
    let maps = import(&[module(&[second])], OF_SESSIONS[0]);
    // SAFETY: a live map, whose first field is how many entries it has.
    assert_eq!(unsafe { lean_unbox(lean_ctor_get(maps[0], 0)) }, 1);
    let_go(maps);
}
