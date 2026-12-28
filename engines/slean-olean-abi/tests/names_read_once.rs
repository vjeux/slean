//! spec 012 FR17: of files that run beside each other the first reads each name of a module, and the others none. A file that has nobody beside it leaves nothing
//! of its names behind. (A test of a process of its own: once a program has freed a region, each import reads its names itself.)
#![cfg(unix)]

use lean_obj::{LString, Obj};
use lean_types::init::prelude::{Name, NameApi as _};
use slean_olean_abi::import::{Life, build_maps};
// Lean's Init ports: what the runtime takes from Init.
use slean_init as _;
use slean_rt::alloc::Pages;
use slean_rt::lean::*;

type Object = *mut lean_object;

/// A module's data, which stays, with one constant, `one`, whose name is a page of its own.
struct Module {
    data: Object,
    page: *mut u8,
}

impl Module {
    fn new() -> Module {
        let name: Obj = Name::str(Name::anonymous(), LString::new("one")).into_obj();
        let name = lean_obj::ffi::into_raw(name);
        // SAFETY: a copy of an object that stays, in a page that nobody else has. Then new objects of the layouts that `build_maps` reads, whose fields are all
        // filled: imports, constNames, constants (which nobody reads here), extraConstNames, entries, isModule.
        unsafe {
            lean_mark_persistent(name);
            let page = Pages::new(slean_os::page_size()).take(slean_os::page_size());
            page.copy_from_nonoverlapping(name.cast(), lean_object_byte_size(name));
            let array = |its: &[Object]| {
                let a = lean_alloc_array(its.len(), its.len());
                let places = its.iter().enumerate();
                places.for_each(|(i, o)| *lean_array_cptr(a).add(i) = *o);
                a
            };
            let data = lean_alloc_ctor(0, 5, 1);
            let fields = [&[], &[page.cast()][..], &[lean_box(0)], &[], &[]].map(array);
            (0..)
                .zip(fields)
                .for_each(|(i, f)| lean_ctor_set(data, i, f));
            lean_ctor_set_uint8(data, (5 * size_of::<Object>()) as u32, 0);
            lean_mark_persistent(data);
            Module { data, page }
        }
    }

    /// A session's file imports it, beside others or alone.
    fn is_imported(&self, with_others: bool) {
        // SAFETY: a module's data, live; its maps, this test's own.
        unsafe {
            let life = Life::Shared { with_others };
            let maps = build_maps(&[self.data], &[], None, &[], life);
            let maps = maps.expect("no constant twice");
            assert_eq!(lean_unbox(lean_ctor_get(maps.private, 0)), 1);
            for map in [maps.private, maps.const2mod, maps.public] {
                lean_dec(map);
            }
        }
    }

    /// Whoever reads its name from now on ends the process.
    fn cant_be_read(&self) {
        let size = slean_os::page_size();
        // SAFETY: a whole page of this test's.
        let done = unsafe { libc::mprotect(self.page.cast(), size, libc::PROT_NONE) };
        assert_eq!(done, 0);
    }
}

#[test]
fn files_beside_each_other_read_a_name_once() {
    // SAFETY: initializes the runtime once for this test process.
    unsafe { lean_initialize_runtime_module() };
    let first = Module::new();
    first.is_imported(false);
    // (whoever had entered it would look at it now: the second one's name has the same hash)
    first.cant_be_read();
    let second = Module::new();
    second.is_imported(true);
    second.cant_be_read();
    second.is_imported(true);
}
