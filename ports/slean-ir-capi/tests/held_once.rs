//! spec 048 FR18: what slean's table says of the C functions that change or make an array is so of slean's own runtime too. That one
//! differs from stock Lean's in one of them, `lean_array_push` (spec 010 FR53); stock's is held against the table in slean-ir's
//! tests/c_functions.rs.

use slean_cadical as _;
use slean_ir::c_fn::{ArrayOp, CFn, Counts, ScalarsOp};
use slean_rt::lean::*;
use slean_rt::object::{lean_mark_mt, lean_mark_persistent};

/// The functions as compiled code calls them. (For the others of the table machine code runs, which slean-ir's test holds against stock
/// Lean's C; what the runtime itself calls in their place, in Rust, is asked here.)
mod c {
    use super::{b_lean_obj_arg, lean_obj_arg, lean_obj_res};
    unsafe extern "C-unwind" {
        pub fn lean_array_push(a: lean_obj_arg, v: lean_obj_arg) -> lean_obj_res;
        pub fn lean_array_pop(a: lean_obj_arg) -> lean_obj_res;
        pub fn lean_mk_empty_array_with_capacity(n: b_lean_obj_arg) -> lean_obj_res;
        pub fn lean_byte_array_fset(a: lean_obj_arg, i: b_lean_obj_arg, b: u8) -> lean_obj_res;
        pub fn lean_byte_array_uset(a: lean_obj_arg, i: usize, b: u8) -> lean_obj_res;
        pub fn lean_byte_array_set(a: lean_obj_arg, i: b_lean_obj_arg, b: u8) -> lean_obj_res;
        pub fn lean_byte_array_push(a: lean_obj_arg, b: u8) -> lean_obj_res;
        pub fn lean_mk_empty_byte_array(n: b_lean_obj_arg) -> lean_obj_res;
        pub fn lean_float_array_fset(a: lean_obj_arg, i: b_lean_obj_arg, x: f64) -> lean_obj_res;
        pub fn lean_float_array_uset(a: lean_obj_arg, i: usize, x: f64) -> lean_obj_res;
        pub fn lean_float_array_set(a: lean_obj_arg, i: b_lean_obj_arg, x: f64) -> lean_obj_res;
        pub fn lean_float_array_push(a: lean_obj_arg, x: f64) -> lean_obj_res;
        pub fn lean_mk_empty_float_array(n: b_lean_obj_arg) -> lean_obj_res;
    }
}

/// How an array is held when it is given, by its count then. (Below 0: it may be seen by several threads; 0: never counted.)
const HELD: [i32; 5] = [1, 2, -1, -2, 0];

/// `a`, a new array, held so.
unsafe fn held(a: lean_obj_res, count: i32) -> lean_obj_res {
    // SAFETY: a live object of this test's own.
    unsafe {
        if count < 0 {
            lean_mark_mt(a);
        }
        if count.abs() == 2 {
            lean_inc(a);
        }
        if count == 0 {
            lean_mark_persistent(a);
        }
        assert_eq!(lean_internal_get_rc(a), count);
    }
    a
}

/// An object of a constructor with one field.
unsafe fn leaf() -> lean_obj_res {
    // SAFETY: a new object, its field written before anything reads it.
    unsafe {
        let o = lean_alloc_ctor(0, 1, 0);
        lean_ctor_set(o, 0, lean_box(0));
        o
    }
}

/// An array of three objects, with room for `room` more.
unsafe fn objects(room: usize) -> lean_obj_res {
    // SAFETY: a new array, its elements written before anything reads them.
    unsafe {
        let a = lean_alloc_array(3, 3 + room);
        (0..3).for_each(|i| lean_array_cptr(a).add(i).write(leaf()));
        a
    }
}

/// An array of three numbers of `size` bytes, with room for `room` more.
unsafe fn numbers(size: u32, room: usize) -> lean_obj_res {
    // SAFETY: a new array, its bytes written before anything reads them.
    unsafe {
        let a = lean_alloc_sarray(size, 3, 3 + room);
        lean_sarray_cptr(a).write_bytes(7, 3 * size as usize);
        a
    }
}

/// What `f`, which changes or makes an array, gives for `a`, at the index `i`: past the end where it looks at that.
unsafe fn call(f: CFn, a: lean_obj_res, i: usize) -> lean_obj_res {
    // SAFETY: each function is given what `lean.h` says it takes, an index in bounds where it doesn't look.
    unsafe {
        match f {
            CFn::Array(ArrayOp::FSet) => lean_array_fset(a, lean_box(1), leaf()),
            CFn::Array(ArrayOp::USet) => lean_array_uset(a, 1, leaf()),
            CFn::Array(ArrayOp::Set) => lean_array_set(a, lean_box(i), leaf()),
            CFn::Array(ArrayOp::FSwap) => lean_array_fswap(a, lean_box(1), lean_box(2)),
            CFn::Array(ArrayOp::USwap) => lean_array_uswap(a, 1, 2),
            CFn::Array(ArrayOp::Swap) => lean_array_swap(a, lean_box(i), lean_box(2)),
            CFn::Array(ArrayOp::Push) => c::lean_array_push(a, leaf()),
            CFn::Array(ArrayOp::Pop) => c::lean_array_pop(a),
            CFn::Array(ArrayOp::Empty) => c::lean_mk_empty_array_with_capacity(lean_box(i)),
            CFn::Scalars(ScalarsOp::BytesFSet) => c::lean_byte_array_fset(a, lean_box(1), 5),
            CFn::Scalars(ScalarsOp::BytesUSet) => c::lean_byte_array_uset(a, 1, 5),
            CFn::Scalars(ScalarsOp::BytesSet) => c::lean_byte_array_set(a, lean_box(i), 5),
            CFn::Scalars(ScalarsOp::BytesPush) => c::lean_byte_array_push(a, 5),
            CFn::Scalars(ScalarsOp::BytesEmpty) => c::lean_mk_empty_byte_array(lean_box(i)),
            CFn::Scalars(ScalarsOp::FloatsFSet) => c::lean_float_array_fset(a, lean_box(1), 0.5),
            CFn::Scalars(ScalarsOp::FloatsUSet) => c::lean_float_array_uset(a, 1, 0.5),
            CFn::Scalars(ScalarsOp::FloatsSet) => c::lean_float_array_set(a, lean_box(i), 0.5),
            CFn::Scalars(ScalarsOp::FloatsPush) => c::lean_float_array_push(a, 0.5),
            CFn::Scalars(ScalarsOp::FloatsEmpty) => c::lean_mk_empty_float_array(lean_box(i)),
            f => panic!("{f:?} changes or makes an array, and isn't called here"),
        }
    }
}

/// spec 048 FR18: what a function of the table gives has a count of 1 wherever the table says that it is held once: where the array was
/// given so, whatever the index, and of most however it was held. Those of which the table doesn't say it do give something else at
/// some time.
#[test]
fn what_the_table_says_to_be_held_once_is_by_sleans_runtime() {
    slean_rt::object::lean_set_panic_messages(false);
    for f in CFn::all() {
        let (always, changes) = match f.counts() {
            Counts::Changes { always } => (always, true),
            Counts::Makes => (true, false),
            Counts::Nothing { .. } | Counts::Lends(_) | Counts::Something => continue,
        };
        let mut wrong = Vec::new();
        for count in HELD {
            for (i, room) in [(1, 0), (1, 2), (9, 0), (9, 2)] {
                // SAFETY: a new array of the kind that the function takes; what it gives is a live object.
                let (given, gives) = unsafe {
                    let a = match f {
                        CFn::Scalars(_) if f.symbol().contains("float") => numbers(8, room),
                        CFn::Scalars(_) => numbers(1, room),
                        _ => objects(room),
                    };
                    let a = held(a, count);
                    let r = call(f, a, i);
                    (a, (r, lean_internal_get_rc(r)))
                };
                if gives.1 != 1 {
                    wrong.push((count, gives.1));
                }
                // (held once, it is changed where it is)
                let in_place = changes && count == 1 && (room > 0 || i == 1);
                let grown = matches!(
                    f,
                    CFn::Array(ArrayOp::Push)
                        | CFn::Scalars(ScalarsOp::BytesPush | ScalarsOp::FloatsPush)
                );
                if in_place && !(grown && room == 0) {
                    assert_eq!(gives.0, given, "{f:?} copies what is held once");
                }
            }
        }
        assert_eq!(wrong.is_empty(), always, "{f:?}: {wrong:?}");
        let once = wrong.iter().find(|(count, _)| *count == 1);
        assert_eq!(once, None, "{f:?}, given an array that is held once");
    }
}
