//! What somebody asks for by itself, once an import is done (`slean_rt_core::for_good`): of a binary of its own, since it goes by what the system says of the process's memory.
//! (Not in a `memcheck` build, where nothing goes there.)
#![cfg(not(feature = "memcheck"))]

use slean_rt_core::for_good::{is_there, put};
use slean_rt_core::lean::*;

/// One test after the other: what another one puts there lies between.
fn alone() -> std::sync::MutexGuard<'static, ()> {
    static ONE_TEST: std::sync::Mutex<()> = std::sync::Mutex::new(());
    ONE_TEST.lock().unwrap_or_else(|e| e.into_inner())
}

/// Whether nobody can write at `p`. (Of Linux alone, which says it of each address: elsewhere it isn't asked.)
fn is_read_only(p: usize) -> bool {
    match std::fs::read_to_string("/proc/self/maps") {
        Ok(maps) => is_read_only_by(&maps, p),
        Err(_) => !cfg!(target_os = "linux"),
    }
}

/// The same by `maps`, what the system says of the process's memory.
fn is_read_only_by(maps: &str, p: usize) -> bool {
    let of = |line: &str| {
        let mut words = line.split(' ');
        let (from, to) = words.next()?.split_once('-')?;
        let [from, to] = [from, to].map(|at| usize::from_str_radix(at, 16).unwrap());
        let access = words.next()?;
        (from <= p && p < to).then(|| access.starts_with("r-"))
    };
    maps.lines().find_map(of).expect("mapped memory")
}

/// A constructor's object with these fields and the number `word` behind them.
fn ctor(fields: &[*mut lean_object], word: u64) -> *mut lean_object {
    // SAFETY: a fresh object with room for as much.
    unsafe {
        let o = lean_alloc_ctor(1, fields.len() as u32, 8);
        let slots = lean_ctor_obj_cptr(o);
        for (i, f) in fields.iter().enumerate() {
            *slots.add(i) = *f;
        }
        slots.add(fields.len()).cast::<u64>().write(word);
        o
    }
}

fn text(s: &str) -> *mut lean_object {
    // SAFETY: a text's bytes.
    unsafe { lean_mk_string_from_bytes(s.as_ptr().cast(), s.len()) }
}

fn is_text(o: *mut lean_object, s: &str) -> bool {
    // SAFETY: a live object of the callers'.
    unsafe {
        lean_ptr_tag(o) == LeanString
            && lean_string_size(o) == s.len() + 1
            && std::ffi::CStr::from_ptr(lean_string_cstr(o).cast()).to_bytes() == s.as_bytes()
    }
}

/// spec 003 FR33: an object of each kind that a file has, with room to spare or two that have it, is as it was, never freed, and nobody can write there. One that was never freed before stays where it is.
#[test]
fn what_is_put_there_is_whole_and_read_only() {
    let _one = alone();
    // SAFETY: live objects of this thread, each given up once.
    unsafe {
        let there = put(text("there"));
        let limbs = [1u64, u64::MAX, 7];
        let number = alloc_mpz(true, &limbs);
        mark_mpz_imported(number);
        let bytes = lean_alloc_sarray(1, 5, 4000);
        std::ptr::copy_nonoverlapping(b"bytes".as_ptr(), lean_sarray_cptr(bytes), 5);
        let twice = text("twice");
        lean_inc(twice);
        let array = lean_alloc_array(4, 1000);
        for (i, x) in [twice, lean_box(8), there, number].into_iter().enumerate() {
            lean_array_set_core(array, i, x);
        }
        // (one that ran says of itself that it has no bytes)
        let task = lean_task_pure(bytes);
        (*task).m_cs_sz = 0;
        let all = [array, lean_thunk_pure(twice), task, ctor(&[], 9)];
        let o = put(ctor(&all, 5));

        let field = |i| lean_ctor_get(o, i);
        let its = |i| lean_array_get_core(field(0), i);
        let (thunk, task) = (lean_thunk_get(field(1)), lean_task_get(field(2)));
        assert_eq!(
            (lean_array_size(field(0)), its(1), its(2)),
            (4, lean_box(8), there)
        );
        assert!(is_text(its(0), "twice") && is_text(there, "there") && is_text(thunk, "twice"));
        assert!(mpz_is_neg(its(3)) && mpz_limbs(its(3)) == limbs && (*its(3)).m_cs_sz == 48);
        let bytes = std::slice::from_raw_parts(lean_sarray_cptr(task), lean_sarray_size(task));
        assert_eq!(bytes, b"bytes");
        let word = |o, fields| lean_ctor_obj_cptr(o).add(fields).cast::<u64>().read();
        assert_eq!((word(o, 4), word(field(3), 0)), (5, 9));
        for o in [
            o,
            field(0),
            field(1),
            field(2),
            field(3),
            its(0),
            its(3),
            there,
            thunk,
            task,
        ] {
            assert!(
                (*o).m_rc == 0 && is_read_only(o.addr()),
                "tag {}",
                lean_ptr_tag(o)
            );
        }
        assert!(is_read_only(mpz_limbs(its(3)).as_ptr().addr()));
        assert_eq!(put(o), o);
        assert_eq!(put(lean_box(3)), lean_box(3));
        // (the control: as it was made anybody could)
        let made = ctor(&[], 1);
        assert!(!cfg!(target_os = "linux") || !is_read_only(made.addr()));
        lean_dec(made);
    }
}

/// spec 010 FR64: what's asked for one after the other lies one behind the other, a long list takes no stack, whichever of its fields goes on, and one that's larger than all that's asked of the system at once has its place, too.
#[test]
fn they_lie_one_behind_the_other() {
    let _one = alone();
    std::thread::Builder::new()
        .stack_size(256 << 10)
        .spawn(|| {
            // SAFETY: as above.
            unsafe {
                let mut list = lean_box(0);
                for i in 0..100_000 {
                    list = ctor(&[lean_box(i), list], 0);
                }
                let bytes = || slean_rt_core::alloc::heap_stats().for_good;
                let before = bytes();
                let (mut at, mut near) = (put(list), 0);
                assert_eq!(bytes() - before, 32 * 100_000);
                for i in (0..100_000).rev() {
                    assert_eq!(lean_ctor_get(at, 0), lean_box(i));
                    let next = lean_ctor_get(at, 1);
                    near += usize::from(next.addr() == at.addr() + 32);
                    at = next;
                }
                // (all but the last one, and where a new stretch begins)
                assert!(near >= 99_990, "{near}");
                let mut list = lean_box(0);
                for i in 0..100_000 {
                    list = ctor(&[list, lean_box(i)], 0);
                }
                let mut at = put(list);
                for i in (0..100_000).rev() {
                    assert_eq!((lean_ctor_get(at, 1), (*at).m_rc), (lean_box(i), 0));
                    at = lean_ctor_get(at, 0);
                }
                let large = lean_alloc_sarray(1, 9 << 20, 9 << 20);
                lean_sarray_cptr(large).write_bytes(7, 9 << 20);
                let large = put(large);
                assert!(is_read_only(large.addr()) && is_read_only(large.addr() + (9 << 20)));
                assert_eq!(lean_sarray_cptr(large).add((9 << 20) - 1).read(), 7);
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

/// spec 003 FR33: threads that put some there at the same moment, more than one stretch has room for: each is whole.
#[test]
fn threads_put_some_there_side_by_side() {
    let _one = alone();
    std::thread::scope(|s| {
        for t in 0..8u64 {
            s.spawn(move || {
                let new = |i: u64| {
                    let fields = vec![lean_box(i as usize); (i % 60) as usize];
                    // SAFETY: a fresh object.
                    unsafe { put(ctor(&fields, i << 8 | t)).addr() }
                };
                let all: Vec<usize> = (0..20_000).map(new).collect();
                for (i, &o) in all.iter().enumerate() {
                    // SAFETY: an object that's never freed.
                    unsafe {
                        let (o, n) = (o as *mut lean_object, i % 60);
                        let slots = lean_ctor_obj_cptr(o);
                        assert!((0..n).all(|k| *slots.add(k) == lean_box(i)));
                        assert_eq!(slots.add(n).cast::<u64>().read(), (i as u64) << 8 | t);
                    }
                }
            });
        }
    });
}

/// spec 003 FR33: a process that came out of this one by a `fork` has what was there, and what each of the two puts there then isn't in the other's way.
#[test]
#[cfg(target_os = "linux")]
fn both_processes_go_on() {
    let _one = alone();
    // SAFETY: fresh objects, and a process that runs this and ends.
    unsafe {
        let before = put(text("before"));
        assert!(is_there());
        let is_right = |mine: &str| {
            let all: Vec<_> = (0..1000)
                .map(|i| (put(ctor(&[], i)), put(text(mine))))
                .collect();
            libc::usleep(50_000);
            let word = |o| lean_ctor_obj_cptr(o).cast::<u64>().read();
            is_text(before, "before")
                && all.iter().enumerate().all(|(i, &(n, s))| {
                    word(n) == i as u64 && is_text(s, mine) && is_read_only(s.addr())
                })
        };
        let child = libc::fork();
        if child == 0 {
            let right =
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| is_right("child")));
            libc::_exit(i32::from(!matches!(right, Ok(true))));
        }
        let here = is_right("parent");
        let mut how = 0;
        libc::waitpid(child, &mut how, 0);
        assert!(here && how == 0, "{how}");
    }
}

/// spec 003 FR33: one whose contents change doesn't come there, nor what's made where all is closed at its end.
#[test]
fn what_changes_does_not_come_there() {
    let _one = alone();
    // SAFETY: a fresh reference, given up.
    let ended =
        std::panic::catch_unwind(|| unsafe { put(lean_alloc_closure(std::ptr::null_mut(), 2, 0)) });
    assert!(ended.is_err());
    assert!(
        is_there()
            && !slean_rt_core::alloc::persistent(slean_rt_core::making::Of::file(0), is_there)
    );
}

/// spec 003 FR33: where the system refuses that memory, as the process may have no file open, an object is read-only all the same, and all that it has.
#[test]
#[cfg(target_os = "linux")]
fn it_is_read_only_where_the_system_refuses() {
    use std::io::Read as _;
    let _one = alone();
    // SAFETY: fresh objects of this thread, and a process that runs this and ends.
    unsafe {
        let child = libc::fork();
        if child == 0 {
            let right = std::panic::catch_unwind(|| {
                let mut maps = std::fs::File::open("/proc/self/maps").unwrap();
                let none = libc::rlimit {
                    rlim_cur: 0,
                    rlim_max: 0,
                };
                assert_eq!(libc::setrlimit(libc::RLIMIT_NOFILE, &none), 0);
                assert!(!is_there());
                let o = put(ctor(&[text("one"), ctor(&[text("two")], 2)], 1));
                let (one, other) = (lean_ctor_get(o, 0), lean_ctor_get(o, 1));
                let two = lean_ctor_get(other, 0);
                assert!(is_text(one, "one") && is_text(two, "two"));
                let mut says = String::new();
                maps.read_to_string(&mut says).unwrap();
                assert!(
                    [o, one, other, two]
                        .iter()
                        .all(|o| is_read_only_by(&says, o.addr()))
                );
            });
            libc::_exit(i32::from(right.is_err()));
        }
        let mut how = 0;
        libc::waitpid(child, &mut how, 0);
        assert_eq!(how, 0);
    }
}
