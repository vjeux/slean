//! The objects that an import makes and somebody fills later (`slean_rt_core::given`): of a binary of its own, since it goes by what the system says of the process's memory.
//! (Not in a `memcheck` build, which has objects of this kind as well, but asks another allocator for most.)

use slean_rt_core::given::{arrays, fill, fill_two, three};
use slean_rt_core::lean::{
    lean_array_get_core, lean_array_size, lean_box, lean_ctor_get, lean_object,
};
use std::sync::Mutex;

/// Whether the process may write at `p`.
#[cfg(target_os = "linux")]
fn writable(p: usize) -> bool {
    let maps = std::fs::read_to_string("/proc/self/maps").unwrap();
    let of = |line: &str| {
        let mut words = line.split(' ');
        let (from, to) = words.next()?.split_once('-')?;
        let [from, to] = [from, to].map(|at| usize::from_str_radix(at, 16).unwrap());
        let access = words.next()?;
        (from <= p && p < to).then(|| access.starts_with("rw"))
    };
    maps.lines().find_map(of).expect("mapped memory")
}

fn elements(o: usize) -> Vec<usize> {
    let o = o as *mut lean_object;
    // SAFETY: an array that's never freed, of numbers.
    unsafe {
        (0..lean_array_size(o))
            .map(|i| lean_array_get_core(o, i).addr() >> 1)
            .collect()
    }
}

/// spec 003 FR33: where an array lies that gets its elements later nobody can write, before it has them as little as after, one over many pages too. A second time nothing is written.
#[test]
#[cfg(target_os = "linux")]
fn what_is_given_later_is_read_only_before_and_after() {
    let room = [1, 3, 5000, 0, 200_000, 7];
    let made: Vec<usize> = arrays(&room).into_iter().map(|o| o.addr()).collect();
    let last = |i: usize| made[i] + 24 + 8 * room[i].max(1) - 1;
    let is_closed = |i: usize| !writable(made[i]) && !writable(last(i));
    assert!((0..room.len()).all(|i| is_closed(i) && elements(made[i]).is_empty()));
    slean_rt_core::alloc::close();
    for (i, &n) in room.iter().enumerate().filter(|(_, n)| **n != 0) {
        for nth in 0..2 {
            let its = (0..n).map(|k| lean_box(10 * k + i));
            // SAFETY: one of those arrays, and numbers.
            let wrote = unsafe { fill(made[i] as *mut lean_object, its) };
            assert_eq!(wrote, nth == 0);
        }
        assert!((0..room.len()).all(is_closed), "after array {i}");
        assert_eq!(
            elements(made[i]),
            (0..n).map(|k| 10 * k + i).collect::<Vec<_>>()
        );
    }
}

/// The same of an object whose first two fields are given later, and of what stands behind its last one.
#[test]
#[cfg(target_os = "linux")]
fn an_object_s_fields_that_are_given_later_are_read_only_before_and_after() {
    let mut data = 5u64;
    // SAFETY: numbers, and an external object whose class nobody asks for.
    let o = unsafe {
        three(
            7,
            [lean_box(1), lean_box(0)],
            std::ptr::null_mut(),
            (&raw mut data).cast(),
        )
    };
    // SAFETY: a live object with three fields.
    let field = |i| unsafe { lean_ctor_get(o, i) };
    assert!(!writable(o.addr()) && !writable(field(2).addr()));
    assert_eq!([field(0), field(1)], [lean_box(1), lean_box(0)]);
    // SAFETY: that object, and numbers.
    unsafe { fill_two(o, [lean_box(1), lean_box(9)]) };
    assert_eq!([field(0), field(1)], [lean_box(1), lean_box(9)]);
    assert!(!writable(o.addr()) && !writable(o.addr() + 31));
}

/// spec 003 FR33: threads that make arrays of all lengths at the same moment, one that needs more memory than is asked for at once among them: no two have a place in common.
#[test]
fn threads_make_side_by_side() {
    let all: Vec<(usize, usize)> = std::thread::scope(|s| {
        let made = |t: usize| {
            let mut its = Vec::new();
            for i in 0..2000 {
                let room = [1 + (7 * i + t) % 40, 3];
                let room = if i == 1000 && t % 4 == 0 {
                    [700_000, 3]
                } else {
                    room
                };
                its.extend(
                    arrays(&room)
                        .into_iter()
                        .zip(room)
                        .map(|(o, n)| (o.addr(), n)),
                );
            }
            its
        };
        let threads: Vec<_> = (0..8).map(|t| s.spawn(move || made(t))).collect();
        threads
            .into_iter()
            .flat_map(|t| t.join().unwrap())
            .collect()
    });
    for (nth, &(o, n)) in all.iter().enumerate() {
        // SAFETY: one of those arrays, and numbers.
        assert!(unsafe { fill(o as *mut lean_object, (0..n).map(|k| lean_box(nth + k))) });
    }
    for (nth, &(o, n)) in all.iter().enumerate() {
        assert!(elements(o).into_iter().eq(nth..nth + n), "array {nth}");
    }
}

/// spec 003 FR33: threads that make some and fill others at the same moment: each array has its own elements in the end, whoever comes to it, and nothing can be written.
#[test]
#[cfg(target_os = "linux")]
fn threads_fill_and_make_side_by_side() {
    let all: Vec<usize> = arrays(&[9; 4000]).into_iter().map(|o| o.addr()).collect();
    let more = Mutex::new(Vec::new());
    std::thread::scope(|s| {
        for t in 0..8 {
            let (all, more) = (&all, &more);
            s.spawn(move || {
                // (two threads come to each)
                for (i, &p) in all.iter().enumerate().filter(|(i, _)| i % 4 == t % 4) {
                    // SAFETY: one of those arrays, and numbers.
                    unsafe { fill(p as *mut lean_object, (0..9).map(|k| lean_box(i + k))) };
                    if i % 64 == t {
                        let new = arrays(&[2, 3]).into_iter().map(|o| o.addr());
                        more.lock().unwrap().extend(new);
                        slean_rt_core::alloc::close();
                    }
                }
            });
        }
    });
    for (i, &p) in all.iter().enumerate() {
        assert_eq!(elements(p), (0..9).map(|k| i + k).collect::<Vec<_>>());
    }
    let more = more.into_inner().unwrap();
    assert!(!more.is_empty() && more.iter().all(|&p| elements(p).is_empty()));
    assert!(!all.iter().chain(&more).any(|&p| writable(p)));
}
