//! spec 002 FR34: what is made of a list is made in the list's own cells, and the lists that share
//! some of them stay as they were.

use lean_obj::{LString, Nat, Obj, Value};
use lean_types::{List, ListApi};
// The runtime's big-number C entries, which lean-obj's `Nat` calls, linked into the test binary.
use slean_rt_full as _;

// Init is not linked: the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
pub extern "C" fn lean_io_eprintln(
    _s: *mut slean_rt::lean::lean_object,
) -> *mut slean_rt::lean::lean_object {
    slean_rt::lean::lean_box(0)
}

fn list(v: &[usize]) -> List<Nat> {
    List::from_vec(v.iter().map(|&n| Nat::small(n)).collect())
}

fn nums(l: &List<Nat>) -> Vec<usize> {
    l.iter().map(|n| n.to_small().expect("small")).collect()
}

fn cells(l: &List<Nat>) -> Vec<usize> {
    let mut at = l.as_obj();
    let mut cells = Vec::new();
    while let Some(c) = at.ctor() {
        cells.push(at.addr());
        at = c.field(1);
    }
    cells
}

/// A list `[0, …, n-1]` whose cells are its own, or from the `shared`th on another list's too (which
/// is returned), of any count a cell has: single-threaded, multi-threaded or persistent.
fn forms(n: usize) -> Vec<(List<Nat>, List<Nat>)> {
    let numbers: Vec<usize> = (0..n).collect();
    let mut forms = vec![(list(&numbers), List::nil())];
    for shared in 0..n {
        for mark in 0..3 {
            let tail = list(&numbers[shared..]);
            match mark {
                0 => {}
                1 => drop(lean_obj::Shared::new(tail.clone())),
                _ => tail.as_obj().mark_persistent(),
            }
            let l = numbers[..shared]
                .iter()
                .rev()
                .fold(tail.clone(), |l, &n| List::cons(Nat::small(n), l));
            forms.push((l, tail));
        }
    }
    forms
}

#[test]
fn a_list_is_changed_in_its_own_cells_only() {
    for n in [0, 1, 2, 5] {
        let numbers: Vec<usize> = (0..n).collect();
        type Op = fn(List<Nat>) -> List<Nat>;
        let ops: [(&str, Op, fn(&[usize]) -> Vec<usize>); 6] = [
            (
                "reversed",
                |l| l.reverse_onto(list(&[7, 8])),
                |v| v.iter().rev().copied().chain([7, 8]).collect(),
            ),
            (
                "appended",
                |l| l.filter_map_onto(Some, list(&[7, 8])),
                |v| v.iter().copied().chain([7, 8]).collect(),
            ),
            (
                "mapped",
                |l| {
                    l.filter_map_onto(
                        |n: Nat| Some(Nat::small(n.to_small().unwrap() * 3)),
                        List::nil(),
                    )
                },
                |v| v.iter().map(|n| n * 3).collect(),
            ),
            (
                "filtered",
                |l| {
                    l.filter_map_onto(
                        |n: Nat| (n.to_small().unwrap() % 2 == 1).then_some(n),
                        List::nil(),
                    )
                },
                |v| v.iter().copied().filter(|n| n % 2 == 1).collect(),
            ),
            (
                "emptied",
                |l| l.filter_map_onto(|_| None, List::nil()),
                |_| vec![],
            ),
            (
                "without its first",
                |l| l.filter_map_onto(|n: Nat| (n.to_small() != Some(0)).then_some(n), list(&[9])),
                |v| v.iter().copied().skip(1).chain([9]).collect(),
            ),
        ];
        for (name, op, want) in ops {
            for (l, other) in forms(n) {
                let (held, at) = (nums(&other), cells(&other));
                let own = &cells(&l)[..n - at.len()].to_vec();
                let r = op(l);
                assert_eq!(nums(&r), want(&numbers), "{name}");
                assert_eq!((nums(&other), cells(&other)), (held, at.clone()), "{name}");
                // no cell of the other list's in it, and as many of its own as it can use
                let made = cells(&r);
                assert!(
                    made.iter().all(|c| !at.contains(c)),
                    "{name}: another's cell"
                );
                let used = made.iter().filter(|c| own.contains(c)).count();
                let kept = want(&numbers[..own.len()]).len() - want(&[]).len();
                // (a cell given up can be the next one made)
                assert!(used >= kept, "{name}: {used} cells used again, not {kept}");
            }
        }
    }
}

/// spec 002 FR34: what stands before a list leaves it the list that it is, as Lean's `++` does its right side: its own cells, none
/// of them copied, so a step that puts one element before a long rest takes no longer for the rest's length.
#[test]
fn what_is_put_before_a_list_leaves_it_as_it_is() {
    for (_, tail) in forms(4) {
        let l = List::from_vec_onto(vec![Nat::small(8), Nat::small(9)], tail.clone());
        assert_eq!(nums(&l), [vec![8, 9], nums(&tail)].concat());
        assert_eq!(cells(&l)[2..], cells(&tail));
        assert_eq!(
            cells(&List::from_vec_onto(vec![], tail.clone())),
            cells(&tail)
        );
    }
}

/// Each element is held as often as before once the list made of it is gone, whether its cells were
/// its own or shared.
#[test]
fn elements_are_held_once() {
    let words: Vec<LString> = ["a", "b", "c", "d"].map(LString::new).to_vec();
    let counts = || words.iter().map(|w| w.as_obj().rc()).collect::<Vec<_>>();
    let l = || List::<LString>::from_vec(words.clone());
    let before = counts();
    drop(l().reverse_onto(l()));
    drop(l().filter_map_onto(Some, l()));
    drop(l().filter_map_onto(|w: LString| (w.as_str() != "b").then_some(w), List::nil()));
    drop(l().filter_map_onto(|_| Some(Obj::boxed(1)), List::nil()));
    let kept = l();
    drop(kept.clone().reverse_onto(kept.clone()));
    drop(kept.clone().filter_map_onto(Some, kept.clone()));
    drop(List::cons(LString::new("e"), kept.clone()).filter_map_onto(Some, kept.clone()));
    drop(kept);
    assert_eq!(counts(), before);
}

/// A function that unwinds in the middle leaves a list that can be freed.
#[test]
fn a_panic_in_the_middle_frees_the_list() {
    let words: Vec<LString> = ["a", "b", "c"].map(LString::new).to_vec();
    let before: Vec<_> = words.iter().map(|w| w.as_obj().rc()).collect();
    for shared in [false, true] {
        let l = List::<LString>::from_vec(words.clone());
        let held = shared.then(|| l.clone());
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            l.filter_map_onto(
                |w: LString| {
                    assert!(w.as_str() != "b", "stop");
                    Some(w)
                },
                List::nil(),
            )
        }));
        assert!(r.is_err());
        drop(held);
    }
    let after: Vec<_> = words.iter().map(|w| w.as_obj().rc()).collect();
    assert_eq!(after, before);
}
