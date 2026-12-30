//! spec 031 FR147: when another module of a build begins. The module is included on its own; what processes hold and what the machine has is said here.

#[path = "../src/build/room.rs"]
mod room;

use room::{Holds, Room};
use slean_base::imported::{Imported, Said};

const MIB: u64 = 1 << 20;

/// A build's own process with `own` MiB of its own, and `files` MiB of files.
fn holds(own: u64, files: u64) -> Holds {
    let (own, files) = (own * MIB, files * MIB);
    Holds {
        own,
        files,
        most: own + files,
    }
}

/// A build whose own process holds what a test says.
struct Build {
    room: Room,
    files: u64,
}

impl Build {
    fn new(at_once: usize) -> Build {
        let room = Room::new(at_once);
        Build { room, files: 100 }
    }

    fn holds(&mut self, own: u64) {
        self.room
            .looks(holds(own, self.files), |_| None, |_| Said::NotYet);
    }

    /// A module begins where that many MiB are available.
    fn begins(&mut self, available: u64) -> Option<u64> {
        let module = self.room.comes();
        let begins = self.room.begins(module, || available * MIB);
        begins.then_some(module)
    }

    /// The least MiB that have to be available for another one to begin, or for the module `apart` to go on in a process of its own, which imports so many modules.
    fn wants(&self, apart: Option<(u64, u64)>) -> u64 {
        let goes = |mib: &u64| {
            let mut build = Build {
                room: self.room.clone(),
                files: self.files,
            };
            match apart {
                Some((module, imports)) => {
                    build.room.goes_apart(module, Some(imports), || mib * MIB)
                }
                None => build.begins(*mib).is_some(),
            }
        };
        (0..1 << 20).find(goes).unwrap()
    }
}

/// A module begins where as much is available as it and those at work are still to take, if each takes what the last ones took on average, and what the largest took more
/// than that, times the root of their number. Before one has ended, each is taken to take what the build held as the first came. One begins whatever there is where no
/// other is at work.
#[test]
fn a_module_begins_where_there_is_room_for_what_the_last_ones_took() {
    let mut b = Build::new(2);
    b.holds(50);
    let first = b.begins(0).expect("the only one");
    assert_eq!(b.wants(None), 50 + 50);
    b.holds(80);
    assert_eq!(b.wants(None), 20 + 50, "30 fell to it");
    let second = b.begins(70).unwrap();
    // Both grow by 300 together, then the first ends: it took 30 and 150.
    b.holds(380);
    b.room.ends(first);
    assert_eq!(b.wants(None), 30 + 180, "the second took 150");
    let [_, _] = [0, 0].map(|_| b.begins(9999).unwrap());
    assert_eq!(b.wants(None), 30 + 180 + 180 + 180, "they have nothing yet");
    b.holds(380 + 150);
    // (50 fell to each: 200, 50 and 50. The first one's 20 more than usual count twice for four)
    assert_eq!(b.wants(None), 130 + 130 + 180 + 2 * 20);
    // The second ends with these: 190 is usual then. What's given back changes nothing.
    b.room.ends(second);
    b.holds(200);
    let _ = b.begins(9999).unwrap();
    assert_eq!(b.wants(None), 140 + 140 + 190 + 190 + 2 * 10);
}

/// Those that ended last say what's usual, the largest of all how much more it may be.
#[test]
fn the_largest_is_never_forgotten() {
    let mut b = Build::new(2);
    let mut one = |mib: u64| {
        let module = b.begins(0).expect("nobody is at work");
        b.holds(0);
        b.holds(mib);
        b.room.ends(module);
        b.holds(0);
        let mut others = b.room.clone();
        let other = others.comes();
        others.has_begun(other);
        let b = Build {
            room: others,
            ..Build::new(2)
        };
        // (one that's at work, and the next: four times the excess squared is what two have squared twice)
        b.wants(None)
    };
    assert_eq!(one(400), 400 + 400);
    assert_eq!(one(200), 300 + 300 + 142, "100 more, for two");
    for _ in 0..3 {
        one(10);
    }
    assert_eq!(one(10), 10 + 10 + 552, "390 more, for two");
}

/// What a module gives back and takes again, over and over, is counted once.
#[test]
fn what_is_taken_again_counts_once() {
    let mut b = Build::new(4);
    b.holds(1000);
    let module = b.begins(0).unwrap();
    for _ in 0..20 {
        b.holds(1300);
        b.holds(900);
    }
    b.room.ends(module);
    b.begins(0).unwrap();
    assert_eq!(b.wants(None), 2 * 400, "from 900 to 1300");
}

/// What a build held between two looks, and gave back before the second, counts where it was more than ever before: the system tells that.
#[test]
fn what_was_held_between_two_looks_counts() {
    let mut b = Build::new(4);
    b.holds(50);
    let module = b.begins(0).unwrap();
    let now = Holds {
        most: 1100 * MIB,
        ..holds(60, 100)
    };
    b.room.looks(now, |_| None, |_| Said::NotYet);
    b.room.ends(module);
    b.begins(0).unwrap();
    assert_eq!(b.wants(None), 2 * 950);
}

/// Modules whose `lean`s are processes of their own: what each holds, as the system and the process itself say it.
struct Processes {
    build: Build,
    /// Of each process the MiB that it holds and, once its imports are there, their number and the MiB that these hold.
    all: std::collections::BTreeMap<u32, (u64, Option<(u64, u64)>)>,
}

impl Processes {
    fn new(at_once: usize, own: u64) -> Processes {
        let mut build = Build::new(at_once);
        build.holds(own);
        Processes {
            build,
            all: Default::default(),
        }
    }

    /// A module that imports so many modules besides Lean's comes: whether it goes on in a process of its own, where that many MiB are available.
    fn goes(&mut self, imports: u64, available: u64) -> Option<u32> {
        let module = self.build.room.comes();
        self.build.room.has_begun(module);
        let goes = self
            .build
            .room
            .goes_apart(module, Some(imports), || available * MIB);
        if !goes {
            self.build.room.ends(module);
            return None;
        }
        self.begins(module)
    }

    fn begins(&mut self, module: u64) -> Option<u32> {
        let pid = u32::try_from(module).unwrap();
        self.build.room.is_apart(module, pid);
        self.all.insert(pid, (1, None));
        Some(pid)
    }

    /// The process `pid` holds so much now, and has said that of its imports.
    fn holds(&mut self, pid: u32, mib: u64, there: Option<(u64, u64)>) {
        self.all.insert(pid, (mib, there));
        let of = |pid| Some(self.all.get(&pid)?.0 * MIB);
        let says = |pid| match self.all.get(&pid) {
            Some((_, Some((modules, own)))) => Said::Is(Imported {
                own: own * MIB,
                modules: *modules,
            }),
            _ => Said::NotYet,
        };
        let own = holds(100, 100);
        self.build.room.looks(own, of, says);
    }

    fn ends(&mut self, pid: u32) {
        self.all.remove(&pid);
        self.build.room.ends(pid.into());
    }

    /// The least MiB that have to be available for another one that imports so many.
    fn wants(&self, imports: u64) -> u64 {
        let goes = |mib: &u64| {
            let mut room = self.build.room.clone();
            let module = room.comes();
            room.has_begun(module);
            room.goes_apart(module, Some(imports), || mib * MIB)
        };
        (0..1 << 20).find(goes).unwrap_or(u64::MAX)
    }
}

/// GitHub #68: 18 modules that each `import Mathlib`, whose `lean`s are processes of their own, on a Mac with 18 processors and 64 GB, 50 of them available. Each holds
/// 6.35 GB once its imports are there, 3 s after it began. (Red first: all 18 had begun within a second, and grew together.) Nobody begins beside the first one until that has
/// said what its imports hold; from then on as many begin as have room, and the others as these end.
#[test]
fn processes_that_import_much_begin_as_they_have_room() {
    const HOLDS: u64 = 6_500;
    const MATHLIB: u64 = 8_706;
    const ALL: u64 = MATHLIB + 2_419;
    let mut its = Processes::new(18, 400);
    // Of each the time at which it began. It takes 3 s to import and 20 more.
    let mut at_work: Vec<(u32, u64)> = Vec::new();
    let (mut left, mut most, mut most_held) = (18, 0, 0);
    let mut begun_at = Vec::new();
    for now in 0..1000 {
        for (pid, since) in at_work.clone() {
            let (took, there) = (now - since, Some((ALL, HOLDS)));
            match took {
                0..30 => its.holds(pid, HOLDS * took / 30, None),
                30..230 => its.holds(pid, HOLDS + took, there),
                _ => {
                    its.ends(pid);
                    at_work.retain(|(other, _)| *other != pid);
                }
            }
        }
        let held = |its: &Processes| its.all.values().map(|its| its.0).sum::<u64>();
        most_held = most_held.max(held(&its));
        while left > 0 {
            let available = 50_000 - held(&its);
            let Some(pid) = its.goes(MATHLIB, available) else {
                break;
            };
            at_work.push((pid, now));
            begun_at.push(now);
            left -= 1;
        }
        most = most.max(at_work.len());
    }
    assert!(left == 0 && at_work.is_empty(), "{left} left");
    assert_eq!(begun_at[..2], [0, 30], "the second one knows");
    assert!((6..=7).contains(&most), "{most} at once");
    assert!(most_held <= 50_000, "{most_held} MiB");
    let first_round = begun_at.iter().filter(|at| **at <= 30).count();
    assert_eq!(
        first_round, most,
        "as many as have room at once: {begun_at:?}"
    );
}

/// What one's imports hold goes by how many modules these are: as much for each as those of the next larger one that has said it.
#[test]
fn what_imports_hold_goes_by_how_many_they_are() {
    let mut its = Processes::new(18, 0);
    // One that imports `Init` alone, 1,000 modules.
    let small = its.goes(0, 0).unwrap();
    assert_eq!(its.wants(0), u64::MAX, "it hasn't said it");
    its.holds(small, 500, Some((1_000, 500)));
    assert_eq!(its.wants(0), 500);
    assert_eq!(its.wants(1_000), 2 * 2 * 500, "a guess");
    assert_eq!(its.wants(8_000), 9 * 9 * 500);
    let large = its.goes(8_000, 50_000).unwrap();
    assert_eq!(its.wants(0), 500 + 40_500, "what that one is still to hold");
    // It has 10,000: more of Lean's own library, too.
    its.holds(large, 6_000, Some((10_000, 6_000)));
    assert_eq!(its.wants(8_000), 6_000);
    assert_eq!(
        its.wants(3_000),
        3_000,
        "5,000 with 2,000 of Lean's, of 10,000"
    );
    assert_eq!(its.wants(0), 500, "one of these has said it itself");
    let needs = its.build.room.needs(Some(None));
    assert_eq!(needs, 6_000 * MIB, "nobody knows how many: the largest's");
    // What they take on top of their imports is what the last ones took.
    its.holds(large, 7_000, None);
    its.ends(large);
    assert_eq!(
        its.wants(8_000),
        6_000 + 1_000 + 1_000,
        "the small one's, too"
    );
    its.ends(small);
    let needs = its.build.room.needs(Some(Some(8_000)));
    assert_eq!(needs, 6_000 * MIB + 500 * MIB + 500 * MIB);
}

/// A guess that's wrong is wrong for all that go by it: the more there are, the more it takes. (Red first, on a machine with 18 processors and 64 GB: six modules that import `Init`
/// alone held 136 MiB each, by which 12 with Mathlib were taken to hold 2.7 GB each; they all began, held 6, and the machine had no memory left.) Small steps up hold nobody up.
#[test]
fn few_go_by_a_guess_and_the_others_once_it_s_said() {
    let begin = |its: &mut Processes, imports: &dyn Fn(u64) -> u64, available: u64| {
        let mut all = Vec::new();
        while let Some(pid) = its.goes(imports(all.len() as u64), available) {
            all.push(pid);
            if all.len() == 18 {
                break;
            }
        }
        all
    };
    let with = |modules: u64, own: u64| {
        let mut its = Processes::new(18, 0);
        let first = its.goes(modules - 1_000, 0).unwrap();
        its.holds(first, own, Some((modules, own)));
        its.ends(first);
        its
    };
    // Of 62,000 MiB: one with Mathlib is taken to hold 10 times 1,360, and two 136,000 each.
    let mut its = with(1_000, 136);
    let begun = begin(&mut its, &|_| 9_000, 62_000);
    assert_eq!(begun.len(), 1);
    for pid in &begun {
        its.holds(*pid, 6_000, Some((10_000, 6_000)));
    }
    let more = begin(&mut its, &|_| 9_000, 62_000 - 6_000);
    assert_eq!(more.len(), 9, "and now they know");
    // Each has one module more than the one before.
    let mut its = with(10_000, 3_000);
    assert_eq!(begin(&mut its, &|n| 9_001 + n, 62_000).len(), 18);
}

/// One that ends before its imports are there says nothing, and the next one begins. Of one that can't say what its imports hold, what it held counts.
#[test]
fn one_that_says_nothing_holds_nobody_up() {
    let mut its = Processes::new(4, 300);
    let first = its.goes(10, 0).unwrap();
    its.holds(first, 200, None);
    assert_eq!(its.goes(10, 9_999), None);
    its.ends(first);
    let next = its.goes(10, 0).unwrap();
    let never = |_: u32| Said::Never;
    its.build
        .room
        .looks(holds(100, 100), |_| Some(2_000 * MIB), never);
    assert_eq!(
        its.wants(10),
        2_000 + 300 + 300,
        "and 300 as the first came"
    );
    its.ends(next);
}

/// One that others wait for has a process of its own whatever there is, before the first one has said anything too, and is counted as any other.
#[test]
fn one_that_others_wait_for_goes_apart_without_room() {
    let mut its = Processes::new(4, 100);
    let first = its.goes(1_000, 0).unwrap();
    let must = its.build.room.comes();
    its.build.room.has_begun(must);
    assert!(
        !its.build
            .room
            .clone()
            .goes_apart(must, Some(1_000), || u64::MAX)
    );
    its.build.room.has_gone_apart(must, Some(1_000));
    let must = its.begins(must).unwrap();
    its.holds(must, 300, Some((2_000, 300)));
    // The first one's imports are still to come, 299 MiB, and 100 each for what they take on top.
    assert_eq!(its.wants(1_000), 299 + 300 + 100 + 100 + 100);
    its.ends(must);
    its.ends(first);
}

/// One that has begun here goes on in a process of its own once there's room for that, and doesn't count here any more. Both kinds are counted side by side.
#[test]
fn a_module_that_began_here_goes_on_in_a_process_of_its_own() {
    let mut b = Build::new(4);
    b.holds(500);
    let [a, c] = [9999; 2].map(|available| b.begins(available).unwrap());
    // Nobody has said what imports hold: as much as the build's own process does. `c` may take 500 here.
    assert_eq!(b.wants(Some((a, 100))), 500 + 500 + 500);
    assert!(!b.room.goes_apart(a, Some(100), || 1499 * MIB));
    assert!(b.room.goes_apart(a, Some(100), || 1500 * MIB));
    b.room.is_apart(a, 7);
    assert!(b.room.has_any_apart());
    // `c` waits to hear what `a`'s imports hold, not for room: one that came later may begin here, where there's room for it, and for what those two and `a`'s imports take.
    assert!(!b.room.goes_apart(c, Some(100), || u64::MAX));
    assert_eq!(b.wants(None), 500 + 500 + 500);
    let of = |_: u32| Some(200 * MIB);
    let says = |_: u32| {
        Said::Is(Imported {
            own: 200 * MIB,
            modules: 1_000,
        })
    };
    b.room.looks(holds(500, 100), of, says);
    // (`c` waits, and takes nothing here any more)
    assert_eq!(b.wants(None), 500 + 500, "and what `a` takes on top");
    assert_eq!(b.wants(Some((c, 100))), 200 + 500 + 500);
    b.room.ends(a);
    b.room.ends(c);
    assert!(!b.room.has_any_apart());
}

/// Whoever came first goes first, also where there'd be room for one that came later.
#[test]
fn modules_go_in_the_order_in_which_they_came() {
    let mut b = Build::new(4);
    b.holds(500);
    let a = b.begins(0).unwrap();
    let c = b.begins(1000).unwrap();
    assert!(!b.room.goes_apart(a, Some(0), || 999 * MIB));
    let last = b.room.comes();
    assert!(!b.room.is_next(last));
    assert!(!b.room.begins(last, || 9999 * MIB), "`a` came before");
    b.room.ends(c);
    assert!(b.room.goes_apart(a, Some(0), || 0), "nobody is at work");
    assert!(b.room.is_next(last));
    assert!(b.room.begins(last, || 9999 * MIB));
    // One that somebody waits for begins in any case.
    let must = b.room.comes();
    b.room.has_begun(must);
    assert!(!b.begins(0).is_some());
}
