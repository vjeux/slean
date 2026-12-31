//! spec 044 FR28, spec 010 FR116: an import builds the same maps on several threads as on its own
//! one, and an import in a process whose sessions have all places starts, ends and wakes no thread.

use slean_base::name;
use slean_olean::closure::{in_library, open_closure};
use slean_olean_abi::externs::lean_compacted_region_read;
use slean_olean_abi::import::{Life, build_maps};
// Lean's Init ports: what the runtime takes from Init.
use slean_init as _;
use slean_rt::lean::*;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::path::{Path, PathBuf};
use std::sync::Barrier;

/// The maps of a file that runs beside others.
const BESIDE_OTHERS: Life = Life::Shared { with_others: true };

fn lib_lean() -> PathBuf {
    let stock = slean_test_env::stock_toolchain().unwrap_or_else(|e| panic!("{e}"));
    stock.join("lib/lean")
}

fn parts(base: &Path) -> Vec<PathBuf> {
    let mut v = vec![base.to_path_buf()];
    for ext in ["olean.server", "olean.private"] {
        let p = base.with_extension(ext);
        if p.exists() {
            v.push(p);
        }
    }
    v
}

/// The root of a module's last part (its private data), its parts read as
/// `readModuleDataPartsOfMod` reads them.
unsafe fn read_module(files: &[PathBuf]) -> *mut lean_object {
    unsafe {
        let mut regions: Vec<*mut lean_object> = Vec::new();
        let mut root = lean_box(0);
        for f in files {
            let deps = lean_alloc_array(regions.len(), regions.len());
            for (i, &r) in regions.iter().enumerate() {
                lean_inc(r);
                *lean_array_cptr(deps).add(i) = r;
            }
            let name = mk_string(f.to_str().unwrap());
            let r = lean_compacted_region_read(name, deps);
            assert!(lean_io_result_is_ok(r), "reading {}", f.display());
            let pair = lean_io_result_get_value(r);
            root = lean_ctor_get(pair, 0);
            let region = lean_ctor_get(pair, 1);
            lean_inc(region);
            regions.push(region);
            lean_dec(name);
            lean_dec(deps);
        }
        root
    }
}

/// The desks' threads: their ids, and what the system says of how long and how often each has run. (One that's only woken for something shows there, too: as
/// long as others sleep, none is started.) None where the system says nothing of it: on all but Linux.
fn threads() -> Vec<(String, String)> {
    if cfg!(not(target_os = "linux")) {
        return Vec::new();
    }
    let all = std::fs::read_dir("/proc/self/task").unwrap();
    let of = |e: std::io::Result<std::fs::DirEntry>| {
        let e = e.unwrap();
        let says = |what| std::fs::read_to_string(e.path().join(what)).unwrap_or_default();
        let id = e.file_name().to_string_lossy().into_owned();
        (says("comm").trim() == "slean-desk").then(|| (id, says("schedstat")))
    };
    let mut v: Vec<_> = all.filter_map(of).collect();
    v.sort();
    v
}

/// The same, once all of them sleep: those that were at something before are on their way there.
fn threads_asleep() -> Vec<(String, String)> {
    for _ in 0..500 {
        let before = threads();
        std::thread::sleep(std::time::Duration::from_millis(20));
        if threads() == before {
            return before;
        }
    }
    panic!("the desks' threads have nothing to do, and don't sleep");
}

/// `f` with all of the process's `n` places taken, as sessions take them (`desks::occupies`): each by a thread of its own, which has one however often it asks.
fn budget_taken<R>(n: usize, f: impl FnOnce() -> R) -> R {
    let (all, over) = (Barrier::new(n + 1), Barrier::new(n + 1));
    let holds = || {
        slean_base::desks::occupies(|| {
            all.wait();
            over.wait();
        })
    };
    std::thread::scope(|s| {
        (0..n).for_each(|_| _ = s.spawn(holds));
        all.wait();
        // (whatever becomes of it, the others go on)
        let r = catch_unwind(AssertUnwindSafe(f));
        over.wait();
        r.unwrap_or_else(|why| resume_unwind(why))
    })
}

/// `ModuleData` with these names, all of the one constant: for good, as a module's that was read from its file.
unsafe fn module_of(names: &[*mut lean_object], constant: *mut lean_object) -> *mut lean_object {
    // SAFETY: new objects of the layouts that `build_maps` reads; the names and the constant are live.
    unsafe {
        let array = |of: &[*mut lean_object]| {
            let a = lean_alloc_array(of.len(), of.len());
            for (i, &o) in of.iter().enumerate() {
                *lean_array_cptr(a).add(i) = o;
            }
            a
        };
        // imports, constNames, constants, extraConstNames, entries; isModule
        let m = lean_alloc_ctor(0, 5, 1);
        for i in [0, 3, 4] {
            lean_ctor_set(m, i, array(&[]));
        }
        lean_ctor_set(m, 1, array(names));
        lean_ctor_set(m, 2, array(&vec![constant; names.len()]));
        lean_ctor_set_uint8(m, (5 * size_of::<*mut lean_object>()) as u32, 0);
        lean_mark_persistent(m);
        m
    }
}

/// The name `text`, with a hash of our own.
unsafe fn name_with(text: &str, hash: u64) -> *mut lean_object {
    // SAFETY: a new object of `Name.str`'s layout.
    unsafe {
        let n = lean_alloc_ctor(1, 2, 8);
        lean_ctor_set(n, 0, lean_box(0));
        lean_ctor_set(n, 1, mk_string(text));
        lean_ctor_set_uint64(n, (2 * size_of::<*mut lean_object>()) as u32, hash);
        n
    }
}

/// spec 044 FR28: the maps of `Lean`'s import closure (enough constants for several threads),
/// built on several threads, are the maps built on the import's thread alone: the
/// same keys in the same order, the same sizes; and while sessions have all places, building
/// them leaves the desks' threads asleep.
///
/// spec 012 FR17: so are those of a file that runs beside others. And two modules more have names that were made to have one hash: two of them are two constants all
/// the same, and the third is one that is there already, whose place it takes.
#[test]
fn imports_build_the_same_maps_and_start_no_thread_in_a_taken_budget() {
    // SAFETY: initializes the runtime once for this test process.
    unsafe { lean_initialize_runtime_module() };
    let search = in_library(&lib_lean());
    let closure = open_closure(&search, &[name!("Lean").into()]).unwrap();
    // SAFETY: the objects come from the regions just read, which stay mapped.
    let mut data: Vec<*mut lean_object> = closure
        .iter()
        .map(|m| unsafe { read_module(&parts(&m.path)) })
        .collect();
    // SAFETY: as above; a theorem, which two modules may have.
    let made = unsafe {
        let of = lean_ctor_get(data[0], 2);
        let mut constants = (0..lean_array_size(of)).map(|i| lean_array_get_core(of, i));
        let theorem = constants.find(|c| lean_ptr_tag(*c) == 2).expect("one");
        let hash = 0x1234_5678_9abc_def0;
        let made = [("one", hash), ("another", hash), ("another", hash)];
        let made = made.map(|(text, hash)| name_with(text, hash));
        data.push(module_of(&made[..2], theorem));
        data.push(module_of(&made[2..], theorem));
        made
    };
    let keys = |maps: &slean_olean_abi::import::ConstMaps| -> Vec<usize> {
        maps.constants_to_list()
            .iter()
            .map(|&(k, _)| k as usize)
            .collect()
    };
    // SAFETY: as above. On several threads.
    let own = unsafe { build_maps(&data, &[], None, &[], Life::Own) }.unwrap();
    // SAFETY: as above.
    let warm = unsafe { build_maps(&data, &[], None, &[], Life::Own) }.unwrap();
    // SAFETY: as above.
    let beside_others = || unsafe { build_maps(&data, &[], None, &[], BESIDE_OTHERS) }.unwrap();
    let ([kept, alone_beside_others], before, after) =
        budget_taken(slean_base::concurrency::budget(), || {
            let before = threads_asleep();
            let is_told = cfg!(target_os = "linux");
            assert_eq!(
                !before.is_empty(),
                is_told,
                "the imports before had helpers"
            );
            // SAFETY: as above. No place left: on this thread alone.
            let kept = unsafe { build_maps(&data, &[], None, &[], Life::Own) }.unwrap();
            ([kept, beside_others()], before, threads())
        });
    assert_eq!(
        after, before,
        "an import in a taken budget starts, ends or wakes a thread"
    );
    let (a, b) = (keys(&own), keys(&kept));
    assert!(a.len() > 100_000, "{} constants", a.len());
    assert_eq!(a, b);
    assert_eq!(keys(&warm), a);
    assert_eq!(keys(&alone_beside_others), a);
    assert_eq!(keys(&beside_others()), a);
    let times = made.map(|n| a.iter().filter(|k| **k == n as usize).count());
    assert_eq!(times, [1, 0, 1], "the third is in the place of the second");
    // SAFETY: `Raw` maps: their sizes.
    unsafe {
        for (x, y) in [
            (own.private, kept.private),
            (own.const2mod, kept.const2mod),
            (own.public, kept.public),
        ] {
            assert_eq!(
                lean_unbox(lean_ctor_get(x, 0)),
                lean_unbox(lean_ctor_get(y, 0))
            );
        }
    }
}
