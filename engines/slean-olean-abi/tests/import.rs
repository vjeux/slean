//! finalizeImport's constant maps built in Rust (`import::build_maps`) have Lean's exact
//! `Std.HashMap` layout: folding the private map by consing gives the order of stock Lean's
//! `env.constants.toList`.
//! The maps are read from the toolchain's own `.olean` files through the compacted-region
//! externs, on slean-rt's runtime.

use slean_base::name;
use slean_olean::closure::{in_library, open_closure};
use slean_olean_abi::externs::lean_compacted_region_read;
use slean_olean_abi::import::{Life, build_maps};
// Lean's Init ports: what the runtime takes from Init.
use slean_init as _;
use slean_rt::frame::{Borrowed, FromC as _};
use slean_rt::lean::*;
use std::ffi::CStr;
use std::path::{Path, PathBuf};
use std::sync::Once;

fn init() {
    static INIT: Once = Once::new();
    // SAFETY: initializes slean-rt once for the test process.
    INIT.call_once(|| unsafe { lean_initialize_runtime_module() });
}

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

/// The roots of a module's parts, read as `readModuleDataPartsOfMod` (the first is its exported
/// data, the last its private data).
unsafe fn read_parts(files: &[PathBuf]) -> Vec<*mut lean_object> {
    unsafe {
        let mut regions: Vec<*mut lean_object> = Vec::new();
        let mut roots = Vec::new();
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
            roots.push(lean_ctor_get(pair, 0));
            let region = lean_ctor_get(pair, 1);
            lean_inc(region);
            regions.push(region);
            lean_dec(name);
            lean_dec(deps);
        }
        roots
    }
}

/// The root of a module's last part (its private data).
unsafe fn read_module(files: &[PathBuf]) -> *mut lean_object {
    unsafe { *read_parts(files).last().unwrap() }
}

/// The components of a `Name` object.
unsafe fn components(mut n: *mut lean_object) -> Vec<String> {
    let mut v = Vec::new();
    unsafe {
        while !lean_is_scalar(n) {
            let c = lean_ctor_get(n, 1);
            v.push(if lean_ptr_tag(n) == 1 {
                CStr::from_ptr(lean_string_cstr(c) as *const std::ffi::c_char)
                    .to_string_lossy()
                    .into_owned()
            } else {
                lean_unbox(c).to_string()
            });
            n = lean_ctor_get(n, 0);
        }
    }
    v.reverse();
    v
}

/// The constants of stock Lean's import of `Init`, in the order of its `env.constants.toList`: their names'
/// components.
fn stock_leans_order() -> Vec<Vec<String>> {
    let stock = slean_test_env::stock_toolchain().unwrap_or_else(|e| panic!("{e}"));
    let file = std::env::temp_dir().join(format!("slean-order-{}.lean", std::process::id()));
    let asks = "import Lean\nopen Lean\n\
                def parts : Name → List String → List String\n  | .anonymous, l => l\n  \
                | .str p s, l => parts p (s :: l)\n  | .num p k, l => parts p (toString k :: l)\n\
                def main : IO Unit := do\n  initSearchPath (← findSysroot)\n  \
                let env ← importModules #[{ module := `Init }] {}\n  let out ← IO.getStdout\n  \
                for (n, _) in env.constants.toList do\n    \
                out.putStrLn (\"\\x1f\".intercalate (parts n []))\n";
    std::fs::write(&file, asks).unwrap();
    let out = std::process::Command::new(stock.join("bin/lean"))
        .arg("--run")
        .arg(&file)
        .output()
        .expect("stock Lean runs");
    let _ = std::fs::remove_file(&file);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let out = String::from_utf8(out.stdout).unwrap();
    let parts = |l: &str| l.split('\x1f').map(String::from).collect();
    out.lines().map(parts).collect()
}

/// spec 017 FR2: the constant maps of an import have Lean's layout.
#[test]
fn constant_maps_have_leans_layout() {
    init();
    let search = in_library(&lib_lean());
    let roots = [name!("Init").into()];
    let closure = open_closure(&search, &roots).unwrap();
    // SAFETY: the objects come from the regions just read, which stay mapped.
    let maps = unsafe {
        let data: Vec<*mut lean_object> = closure
            .iter()
            .map(|m| read_module(&parts(&m.path)))
            .collect();
        build_maps(&data, &[], None, &[], Life::Own).unwrap()
    };
    let got: Vec<Vec<String>> = maps
        .constants_to_list()
        .iter()
        .map(|&(k, _)| unsafe { components(k) })
        .collect();
    let expected = stock_leans_order();
    assert!(expected.len() > 50_000);
    assert_eq!(got.len(), expected.len());
    let first = got.iter().zip(&expected).position(|(a, b)| a != b);
    assert_eq!(first, None, "orders differ at {first:?}");
    // As Lean objects: `Raw` (size, buckets), buckets of `AssocList`s whose fold gives the same
    // order.
    unsafe {
        let m = &maps;
        let raw = m.private;
        assert_eq!(lean_unbox(lean_ctor_get(raw, 0)), expected.len());
        let buckets = lean_ctor_get(raw, 1);
        let mut fold = Vec::new();
        for i in 0..lean_array_size(buckets) {
            let mut l = lean_array_get_core(buckets, i);
            while !lean_is_scalar(l) {
                assert_eq!(lean_ptr_tag(l), 1);
                fold.push(components(lean_ctor_get(l, 0)));
                l = lean_ctor_get(l, 2);
            }
        }
        fold.reverse();
        assert_eq!(fold, expected);
        assert!(lean_array_size(buckets).is_power_of_two());
        lean_dec(m.private);
        lean_dec(m.const2mod);
        lean_dec(m.public);
    }
}

/// spec 017 FR8: the maps never read the constants of persistent module data. Constants that
/// point into unreadable memory (`PROT_NONE`) build the maps without a fault, each name mapped
/// to its pointer.
#[cfg(unix)]
#[test]
fn constant_maps_never_read_persistent_constants() {
    init();
    let search = in_library(&lib_lean());
    let closure = open_closure(&search, &[name!("Init.Prelude").into()]).unwrap();
    // SAFETY: the names come from a region just read, which stays mapped; nothing reads the
    // unreadable pages, which is what the test checks (a read faults).
    unsafe {
        let prelude = read_module(&parts(&closure.last().unwrap().path));
        let names = lean_ctor_get(prelude, 1);
        let n = lean_array_size(names);
        let guard = libc::mmap(
            std::ptr::null_mut(),
            (8 * n).next_multiple_of(4096),
            libc::PROT_NONE,
            libc::MAP_PRIVATE | libc::MAP_ANONYMOUS,
            -1,
            0,
        );
        assert_ne!(guard, libc::MAP_FAILED);
        let consts = lean_alloc_array(n, n);
        for i in 0..n {
            *lean_array_cptr(consts).add(i) = (guard as *mut u8).add(8 * i) as *mut lean_object;
        }
        let empty = || lean_alloc_array(0, 0);
        // A persistent `ModuleData` (reference count 0, as `Runtime.markPersistent` leaves an
        // in-memory one, and as every object of a compacted region is).
        let md = lean_alloc_ctor(0, 5, 1);
        lean_ctor_set(md, 0, empty());
        lean_ctor_set(md, 1, names);
        lean_ctor_set(md, 2, consts);
        lean_ctor_set(md, 3, empty());
        lean_ctor_set(md, 4, empty());
        lean_ctor_set_uint8(md, 8 * 5, 0);
        (*md).m_rc = 0;
        // As a leaked environment's maps: persistent, so nothing ever releases them.
        let m = build_maps(&[md], &[], None, &[], Life::Kept).unwrap();
        assert_eq!(lean_unbox(lean_ctor_get(m.private, 0)), n);
        let buckets = lean_ctor_get(m.private, 1);
        let mut seen = 0usize;
        for b in 0..lean_array_size(buckets) {
            let mut l = lean_array_get_core(buckets, b);
            while !lean_is_scalar(l) {
                let v = lean_ctor_get(l, 1) as usize;
                assert!(v >= guard as usize && v < guard as usize + 8 * n);
                seen += 1;
                l = lean_ctor_get(l, 2);
            }
        }
        assert_eq!(seen, n);
    }
}

/// spec 017 FR8: module data that is not persistent (a module built in memory) keeps its
/// constants counted: the private map takes one reference on each and drops it with the map.
#[test]
fn constant_maps_count_the_constants_of_counted_module_data() {
    init();
    let search = in_library(&lib_lean());
    let closure = open_closure(&search, &[name!("Init.Prelude").into()]).unwrap();
    // SAFETY: the names come from a region just read, which stays mapped; the rest is built here.
    unsafe {
        let prelude = read_module(&parts(&closure.last().unwrap().path));
        let names = lean_ctor_get(prelude, 1);
        let n = lean_array_size(names);
        assert!(n > 1000);
        let consts = lean_alloc_array(n, n);
        for i in 0..n {
            let c = lean_alloc_ctor(0, 1, 0);
            lean_ctor_set(c, 0, lean_box(i));
            *lean_array_cptr(consts).add(i) = c;
        }
        let empty = || lean_alloc_array(0, 0);
        lean_inc(names);
        // `ModuleData`: imports, constNames, constants, extraConstNames, entries; isModule.
        let md = lean_alloc_ctor(0, 5, 1);
        lean_ctor_set(md, 0, empty());
        lean_ctor_set(md, 1, names);
        lean_ctor_set(md, 2, consts);
        lean_ctor_set(md, 3, empty());
        lean_ctor_set(md, 4, empty());
        lean_ctor_set_uint8(md, 8 * 5, 0);
        assert!(!lean_is_persistent(md));
        let rc = |i: usize| (*lean_array_get_core(consts, i)).m_rc;
        let m = build_maps(&[md], &[], None, &[], Life::Own).unwrap();
        assert!(
            (0..n).all(|i| rc(i) == 2),
            "the map holds a reference on each constant"
        );
        lean_dec(m.private);
        lean_dec(m.const2mod);
        lean_dec(m.public);
        assert!((0..n).all(|i| rc(i) == 1), "and drops it with the map");
        // spec 044 FR55: these constants are the thread's alone, and so are the maps that hold them, a session's too.
        let m = build_maps(&[md], &[], None, &[], Life::Shared).unwrap();
        let m = [m.private, m.const2mod, m.public];
        assert!(counts_of(m, 0).iter().all(|&rc| rc >= 0) && rc(0) == 2);
        m.into_iter().for_each(|m| lean_dec(m));
        // spec 010 FR26: a leaked environment's maps are persistent, and so is what they hold: a
        // later marking stops at their cells.
        let m = build_maps(&[md], &[], None, &[], Life::Kept).unwrap();
        assert!(lean_is_persistent(m.private));
        assert!(
            (0..n).all(|i| rc(i) == 0),
            "a persistent map's constants are persistent"
        );
    }
}

/// The count of every object of the maps `m`, down to the names and constants, each object once; those of the arrays of lists less `more`.
unsafe fn counts_of(m: [*mut lean_object; 3], more: i32) -> Vec<i32> {
    let mut all = Vec::new();
    // SAFETY: the caller's: maps that `build_maps` made, live.
    unsafe {
        for map in m {
            let buckets = lean_ctor_get(map, 1);
            all.extend([(*map).m_rc, (*buckets).m_rc + more]);
            for b in 0..lean_array_size(buckets) {
                let mut l = lean_array_get_core(buckets, b);
                while !lean_is_scalar(l) {
                    all.push((*l).m_rc);
                    let held = [lean_ctor_get(l, 0), lean_ctor_get(l, 1)];
                    let held = held.into_iter().filter(|&x| !lean_is_scalar(x));
                    all.extend(held.map(|x| (*x).m_rc));
                    l = lean_ctor_get(l, 2);
                }
            }
        }
    }
    all
}

/// spec 044 FR55: a session's maps begin as `lean_mark_mt` would leave them, so that it finds nothing to do there: the count of each
/// object is the one it has after a marking of the maps that a thread made for itself. (But for one more reference to each array of lists, their
/// memory's own: spec 012 FR18.)
#[test]
fn the_maps_of_a_session_are_shared_from_the_start() {
    init();
    let search = in_library(&lib_lean());
    let closure = open_closure(&search, &[name!("Init").into()]).unwrap();
    // SAFETY: the objects come from the regions just read, which stay mapped; the maps are this test's.
    unsafe {
        let parts: Vec<_> = closure
            .iter()
            .map(|m| read_parts(&parts(&m.path)))
            .collect();
        let private: Vec<*mut lean_object> = parts.iter().map(|p| *p.last().unwrap()).collect();
        let public: Vec<*mut lean_object> = parts.iter().map(|p| p[0]).collect();
        let made = |life| {
            let m = build_maps(&private, &[], Some(&public), &public, life).unwrap();
            [m.private, m.const2mod, m.public]
        };
        let (own, shared) = (made(Life::Own), made(Life::Shared));
        let begins = counts_of(shared, 1);
        assert!(begins.len() > 100_000 && begins.iter().all(|&rc| rc == -1 || rc == 0));
        assert!(counts_of(own, 0).contains(&1));
        own.into_iter().for_each(|m| lean_mark_mt(m));
        assert!(counts_of(own, 0) == begins, "as marked");
        shared.into_iter().for_each(|m| lean_mark_mt(m));
        assert!(counts_of(shared, 1) == begins, "nothing left to mark");
        // (they can be let go of on another thread, as here)
        let maps = [own, shared]
            .concat()
            .into_iter()
            .map(|m| m as usize)
            .collect::<Vec<_>>();
        std::thread::spawn(move || {
            lean_initialize_thread();
            maps.into_iter()
                .for_each(|m| lean_dec(m as *mut lean_object));
            lean_finalize_thread();
        })
        .join()
        .unwrap();
    }
}

/// An importing `module` also builds the public map from the exported parts, where theorems
/// are axioms: duplicates there go through `subsumesInfo`'s axiom case and `isPropCheap`,
/// whose `Prop` is `Sort zero` with `Level.zero` a boxed scalar (this crashed before).
/// spec 017 FR2: an importing module's public map is Lean's.
#[test]
fn public_map_of_an_importing_module() {
    init();
    let search = in_library(&lib_lean());
    let closure = open_closure(&search, &[name!("Init").into()]).unwrap();
    // SAFETY: the objects come from the regions just read, which stay mapped.
    unsafe {
        let parts: Vec<Vec<*mut lean_object>> = closure
            .iter()
            .map(|m| read_parts(&parts(&m.path)))
            .collect();
        let private: Vec<*mut lean_object> = parts.iter().map(|p| *p.last().unwrap()).collect();
        let public: Vec<*mut lean_object> = parts.iter().map(|p| p[0]).collect();
        let m = build_maps(&private, &[], Some(&public), &public, Life::Own).unwrap();
        let (npriv, npub) = (
            lean_unbox(lean_ctor_get(m.private, 0)),
            lean_unbox(lean_ctor_get(m.public, 0)),
        );
        assert!(
            npub > 10_000 && npub <= npriv,
            "public {npub}, private {npriv}"
        );
        lean_dec(m.private);
        lean_dec(m.const2mod);
        lean_dec(m.public);
    }
}

/// spec 017 FR2: a constant two modules define differently fails the import with that constant
/// and the index of the module importing it second, the arguments of Lean's
/// `throwAlreadyImported` (`finalizeImport`, Lean/Environment.lean), both from `build_maps` and
/// from the checked extern Rust callers use (`Except.error (modIdx, constName)`); a clean import
/// is `Except.ok` with the maps.
#[test]
fn a_constant_defined_twice_names_the_module_importing_it_second() {
    use slean_olean_abi::import::slean_import_const_maps_checked;
    init();
    let prelude = lib_lean().join("Init/Prelude.olean");
    // SAFETY: the module's objects come from the region just read, which stays mapped; the
    // arrays and the second module are new objects of the layouts `build_maps` reads.
    unsafe {
        let md = read_module(&parts(&prelude));
        let one = |o: *mut lean_object| {
            lean_inc(o);
            let a = lean_alloc_array(1, 1);
            *lean_array_cptr(a) = o;
            a
        };
        // `ModuleData`: imports, constNames, constants, extraConstNames, entries; isModule. A
        // second module defining Prelude's first constant as its second one.
        let names = lean_ctor_get(md, 1);
        let consts = lean_ctor_get(md, 2);
        let dup = lean_array_get_core(names, 0);
        let other = lean_alloc_ctor(0, 5, 1);
        for i in [0, 3, 4] {
            let f = lean_ctor_get(md, i);
            lean_inc(f);
            lean_ctor_set(other, i, f);
        }
        lean_ctor_set(other, 1, one(dup));
        lean_ctor_set(other, 2, one(lean_array_get_core(consts, 1)));
        let off = (5 * std::mem::size_of::<*mut lean_object>()) as u32;
        lean_ctor_set_uint8(other, off, lean_ctor_get_uint8(md, off));
        match build_maps(&[md, other], &[], None, &[], Life::Own) {
            Err(e) => {
                assert_eq!(e.module_index, 1);
                assert_eq!(components(e.constant), components(dup));
            }
            Ok(_) => panic!("the duplicate was imported"),
        }
        let data = lean_alloc_array(2, 2);
        lean_inc(md);
        *lean_array_cptr(data) = md;
        *lean_array_cptr(data).add(1) = other;
        let empty = lean_alloc_array(0, 0);
        let r = slean_import_const_maps_checked(data, empty, empty, empty, 0);
        assert_eq!(lean_ptr_tag(r), 0, "Except.error");
        let pair = lean_ctor_get(r, 0);
        assert_eq!(lean_unbox(lean_ctor_get(pair, 0)), 1);
        assert_eq!(components(lean_ctor_get(pair, 1)), components(dup));
        lean_dec(r);
        let clean = one(md);
        let r = slean_import_const_maps_checked(clean, empty, empty, empty, 0);
        assert_eq!(lean_ptr_tag(r), 1, "Except.ok");
        lean_dec(r);
        lean_dec(clean);
        lean_dec(data);
        lean_dec(empty);
    }
}

/// spec 015 FR73: two names that differ in a number of 2^64 or more are noted as two.
#[test]
fn a_name_is_noted_with_all_of_its_numbers() {
    use slean_base::names::{Name, Part};
    init();
    let name = |last: &str| {
        // SAFETY: owned objects of Lean's, `Name.num .anonymous last`.
        unsafe {
            let n = lean_alloc_ctor(2, 2, 8);
            lean_ctor_set(n, 0, lean_box(0));
            let last = std::ffi::CString::new(last).unwrap();
            lean_ctor_set(n, 1, lean_cstr_to_nat(last.as_ptr()));
            Borrowed::from_c(n).name()
        }
    };
    let of = |part| Name::ANONYMOUS.with(part);
    let two_to_64 = "18446744073709551616";
    assert_eq!(name("7"), of(Part::Num(7)));
    assert_eq!(name("18446744073709551615"), of(Part::Num(u64::MAX)));
    assert_eq!(name(two_to_64), of(Part::Big(two_to_64)));
    assert_ne!(name(two_to_64), name("18446744073709551617"));
}

/// spec 012 FR17: whatever imports entered their modules before, and in whichever order, each is told the names that its own modules share, with all of
/// their places: those that a look at every name finds. (Of sixty modules with a few names each, out of forty: some can be read at several levels, some
/// have a name twice, and an import can have a module twice.)
#[test]
fn what_modules_share_is_what_a_look_at_all_names_finds() {
    use lean_obj::{LArray, LString, Obj as Object};
    use lean_types::init::prelude::{Name, NameApi as _};
    use slean_olean_abi::names::{Names, Places, Pos, Whose};
    use std::collections::BTreeMap;
    init();
    let mut random = slean_base::random::Random::new(7);
    let mut below = |n: usize| random.below(n);
    let name = |i: &usize| -> Object {
        Name::str(Name::anonymous(), LString::new(&format!("n{i}"))).into_obj()
    };
    let mut modules: Vec<Vec<(Vec<usize>, LArray<Object>)>> = Vec::new();
    for _ in 0..60 {
        let own: Vec<usize> = (0..below(6)).map(|_| below(40)).collect();
        let level = |_| {
            let mut its = own.clone();
            match below(4) {
                0 => its.push(below(40)),
                1 => drop(its.pop()),
                _ => {}
            }
            let array = LArray::from_vec(its.iter().map(name).collect());
            (its, array)
        };
        modules.push([(); 3].into_iter().map(level).collect());
    }
    let names = Names::default();
    let mut shared = 0;
    for _ in 0..2000 {
        // an import: its modules, at which level each is read, and how many of the names there count
        let import: Vec<(usize, usize, usize)> = (0..1 + below(8))
            .map(|_| {
                let (module, level) = (below(60), below(3));
                let many = modules[module][level].0.len();
                (module, level, if below(5) == 0 { many / 2 } else { many })
            })
            .collect();
        let arrays: Vec<_> = import
            .iter()
            .map(|(m, l, _)| (Whose::Constants(*m), &modules[*m][*l].1))
            .collect();
        let which = names.enter(&arrays);
        let many = import.iter().map(|i| i.2);
        let order: Vec<_> = which.into_iter().zip(many).collect();
        let mut told = names.in_common(&order);
        told.sort();
        let mut all: BTreeMap<usize, Vec<Pos>> = BTreeMap::new();
        for (place, (m, l, many)) in import.iter().enumerate() {
            for (at, n) in modules[*m][*l].0.iter().take(*many).enumerate() {
                all.entry(*n).or_default().push((place, at));
            }
        }
        let mut found: Vec<_> = all.values().filter(|p| p.len() > 1).cloned().collect();
        found.sort();
        assert_eq!(told, found);
        shared += found.len();
        let places = Places::of(&order);
        for n in 0..40 {
            assert_eq!(names.first(&places, &name(&n)), all.get(&n).map(|p| p[0]));
        }
    }
    assert!(shared > 2000, "{shared} names in common");
}

/// spec 015 FR73: an import notes each name of a module that `const2ModIdx` gives to an earlier one:
/// a name of its IR that is another module's constant or IR name, a constant that is another's IR
/// name; not a constant both define alike, nor a name of its IR that is a constant of its own.
#[test]
fn the_names_an_earlier_module_took_are_noted() {
    use slean_olean_abi::import::{Taken, slean_import_const_maps_checked, taken_in};
    init();
    let prelude = lib_lean().join("Init/Prelude.olean");
    // SAFETY: as in `a_constant_defined_twice_names_the_module_importing_it_second`.
    unsafe {
        let md = read_module(&parts(&prelude));
        let (names, consts) = (lean_ctor_get(md, 1), lean_ctor_get(md, 2));
        let array = |of: &[*mut lean_object]| {
            let a = lean_alloc_array(of.len(), of.len());
            for (i, &o) in of.iter().enumerate() {
                lean_inc(o);
                *lean_array_cptr(a).add(i) = o;
            }
            a
        };
        // A module with Prelude's constants at `at`, and its IR's names.
        let at = |i: usize| lean_array_get_core(names, i);
        let module = |constants: &[usize]| {
            let m = lean_alloc_ctor(0, 5, 1);
            for i in [0, 3, 4] {
                let f = lean_ctor_get(md, i);
                lean_inc(f);
                lean_ctor_set(m, i, f);
            }
            let of = |a: *mut lean_object| -> Vec<*mut lean_object> {
                constants
                    .iter()
                    .map(|&i| lean_array_get_core(a, i))
                    .collect()
            };
            lean_ctor_set(m, 1, array(&of(names)));
            lean_ctor_set(m, 2, array(&of(consts)));
            let off = (5 * std::mem::size_of::<*mut lean_object>()) as u32;
            lean_ctor_set_uint8(m, off, 0);
            m
        };
        // A theorem of Prelude, which two modules can have.
        let theorem = (0..lean_array_size(consts))
            .find(|&i| lean_ptr_tag(lean_array_get_core(consts, i)) == 2)
            .expect("a theorem");
        let data = array(&[
            module(&[0, theorem]),
            module(&[1, theorem, 2]),
            module(&[3, 4]),
        ]);
        let extra = array(&[
            array(&[at(3)]),
            array(&[at(1), at(0)]),
            array(&[at(4), at(1)]),
        ]);
        let empty = lean_alloc_array(0, 0);
        let taken = |data, extra, life| {
            let r = slean_import_const_maps_checked(data, extra, empty, empty, life);
            assert_eq!(lean_ptr_tag(r), 1, "Except.ok");
            let const2mod = lean_ctor_get(lean_ctor_get(r, 0), 0);
            let taken = taken_in(const2mod as usize).map(|t| t.to_vec());
            lean_dec(r);
            taken
        };
        let name = |module, i, by| Taken {
            module,
            by,
            name: Borrowed::from_c(at(i)).name(),
        };
        let names = [name(1, 0, 0), name(2, 3, 0), name(2, 1, 1)];
        assert!(names.iter().all(|t| !t.name.is_anonymous()));
        assert_eq!(taken(data, extra, 0), Some(names.to_vec()));
        let own = array(&[empty, array(&[at(1)]), array(&[at(4)])]);
        assert_eq!(taken(data, own, 0), None);
        // spec 012 FR17: the same for a session, which finds the names there that other imports entered: here the same modules in another order,
        // whose first one has other names of its own then, and two of them alone
        let of = |a, i| lean_array_get_core(a, i);
        let turned = [2, 0, 1];
        let (data_turned, extra_turned) = (
            array(&turned.map(|i| of(data, i))),
            array(&turned.map(|i| of(extra, i))),
        );
        for a in [data, extra, own, data_turned, extra_turned] {
            lean_mark_persistent(a);
        }
        let names_turned = [name(1, 3, 0), name(2, 1, 0), name(2, 1, 0), name(2, 0, 1)];
        assert_eq!(
            taken(data_turned, extra_turned, 2),
            Some(names_turned.to_vec())
        );
        let two = [
            array(&[of(data, 1), of(data, 2)]),
            array(&[of(extra, 1), of(extra, 2)]),
        ];
        for a in two {
            lean_mark_persistent(a);
        }
        assert_eq!(taken(two[0], two[1], 2), Some(vec![name(1, 1, 0)]));
        for _ in 0..2 {
            assert_eq!(taken(data, extra, 2), Some(names.to_vec()));
            assert_eq!(taken(data, own, 2), None);
        }
    }
}

/// spec 003 FR31: what a module's file has in place of its arrays, a name or a constant is asked what it is before it's
/// read. What's no name is found by none and is the same as none, and the import goes on; a module without its arrays, or
/// a constant that has to be compared and is none, ends it, with a message. (Red first: each was read all the same, which ends the process.)
#[test]
fn what_a_module_has_in_place_of_something_is_asked() {
    use slean_olean_abi::import::ConstMaps;
    type Object = *mut lean_object;
    init();
    let prelude = lib_lean().join("Init/Prelude.olean");
    // SAFETY: as in `a_constant_defined_twice_names_the_module_importing_it_second`, but for what stands in place of
    // something else: scalars and live objects.
    let md = unsafe { read_module(&parts(&prelude)) };
    let of = |i, k| unsafe { lean_array_get_core(lean_ctor_get(md, i), k) };
    let (name, constant) = (|k| of(1, k), |k| of(2, k));
    let array = |of: &[Object]| unsafe {
        let a = lean_alloc_array(of.len(), of.len());
        for (i, &o) in of.iter().enumerate() {
            lean_inc(o);
            *lean_array_cptr(a).add(i) = o;
        }
        a
    };
    // `ModuleData`: imports, constNames, constants, extraConstNames, entries; isModule.
    let module = |names: Object, constants: Object| unsafe {
        let m = lean_alloc_ctor(0, 5, 1);
        for (i, field) in [array(&[]), names, constants, array(&[]), array(&[])]
            .into_iter()
            .enumerate()
        {
            lean_ctor_set(m, i as u32, field);
        }
        lean_ctor_set_uint8(m, 5 * size_of::<Object>() as u32, 0);
        m
    };
    // `Name.str .anonymous text`, whose hash is 7 whatever it says.
    let with_text = |text| unsafe {
        let n = lean_alloc_ctor(1, 2, 8);
        lean_ctor_set(n, 0, lean_box(0));
        lean_ctor_set(n, 1, text);
        lean_ctor_set_uint64(n, 16, 7);
        n
    };
    let maps = |modules: &[Object], extra: &[Object]| {
        let (modules, extra) = (modules.to_vec(), extra.to_vec());
        let build = std::panic::AssertUnwindSafe(move || {
            // SAFETY: scalars and live objects.
            let made = unsafe { build_maps(&modules, &extra, None, &[], Life::Own) };
            made.map_err(|e| e.module_index)
        });
        std::panic::catch_unwind(build).map_err(|said| match said.downcast::<String>() {
            Ok(said) => *said,
            Err(said) => said.downcast_ref::<&str>().unwrap().to_string(),
        })
    };
    let sizes = |m: &ConstMaps| {
        [m.private, m.const2mod].map(|m| unsafe { lean_unbox(lean_ctor_get(m, 0)) })
    };

    // What's no name: a number, a text, a cell without a hash, and two names whose texts are none.
    let none = |first: usize| {
        // SAFETY: a new object, which is filled.
        let cell = unsafe {
            let cell = lean_alloc_ctor(1, 2, 0);
            lean_ctor_set(cell, 0, lean_box(0));
            lean_ctor_set(cell, 1, lean_box(0));
            cell
        };
        [
            lean_box(5),
            mk_string("text"),
            cell,
            with_text(lean_box(first)),
            with_text(lean_box(first + 1)),
        ]
    };
    let own = none(0);
    let names = array(&[own.as_slice(), &[name(0)]].concat());
    let first = module(names, array(&[constant(0); 6]));
    let second = module(array(&[name(1)]), array(&[constant(1)]));
    let m = maps(&[first, second], &[array(&own), array(&none(2))]);
    let m = m.expect("no message").expect("no constant twice");
    // The first module's are its own again, by their addresses. Of the second's only the number is the first's.
    assert_eq!(sizes(&m), [7, 11]);
    let taken = m
        .taken
        .iter()
        .map(|t| (t.module, t.by, t.name.parts().len()));
    assert_eq!(taken.collect::<Vec<_>>(), [(1, 0, 0)]);

    // What's no array, or no module's data.
    let (names, constants) = (|| array(&[name(0)]), || array(&[constant(0)]));
    let right = || module(names(), constants());
    for (what, modules, extra) in [
        (
            "extraConstNames",
            vec![right()],
            vec![lean_box(usize::MAX >> 1)],
        ),
        (
            "extraConstNames, a text",
            vec![right()],
            vec![mk_string("text")],
        ),
        ("constNames", vec![module(lean_box(0), constants())], vec![]),
        ("constants", vec![module(names(), lean_box(7))], vec![]),
        ("the data, a number", vec![lean_box(3)], vec![]),
        ("the data, another object", vec![own[2]], vec![]),
    ] {
        let said = maps(&modules, &extra).map(|_| ()).expect_err(what);
        assert!(
            ["not an array", "not a ModuleData object", "field"]
                .iter()
                .any(|w| said.contains(w)),
            "{what}: {said}"
        );
    }

    // Two modules' constant of one name is compared: here with a number, and with a value that has no fields.
    let value = unsafe {
        let ci = lean_alloc_ctor(2, 1, 0);
        lean_ctor_set(ci, 0, lean_box(0));
        ci
    };
    for other in [lean_box(3), value] {
        let second = module(names(), array(&[other]));
        let said = maps(&[right(), second], &[])
            .map(|_| ())
            .expect_err("a message");
        assert!(said.contains("ConstantInfo"), "{said}");
    }
}
