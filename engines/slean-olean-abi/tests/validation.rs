//! spec 017 FR22: region files are validated before anything reads through them, through Lean's
//! `lean_compacted_region_read`: a corrupted `.olean` is refused with a message carrying
//! [`REFUSED`] (no crash), and a dependency validated in an earlier process (by file identity)
//! gives its object starts to a part read later on demand, still checking its pointers.

use slean_olean_abi::externs::{lean_compacted_region_free, lean_compacted_region_read};
use slean_olean_abi::reader::REFUSED;
// Lean's Init ports: what the runtime takes from Init.
use slean_init as _;
use slean_rt::lean::*;
use std::ffi::CStr;
use std::path::PathBuf;
use std::sync::Once;

/// The test that started this process gives it its directory by this.
const OF_ANOTHER: &str = "VALIDATION_TEST_DIR";

fn temp_dir() -> PathBuf {
    let own =
        || std::env::temp_dir().join(format!("slean-olean-validation-{}", std::process::id()));
    std::env::var_os(OF_ANOTHER).map_or_else(own, PathBuf::from)
}

/// The runtime, and a validation record and key of this test process's own (set before the
/// first read, which reads them).
/// The tests of this file read through one registry and one dependency-view cache: one at a time.
fn serial() -> std::sync::MutexGuard<'static, ()> {
    static L: std::sync::Mutex<()> = std::sync::Mutex::new(());
    L.lock().unwrap_or_else(|e| e.into_inner())
}

fn init() {
    static INIT: Once = Once::new();
    INIT.call_once(|| {
        let d = temp_dir();
        std::fs::create_dir_all(&d).unwrap();
        // SAFETY: before any thread of this process reads the environment.
        unsafe {
            std::env::set_var("XDG_CACHE_HOME", d.join("cache-home"));
            std::env::set_var("XDG_CONFIG_HOME", d.join("config"));
            lean_initialize_runtime_module();
        }
    });
}

fn lib_lean() -> PathBuf {
    let stock = slean_test_env::stock_toolchain().unwrap_or_else(|e| panic!("{e}"));
    stock.join("lib/lean")
}

/// `CompactedRegion.read path deps`: the (root, region) pair, or the error's message.
unsafe fn read(
    path: &std::path::Path,
    deps: &[*mut lean_object],
) -> Result<*mut lean_object, String> {
    unsafe {
        let fname = mk_string(path.to_str().unwrap());
        let arr = lean_alloc_array(deps.len(), deps.len());
        for (i, &d) in deps.iter().enumerate() {
            lean_inc(d);
            *lean_array_cptr(arr).add(i) = d;
        }
        let r = lean_compacted_region_read(fname, arr);
        lean_dec(fname);
        lean_dec(arr);
        if lean_io_result_is_ok(r) {
            let v = lean_io_result_get_value(r);
            lean_inc(v);
            lean_dec(r);
            Ok(v)
        } else {
            let msg = lean_ctor_get(lean_ctor_get(r, 0), 0);
            let s = CStr::from_ptr(lean_string_cstr(msg) as *const std::ffi::c_char)
                .to_string_lossy()
                .into_owned();
            lean_dec(r);
            Err(s)
        }
    }
}

/// The region of a (root, region) pair, the pair released.
unsafe fn region_of(pair: *mut lean_object) -> *mut lean_object {
    unsafe {
        let region = lean_ctor_get(pair, 1);
        lean_inc(region);
        lean_dec(pair);
        region
    }
}

unsafe fn free(region: *mut lean_object) {
    unsafe {
        let r = lean_compacted_region_free(region);
        assert!(lean_io_result_is_ok(r));
        lean_dec(r);
    }
}

const HEADER: usize = 88;
/// Where a format 4 file's compacted data starts: after the header and the data's size.
const DATA: usize = HEADER + 8;

/// The byte range of a format 4 file's compacted data (its root, then its objects).
fn data_range(bytes: &[u8]) -> std::ops::Range<usize> {
    let size = u64::from_le_bytes(bytes[HEADER..DATA].try_into().unwrap()) as usize;
    DATA..DATA + size
}

/// spec 017 FR22: a copy of Init's Prelude reads; with its root pointing outside the region, or
/// an object's tag made unknown, it is refused with a message carrying `REFUSED`, and nothing
/// crashes.
#[test]
fn a_corrupted_olean_is_refused_cleanly() {
    let _serial = serial();
    init();
    let src = lib_lean().join("Init/Prelude.olean");
    let bytes = std::fs::read(&src).unwrap();
    let d = temp_dir();
    let write = |name: &str, b: &[u8]| {
        let p = d.join(name);
        std::fs::write(&p, b).unwrap();
        p
    };
    // SAFETY: the externs on region files of this test.
    unsafe {
        let ok = read(&write("Prelude.olean", &bytes), &[]).expect("a pristine copy reads");
        free(region_of(ok));
        let mut root = bytes.clone();
        root[DATA..DATA + 8].copy_from_slice(&0x7777_0000_0000u64.to_le_bytes());
        let e = read(&write("Root.olean", &root), &[]).unwrap_err();
        assert!(e.contains(REFUSED) && e.contains("root"), "{e}");
        let mut tag = bytes.clone();
        tag[DATA + 8 + 7] = 255;
        let e = read(&write("Tag.olean", &tag), &[]).unwrap_err();
        assert!(e.contains(REFUSED) && e.contains("tag 255"), "{e}");
        let mut rc = bytes.clone();
        rc[DATA + 8..DATA + 12].copy_from_slice(&1i32.to_le_bytes());
        let e = read(&write("Count.olean", &rc), &[]).unwrap_err();
        assert!(e.contains(REFUSED) && e.contains("reference count"), "{e}");
    }
}

/// The tag of compiled Lean's closures (`LeanClosure`): code a region file may never hold.
const CLOSURE_TAG: u8 = 245;

/// spec 003 FR14, spec 017 FR22: a module's IR part (`.ir`, read after its `.ir.sig` part, as an
/// import's `readIRPartsOfMod` reads them) is validated as an `.olean` is: a pristine copy reads;
/// with an object's tag made unknown, or made a closure's, it is refused with a message carrying
/// `REFUSED`, and nothing crashes.
#[test]
fn a_corrupted_ir_part_is_refused_cleanly() {
    let _serial = serial();
    init();
    let lib = lib_lean();
    let sig = std::fs::read(lib.join("Init/Prelude.ir.sig")).unwrap();
    let ir = std::fs::read(lib.join("Init/Prelude.ir")).unwrap();
    let d = temp_dir().join("ir");
    std::fs::create_dir_all(&d).unwrap();
    let write = |name: &str, b: &[u8]| {
        let p = d.join(name);
        std::fs::write(&p, b).unwrap();
        p
    };
    // SAFETY: the externs on region files of this test.
    unsafe {
        let sig_region =
            region_of(read(&write("Prelude.ir.sig", &sig), &[]).expect("the signature part reads"));
        let ok = read(&write("Prelude.ir", &ir), &[sig_region]).expect("a pristine copy reads");
        free(region_of(ok));
        let mut tag = ir.clone();
        tag[DATA + 8 + 7] = 255;
        let e = read(&write("Tag.ir", &tag), &[sig_region]).unwrap_err();
        assert!(e.contains(REFUSED), "{e}");
        let mut closure = ir.clone();
        closure[DATA + 8 + 7] = CLOSURE_TAG;
        let e = read(&write("Closure.ir", &closure), &[sig_region]).unwrap_err();
        assert!(e.contains(REFUSED), "{e}");
        free(sig_region);
    }
}

/// spec 017 FR22: Prelude's main part, validated once (and so recorded), is read again without a
/// walk; a fresh copy of its server part read with it as a dependency is validated, its pointers
/// into the main part checked against the main part's object starts, walked on demand: the copy
/// reads, and with a pointer into the main part moved off an object start it is refused.
#[test]
fn a_cached_dependency_gives_its_object_starts_on_demand() {
    let _serial = serial();
    init();
    let lib = lib_lean();
    let main = lib.join("Init/Prelude.olean");
    let server = std::fs::read(lib.join("Init/Prelude.olean.server")).unwrap();
    let main_bytes = std::fs::read(&main).unwrap();
    let base = u64::from_le_bytes(main_bytes[80..88].try_into().unwrap());
    let main_data = data_range(&main_bytes);
    let end = base + main_data.end as u64;
    let d = temp_dir();
    // SAFETY: the externs on region files of this test.
    unsafe {
        // Validated and recorded, then read again: recorded, not walked.
        free(region_of(read(&main, &[]).expect("Prelude reads")));
        let m = region_of(read(&main, &[]).expect("Prelude reads again"));
        let copy = d.join("Prelude.olean.server");
        std::fs::write(&copy, &server).unwrap();
        let s = read(&copy, &[m]).expect("the server part reads over the recorded main part");
        free(region_of(s));
        // A word of the server part pointing at an object of the main part longer than a word,
        // moved one word into it.
        let data_base = base + DATA as u64;
        let starts = slean_olean_abi::validate::object_starts(
            &main_bytes[main_data.clone()],
            data_base,
            slean_olean_abi::validate::Policy::DATA,
        )
        .unwrap();
        let server_data = data_range(&server);
        let at = (server_data.start + 8..server_data.end)
            .step_by(8)
            .find(|&o| {
                let v = u64::from_le_bytes(server[o..o + 8].try_into().unwrap());
                let off = v.wrapping_sub(data_base) as usize;
                v > data_base && v < end && starts.get(off) && !starts.get(off + 8)
            })
            .expect("a pointer into the main part");
        let mut bad = server.clone();
        let v = u64::from_le_bytes(bad[at..at + 8].try_into().unwrap());
        // Aligned, inside the region, and still not an object start: only the starts tell.
        bad[at..at + 8].copy_from_slice(&(v + 8).to_le_bytes());
        let copy2 = d.join("Bad.olean.server");
        std::fs::write(&copy2, &bad).unwrap();
        let e = read(&copy2, &[m]).unwrap_err();
        assert!(e.contains(REFUSED), "{e}");
        free(m);
    }
}

/// spec 017 FR22: Lake's check of a module's region files (`parts_validate`, each part over the
/// earlier ones): Prelude's three parts validate; with its server part corrupted (a pointer into
/// the main part moved off its object) they do not, and Lake rebuilds the module from source.
#[test]
fn lakes_check_of_a_modules_parts() {
    let _serial = serial();
    init();
    let lib = lib_lean();
    let main = lib.join("Init/Prelude.olean");
    let server = lib.join("Init/Prelude.olean.server");
    let private = lib.join("Init/Prelude.olean.private");
    let paths = [&main, &server, &private].map(|p| p.to_str().unwrap().to_string());
    let refs: Vec<&str> = paths.iter().map(String::as_str).collect();
    slean_olean_abi::reader::parts_validate(&refs).expect("Prelude's parts validate");
    let d = temp_dir().join("lake");
    std::fs::create_dir_all(&d).unwrap();
    let main_bytes = std::fs::read(&main).unwrap();
    let mut bad = std::fs::read(&server).unwrap();
    let data_base = u64::from_le_bytes(main_bytes[80..88].try_into().unwrap()) + DATA as u64;
    let main_data = data_range(&main_bytes);
    let end = data_base + main_data.len() as u64;
    let starts = slean_olean_abi::validate::object_starts(
        &main_bytes[main_data],
        data_base,
        slean_olean_abi::validate::Policy::DATA,
    )
    .unwrap();
    let bad_data = data_range(&bad);
    let at = (bad_data.start + 8..bad_data.end)
        .step_by(8)
        .find(|&o| {
            let v = u64::from_le_bytes(bad[o..o + 8].try_into().unwrap());
            let off = v.wrapping_sub(data_base) as usize;
            v > data_base && v < end && starts.get(off) && !starts.get(off + 8)
        })
        .expect("a pointer into the main part");
    let v = u64::from_le_bytes(bad[at..at + 8].try_into().unwrap());
    bad[at..at + 8].copy_from_slice(&(v + 8).to_le_bytes());
    let copies = [
        (d.join("Prelude.olean"), main_bytes.clone()),
        (d.join("Prelude.olean.server"), bad),
        (
            d.join("Prelude.olean.private"),
            std::fs::read(&private).unwrap(),
        ),
    ];
    for (p, b) in &copies {
        std::fs::write(p, b).unwrap();
    }
    let paths: Vec<String> = copies
        .iter()
        .map(|(p, _)| p.to_str().unwrap().to_string())
        .collect();
    let refs: Vec<&str> = paths.iter().map(String::as_str).collect();
    let e = slean_olean_abi::reader::parts_validate(&refs).unwrap_err();
    assert!(
        e.contains(REFUSED) && e.contains("Prelude.olean.server"),
        "{e}"
    );
}

/// spec 017 FR22: a file found valid is recorded so, by its identity, once that tells of the file's later
/// changes: not one that somebody may be writing, whose bytes may be others under the same identity;
/// nor when they are still those recorded for it before, only its change time having moved.
#[test]
fn a_file_is_recorded_once_its_identity_lasts() {
    use slean_base::file::{FileId, SETTLED};
    use slean_olean_abi::valid_cache::{Policy, known};
    let _serial = serial();
    init();
    let [a, b] = ["RecordedA.olean", "RecordedB.olean"].map(|name| temp_dir().join(name));
    for copy in [&a, &b] {
        std::fs::copy(lib_lean().join("Init/Prelude.olean"), copy).unwrap();
    }
    // By the reader, and by Lake's check of a module's files.
    let recorded = |file: &std::path::Path, by_reader: bool| {
        let path = file.to_str().unwrap();
        if by_reader {
            // SAFETY: the externs on a region file of this test. (While somebody writes a file it's an error on Windows, as in Lean, and nothing is recorded.)
            match unsafe { read(file, &[]) } {
                // SAFETY: as above.
                Ok(read) => unsafe { free(region_of(read)) },
                Err(why) => assert!(cfg!(windows), "the copy reads: {why}"),
            }
        } else {
            slean_olean_abi::reader::parts_validate(&[path]).unwrap();
        }
        known(&FileId::at(path.as_ref(), true).unwrap(), Policy::DATA)
    };
    // (its bytes' digest is recorded once its change time has moved)
    // Open for writing, where the kernel says so, or just changed, where it doesn't.
    let while_written = || {
        let writer = std::fs::File::options().append(true).open(&a).unwrap();
        let noted = recorded(&a, true) || recorded(&a, false);
        drop(writer);
        noted
    };
    let a_while = || std::thread::sleep(SETTLED + std::time::Duration::from_millis(100));

    assert!(!while_written());
    a_while();
    assert!(recorded(&a, false) && recorded(&b, true));
    // The change time moves, as at the start of a write; the bytes are those recorded.
    let mode = std::fs::metadata(&a).unwrap().permissions();
    std::fs::set_permissions(&a, mode).unwrap();
    assert!(!while_written());
    a_while();
    assert!(recorded(&a, false));
}

/// spec 017 FR27: what an import notes of its files' lists of names is there for the next process once it's written, and
/// says nothing else of them; a file that is only valid is none whose list was looked at.
#[test]
fn what_was_noted_for_later_is_read_by_the_next_process() {
    use slean_base::file::FileId;
    use slean_olean_abi::valid_cache::{NO_DIGEST, Policy, Walk, known, note};
    const NEXT: &str = "THE_NEXT_PROCESS";
    let id = |n: u64| FileId::of_words([770, n, 3, 4, 5, 6, 7, 0]).unwrap();
    let (looked_at, valid): (Vec<FileId>, FileId) = ((0..40).map(id).collect(), id(40));
    let as_noted = || {
        looked_at.iter().all(|f| known(f, Policy::LISTED))
            && !known(&looked_at[0], Policy::DATA)
            && known(&valid, Policy::DATA)
            && !known(&valid, Policy::LISTED)
    };
    if std::env::var_os(NEXT).is_some() {
        assert!(as_noted());
        return;
    }
    let _serial = serial();
    init();
    let of_the_next = || {
        let out = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "what_was_noted_for_later_is_read_by_the_next_process",
            ])
            .env(NEXT, "1")
            .output()
            .unwrap();
        out.status.success()
    };
    note(&valid, Policy::DATA, &NO_DIGEST);
    let walk = Walk::begin();
    for f in &looked_at {
        note(f, Policy::LISTED, &NO_DIGEST);
    }
    assert!(as_noted());
    assert!(!of_the_next(), "nothing is written yet");
    drop(walk);
    assert!(of_the_next());
}

/// spec 003 FR17: freeing a region (`CompactedRegion.free`, which a linter also calls directly,
/// not only `Environment.freeRegions`) advances the count of regions freed, so that values kept past
/// the call that made them (lean-containers' `Kept`) are forgotten: the program may write over the
/// file from now on.
#[test]
fn freeing_a_region_advances_the_count_of_regions_freed() {
    let _serial = serial();
    init();
    let main = lib_lean().join("Init/Prelude.olean");
    // SAFETY: a region read and freed through the externs, nothing kept from it.
    unsafe {
        let region = region_of(read(&main, &[]).expect("Prelude reads"));
        let before = slean_rt::containers::regions::generation();
        free(region);
        assert!(slean_rt::containers::regions::generation() > before);
    }
}

/// The parts that Prelude has data in.
const PARTS: [&str; 3] = [
    "Prelude.olean",
    "Prelude.olean.server",
    "Prelude.olean.private",
];

/// Copies of [`PARTS`], in a new directory: no validation recorded their identities yet.
fn copies(name: &str) -> Vec<String> {
    let dir = temp_dir().join(name);
    std::fs::create_dir_all(&dir).unwrap();
    let copy = |part: &str| {
        std::fs::copy(lib_lean().join("Init").join(part), dir.join(part)).unwrap();
        dir.join(part).to_str().unwrap().to_string()
    };
    PARTS.map(copy).into()
}

/// Until a file that was just written is recorded: its identity may be another version's too before.
fn a_while() {
    std::thread::sleep(slean_base::file::SETTLED + std::time::Duration::from_millis(100));
}

fn validated(files: &[String]) -> Result<(), String> {
    let files: Vec<&str> = files.iter().map(String::as_str).collect();
    slean_olean_abi::reader::parts_validate(&files)
}

/// spec 017 FR22: a file is recorded without the digest of its bytes, which most never need, and with it once its change time
/// has moved: from then on they tell that it's the same. (Each round in a process of its own, which knows the record alone.)
#[test]
fn a_file_is_recorded_with_its_digest_once_its_change_time_moves() {
    use slean_base::file::FileId;
    use slean_olean_abi::valid_cache::{Policy, recorded_digest};
    const ROUND: &str = "VALIDATION_TEST_ROUND";
    let _serial = serial();
    if let Ok(round) = std::env::var(ROUND) {
        init();
        let dir = temp_dir().join("digests");
        let files = PARTS.map(|part| dir.join(part).to_str().unwrap().to_string());
        validated(&files).expect("Prelude's parts validate");
        for file in &files {
            let id = FileId::at(file.as_ref(), true).unwrap();
            let of = || slean_base::hash::digest(&std::fs::read(file).unwrap());
            let digest = (round != "0").then(of);
            let recorded = recorded_digest(&id, Policy::DATA);
            assert_eq!(recorded, (true, digest), "{file}");
        }
        return;
    }
    let files = copies("digests");
    for round in ["0", "1", "2"] {
        for file in files.iter().filter(|_| round != "0") {
            std::fs::hard_link(file, format!("{file}.{round}")).unwrap();
        }
        a_while();
        let out = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "--nocapture"])
            .arg("a_file_is_recorded_with_its_digest_once_its_change_time_moves")
            .env(OF_ANOTHER, temp_dir())
            .env(ROUND, round)
            .output()
            .unwrap();
        let said = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "round {round}: {said}");
    }
}

/// spec 017 FR22, FR28: what was found valid ahead of an import is what the import uses: a file that's another by the time it's
/// read, or that was written over in place with its time put back, is walked again, and refused where it's damaged.
#[test]
fn a_file_that_is_another_since_it_was_found_valid_is_walked() {
    let _serial = serial();
    init();
    for replaced in [true, false] {
        let files = copies(if replaced { "replaced" } else { "written" });
        let main = std::path::Path::new(&files[0]);
        a_while();
        validated(&files[..1]).expect("the copy validates");
        let time = std::fs::metadata(main).unwrap().modified().unwrap();
        let mut damaged = std::fs::read(main).unwrap();
        damaged[HEADER + 8 + 7] = 255;
        let to = if replaced {
            main.with_extension("new")
        } else {
            main.to_path_buf()
        };
        std::fs::write(&to, &damaged).unwrap();
        let file = std::fs::File::options().write(true).open(&to).unwrap();
        file.set_modified(time).unwrap();
        drop(file);
        if replaced {
            std::fs::rename(&to, main).unwrap();
        }
        // SAFETY: the extern on a region file of this test.
        let e = unsafe { read(main, &[]) }.unwrap_err();
        assert!(e.contains(REFUSED), "replaced: {replaced}: {e}");
    }
}

/// spec 017 FR28: while an import walks its files, what's found valid is written to the record some at a time, and all of it
/// by the import's end.
#[test]
fn an_import_s_end_writes_the_record_of_its_files() {
    let _serial = serial();
    init();
    let record = temp_dir().join("cache-home/slean/checked-oleans");
    let written = || -> u64 {
        let files = std::fs::read_dir(&record).into_iter().flatten().flatten();
        files.map(|f| f.metadata().unwrap().len()).sum()
    };
    let files = copies("recorded");
    a_while();
    let before = written();
    let walk = slean_olean::valid_cache::Walk::begin();
    validated(&files).expect("Prelude's parts validate");
    assert_eq!(written(), before, "kept back");
    drop(walk);
    let (after, an_entry) = (written(), 128);
    assert_eq!(after - before, 3 * an_entry);
    // one by one again
    let files = copies("recorded-after");
    a_while();
    validated(&files).expect("Prelude's parts validate");
    assert_eq!(written() - after, 3 * an_entry);
}

/// spec 017 FR28: the files of the modules that a module imports are found ahead of the import walk as that finds them
/// ([`slean_olean::prevalidate::Ahead::submit`]): each imported module's `.olean` with the `.server`
/// and `.private` parts it has, then its `.ir.sig` and `.ir`, in the order the module names its imports.
#[test]
fn a_modules_imports_are_found_as_the_walk_finds_them() {
    let _serial = serial();
    init();
    let lib = lib_lean();
    let find = slean_olean::closure::in_library(&lib);
    let core = lib.join("Init/Core.olean");
    let img = slean_olean::image::Image::open_module(&core).unwrap();
    let data = slean_olean::module::ModuleData::read(&img, img.root()).unwrap();
    let names = slean_olean::closure::imports_of(&img, &data).unwrap();
    assert!(!names.is_empty(), "Init.Core imports modules");
    let text = |p: PathBuf| p.to_str().unwrap().to_string();
    let mut expected = Vec::new();
    for m in &names {
        let o = slean_base::modname::path(&lib, m, slean_base::part::Part::Olean);
        let mut parts = vec![text(o.clone())];
        for ext in ["olean.server", "olean.private"] {
            let p = o.with_extension(ext);
            if p.is_file() {
                parts.push(text(p));
            }
        }
        expected.push(parts);
        let ir: Vec<String> = ["ir.sig", "ir"]
            .iter()
            .map(|x| o.with_extension(x))
            .take_while(|p| p.is_file())
            .map(text)
            .collect();
        if !ir.is_empty() {
            expected.push(ir);
        }
    }
    assert_eq!(
        slean_olean::prevalidate::imported_chains(&find, core.to_str().unwrap(), |_| false),
        expected
    );
    // A file that is no module file has no imports to find.
    let junk = temp_dir().join("not-a-module.olean");
    std::fs::write(&junk, b"not an olean").unwrap();
    assert!(
        slean_olean::prevalidate::imported_chains(&find, junk.to_str().unwrap(), |_| false)
            .is_empty()
    );
}

/// spec 017 FR22: regions read with the same dependency list share its views, built once: also
/// once the regions of the list were freed and read again (they are the same, spec 011 FR32).
#[test]
fn dependency_views_are_shared_between_reads() {
    let _serial = serial();
    init();
    let lib = lib_lean();
    let server = std::fs::read(lib.join("Init/Prelude.olean.server")).unwrap();
    let d = temp_dir().join("views");
    std::fs::create_dir_all(&d).unwrap();
    // (a file of this test's own: another test's regions of the library's would have views already)
    let main = d.join("M.olean");
    std::fs::copy(lib.join("Init/Prelude.olean"), &main).unwrap();
    // SAFETY: the externs on region files of this test.
    unsafe {
        // Three fresh copies of the server part (each walked: unknown identities), over `m`.
        let built = slean_olean_abi::reader::dep_views_built();
        for copy in ["A.olean.server", "B.olean.server", "C.olean.server"] {
            let m = region_of(read(&main, &[]).expect("Prelude reads"));
            let copy = d.join(copy);
            std::fs::write(&copy, &server).unwrap();
            free(region_of(read(&copy, &[m]).expect("a copy reads")));
            free(m);
        }
        assert_eq!(slean_olean_abi::reader::dep_views_built() - built, 1);
    }
}
