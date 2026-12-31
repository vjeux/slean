//! `Init.System.IO` and `Init.System.FilePath`'s ports (slean-init's system lane) on slean-rt
//! alone: files written, read back, split into lines and removed through the ported functions.

use lean_obj::{LByteArray, LString, Value as _};
use lean_types::init::system::file_path::{FilePath, FilePathApi as _};
use lean_types::{ByteArray, OptionApi as _};
use slean_init::system::init::system::{file_path, io, io_error};

/// The runtime initialized once (its handles' class, its standard streams through the ported
/// `IO.FS.Stream.ofHandle`).
fn init() {
    static INIT: std::sync::Once = std::sync::Once::new();
    // SAFETY: initializes slean-rt once for the test process, before any test uses it.
    INIT.call_once(|| unsafe { slean_rt::lean::lean_initialize_runtime_module() });
}

fn path(p: &std::path::Path) -> FilePath {
    init();
    FilePath::mk(LString::new(p.to_str().expect("a UTF-8 path")))
}

fn scratch(name: &str) -> std::path::PathBuf {
    let d = std::env::temp_dir().join(format!("slean-init-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    d
}

/// spec 002 FR29: `IO.FS.writeFile`/`readFile`/`readBinFile`, `Handle.readToEnd` and
/// `Stream.lines` (over `Stream.ofHandle`) as Init/System/IO.lean defines them: lines lose their
/// `\n` or `\r\n`, a last line without one is kept, and a file that is not UTF-8 is a user error
/// naming it.
#[test]
fn files_read_and_write_as_lean_reads_and_writes_them() {
    let d = scratch("files");
    std::fs::create_dir_all(&d).unwrap();
    let f = d.join("a.txt");
    io::write_file(&path(&f), &LString::new("one\ntwo\r\nthree")).unwrap();
    assert_eq!(
        io::read_file(&path(&f)).unwrap().as_str(),
        "one\ntwo\r\nthree"
    );
    let bytes = io::read_bin_file(&path(&f)).unwrap();
    assert_eq!(
        LByteArray::cast_ref(bytes.as_obj()).as_slice(),
        b"one\ntwo\r\nthree"
    );

    let h = lean_types::externs::init::system::io::mk(&path(&f), 0).unwrap();
    let lines = io::stream_lines(io::of_handle(h)).unwrap();
    let lines: Vec<&str> = lines.iter().map(|l| l.as_str()).collect();
    assert_eq!(lines, ["one", "two", "three"]);

    let h = lean_types::externs::init::system::io::mk(&path(&f), 0).unwrap();
    assert_eq!(
        io::handle_read_to_end(&h).unwrap().as_str(),
        "one\ntwo\r\nthree"
    );
    drop(h); // (nobody removes the directory of an open file on Windows)

    // through the stream's `read`, whose `USize` argument arrives boxed (`lean_box_usize`)
    let h = lean_types::externs::init::system::io::mk(&path(&f), 0).unwrap();
    let all = io::stream_read_bin_to_end(io::of_handle(h)).unwrap();
    assert_eq!(
        LByteArray::cast_ref(all.as_obj()).as_slice(),
        b"one\ntwo\r\nthree"
    );

    let bad = d.join("bad.bin");
    let invalid = ByteArray::from_obj(LByteArray::from_slice(&[0xff, 0xfe]).into_obj());
    io::write_bin_file(&path(&bad), &invalid).unwrap();
    let e = io::read_file(&path(&bad)).unwrap_err();
    assert_eq!(
        io_error::to_string(e).as_str(),
        format!(
            "Tried to read file '{}' containing non UTF-8 data.",
            bad.display()
        )
    );
    let e = io::read_file(&path(&d.join("missing"))).unwrap_err();
    // (it asks for the file's size first, which libuv does: its own number on Windows, in official Lean's words, too)
    let number = if cfg!(windows) { 4058 } else { 2 };
    assert_eq!(
        io_error::to_string(e).as_str(),
        format!(
            "no such file or directory (error code: {number})\n  file: {}",
            d.join("missing").display()
        )
    );
    std::fs::remove_dir_all(&d).unwrap();
}

/// spec 002 FR29: `IO.FS.createDirAll` makes the missing parents, `removeDirAll` removes a tree
/// (its symlinks not followed), and `isDir`/`pathExists` see the result.
#[cfg(unix)]
#[test]
fn directory_trees_are_made_and_removed() {
    let d = scratch("dirs");
    let deep = d.join("x").join("y").join("z");
    io::create_dir_all(path(&deep)).unwrap();
    assert!(io::is_dir(&path(&deep)));
    // again: an existing directory is no error
    io::create_dir_all(path(&deep)).unwrap();
    std::fs::write(deep.join("f"), "f").unwrap();
    let outside = scratch("dirs-outside");
    std::fs::create_dir_all(&outside).unwrap();
    std::fs::write(outside.join("kept"), "kept").unwrap();
    std::os::unix::fs::symlink(&outside, d.join("x").join("link")).unwrap();
    io::remove_dir_all(&path(&d)).unwrap();
    assert!(!io::path_exists(&path(&d)));
    assert!(
        outside.join("kept").exists(),
        "a symlink's target is not followed"
    );
    std::fs::remove_dir_all(&outside).unwrap();
}

/// Each kind of link that this system has, with what makes one: at its first path, to its second.
type MakesLink = fn(&std::path::Path, &std::path::Path);
#[cfg(unix)]
const LINKS: &[(&str, MakesLink)] = &[("a link", |at, to| {
    std::os::unix::fs::symlink(to, at).unwrap()
})];
#[cfg(windows)]
const LINKS: &[(&str, MakesLink)] = &[
    ("a link to a directory", |at, to| {
        std::os::windows::fs::symlink_dir(to, at).unwrap()
    }),
    ("a link to a file", |at, to| {
        std::os::windows::fs::symlink_file(to, at).unwrap()
    }),
    ("a junction", |at, to| {
        let mut cmd = std::process::Command::new("cmd");
        let made = cmd.args(["/c", "mklink", "/J"]).arg(at).arg(to).output();
        assert!(made.unwrap().status.success(), "mklink /J {at:?} {to:?}");
    }),
];

/// spec 010 FR94: `IO.FS.removeDirAll` removes a link and leaves what it leads to, whether it's what is to be removed (with
/// separators at its end too) or in a directory that is: one to a directory, to a file, to another link, to a directory
/// above it, and one that leads nowhere. Red first: what a link led to was emptied, and on Windows a link in a directory was an
/// error.
#[test]
fn a_directory_is_removed_without_going_through_a_link() {
    let top = scratch("links");
    let (there, nowhere) = (top.join("there"), top.join("nowhere"));
    let file = there.join("sub").join("file");
    std::fs::create_dir_all(there.join("sub")).unwrap();
    std::fs::write(&file, "kept").unwrap();
    let is_there = || std::fs::read_to_string(&file).is_ok_and(|text| text == "kept");
    let is_gone = |p: &std::path::Path| p.symlink_metadata().is_err();
    for (kind, link) in LINKS {
        let another = top.join("another");
        link(&another, &there.join("sub"));
        let above = top.join("above");
        let places = [
            ("a directory", there.join("sub")),
            ("a file", file.clone()),
            ("a link", another.clone()),
            ("nowhere", nowhere.clone()),
            ("a directory above it", above.clone()),
        ];
        for (what, to) in &places {
            for end in ["", "/", "///"] {
                std::fs::create_dir_all(above.join("in")).unwrap();
                let at = above.join("in").join("link");
                link(&at, to);
                io::remove_dir_all(&path(format!("{}{end}", at.display()).as_ref()))
                    .unwrap_or_else(|e| {
                        panic!(
                            "{kind} to {what}, {end:?}: {}",
                            io_error::to_string(e).as_str()
                        )
                    });
                assert!(is_gone(&at) && is_there(), "{kind} to {what}, {end:?}");
                link(&at, to);
                std::fs::write(above.join("file"), "gone").unwrap();
                io::remove_dir_all(&path(format!("{}{end}", above.display()).as_ref()))
                    .unwrap_or_else(|e| {
                        panic!(
                            "{kind} to {what} inside: {}",
                            io_error::to_string(e).as_str()
                        )
                    });
                assert!(is_gone(&above) && is_there(), "{kind} to {what} inside");
            }
        }
        assert!(!is_gone(&another), "{kind} that a link led to");
        io::remove_dir_all(&path(&another)).unwrap();
    }
    std::fs::remove_dir_all(&top).unwrap();
}

/// spec 002 FR29: the path functions on Lean objects (`System.FilePath.parent`, `fileName`,
/// `withExtension`, `join`).
#[test]
fn paths_split_and_join_as_lean_objects() {
    let p = FilePath::mk(LString::new("/a/b/file.tar.gz"));
    let parent = file_path::parent(p.clone()).get().cloned().unwrap();
    assert_eq!(parent.to_string().as_str(), "/a/b");
    assert_eq!(
        file_path::file_name(p.clone()).get().unwrap().as_str(),
        "file.tar.gz"
    );
    assert_eq!(
        file_path::with_extension(p.clone(), &LString::new("xz"))
            .to_string()
            .as_str(),
        // (it goes together again with the system's own separator)
        if cfg!(windows) {
            "/a/b\\file.tar.xz"
        } else {
            "/a/b/file.tar.xz"
        }
    );
    let abs = FilePath::mk(LString::new("/c"));
    assert_eq!(file_path::join(p, abs).to_string().as_str(), "/c");
}

/// spec 002 FR29: `IO.FS.Stream.ofBuffer`: writes land at the position and move it, `getLine`
/// keeps its `\n` but stops before a `\0`, and `read` takes at most what is left.
#[test]
fn buffer_streams_read_and_write_at_their_position() {
    use lean_obj::closure::{Closure, decode_est_out};
    use lean_obj::{Nat, Obj};
    use lean_types::init::system::io::{Buffer, BufferApi as _, Stream, StreamApi as _};
    init();
    let call = |s: &Stream, f: &Obj, args: Vec<Obj>| -> Obj {
        let _ = s;
        decode_est_out(Closure::cast_ref(f).apply(args)).unwrap_or_else(|_| panic!("an IO error"))
    };
    let empty = ByteArray::from_obj(LByteArray::new().into_obj());
    let r = io::mk_ref(Buffer::mk(empty, Nat::small(0)).into_obj());
    let s = io::of_buffer(r.clone());
    call(
        &s,
        s.put_str(),
        vec![LString::new("ab\n").into_obj(), Obj::boxed(0)],
    );
    let bytes = ByteArray::from_obj(LByteArray::from_slice(b"c\0d").into_obj());
    call(&s, s.write(), vec![bytes.into_obj(), Obj::boxed(0)]);
    let b = lean_types::externs::init::system::st::r_ref_get_(lean_types::init::system::st::Ref::<
        Obj,
        Buffer,
    >::cast_ref(&r));
    assert_eq!(
        LByteArray::cast_ref(b.data().as_obj()).as_slice(),
        b"ab\nc\0d"
    );
    assert_eq!(b.pos().to_u64(), Some(6));

    // the same bytes read back from the start
    let r = io::mk_ref(b.with_pos(Nat::small(0)).into_obj());
    let s = io::of_buffer(r);
    let line = call(&s, s.get_line(), vec![Obj::boxed(0)]);
    assert_eq!(LString::cast_ref(&line).as_str(), "ab\n");
    let line = call(&s, s.get_line(), vec![Obj::boxed(0)]);
    assert_eq!(LString::cast_ref(&line).as_str(), "c");
    use lean_obj::ffi::IntoBoxed as _;
    let rest = call(&s, s.read(), vec![10usize.into_boxed(), Obj::boxed(0)]);
    assert_eq!(LByteArray::cast_ref(&rest).as_slice(), b"\0d");
    let is_tty = Closure::cast_ref(s.is_tty()).apply1(Obj::boxed(0));
    assert_eq!(is_tty.unbox(), Some(0));
}

/// spec 002 FR29: `System.FilePath.walkDir`: every entry under the root, a directory's entries
/// when `enter` accepts it, and a symlinked directory entered through its link (its metadata
/// follows the link).
#[cfg(unix)]
#[test]
fn walks_visit_the_directories_enter_accepts() {
    use lean_obj::Obj;
    use lean_obj::closure::{Closure, est_out};
    let d = scratch("walk");
    std::fs::create_dir_all(d.join("a/b")).unwrap();
    std::fs::write(d.join("a/b/c.txt"), "").unwrap();
    std::fs::write(d.join("d.txt"), "").unwrap();
    std::os::unix::fs::symlink(d.join("a"), d.join("link")).unwrap();
    let walk = |enter: Obj| -> Vec<String> {
        let ps = io::walk_dir(path(&d), enter).unwrap();
        let mut got: Vec<String> = ps
            .iter()
            .map(|p| p.to_string().as_str().to_string())
            .collect();
        got.sort();
        got
    };
    let all = Closure::from_fn_with(vec![], 2, |_, _| est_out(Ok(Obj::boxed(1)))).into_obj();
    let want: Vec<String> = [
        "a",
        "a/b",
        "a/b/c.txt",
        "d.txt",
        "link",
        "link/b",
        "link/b/c.txt",
    ]
    .iter()
    .map(|s| d.join(s).display().to_string())
    .collect();
    assert_eq!(walk(all), want);
    // `enter` refusing `a/b` (under either name) keeps `b` but not its entries
    let not_b = Closure::from_fn_with(vec![], 2, |_, a| {
        let p = lean_types::init::system::file_path::FilePath::cast_ref(&a[0]);
        est_out(Ok(Obj::boxed(usize::from(
            !p.to_string().as_str().ends_with("/b"),
        ))))
    })
    .into_obj();
    let want: Vec<String> = ["a", "a/b", "d.txt", "link", "link/b"]
        .iter()
        .map(|s| d.join(s).display().to_string())
        .collect();
    assert_eq!(walk(not_b), want);
    std::fs::remove_dir_all(&d).unwrap();
}

/// spec 017 FR45: `walkDir` finds what slean serves in a directory, one that's there or one that's only served, by the names in it: it asks of no
/// file what it is, since a file's metadata has its size, too, for which some would have to be made. A file on the disk stays what it is there. And an
/// entry that says no more than an error ends the walk with it (a link that leads to itself), as Lean's does. `createDirAll` and `removeDirAll` see none of
/// what's served.
#[cfg(unix)]
#[test]
fn a_walk_goes_by_the_names_that_are_served() {
    use lean_obj::Obj;
    use lean_obj::closure::{Closure, est_out};
    use slean_rt_core::io::{VirtualFile, set_virtual_file_hook, set_virtual_names_hook};
    static ASKED: std::sync::Mutex<Vec<String>> = std::sync::Mutex::new(Vec::new());
    let d = scratch("served");
    std::fs::create_dir_all(d.join("Served")).unwrap();
    std::fs::write(d.join("Served/there"), "").unwrap();
    set_virtual_names_hook(|path| {
        let served = |names: &[(&str, bool)]| {
            let own = names.iter().map(|(name, is)| (name.to_string(), *is));
            Some(own.collect())
        };
        // (what's on the disk is a file, whatever is served by its name)
        match path {
            path if path.ends_with(b"/Served") => {
                served(&[("Below", true), ("Module.olean", false), ("there", true)])
            }
            path if path.ends_with(b"/Served/Below") => served(&[("Deep.olean", false)]),
            _ => None,
        }
    });
    set_virtual_file_hook(|path, _| {
        let path = String::from_utf8_lossy(path).into_owned();
        let is_dir = path.ends_with("/Served/Below");
        if path.contains("/Served/") {
            ASKED.lock().unwrap().push(path);
        }
        is_dir.then_some(VirtualFile {
            size: 0,
            mtime_sec: 0,
            mtime_nsec: 0,
            is_dir,
        })
    });
    let walk = || {
        let all = Closure::from_fn_with(vec![], 2, |_, _| est_out(Ok(Obj::boxed(1)))).into_obj();
        let mut got: Vec<String> = io::walk_dir(path(&d), all)
            .map_err(|e| io_error::to_string(e).as_str().to_owned())?
            .iter()
            .map(|p| p.to_string().as_str().replace(d.to_str().unwrap(), ""))
            .collect();
        got.sort();
        Ok::<_, String>(got)
    };
    let want = [
        "/Served",
        "/Served/Below",
        "/Served/Below/Deep.olean",
        "/Served/Module.olean",
        "/Served/there",
    ];
    assert_eq!(walk().unwrap(), want);
    assert_eq!(*ASKED.lock().unwrap(), Vec::<String>::new());
    std::os::unix::fs::symlink("loop", d.join("loop")).unwrap();
    let e = walk().unwrap_err();
    assert!(e.contains("too many"), "{e}");
    std::fs::remove_file(d.join("loop")).unwrap();
    // Who makes a directory or deletes one with all that's in it goes by the disk: `Below` is only served, and what else is served can't be deleted by
    // its name.
    let below = d.join("Served/Below/New");
    assert!(io::is_dir(&path(below.parent().unwrap())));
    io::create_dir_all(path(&below)).unwrap();
    assert!(below.is_dir());
    std::fs::write(below.join("file"), "").unwrap();
    io::remove_dir_all(&path(&d.join("Served"))).unwrap();
    assert!(!d.join("Served").exists());
    // (and is over with it: another call on the same thread finds what's served again)
    std::fs::create_dir(d.join("Served")).unwrap();
    std::fs::write(d.join("Served/there"), "").unwrap();
    assert_eq!(walk().unwrap(), want);
    std::fs::remove_dir_all(&d).unwrap();
}

/// spec 002 FR29: `ST.Prim.Ref.set`, `modifyUnsafe` and `modifyGetUnsafe` (over the runtime's
/// `take`, `put` and `swap`), `IO.TaskState.toString` and `IO.FS.DirEntry.path`.
#[test]
fn references_task_states_and_directory_entries() {
    use lean_obj::Obj;
    use lean_obj::closure::Closure;
    use lean_types::init::system::io::{DirEntry, DirEntryApi as _, TaskState};
    use slean_init::system::init::system::st;
    init();
    let r = lean_types::externs::init::system::st::prim_mk_ref::<Obj, Obj>(Obj::boxed(1));
    st::prim_ref_set(&r, Obj::boxed(2));
    assert_eq!(
        lean_types::externs::init::system::st::r_ref_get_(&r).unbox(),
        Some(2)
    );
    let add_ten = Closure::from_fn(1, |a| Obj::boxed(a[0].unbox().unwrap() + 10));
    st::prim_ref_modify_unsafe(&r, add_ten.into_obj());
    assert_eq!(
        lean_types::externs::init::system::st::r_ref_get_(&r).unbox(),
        Some(12)
    );
    // `(old, old + 1)`: returns the old value and stores the next
    let bump = Closure::from_fn(1, |a| {
        let v = a[0].unbox().unwrap();
        Obj::new_ctor(0, [Obj::boxed(v), Obj::boxed(v + 1)], 0).finish()
    });
    assert_eq!(
        st::prim_ref_modify_get_unsafe(&r, bump.into_obj()).unbox(),
        Some(12)
    );
    assert_eq!(
        lean_types::externs::init::system::st::r_ref_get_(&r).unbox(),
        Some(13)
    );
    assert_eq!(
        io::task_state_to_string(TaskState::Running).as_str(),
        "running"
    );
    assert_eq!(
        io::task_state_to_string(TaskState::Finished).as_str(),
        "finished"
    );
    let entry = DirEntry::mk(
        FilePath::mk(LString::new("/tmp/dir")),
        LString::new("f.lean"),
    );
    assert_eq!(
        io::dir_entry_path(entry).to_string().as_str(),
        if cfg!(windows) {
            "/tmp/dir\\f.lean"
        } else {
            "/tmp/dir/f.lean"
        }
    );
}

/// spec 002 FR29: `EIO.toBaseIO` turns an action's error into `Except.error`, `BaseIO.toIO` runs a
/// `BaseIO` action, and `instMonadExceptOfEIO`'s `tryCatch` runs its handler on an error only.
#[test]
fn eio_actions_convert_and_catch() {
    use lean_obj::Obj;
    use lean_obj::closure::Closure;
    use lean_types::init::prelude::ExceptView;
    init();
    // an `EIO` action: the world, then an `EStateM`-shaped result (`lean_obj::closure::est_out`)
    let failing = Closure::from_fn(1, |_| lean_obj::closure::est_out(Err(Obj::boxed(3))));
    let ok = Closure::from_fn(1, |_| lean_obj::closure::est_out(Ok(Obj::boxed(4))));
    match io::eio_to_base_io(failing.clone().into_obj()).view() {
        ExceptView::Error { .. } => {}
        _ => panic!("the error"),
    }
    // a `BaseIO` action returns its value as it is
    let base = Closure::from_fn(1, |_| Obj::boxed(5));
    assert_eq!(io::base_io_to_io(base.into_obj()).unwrap().unbox(), Some(5));
    let handler = Closure::from_fn(2, |a| {
        lean_obj::closure::est_out(Ok(Obj::boxed(a[0].unbox().unwrap() * 100)))
    });
    let caught =
        io::inst_monad_except_of_eio_try_catch(failing.into_obj(), handler.clone().into_obj());
    assert_eq!(caught.unwrap().unbox(), Some(300));
    let untouched = io::inst_monad_except_of_eio_try_catch(ok.into_obj(), handler.into_obj());
    assert_eq!(untouched.unwrap().unbox(), Some(4));
}

/// Run as a child by [`processes_run_and_report_as_v4_37_does`] (`SLEAN_INIT_TEST_CHILD` set):
/// writes bytes that are not UTF-8 to its standard error and exits with code 3. Nothing otherwise.
#[test]
fn child_writing_invalid_utf8_to_stderr() {
    if std::env::var_os("SLEAN_INIT_TEST_CHILD").is_some() {
        use std::io::Write as _;
        std::io::stderr().write_all(b"\xffbad").unwrap();
        std::process::exit(3);
    }
}

/// `IO.Process.SpawnArgs` for `cmd args` (the streams inherited, as `binOutput` ignores them), the
/// environment inherited plus `env`.
fn spawn_args(
    cmd: &str,
    args: &[&str],
    env: &[(&str, &str)],
) -> lean_types::init::system::io::SpawnArgs {
    use lean_types::init::system::io::{
        SpawnArgs, SpawnArgsApi as _, Stdio, StdioConfig, StdioConfigApi as _,
    };
    use lean_types::{Prod, ProdApi as _};
    init();
    SpawnArgs::mk(
        StdioConfig::mk(Stdio::Inherit, Stdio::Inherit, Stdio::Inherit),
        LString::new(cmd),
        lean_obj::LArray::from_vec(args.iter().map(|a| LString::new(a)).collect()),
        lean_types::Option::none(),
        lean_obj::LArray::from_vec(
            env.iter()
                .map(|(k, v)| Prod::new(LString::new(k), lean_types::Option::some(LString::new(v))))
                .collect(),
        ),
        true,
        false,
    )
}

/// spec 036 FR3: v4.37's `IO.Process.run` and `IO.Process.output` (through `binOutput` and
/// `decodeOutput`, Init/System/IO.lean) answer as stock v4.37.0's do, each message checked against
/// `lean --run` of v4.37.0: a failing command's error carries its exit code and its standard
/// error (invalid UTF-8 replaced by U+FFFD), output that is not UTF-8 is an error naming the
/// stream once the child has exited, and the child need not read its input.
#[test]
fn processes_run_and_report_as_v4_37_does() {
    use lean_types::init::system::io::OutputApi as _;
    let none = lean_types::Option::none;
    let some = |s: &str| lean_types::Option::some(LString::new(s));
    let msg = |e| io_error::to_string(e).as_str().to_string();
    let e = io::run(spawn_args("false", &[], &[]), none()).unwrap_err();
    assert_eq!(msg(e), "process 'false' exited with code 1\nstderr:\n");
    let e = io::run(spawn_args("printf", &["\\377"], &[]), none()).unwrap_err();
    assert_eq!(
        msg(e),
        "process 'printf' wrote non-UTF-8 data to its standard output"
    );
    let e = io::output(spawn_args("printf", &["a\\377"], &[]), none()).unwrap_err();
    assert_eq!(
        msg(e),
        "process 'printf' wrote non-UTF-8 data to its standard output"
    );
    let exe = std::env::current_exe().unwrap();
    let exe = exe.to_str().unwrap();
    let child = || {
        spawn_args(
            exe,
            &[
                "child_writing_invalid_utf8_to_stderr",
                "--exact",
                "--nocapture",
            ],
            &[("SLEAN_INIT_TEST_CHILD", "1")],
        )
    };
    let e = io::run(child(), none()).unwrap_err();
    assert_eq!(
        msg(e),
        format!("process '{exe}' exited with code 3\nstderr:\n\u{FFFD}bad")
    );
    let e = io::output(child(), none()).unwrap_err();
    assert_eq!(
        msg(e),
        format!("process '{exe}' wrote non-UTF-8 data to its standard error")
    );
    let s = io::run(spawn_args("true", &[], &[]), some("unread input")).unwrap();
    assert_eq!(s.as_str(), "");
    let s = io::run(spawn_args("cat", &[], &[]), some("héllo")).unwrap();
    assert_eq!(s.as_str(), "héllo");
    let o = io::output(spawn_args("cat", &["/nonexistent-slean-proc"], &[]), none()).unwrap();
    assert_eq!(o.exit_code(), 1);
    assert_eq!(o.stdout().as_str(), "");
    assert!(o.stderr().as_str().contains("/nonexistent-slean-proc"));
}
