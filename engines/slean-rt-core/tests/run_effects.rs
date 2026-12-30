//! spec 044 FR41: what the run of a module in a process of its own changes outside is noted before it happens, for the build that has started it: on Linux in the build's
//! table, on macOS and Windows in the file that `slean_base::imported` has for it.
#![cfg(feature = "abi")]

// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call
use slean_rt as _;

mod in_a_child;

use in_a_child::{case, child, on, start, write_to};
use slean_rt_core::frame::Owned;
use slean_rt_core::io::{
    lean_io_create_tempdir, lean_io_create_tempfile, lean_io_hard_link, lean_io_prim_handle_mk,
    lean_io_remove_dir, lean_io_remove_file,
};
use slean_rt_core::runs;
use slean_rt_core::uv::system::lean_uv_os_unsetenv;
use std::path::{Path, PathBuf};

/// spec 044 FR41: writing, making and deleting a file, starting a program and opening a socket are
/// effects; reading is none, nor what the run is there to write, nor its temporary files. A process
/// started for a run notes its effects for the build that started it. (Red first: another module's file
/// below a directory with this one's name; what's reached by `..` out of a temporary directory; and
/// another name in there for a file that was there before.)
#[test]
fn a_run_s_effects_are_noted_before_they_happen() {
    let test = "a_run_s_effects_are_noted_before_they_happen";
    if let Some(how) = case() {
        runs::read_environment();
        assert_eq!(std::env::var_os("SLEAN_INTERNAL_RUNS"), None);
        start();
        let dir = std::env::temp_dir().join(format!("slean-effects-{}", std::process::id()));
        std::fs::create_dir(&dir).unwrap();
        effects_of(&how, &dir);
        std::fs::remove_dir_all(&dir).unwrap();
        return;
    }
    for (how, has) in [
        ("read", false),
        ("outputs", false),
        ("temporary", false),
        ("write", true),
        ("remove", true),
        ("beside", true),
        ("below", true),
        ("out-of-a-temporary-directory", true),
        ("another-name", true),
        ("process", true),
        ("socket", true),
        ("write-in-another-environment", true),
        ("write-and-another-lean", true),
    ] {
        let had = Noted::of(how);
        // (in a file a run says itself that it had none, once it has begun)
        let says_so = matches!(had, Noted::InAFile(_));
        assert_eq!(had.effects(), says_so, "{how}: before it");
        let out = child(test, how, Some(had.variable()));
        let ended_well = out.ends_with("exit status: 0") || out.ends_with("exit code: 0");
        assert!(ended_well, "{how}: {out}");
        assert_eq!(had.effects(), has, "{how}");
    }
}

/// Where the build has a run's effects noted.
enum Noted {
    InItsTable(runs::Run),
    InAFile(slean_base::imported::Asked),
}

impl Noted {
    fn of(run: &str) -> Noted {
        if let Some(run) = runs::run(run, None) {
            return Noted::InItsTable(run);
        }
        let made = format!("slean-effects-of-{run}-{}.olean", std::process::id());
        let asked = slean_base::imported::Asked::of(&std::env::temp_dir().join(made));
        Noted::InAFile(asked.unwrap())
    }

    fn effects(&self) -> bool {
        match self {
            Noted::InItsTable(run) => run.had_effects(),
            Noted::InAFile(asked) => asked.has_changed_something(),
        }
    }

    fn variable(&self) -> (&str, String) {
        match self {
            Noted::InItsTable(run) => run.variable(),
            Noted::InAFile(asked) => {
                let (name, file) = asked.variable().unwrap();
                (name, file.to_string())
            }
        }
    }
}

/// A directory that `IO.FS.createTempDir` makes.
fn temporary_directory() -> PathBuf {
    // SAFETY: an owned result of a function without arguments.
    let made = unsafe { Owned::from_raw(lean_io_create_tempdir()) };
    let made = made.borrow().field(0).str_bytes().unwrap().to_vec();
    String::from_utf8(made).unwrap().into()
}

/// `IO.FS.hardLink`.
fn another_name(file: &[u8], name: &[u8]) {
    // SAFETY (both): borrowed strings.
    on(file, |file| {
        let its = on(name, |name| unsafe { lean_io_hard_link(file, name) });
        its.into_raw()
    });
}

fn effects_of(how: &str, dir: &Path) {
    let bytes = |p: &Path| p.to_str().unwrap().as_bytes().to_vec();
    // SAFETY (each): a borrowed string.
    let remove = |path: &[u8]| drop(on(path, |p| unsafe { lean_io_remove_file(p) }));
    let (olean, ilean) = (dir.join("Pk/Foo.olean"), dir.join("Pk/Foo.ilean"));
    std::fs::create_dir(dir.join("Pk")).unwrap();
    runs::writes_outputs_of(&[
        "Foo.lean".into(),
        "-o".into(),
        olean.to_str().unwrap().into(),
        "-i".into(),
        ilean.to_str().unwrap().into(),
    ]);
    match how {
        "read" => {
            std::fs::write(dir.join("x"), "x").unwrap();
            // SAFETY: a borrowed string and a mode.
            on(&bytes(&dir.join("x")), |p| unsafe {
                lean_io_prim_handle_mk(p, 0)
            });
        }
        "outputs" => {
            write_to(&olean);
            write_to(&ilean);
            write_to(&dir.join("Pk/Foo.olean.private"));
            remove(&bytes(&ilean));
        }
        "temporary" => {
            // SAFETY: an owned result of a function without arguments.
            let file = unsafe { Owned::from_raw(lean_io_create_tempfile()) };
            let file = file
                .borrow()
                .field(0)
                .field(1)
                .str_bytes()
                .unwrap()
                .to_vec();
            let made = temporary_directory();
            let inside = made.join("x");
            write_to(&inside);
            remove(&bytes(&inside));
            another_name(&file, &bytes(&made.join("y")));
            remove(&bytes(&made.join("y")));
            remove(&file);
            // SAFETY: a borrowed string.
            on(&bytes(&made), |p| unsafe { lean_io_remove_dir(p) });
        }
        // (it lies beside the directory that the run has made for itself)
        "out-of-a-temporary-directory" => {
            let made = temporary_directory();
            let name = format!("slean-effects-x-{}", std::process::id());
            write_to(&made.join("..").join(&name));
            std::fs::remove_file(made.parent().unwrap().join(name)).unwrap();
            std::fs::remove_dir(made).unwrap();
        }
        // (whoever writes there writes into the file that has the other name)
        "another-name" => {
            let made = temporary_directory();
            std::fs::write(dir.join("x"), "x").unwrap();
            another_name(&bytes(&dir.join("x")), &bytes(&made.join("x")));
            std::fs::remove_dir_all(made).unwrap();
        }
        "write" => write_to(&dir.join("x")),
        // (what `Std.Internal.UV.System.osUnsetenv` does: a run's own code can take away how the build has told it where it's to say so)
        "write-in-another-environment" => {
            for name in ["SLEAN_INTERNAL_IMPORTED", "SLEAN_INTERNAL_RUNS"] {
                let name = Owned::string(name.as_bytes()).into_raw();
                // SAFETY: an owned string; an owned result.
                drop(unsafe { Owned::from_raw(lean_uv_os_unsetenv(name)) });
            }
            write_to(&dir.join("x"));
        }
        // (a `lean` that it starts itself, with all that it inherits, has nothing to say there)
        "write-and-another-lean" => {
            write_to(&dir.join("x"));
            let its = child("a_run_s_effects_are_noted_before_they_happen", "read", None);
            assert!(its.ends_with(": 0"), "{its}");
        }
        "remove" => {
            std::fs::write(dir.join("x"), "x").unwrap();
            remove(&bytes(&dir.join("x")));
        }
        // (`Foo` is the module's, `Foob` is not)
        "beside" => write_to(&dir.join("Pk/Foob.olean")),
        // (nor `Foo.Bar`)
        "below" => {
            std::fs::create_dir(dir.join("Pk/Foo")).unwrap();
            write_to(&dir.join("Pk/Foo/Bar.olean"));
        }
        "process" => {
            let text = |s: &str| Owned::string(s.as_bytes());
            let empty = || Owned::array(vec![]);
            // a program that does nothing, its standard streams inherited
            let program = match cfg!(windows) {
                true => ("cmd", vec![text("/c"), text("exit")]),
                false => ("true", vec![]),
            };
            let streams = Owned::ctor(0, vec![], &[1, 1, 1]);
            let none = Owned::boxed(0);
            let arguments = Owned::array(program.1);
            let fields = vec![streams, text(program.0), arguments, none, empty()];
            let args = Owned::ctor(0, fields, &[1, 0]).into_raw();
            // SAFETY: an owned `SpawnArgs`; an owned result.
            let r = unsafe { Owned::from_raw(slean_rt_core::process::lean_io_process_spawn(args)) };
            assert_eq!(r.borrow().ctor_tag(), Some(0));
        }
        "socket" => {
            // SAFETY: an owned result.
            drop(unsafe { Owned::from_raw(slean_rt_core::uv::tcp::lean_uv_tcp_new()) });
        }
        how => unreachable!("{how}"),
    }
}
