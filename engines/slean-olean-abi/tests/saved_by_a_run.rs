//! A file that `CompactedRegion.save` writes is one that a run changes outside, as those of `IO.FS` are (spec 044 FR39, FR41, FR62).

// Lean's Init ports: what the runtime takes from Init.
use slean_init as _;
use slean_olean_abi::externs::lean_compacted_region_save;
use slean_rt::lean::*;
use slean_rt::runs::{self, Run};
use slean_rt::session::{self, Ended, Session};
use slean_rt::stop::run_apart;
use std::path::{Path, PathBuf};
use std::sync::Arc;

/// `Lean.saveModuleData path`, of a number: whether it's written.
fn save(path: &Path) -> bool {
    // SAFETY: new objects, lent and released; the result is owned.
    unsafe {
        let (name, none) = (mk_string(path.to_str().unwrap()), lean_box(0));
        let deps = lean_alloc_array(0, 0);
        let saved = lean_compacted_region_save(name, none, lean_box(7), deps, none, 0);
        let is_well = lean_io_result_is_ok(saved);
        [name, deps, saved].into_iter().for_each(|o| lean_dec(o));
        is_well
    }
}

/// spec 044 FR39, FR41, FR62: a run that has only its imports' code here leaves before it saves a file, and one that has left saves none. One that may leave and doesn't for this has the
/// build told of it first, and stays from then on, unless the file is its own result. (Red first: the first two wrote it, and no build was told.)
#[test]
fn a_run_that_saves_a_file_changes_something_outside() {
    // SAFETY: once, before any Lean code runs in this process.
    unsafe { slean_rt::init::lean_initialize_runtime_module() };
    session::enable();
    slean_rt::task::lean_init_task_manager_using(2);
    session::freeze();
    let dir = std::env::temp_dir().join(format!("slean-saved-by-a-run-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("M.olean");
    let does = |s: &Arc<Session>, f: fn(PathBuf) -> [bool; 2]| {
        let at = file.clone();
        run_apart(s, move || f(at)).unwrap()
    };

    let s = Session::new();
    s.only_imports_run();
    assert_eq!(does(&s, |at| [save(&at); 2]), Err(Ended::Left));

    let s = Session::new();
    s.shares_process(true);
    let (tell, told) = std::sync::mpsc::channel();
    let at = file.clone();
    let left = run_apart(&s, move || {
        assert!(session::leave("a test"));
        tell.send(save(&at)).unwrap();
    });
    assert_eq!(left.unwrap(), Err(Ended::Left));
    assert_eq!(told.recv(), Ok(false));
    assert!(!file.exists());

    // the run's own result, once Lean code can't ask for one any more: what its options name, and nothing else
    let ends = |path: PathBuf, over: bool| {
        let s = Session::new();
        s.only_imports_run();
        let its = file.to_str().unwrap().to_string();
        run_apart(&s, move || {
            runs::writes_outputs_of(&["-o".into(), its]);
            assert!(!over || session::leave("a test"));
            runs::asks_to_write_its_result(&path).is_ok()
        })
        .unwrap()
    };
    assert_eq!(ends(file.clone(), false), Ok(true));
    assert_eq!(ends(dir.join("N.olean"), false), Err(Ended::Left));
    assert_eq!(ends(file.clone(), true), Err(Ended::Left));

    for is_its_own in [false, true] {
        let s = Session::new();
        s.shares_process(true);
        let run: Option<Run> = runs::run("M", None);
        run.iter().for_each(|run| run.notes(&s));
        let r = does(
            &s,
            match is_its_own {
                false => |at| [save(&at), session::may_leave()],
                true => |at| {
                    runs::writes_outputs_of(&["-o".into(), at.to_str().unwrap().into()]);
                    [save(&at), session::may_leave()]
                },
            },
        );
        // (on Windows no run shares a build's process yet, and nobody has it noted)
        let may_leave = is_its_own || cfg!(windows);
        assert_eq!(r, Ok([true, may_leave]), "its own: {is_its_own}");
        assert_eq!(
            run.is_none_or(|run| run.had_effects()),
            !is_its_own || cfg!(windows)
        );
        std::fs::remove_file(&file).unwrap();
    }
    std::fs::remove_dir_all(&dir).unwrap();
}
