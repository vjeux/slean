//! spec 035 FR38: a starter is to its caller what the `lean.exe` beside it would be. This program is
//! the test, and, copied beside a starter as `lean.exe`, what the starter starts: `START_TEST` says
//! what that one does.

#[cfg(not(windows))]
fn main() {}

#[cfg(windows)]
fn main() {
    match std::env::var("START_TEST").as_deref() {
        Ok("test") => windows::test(),
        Ok(what) => windows::act_as_lean(what),
        Err(_) => windows::test_on_its_own_console(),
    }
}

#[cfg(windows)]
mod windows {
    use slean_os::next::Next;
    use std::io::{Read as _, Write as _};
    use std::os::windows::process::CommandExt as _;
    use std::path::{Path, PathBuf};
    use std::process::{Child, Command, Stdio};
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::time::{Duration, Instant};
    use windows_sys::Win32::System::Console::{
        CTRL_C_EVENT, GenerateConsoleCtrlEvent, SetConsoleCtrlHandler,
    };
    use windows_sys::Win32::System::Threading::CREATE_NO_WINDOW;

    static INTERRUPTED: AtomicBool = AtomicBool::new(false);

    unsafe extern "system" fn on_ctrl_c(_: u32) -> windows_sys::core::BOOL {
        INTERRUPTED.store(true, Ordering::SeqCst);
        1
    }

    /// The `lean.exe` a starter started.
    pub fn act_as_lean(what: &str) {
        let mut out = std::io::stdout();
        match what {
            // Its name and arguments, one a line, then what it reads.
            "echo" => {
                for a in std::env::args() {
                    writeln!(out, "[{a}]").unwrap();
                }
                let mut input = Vec::new();
                std::io::stdin().read_to_end(&mut input).unwrap();
                out.write_all(&input).unwrap();
                eprint!("to stderr");
            }
            // Says it is ready, then takes a moment to stop after Ctrl+C.
            "tidy" => {
                // SAFETY: the handler is a function of this program.
                unsafe { SetConsoleCtrlHandler(Some(on_ctrl_c), 1) };
                writeln!(out, "ready").unwrap();
                let t = Instant::now();
                while !INTERRUPTED.load(Ordering::SeqCst) {
                    assert!(t.elapsed() < Duration::from_secs(30), "no Ctrl+C came");
                    std::thread::sleep(Duration::from_millis(5));
                }
                std::thread::sleep(Duration::from_millis(500));
                writeln!(out, "tidied").unwrap();
                std::process::exit(7);
            }
            "wait" => {
                writeln!(out, "ready").unwrap();
                std::thread::sleep(Duration::from_secs(60));
            }
            // Asks for a next one, twice, and says what each has. (Without a starter that would start one it says so.)
            "next" => {
                const NTH: &str = "START_TEST_NTH";
                let nth = std::env::var(NTH).unwrap_or("0".into());
                let args: Vec<String> = std::env::args().skip(1).collect();
                writeln!(out, "{nth}: {}", args.join("|")).unwrap();
                let starter = std::env::var(slean_os::next::VARIABLE);
                if starter.is_err() {
                    writeln!(out, "no starter").unwrap();
                }
                let more = format!("{NTH}=");
                let next = Next::new(std::env::vars_os(), &more, starter.ok().as_deref());
                if let Some(next) = next.filter(|_| nth != "2") {
                    let nth = nth.parse::<u32>().unwrap() + 1;
                    next.takes_its_place(nth.to_string().as_bytes(), None);
                }
                std::process::exit(5);
            }
            // Writes to a file until it is ended, as does a program it starts, which outlives it.
            "parent" => {
                Command::new(std::env::current_exe().unwrap())
                    .env("START_TEST", "beat")
                    .env("BEAT", std::env::var("BEAT").unwrap() + ".child")
                    .stdin(Stdio::null())
                    .stdout(Stdio::null())
                    .stderr(Stdio::null())
                    .spawn()
                    .unwrap();
                beat(|| {
                    let _ = writeln!(std::io::stdout(), "ready");
                });
            }
            "beat" => beat(|| {}),
            code => std::process::exit(code.parse::<u32>().unwrap() as i32),
        }
    }

    /// Appends to the file `$BEAT` every 20 ms for a minute, or until `$BEAT.stop` exists.
    fn beat(started: impl Fn()) {
        let path = std::env::var("BEAT").unwrap();
        for i in 0..3000 {
            if Path::new(&format!("{path}.stop")).exists() {
                return;
            }
            let mut f = std::fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(&path)
                .unwrap();
            f.write_all(b".").unwrap();
            if i == 0 {
                started();
            }
            std::thread::sleep(Duration::from_millis(20));
        }
    }

    struct Toolchain(PathBuf);

    impl Toolchain {
        fn new() -> Toolchain {
            // A space and a letter outside ASCII, as in a user's name.
            let bin = std::env::temp_dir().join(format!("slean start é {}", std::process::id()));
            let _ = std::fs::remove_dir_all(&bin);
            std::fs::create_dir_all(&bin).unwrap();
            // (or, on another machine than the one that compiled this, a release's own: `xtask release user-check`)
            let ours = || env!("CARGO_BIN_EXE_slean-start").into();
            let starter = std::env::var_os("START_TEST_OF").unwrap_or_else(ours);
            std::fs::copy(starter, bin.join("lake.exe")).unwrap();
            std::fs::copy(std::env::current_exe().unwrap(), bin.join("lean.exe")).unwrap();
            Toolchain(bin)
        }

        /// `program`, a starter (`lake.exe`) or `lean.exe` itself, doing `what`.
        fn run(&self, program: &str, what: &str) -> Command {
            let mut c = Command::new(self.0.join(program));
            c.env("START_TEST", what)
                .stdin(Stdio::null())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped());
            c
        }

        fn lake(&self, what: &str) -> Command {
            self.run("lake.exe", what)
        }
    }

    /// Reads the child's first line, `ready`.
    fn ready(c: &mut Child) {
        let mut line = Vec::new();
        let mut byte = [0];
        let out = c.stdout.as_mut().unwrap();
        while out.read(&mut byte).unwrap() == 1 && byte[0] != b'\n' {
            line.push(byte[0]);
        }
        assert_eq!(String::from_utf8_lossy(&line), "ready");
    }

    /// Whether the file still grows.
    fn grows(path: &Path) -> bool {
        let len = |p: &Path| std::fs::metadata(p).map_or(0, |m| m.len());
        let before = len(path);
        std::thread::sleep(Duration::from_millis(400));
        len(path) > before
    }

    /// The test in a process with a console of its own (one without a window): Ctrl+C reaches every
    /// program of a console, and no other program may get the test's.
    pub fn test_on_its_own_console() {
        let st = Command::new(std::env::current_exe().unwrap())
            .env("START_TEST", "test")
            .creation_flags(CREATE_NO_WINDOW)
            .status()
            .unwrap();
        std::process::exit(st.code().unwrap_or(1));
    }

    pub fn test() {
        let tc = Toolchain::new();
        passes_arguments_and_streams(&tc);
        gives_the_exit_code(&tc);
        starts_the_next_one_that_lake_asks_for(&tc);
        leaves_ctrl_c_to_lean(&tc);
        takes_lean_along_when_killed(&tc);
        says_when_lean_is_missing(&tc);
        let _ = std::fs::remove_dir_all(&tc.0);
        println!("test result: ok. 6 passed; 0 failed");
    }

    /// spec 044 FR51: the `lean.exe` that asks for a next one as it ends gets one, started as it was, under `lake.exe`, and the last one's exit code is the starter's. Another tool's gets none.
    fn starts_the_next_one_that_lake_asks_for(tc: &Toolchain) {
        std::fs::copy(tc.0.join("lake.exe"), tc.0.join("leanc.exe")).unwrap();
        for (tool, says) in [
            ("lake.exe", "0: a b|\n1: a b|\n2: a b|\n"),
            ("leanc.exe", "0: a b|\nno starter\n"),
        ] {
            let out = tc.run(tool, "next").args(["a b", ""]).output().unwrap();
            assert_eq!(String::from_utf8_lossy(&out.stdout), says, "{tool}");
            assert_eq!(out.status.code(), Some(5), "{tool}");
        }
    }

    fn passes_arguments_and_streams(tc: &Toolchain) {
        let args = [
            "build",
            "",
            "a b",
            r#"say "hi""#,
            r"C:\dir\",
            "é λ 𝔸",
            "*",
            "%PATH%",
        ];
        let mut c = tc
            .lake("echo")
            .args(args)
            .stdin(Stdio::piped())
            .spawn()
            .unwrap();
        // More than a pipe holds, with bytes a text stream would change.
        let input: Vec<u8> = (0..300_000u32).map(|i| (i * 7 % 256) as u8).collect();
        let mut stdin = c.stdin.take().unwrap();
        let sent = input.clone();
        let writer = std::thread::spawn(move || stdin.write_all(&sent).unwrap());
        let out = c.wait_with_output().unwrap();
        writer.join().unwrap();
        assert!(out.status.success());
        assert_eq!(out.stderr, b"to stderr");
        let (head, tail) = out.stdout.split_at(out.stdout.len() - input.len());
        assert!(tail == input, "standard input and output pass unchanged");
        let mut want = format!("[{}]\n", tc.0.join("lake.exe").display());
        for a in args {
            want += &format!("[{a}]\n");
        }
        assert_eq!(String::from_utf8_lossy(head), want);
        // A shell gives the name as it was typed.
        let out = Command::new("lake")
            .arg("-v")
            .env("START_TEST", "echo")
            .env("PATH", &tc.0)
            .stdin(Stdio::null())
            .output()
            .unwrap();
        assert_eq!(String::from_utf8_lossy(&out.stdout), "[lake]\n[-v]\n");
    }

    fn gives_the_exit_code(tc: &Toolchain) {
        // The last is an access violation's.
        for code in [0u32, 1, 3, 255, 0xC000_0005] {
            let st = tc.lake(&code.to_string()).status().unwrap();
            assert_eq!(st.code(), Some(code as i32));
        }
    }

    fn leaves_ctrl_c_to_lean(tc: &Toolchain) {
        // SAFETY: the handler is a function of this program, which itself goes on; the second call
        // takes back what a parent may have set for its children, to ignore Ctrl+C.
        unsafe {
            SetConsoleCtrlHandler(Some(on_ctrl_c), 1);
            SetConsoleCtrlHandler(None, 0);
        }
        let interrupted = |program: &str, what: &str| {
            let mut c = tc.run(program, what).spawn().unwrap();
            ready(&mut c);
            // SAFETY: takes numbers; the console is this process's and its children's alone.
            let sent = unsafe { GenerateConsoleCtrlEvent(CTRL_C_EVENT, 0) };
            assert_ne!(sent, 0, "{}", std::io::Error::last_os_error());
            let out = c.wait_with_output().unwrap();
            let text = String::from_utf8_lossy(&out.stdout).into_owned();
            (out.status.code(), text)
        };
        for what in ["tidy", "wait"] {
            assert_eq!(
                interrupted("lake.exe", what),
                interrupted("lean.exe", what),
                "{what}"
            );
        }
        assert_eq!(
            interrupted("lake.exe", "tidy"),
            (Some(7), "tidied\n".to_string())
        );
    }

    fn takes_lean_along_when_killed(tc: &Toolchain) {
        let file = tc.0.join("beat");
        let started = tc.0.join("beat.child");
        let mut c = tc.lake("parent").env("BEAT", &file).spawn().unwrap();
        ready(&mut c);
        let t = Instant::now();
        while !started.exists() {
            assert!(t.elapsed() < Duration::from_secs(10));
            std::thread::sleep(Duration::from_millis(10));
        }
        assert!(grows(&file) && grows(&started));
        c.kill().unwrap();
        c.wait().unwrap();
        let t = Instant::now();
        while grows(&file) {
            assert!(
                t.elapsed() < Duration::from_secs(10),
                "lean.exe goes on without its starter"
            );
        }
        assert!(grows(&started), "what lean.exe started goes on");
        std::fs::write(tc.0.join("beat.child.stop"), "").unwrap();
        while grows(&started) {}
    }

    fn says_when_lean_is_missing(tc: &Toolchain) {
        std::fs::remove_file(tc.0.join("lean.exe")).unwrap();
        let out = tc.lake("0").output().unwrap();
        assert_eq!(out.status.code(), Some(1));
        let err = String::from_utf8_lossy(&out.stderr).into_owned();
        assert!(
            err.starts_with("lake: cannot start ") && err.contains("lean.exe"),
            "{err}"
        );
    }
}
