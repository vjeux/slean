//! A tool of a Windows toolchain (spec 035 FR38). slean is one binary, `lean.exe`, that acts as
//! the tool its command line names (spec 004 FR26). On Linux and macOS `bin/lake`, `bin/leanc` and
//! the others are symbolic links to it. Windows lets only administrators and Developer Mode create
//! those, and elan refuses hard links, so there each of them is a copy of this program: it starts
//! the `lean.exe` beside it with its own command line, and is to its caller what that `lean.exe`
//! would be:
//! - the same arguments, standard streams, inherited handles, environment, directory and console;
//! - its exit code;
//! - Ctrl+C and Ctrl+Break are `lean.exe`'s to answer, and this program ends after it;
//! - ending this program ends `lean.exe`, and nothing that `lean.exe` started.
//!
//! `lake.exe` does one thing more (spec 044 FR51). A module can break the process of the `lake build` that runs it, which goes on in a new one then. On Linux and macOS the process
//! becomes that; here it asks this program for it as it ends ([`slean_os::next`]), and gets the next one, whose exit code is this program's then.

#[cfg(windows)]
fn main() {
    std::process::exit(windows::start())
}

#[cfg(not(windows))]
fn main() {
    eprintln!("slean-start: a Windows toolchain's tools; elsewhere they are links to `lean`");
    std::process::exit(2)
}

#[cfg(windows)]
mod windows {
    use slean_os::next::{Starter, VARIABLE, variables_and};
    use std::ffi::OsString;
    use std::os::windows::ffi::OsStrExt as _;
    use std::path::{Path, PathBuf};
    use std::sync::atomic::{AtomicBool, Ordering::SeqCst};
    use windows_sys::Win32::Foundation::{
        HANDLE, HANDLE_FLAG_INHERIT, STATUS_CONTROL_C_EXIT, SetHandleInformation,
    };
    use windows_sys::Win32::System::Console::{
        CTRL_BREAK_EVENT, CTRL_C_EVENT, GetConsoleCP, GetStdHandle, STD_ERROR_HANDLE,
        STD_INPUT_HANDLE, STD_OUTPUT_HANDLE, SetConsoleCtrlHandler,
    };
    use windows_sys::Win32::System::Environment::GetCommandLineW;
    use windows_sys::Win32::System::JobObjects::{
        AssignProcessToJobObject, CreateJobObjectW, JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE,
        JOB_OBJECT_LIMIT_SILENT_BREAKAWAY_OK, JOBOBJECT_EXTENDED_LIMIT_INFORMATION,
        JobObjectExtendedLimitInformation, SetInformationJobObject,
    };
    use windows_sys::Win32::System::Threading::{
        CREATE_UNICODE_ENVIRONMENT, CreateProcessW, DETACHED_PROCESS, GetExitCodeProcess,
        GetStartupInfoW, INFINITE, PROCESS_INFORMATION, STARTF_USESHOWWINDOW, STARTF_USESTDHANDLES,
        STARTUPINFOW, Sleep, WaitForSingleObject,
    };

    /// Runs the `lean.exe` beside this program and gives its exit code, or says why it did not
    /// start.
    pub fn start() -> i32 {
        let own = std::env::current_exe().unwrap_or_else(|_| PathBuf::from("slean"));
        let lean = own.with_file_name("lean.exe");
        let tool = own.file_stem().unwrap_or_default().to_string_lossy();
        // Before `lean.exe` runs: a Ctrl+C from then on is its to answer.
        // SAFETY: the handler is a function of this program, which lives as long as the process.
        unsafe { SetConsoleCtrlHandler(Some(on_console_event), 1) };
        match run(&lean, tool.eq_ignore_ascii_case("lake")) {
            Ok(code) => code as i32,
            Err(e) => {
                eprintln!("{tool}: cannot start {}: {e}", lean.display());
                1
            }
        }
    }

    /// Runs `lean`, and where it `may_go_on`, each next one that it asks for: the last one's exit code.
    fn run(lean: &Path, may_go_on: bool) -> std::io::Result<u32> {
        // (Without that memory it runs all the same, and can't ask.)
        let starter = may_go_on.then(Starter::new).flatten();
        let told = starter
            .as_ref()
            .map(|its| (VARIABLE.into(), its.name().into()));
        let mut more: Vec<(OsString, OsString)> = told.into_iter().collect();
        loop {
            RUNS.store(true, SeqCst);
            let code = once(lean, &more);
            RUNS.store(false, SeqCst);
            let code = code?;
            let Some((name, value)) = starter.as_ref().and_then(Starter::wants_a_next_one) else {
                return Ok(code);
            };
            if INTERRUPTED.load(SeqCst) {
                return Ok(STATUS_CONTROL_C_EXIT as u32);
            }
            more.retain(|(its, _)| *its != name);
            more.push((name, value));
        }
    }

    /// Runs `lean` once, with this process's variables and these.
    fn once(lean: &Path, more: &[(OsString, OsString)]) -> std::io::Result<u32> {
        let variables = variables_and(more);
        let program: Vec<u16> = lean.as_os_str().encode_wide().chain([0]).collect();
        let mut line = command_line();
        let info = startup_info();
        // SAFETY: a structure of numbers and handles, for which zero is a value.
        let mut child: PROCESS_INFORMATION = unsafe { std::mem::zeroed() };
        // A program started with no console gives `lean.exe` none, or Windows would open a window.
        // SAFETY: takes nothing and returns a number, 0 without a console.
        let flags = match unsafe { GetConsoleCP() } {
            0 => DETACHED_PROCESS,
            _ => 0,
        };
        // SAFETY: `program`, `line` and `variables` end with zeros and outlive the call, which may write to
        // `line` (its own copy); null attributes and directory mean this process's;
        // `info` holds pointers Windows gave this process, or null; `child` receives the result.
        let started = unsafe {
            CreateProcessW(
                program.as_ptr(),
                line.as_mut_ptr(),
                std::ptr::null(),
                std::ptr::null(),
                1,
                flags | CREATE_UNICODE_ENVIRONMENT,
                variables.as_ptr().cast(),
                std::ptr::null(),
                &info,
                &mut child,
            )
        };
        if started == 0 {
            return Err(std::io::Error::last_os_error());
        }
        end_with_this_process(child.hProcess);
        let mut code = 1;
        // SAFETY: `child.hProcess` is the handle `CreateProcessW` just gave, never closed here.
        unsafe {
            WaitForSingleObject(child.hProcess, INFINITE);
            if GetExitCodeProcess(child.hProcess, &mut code) == 0 {
                return Err(std::io::Error::last_os_error());
            }
        }
        Ok(code)
    }

    /// This process's command line as it was given, not split and joined again: its first word is
    /// the tool's name, which tells `lean.exe` what to run as.
    fn command_line() -> Vec<u16> {
        // SAFETY: Windows keeps the command line, NUL-terminated, for the process's life, and
        // nothing here writes to it.
        unsafe {
            let line = GetCommandLineW();
            let len = (0..).take_while(|&i| *line.add(i) != 0).count();
            std::slice::from_raw_parts(line, len + 1).to_vec()
        }
    }

    /// What this process was started with, for `lean.exe`: the standard streams, the window's state
    /// and the C runtime's list of inherited files (`lpReserved2`).
    fn startup_info() -> STARTUPINFOW {
        // SAFETY: `STARTUPINFOW` is numbers, handles and pointers, for which zero is a value, and
        // `GetStartupInfoW` fills it. The standard handles are this process's; one that is missing
        // stays null, and making a handle inheritable that already is, or is none, changes nothing.
        unsafe {
            let mut info: STARTUPINFOW = std::mem::zeroed();
            GetStartupInfoW(&mut info);
            info.lpReserved = std::ptr::null_mut();
            info.dwFlags = info.dwFlags & STARTF_USESHOWWINDOW | STARTF_USESTDHANDLES;
            for (handle, which) in [
                (&mut info.hStdInput, STD_INPUT_HANDLE),
                (&mut info.hStdOutput, STD_OUTPUT_HANDLE),
                (&mut info.hStdError, STD_ERROR_HANDLE),
            ] {
                *handle = GetStdHandle(which);
                SetHandleInformation(*handle, HANDLE_FLAG_INHERIT, HANDLE_FLAG_INHERIT);
            }
            info
        }
    }

    /// Windows ends `child` when this process ends, however it ends (an editor that kills
    /// `lake.exe` means Lake): the job's only handle is this process's, closed with it. What `child`
    /// starts is outside the job, and outlives both as it would outlive a killed `lean.exe`. Where a
    /// job this process is already in allows none of its own, `child` runs without.
    fn end_with_this_process(child: HANDLE) {
        // SAFETY: a structure of numbers, for which zero is a value; the job is the handle just
        // made (a null one makes the calls fail); `child` is a process handle of the caller's.
        unsafe {
            let mut limits: JOBOBJECT_EXTENDED_LIMIT_INFORMATION = std::mem::zeroed();
            limits.BasicLimitInformation.LimitFlags =
                JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE | JOB_OBJECT_LIMIT_SILENT_BREAKAWAY_OK;
            let job = CreateJobObjectW(std::ptr::null(), std::ptr::null());
            let set = SetInformationJobObject(
                job,
                JobObjectExtendedLimitInformation,
                (&raw const limits).cast(),
                size_of_val(&limits) as u32,
            );
            if set != 0 {
                AssignProcessToJobObject(job, child);
            }
        }
    }

    /// Whether a `lean.exe` runs, or is being started.
    static RUNS: AtomicBool = AtomicBool::new(false);
    /// Whether Ctrl+C or Ctrl+Break came between two of them.
    static INTERRUPTED: AtomicBool = AtomicBool::new(false);

    /// Ctrl+C and Ctrl+Break reach every program of the console: `lean.exe` answers, and this one
    /// goes on waiting for it; where there's none at that moment, there's no next one. When the console closes or the user logs off, `lean.exe` has the few
    /// seconds Windows gives to finish: this program would take it along by ending first, so it
    /// waits too (`run` ends it once `lean.exe` has ended).
    unsafe extern "system" fn on_console_event(event: u32) -> windows_sys::core::BOOL {
        if !RUNS.load(SeqCst) {
            INTERRUPTED.store(true, SeqCst);
        }
        if event != CTRL_C_EVENT && event != CTRL_BREAK_EVENT {
            // SAFETY: takes a number; blocks this handler's own thread.
            unsafe { Sleep(INFINITE) };
        }
        1
    }
}
