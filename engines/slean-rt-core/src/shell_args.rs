//! The `lean` executable's command line: its options (`g_long_options` and `g_opt_str` of Lean
//! v4.37.0's `src/util/shell.cpp`, Copyright Microsoft Corporation, Apache 2.0), parsed with the C
//! library's `getopt_long` on Unix.

#[cfg(unix)]
use core::ffi::c_char;
#[cfg(any(unix, feature = "lean-lib"))]
use core::ffi::{CStr, c_int};

/// The `lean` executable's options (`g_long_options`, with `LEAN_MULTI_THREAD` and without
/// `LEAN_DEBUG`, as Lean's release builds).
#[cfg(any(unix, feature = "lean-lib"))]
pub(crate) const LONG_OPTIONS: &[(&CStr, c_int, u8)] = {
    const NO: c_int = 0;
    const REQ: c_int = 1;
    const OPT: c_int = 2;
    &[
        (c"version", NO, b'v'),
        (c"help", NO, b'h'),
        (c"githash", NO, b'g'),
        (c"short-version", NO, b'V'),
        (c"run", NO, b'r'),
        (c"o", OPT, b'o'),
        (c"i", OPT, b'i'),
        (c"stdin", NO, b'I'),
        (c"root", REQ, b'R'),
        (c"memory", REQ, b'M'),
        (c"trust", REQ, b't'),
        (c"profile", NO, b'P'),
        (c"stats", NO, b'a'),
        (c"quiet", NO, b'q'),
        (c"deps", NO, b'd'),
        (c"src-deps", NO, b'O'),
        (c"deps-json", NO, b'N'),
        (c"timeout", OPT, b'T'),
        (c"c", OPT, b'c'),
        (c"bc", OPT, b'b'),
        (c"features", NO, b'f'),
        (c"exitOnPanic", NO, b'e'),
        (c"threads", REQ, b'j'),
        (c"tstack", REQ, b's'),
        (c"server", NO, b'S'),
        (c"worker", NO, b'W'),
        (c"plugin", REQ, b'p'),
        (c"load-dynlib", REQ, b'l'),
        (c"setup", REQ, b'u'),
        (c"error", REQ, b'E'),
        (c"json", NO, b'J'),
        (c"print-prefix", NO, b'x'),
        (c"print-libdir", NO, b'L'),
        (c"incr-save", REQ, b'Y'),
        (c"incr-load", REQ, b'Z'),
        (c"incr-header-save", REQ, b'H'),
    ]
};

/// `g_opt_str` (with `LEAN_MULTI_THREAD`).
#[cfg(any(unix, feature = "lean-lib"))]
pub(crate) const OPT_STR: &CStr = c"PdD:o:i:b:c:C:qgvVht:012j:012rR:M:012T:012ap:eE:Y:Z:H:s:012";

/// What the parse does after an option.
#[cfg(unix)]
pub(crate) enum Next {
    /// The next option.
    Continue,
    /// No more options: the arguments left are the program's (after `--run`).
    Stop,
    /// The process ends with this exit code (an option that exits, as `--version`).
    Exit(c_int),
}

#[cfg(unix)]
unsafe extern "C" {
    // the C library's `getopt_long` state
    static mut optarg: *mut c_char;
    static mut optind: c_int;
}

/// spec 010 FR33: `getopt_long` over `argv` (`argc` C strings, `argv[0]` the program's name) with
/// the `lean` executable's options, calling `f(option, its argument)` for each, from the first
/// argument whatever a parse before it in this process left (each session of a process parses its
/// own command line after the ones before: glibc, musl and the BSDs start over when `optind` is 0). Returns
/// the index of the first argument left (the C library moves the non-option arguments after the
/// options), or the exit code an option asked for.
///
/// # Safety
/// `argv` holds `argc` NUL-terminated strings, which the C library may reorder; no other thread
/// parses a command line meanwhile.
#[cfg(unix)]
pub(crate) unsafe fn each_option(
    argc: c_int,
    argv: *mut *mut c_char,
    mut f: impl FnMut(c_int, Option<&CStr>) -> Next,
) -> Result<c_int, c_int> {
    let options: Vec<libc::option> = LONG_OPTIONS
        .iter()
        .map(|(name, has_arg, val)| libc::option {
            name: name.as_ptr(),
            has_arg: *has_arg,
            flag: std::ptr::null_mut(),
            val: *val as c_int,
        })
        .chain(std::iter::once(libc::option {
            name: std::ptr::null(),
            has_arg: 0,
            flag: std::ptr::null_mut(),
            val: 0,
        }))
        .collect();
    // SAFETY: the caller's contract; `optarg` and `optind` are read right after each call, on this
    // thread, and `optarg` points into `argv`.
    unsafe {
        optind = 0;
        loop {
            let c = libc::getopt_long(
                argc,
                argv,
                OPT_STR.as_ptr(),
                options.as_ptr(),
                std::ptr::null_mut(),
            );
            if c == -1 {
                break; // end of command line
            }
            let arg = (!optarg.is_null()).then(|| CStr::from_ptr(optarg));
            match f(c, arg) {
                Next::Continue => {}
                Next::Stop => break,
                Next::Exit(rc) => return Err(rc),
            }
        }
        Ok(optind)
    }
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;
    use std::ffi::CString;

    /// Held by each test's parse: the C library's parse state is the process's.
    static PARSING: slean_base::sync::Mutex<()> = slean_base::sync::Mutex::new(());

    /// Parses `args` (the program's name first) as `lean` does, stopping at `--run`: the options
    /// seen and the arguments left.
    fn parse(args: &[&str]) -> (Vec<(char, Option<String>)>, Vec<String>) {
        let owned: Vec<CString> = args.iter().map(|a| CString::new(*a).unwrap()).collect();
        let mut argv: Vec<*mut c_char> = owned.iter().map(|s| s.as_ptr() as *mut c_char).collect();
        argv.push(std::ptr::null_mut());
        let mut seen = vec![];
        let _parsing = PARSING.lock().unwrap_or_else(|e| e.into_inner());
        // SAFETY: `argv` holds the strings of `owned`, alive until after the reads below; no other
        // parse runs meanwhile (`PARSING`).
        let rest = unsafe {
            let first = each_option(args.len() as c_int, argv.as_mut_ptr(), |c, arg| {
                seen.push((
                    c as u8 as char,
                    arg.map(|a| a.to_string_lossy().into_owned()),
                ));
                if c == b'r' as c_int {
                    Next::Stop
                } else {
                    Next::Continue
                }
            })
            .unwrap_or_else(|rc| panic!("exit {rc}"));
            (first as usize..args.len())
                .map(|i| CStr::from_ptr(argv[i]).to_string_lossy().into_owned())
                .collect()
        };
        (seen, rest)
    }

    /// spec 010 FR33: an option whose handler ends the process (as `--version` does) ends the parse
    /// with the handler's exit code.
    #[test]
    fn an_option_that_exits_ends_the_parse() {
        let owned: Vec<CString> = ["lean", "--version", "a.lean"]
            .iter()
            .map(|a| CString::new(*a).unwrap())
            .collect();
        let mut argv: Vec<*mut c_char> = owned.iter().map(|s| s.as_ptr() as *mut c_char).collect();
        argv.push(std::ptr::null_mut());
        let _parsing = PARSING.lock().unwrap_or_else(|e| e.into_inner());
        // SAFETY: `argv` holds the strings of `owned`, alive for the parse; no other parse runs
        // meanwhile (`PARSING`).
        let r = unsafe {
            each_option(3, argv.as_mut_ptr(), |c, _| {
                if c == b'v' as c_int {
                    Next::Exit(3)
                } else {
                    Next::Continue
                }
            })
        };
        assert_eq!(r, Err(3));
    }

    /// spec 010 FR33: a second parse in the same process reads its command line from its first
    /// argument (a session's after the process's own), and each gets its options and arguments
    /// as `lean` reads them: long and short forms, `--run` ending the options.
    #[test]
    fn a_second_parse_starts_from_the_first_argument() {
        let (seen, rest) = parse(&["lean", "-j", "4", "--run", "a.lean", "-x", "y"]);
        assert_eq!(seen, [('j', Some("4".into())), ('r', None)]);
        assert_eq!(rest, ["a.lean", "-x", "y"]);
        let (seen, rest) = parse(&["lean", "b.lean", "--threads=2", "-oout.olean", "--quiet"]);
        assert_eq!(
            seen,
            [
                ('j', Some("2".into())),
                ('o', Some("out.olean".into())),
                ('q', None)
            ]
        );
        assert_eq!(rest, ["b.lean"]);
    }
}
