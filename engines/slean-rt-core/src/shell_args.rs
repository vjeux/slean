//! The `lean` executable's command line: its options (`g_long_options` and `g_opt_str` of Lean
//! v4.36.0's `src/util/shell.cpp`, Copyright Microsoft Corporation, Apache 2.0), parsed with the C
//! library's `getopt_long` on Unix.

#[cfg(unix)]
use core::ffi::c_char;
use core::ffi::{CStr, c_int};

/// The `lean` executable's options (`g_long_options`, with `LEAN_MULTI_THREAD` and without
/// `LEAN_DEBUG`, as Lean's release builds).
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
        // spec 017 FR48: a long option only. After --run it belongs to the program (#62).
        (LONG_NO_PROOF_CACHE, NO, b'X'),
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

/// slean's own option among [`LONG_OPTIONS`], and as it stands on a command line.
const LONG_NO_PROOF_CACHE: &CStr = c"no-proof-cache";
#[cfg(unix)]
const NO_PROOF_CACHE: &CStr = c"--no-proof-cache";

/// `g_opt_str` (with `LEAN_MULTI_THREAD`).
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
    // (slean's own flag, only where the command line has it in full: the C library takes the beginning of a long option for that option, and would
    // say nothing of a `--no-proof`, which official Lean doesn't know)
    // SAFETY: the caller's contract.
    let own = (1..argc).any(|i| unsafe { CStr::from_ptr(*argv.add(i as usize)) } == NO_PROOF_CACHE);
    let options: Vec<libc::option> = LONG_OPTIONS
        .iter()
        .filter(|(name, ..)| own || *name != LONG_NO_PROOF_CACHE)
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
            let mut c = libc::getopt_long(
                argc,
                argv,
                OPT_STR.as_ptr(),
                options.as_ptr(),
                std::ptr::null_mut(),
            );
            if c == -1 {
                break; // end of command line
            }
            // getopt_long accepts prefixes. Only the exact flag may change the process's
            // cache setting (the Lake worker declines that spelling, spec 044 FR23).
            // SAFETY: for this no-argument long option, optind just advanced past its token.
            if c == c_int::from(b'X')
                && CStr::from_ptr(*argv.add((optind - 1) as usize)) != NO_PROOF_CACHE
            {
                c = c_int::from(b'?');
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

/// `getopt_long` for Windows, where the `libc` crate has none: `args[1..]` read by [`LONG_OPTIONS`] and [`OPT_STR`] as the
/// C library reads them (which `the_windows_reader_reads_as_the_c_library` holds it to), each option with its argument and `?` for what is none. What
/// it says of such a one is what the C library says that Lean's toolchain for Windows has (mingw-w64's `getopt.c`), which other systems' don't.
#[cfg(any(windows, test))]
pub(crate) struct WinGetopt {
    args: Vec<String>,
    /// What's wrong with the option that `?` was the answer for, as that library writes it behind the program's name.
    pub(crate) wrong: Option<String>,
    /// The argument to read next, or the one whose letters are being read.
    idx: usize,
    /// Where in it the next letter is; 0 before an argument.
    short_pos: usize,
    /// The arguments so far that are no options.
    positional: Vec<String>,
    /// Whether the options are over.
    over: bool,
}

#[cfg(any(windows, test))]
impl WinGetopt {
    pub(crate) fn new(args: Vec<String>) -> Self {
        Self {
            args,
            wrong: None,
            idx: 1,
            short_pos: 0,
            positional: Vec::new(),
            over: false,
        }
    }

    /// Whether the option `ch` takes an argument (0, 1, or 2 where it may); none for a letter that is no option.
    fn short_spec(ch: u8) -> Option<c_int> {
        let bytes = OPT_STR.to_bytes();
        let at = bytes.iter().position(|&b| b == ch && b != b':')?;
        let colons = bytes[at + 1..].iter().take_while(|&&b| b == b':').count();
        Some(colons.min(2) as c_int)
    }

    /// The long option called `name`, or the only one whose name begins so (slean's own by its whole name alone); else whether several do.
    fn long_spec(name: &str) -> Result<(c_int, u8), bool> {
        let named = |n: &CStr| n.to_bytes() == name.as_bytes();
        let begun =
            |n: &CStr| n.to_bytes().starts_with(name.as_bytes()) && n != LONG_NO_PROOF_CACHE;
        let mut found = LONG_OPTIONS.iter().filter(|(n, ..)| begun(n));
        let (_, has_arg, val) = match LONG_OPTIONS.iter().find(|(n, ..)| named(n)) {
            Some(option) => option,
            None => match (found.next(), found.next()) {
                (Some(option), None) => option,
                (first, _) => return Err(first.is_some()),
            },
        };
        Ok((*has_arg, *val))
    }

    /// The answer for a wrong option, of which `says` is said.
    fn is_wrong(&mut self, says: String) -> Option<(c_int, Option<String>)> {
        self.wrong = Some(says);
        Some((c_int::from(b'?'), None))
    }

    pub(crate) fn next_opt(&mut self) -> Option<(c_int, Option<String>)> {
        loop {
            let Some(tok) = self.args.get(self.idx).cloned() else {
                self.over = true;
                return None;
            };
            if self.short_pos > 0 {
                // (that library takes a dash among the letters for the second one of a long option: `-q-version`)
                if let Some(long) = tok.get(self.short_pos..).and_then(|t| t.strip_prefix('-')) {
                    self.idx += 1;
                    self.short_pos = 0;
                    return self.long(long);
                }
                let ch = tok.as_bytes()[self.short_pos];
                self.short_pos += 1;
                let rest = tok.get(self.short_pos..).filter(|rest| !rest.is_empty());
                let has_arg = Self::short_spec(ch);
                // (behind its last letter an argument is read, and only then)
                if rest.is_none() || has_arg.is_some_and(|has_arg| has_arg > 0) {
                    self.idx += 1;
                    self.short_pos = 0;
                }
                return match (has_arg, rest) {
                    // (that library writes the byte, which for a letter past ASCII is no text)
                    (None, _) => self.is_wrong(format!("unknown option -- {}", char::from(ch))),
                    (Some(0), _) => Some((c_int::from(ch), None)),
                    (Some(_), Some(rest)) => Some((c_int::from(ch), Some(rest.to_string()))),
                    (Some(1), None) => self.argument_of(ch, &char::from(ch).to_string()),
                    (Some(_), None) => Some((c_int::from(ch), None)),
                };
            }
            self.idx += 1;
            if tok == "--" {
                self.positional.extend(self.args.drain(self.idx..));
                self.over = true;
                return None;
            }
            if let Some(long) = tok.strip_prefix("--") {
                return self.long(long);
            }
            if tok.starts_with('-') && tok.len() > 1 {
                self.idx -= 1;
                self.short_pos = 1;
                continue;
            }
            self.positional.push(tok);
        }
    }

    /// The long option that the command line calls `long`, with its argument if one stands behind a `=`.
    fn long(&mut self, long: &str) -> Option<(c_int, Option<String>)> {
        let (name, value) = match long.split_once('=') {
            Some((name, value)) => (name, Some(value.to_string())),
            None => (long, None),
        };
        match (Self::long_spec(name), value) {
            (Err(true), _) => self.is_wrong(format!("ambiguous option -- {name}")),
            (Err(false), _) => self.is_wrong(format!("unknown option -- {long}")),
            (Ok((0, _)), Some(_)) => {
                self.is_wrong(format!("option doesn't take an argument -- {name}"))
            }
            (Ok((1, val)), None) => self.argument_of(val, long),
            (Ok((_, val)), value) => Some((c_int::from(val), value)),
        }
    }

    /// The option `val`, which the command line calls `name`, with the next argument, whatever that is, as its own.
    fn argument_of(&mut self, val: u8, name: &str) -> Option<(c_int, Option<String>)> {
        let Some(value) = self.args.get(self.idx).cloned() else {
            return self.is_wrong(format!("option requires an argument -- {name}"));
        };
        self.idx += 1;
        Some((c_int::from(val), Some(value)))
    }

    /// The arguments left. Once the options are over: those that are none. After an option that ends the reading (`--run`): what stands behind it,
    /// from the argument that it stands in where more letters follow it there (`-rq`), and nothing from before it, as at `argv + optind`.
    pub(crate) fn remaining(mut self) -> Vec<String> {
        match self.over {
            true => self.positional,
            false => self.args.split_off(self.idx.min(self.args.len())),
        }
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
        parse_until(args, |c| c == 'r')
    }

    /// [`parse`], stopping at an option that `ends` it.
    fn parse_until(
        args: &[&str],
        ends: impl Fn(char) -> bool,
    ) -> (Vec<(char, Option<String>)>, Vec<String>) {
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
                if ends(c as u8 as char) {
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

    /// spec 010 FR33: the reader of Windows gives what this machine's `getopt_long` gives, for each command line of up to four of these words: the
    /// options up to the first that `lean` ends at (one that it doesn't know, or `--run`, behind which everything is the program's), and the arguments left.
    #[test]
    fn the_windows_reader_reads_as_the_c_library() {
        unsafe extern "C" {
            static mut opterr: c_int;
        }
        const WORDS: [&str; 26] = [
            "a.lean",
            "-",
            "--",
            "",
            "-q",
            "-r",
            "-qr",
            "-rq",
            "-z",
            "-qz",
            "-o",
            "-ox",
            "-qo",
            "-j",
            "-T1",
            "--run",
            "--ru",
            "--r",
            "--quiet",
            "--o=x",
            "--o",
            "--threads",
            "--threads=2",
            "--run=x",
            "--no-proof-cache",
            "--no-proof",
        ];
        let mut lines: Vec<Vec<&str>> = vec![vec![]];
        let mut from = 0;
        for _ in 0..4 {
            let end = lines.len();
            for i in from..end {
                lines.extend(WORDS.map(|w| [&lines[i][..], &[w]].concat()));
            }
            from = end;
        }
        // SAFETY: the C library's own switch for its messages, which only these tests' parses read (`PARSING`, held by each).
        unsafe { opterr = 0 };
        for line in &lines {
            let line = [&["lean"], &line[..]].concat();
            let ends = |c: char| c == 'r' || c == '?';
            let theirs = parse_until(&line, ends);
            let mut reader = WinGetopt::new(line.iter().map(|a| a.to_string()).collect());
            let mut seen = vec![];
            while let Some((c, arg)) = reader.next_opt() {
                seen.push((c as u8 as char, arg));
                if seen.last().is_some_and(|(c, _)| ends(*c)) {
                    break;
                }
            }
            // (`lean` ends at what it doesn't know: nothing is left to compare then)
            let refused = seen.last().is_some_and(|(c, _)| *c == '?');
            let left = |rest: Vec<String>| (!refused).then_some(rest);
            let ours = (seen, left(reader.remaining()));
            assert_eq!(ours, (theirs.0, left(theirs.1)), "{line:?}");
        }
        assert_eq!(
            lines.len(),
            1 + 26 + 26 * 26 + 26 * 26 * 26 + 26 * 26 * 26 * 26
        );
    }

    /// spec 010 FR33: what's said of a wrong option on Windows, as stock Lean's `lean.exe` says it (each line from a run of it in wine, Dec 29, 2026).
    #[test]
    fn the_windows_reader_says_what_is_wrong() {
        for (line, says) in [
            (&["-Z"][..], "option requires an argument -- Z"),
            (&["a.lean", "-qZ"], "option requires an argument -- Z"),
            (&["--threads"], "option requires an argument -- threads"),
            (&["--thr"], "option requires an argument -- thr"),
            (&["--run=x"], "option doesn't take an argument -- run"),
            (
                &["--version="],
                "option doesn't take an argument -- version",
            ),
            (&["--t"], "ambiguous option -- t"),
            (&["--=x"], "ambiguous option -- "),
            (&["-z"], "unknown option -- z"),
            (&["-qzx"], "unknown option -- z"),
            (&["-?"], "unknown option -- ?"),
            (&["--ilean"], "unknown option -- ilean"),
            (&["--no-proof"], "unknown option -- no-proof"),
            (&["--nothing=1"], "unknown option -- nothing=1"),
            // (what stands behind a dash among the letters is a long option there)
            (&["-q-"], "ambiguous option -- "),
            (&["-q-x"], "unknown option -- x"),
            (&["-qr-run=x"], "option doesn't take an argument -- run"),
        ] {
            let args = std::iter::once("lean").chain(line.iter().copied());
            let mut reader = WinGetopt::new(args.map(String::from).collect());
            while reader
                .next_opt()
                .is_some_and(|(c, _)| c != c_int::from(b'?'))
            {}
            assert_eq!(reader.wrong.as_deref(), Some(says), "{line:?}");
        }
    }

    /// spec 010 FR33, spec 017 FR48: only a complete option of lean's disables the cache.
    #[test]
    fn proof_cache_flag_is_an_option_only_in_option_position() {
        let flag = "--no-proof-cache";
        let (seen, rest) = parse(&["lean", "-o", flag, flag, "-qr", "a.lean", flag]);
        assert_eq!(
            seen,
            [
                ('o', Some(flag.into())),
                ('X', None),
                ('q', None),
                ('r', None)
            ]
        );
        assert_eq!(rest, ["a.lean", flag]);
        assert_eq!(parse(&["lean", "--", flag]), (vec![], vec![flag.into()]));
        assert_eq!(parse(&["lean", "--no-proof"]).0, [('?', None)]);
    }
}
