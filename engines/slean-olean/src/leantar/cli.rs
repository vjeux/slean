//! Port of leangz v0.1.22-pre2's `src/tar.rs` (Kha/leangz; Copyright Mario Carneiro, Apache 2.0):
//! the `leantar` command line.

use crate::leantar::ltar;
use crate::leantar::ltar::UnpackError;
use rayon::prelude::*;
use std::borrow::Cow;
use std::ffi::OsString;
use std::fs::File;
use std::io;
use std::io::BufReader;
use std::io::BufWriter;
use std::path::PathBuf;
use std::sync::atomic::AtomicBool;

/// The stack size of the threads that pack and unpack.  `lgz` recurses once
/// per object along a chain of objects that point to each other, such as the
/// cells of a linked list, at about 256 bytes per object, so the default
/// stacks overflow on a list of some ten thousand elements.  The size is only
/// reserved, and the system commits the pages when they are first used.
const STACK_SIZE: usize = 1 << 30;

/// `leantar` with its arguments (without the program name), which it reads as leangz reads
/// `std::env::args()`: each one as it gets to it, panicking at one that is not Unicode.
pub fn main(args: Vec<OsString>) -> ! {
    on_big_stack(move || run(args.into_iter().map(|arg| arg.into_string().unwrap())));
    std::process::exit(0)
}

/// Runs `f` in a thread with [`STACK_SIZE`] of stack and returns what it returns, resuming its
/// panic if it panics: leangz's `main`, which runs all of `leantar` so.
fn on_big_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    // The stack size of the main thread is fixed by the system (`ulimit -s`, or
    // 1 MiB on Windows), so do all the work in a thread of our own.
    let thread = std::thread::Builder::new()
        .stack_size(STACK_SIZE)
        .spawn(f)
        .unwrap();
    match thread.join() {
        Ok(t) => t,
        Err(e) => std::panic::resume_unwind(e),
    }
}

/// The thread pool `archives` archives unpack on, with `--jobs`' threads (all the CPUs' when it is
/// missing or 0) but no more than there are archives, each with [`STACK_SIZE`] of stack. leangz
/// builds rayon's global pool so; in the multi-call binary another part may have built that pool
/// already, so the archives unpack on a pool of their own.
fn unpack_pool(jobs: Option<usize>, archives: usize) -> rayon::ThreadPool {
    // No more threads than files, so as not to reserve stacks for nothing
    let jobs = jobs
        .filter(|&jobs| jobs != 0)
        .or_else(|| std::thread::available_parallelism().ok().map(Into::into))
        .unwrap_or(1);
    ThreadPoolBuilder::new()
        .num_threads(jobs.min(archives).max(1))
        .stack_size(STACK_SIZE)
        .build()
        .unwrap()
}

fn run(args: impl Iterator<Item = String>) {
    let help = || {
        eprintln!(
            "leantar {} lean (de)compression utility\
      \n\
      \nusage:\
      \n* leantar [OPTS] {{-d,-x}} [FILE.ltar ...]\
      \n  Decompress each file FILE.ltar into the current directory.\
      \n  * If one of the arguments is '-', then additional files are read from stdin,\
      \n    one filename per line.\
      \n  * With '-j -', stdin is instead read as JSON: a list of records of the form\
      \n      {{ file: string, base?: string | [string], hash?: string }}\
      \n    where \"foo\" is interpreted like {{\"file\": \"foo\"}}.\
      \n    * file: the ltar file to decompress\
      \n    * base: the extraction base (overrides -C)\
      \n    * hash: a (hex) depHash to write into the unpacked .trace, replacing the\
      \n      one stored in the .ltar (required if the file was packed with -s)\
      \n\
      \n* leantar [OPTS] OUT.ltar FILE.trace [(FILE | -c COMMENT) ...]\
      \n  Compress files FILE.trace and FILE ... into OUT.ltar\
      \n  * -c COMMENT will add a comment to the file which can be recovered using -k\
      \n\
      \n* leantar [OPTS] -k FILE.ltar\
      \n  Unpack comments in FILE.ltar\
      \n\
      \ngeneral options:\
      \n  --version   Prints the version and exits\
      \n  --help      Prints the help and exits\
      \n  -v          Show verbose information\
      \n  -C <DIR>    Use DIR instead of current dir as extraction base\
      \n              (can be overridden per-file with the JSON input)\
      \n\
      \ncompress opts:\
      \n  -s          Strip depHash from .ltar output\
      \n\
      \ndecompress opts:\
      \n  -f          Always unpack even if a matching trace file exists\
      \n  -j          Read the '-' stdin input as JSON (default: one filename per line)\
      \n  -r, --delete-corrupted\
      \n              Delete input FILE.ltar files if they fail parsing\
      \n  --jobs <N>  Unpack files with N threads (default: num CPUs)",
            crate::leantar::LEANTAR_VERSION
        )
    };
    let help_err = |s: &str| {
        eprintln!("error: {s}");
        help();
        std::process::exit(1)
    };
    let mut do_decompress = false;
    let mut do_show_comments = false;
    let mut verbose = false;
    let mut force = false;
    let mut from_stdin = false;
    let mut json_stdin = false;
    let mut delete_corrupted = false;
    let mut include_hash = true;
    let mut basedirs = vec![];
    let mut jobs = None;
    let mut args = args.peekable();
    while let Some(arg) = args.peek() {
        match &**arg {
            "--version" => {
                println!("leantar {}", crate::leantar::LEANTAR_VERSION);
                std::process::exit(0);
            }
            "--help" => {
                help();
                std::process::exit(0)
            }
            "-v" => {
                verbose = true;
                args.next();
            }
            "-f" => {
                force = true;
                args.next();
            }
            "-j" => {
                json_stdin = true;
                args.next();
            }
            "-r" | "--delete-corrupted" => {
                delete_corrupted = true;
                args.next();
            }
            "--jobs" => {
                args.next();
<<<<<<< branch
                jobs = Some(
                    args.next()
                        .unwrap_or_else(|| help_err("--jobs missing argument"))
                        .parse::<usize>()
                        .unwrap(),
                );
||||||| base
                let jobs = args
                    .next()
                    .unwrap_or_else(|| help_err("--jobs missing argument"))
                    .parse::<usize>()
                    .unwrap();
                ThreadPoolBuilder::new()
                    .num_threads(jobs)
                    .build_global()
                    .unwrap();
=======
                let jobs = args
                    .next()
                    .unwrap_or_else(|| help_err("--jobs missing argument"))
                    .parse::<usize>()
                    .unwrap();
                // spec 010 FR58: the process's thread budget, which its pool takes.
                slean_base::concurrency::set_budget(jobs);
>>>>>>> main
            }
            "-d" | "-x" => {
                do_decompress = true;
                args.next();
            }
            "-C" => {
                args.next();
                basedirs.push(PathBuf::from(
                    args.next()
                        .unwrap_or_else(|| help_err("-C missing argument")),
                ));
            }
            "-k" => {
                do_show_comments = true;
                args.next();
            }
            "-s" => {
                include_hash = false;
                args.next();
            }
            _ => break,
        }
    }
    if basedirs.is_empty() {
        basedirs.push(".".into())
    }
    if do_show_comments {
        let file = args
            .next()
            .unwrap_or_else(|| help_err("expected FILE.ltar"));
        let tarfile = match File::open(&file) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                eprintln!("{file} not found");
                std::process::exit(1);
            }
            e => BufReader::new(e.unwrap()),
        };
        match ltar::comments(tarfile) {
            Err(e) => {
                eprintln!("{e}");
                std::process::exit(1);
            }
            Ok(comments) => {
                for comment in comments {
                    println!("{comment}")
                }
            }
        }
    } else if do_decompress {
        struct Arg {
            base: Vec<Option<PathBuf>>,
            file: String,
            hash: Option<u64>,
        }
        fn from_file(file: String) -> Arg {
            Arg {
                base: vec![],
                file,
                hash: None,
            }
        }
        let mut args_vec = vec![];
        for arg in args {
            if arg == "-" {
                assert!(!from_stdin, "two stdin inputs");
                from_stdin = true;
                if json_stdin {
                    let str = std::io::read_to_string(std::io::stdin()).unwrap();
                    for j in serde_json::from_str::<Vec<serde_json::Value>>(&str).unwrap() {
                        args_vec.push(if let serde_json::Value::String(s) = j {
                            from_file(s)
                        } else {
                            let j = j.as_object().expect("expected object");
                            let file = j["file"].as_str().expect("expected string");
                            let base = match j.get("base") {
                                None => vec![],
                                Some(b) => match b.as_array() {
                                    Some(arr) => arr
                                        .iter()
                                        .map(|v| {
                                            if v.is_null() {
                                                None::<PathBuf>
                                            } else {
                                                Some(
                                                    v.as_str()
                                                        .expect("expected string or null")
                                                        .into(),
                                                )
                                            }
                                        })
                                        .collect(),
                                    None => vec![Some(
                                        b.as_str().expect("expected string or array").into(),
                                    )],
                                },
                            };
                            let hash = j.get("hash").filter(|v| !v.is_null()).map(|value| {
                                value
                                    .as_str()
                                    .and_then(|s| u64::from_str_radix(s, 16).ok())
                                    .expect("expected hex hash")
                            });
                            Arg {
                                base,
                                file: file.into(),
                                hash,
                            }
                        })
                    }
                } else {
                    for arg in std::io::stdin().lines().map(|arg| arg.unwrap()) {
                        args_vec.push(from_file(arg))
                    }
                }
            } else {
                args_vec.push(from_file(arg))
            }
        }

        let pool = unpack_pool(jobs, args_vec.len());
        let mut error = AtomicBool::new(false);
        let fail = || error.store(true, std::sync::atomic::Ordering::Relaxed);
<<<<<<< branch
        pool.install(|| {
            args_vec
                .into_par_iter()
                .for_each(|Arg { base, file, hash }| {
                    if verbose {
                        println!("unpacking {file}");
||||||| base
        args_vec
            .into_par_iter()
            .for_each(|Arg { base, file, hash }| {
                if verbose {
                    println!("unpacking {file}");
                }
                let mut basedirs = Cow::Borrowed(&basedirs);
                for (i, basedir2) in base.iter().enumerate() {
                    if let Some(basedir2) = basedir2 {
                        let basedirs = basedirs.to_mut();
                        if let Some(b) = basedirs.get_mut(i) {
                            b.clone_from(basedir2)
                        } else {
                            assert_eq!(
                                i,
                                basedirs.len(),
                                "{file}: missing basedir {}",
                                basedirs.len()
                            );
                            basedirs.push(basedir2.clone())
                        }
=======
        // spec 010 FR58: on the process's pool, of its thread budget (`--jobs`).
        slean_base::concurrency::start_pool();
        args_vec
            .into_par_iter()
            .for_each(|Arg { base, file, hash }| {
                if verbose {
                    println!("unpacking {file}");
                }
                let mut basedirs = Cow::Borrowed(&basedirs);
                for (i, basedir2) in base.iter().enumerate() {
                    if let Some(basedir2) = basedir2 {
                        let basedirs = basedirs.to_mut();
                        if let Some(b) = basedirs.get_mut(i) {
                            b.clone_from(basedir2)
                        } else {
                            assert_eq!(
                                i,
                                basedirs.len(),
                                "{file}: missing basedir {}",
                                basedirs.len()
                            );
                            basedirs.push(basedir2.clone())
                        }
>>>>>>> main
                    }
                    let mut basedirs = Cow::Borrowed(&basedirs);
                    for (i, basedir2) in base.iter().enumerate() {
                        if let Some(basedir2) = basedir2 {
                            let basedirs = basedirs.to_mut();
                            if let Some(b) = basedirs.get_mut(i) {
                                b.clone_from(basedir2)
                            } else {
                                assert_eq!(
                                    i,
                                    basedirs.len(),
                                    "{file}: missing basedir {}",
                                    basedirs.len()
                                );
                                basedirs.push(basedir2.clone())
                            }
                        }
                    }
                    let tarfile = match File::open(&file) {
                        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                            eprintln!("{file} not found");
                            return fail();
                        }
                        e => BufReader::new(e.unwrap()),
                    };
                    if let Err(e) = ltar::unpack(&basedirs, tarfile, force, hash, verbose) {
                        if matches!(&e, UnpackError::IOError(e)
          if matches!(e.kind(), io::ErrorKind::UnexpectedEof))
                        {
                            if delete_corrupted {
                                eprintln!("{file}: removing corrupted file");
                                let _ = std::fs::remove_file(file);
                            } else {
                                eprintln!(
                                    "{file}: file is corrupted, try deleting or redownloading it"
                                );
                                fail()
                            }
                        } else {
                            eprintln!("{file}: {e}");
                            fail()
                        }
                    }
                })
        });
        std::process::exit(*error.get_mut() as i32);
    } else {
        let tarfile = args.next().unwrap_or_else(|| help_err("expected OUT.ltar"));
        let trace_path = args
            .next()
            .unwrap_or_else(|| help_err("expected FILE.trace"));
        let mut temp = crate::leantar::TempFile::new(tarfile.into()).unwrap();
        ltar::pack(
            &basedirs,
            BufWriter::new(&mut *temp),
            &trace_path,
            args,
            include_hash,
            verbose,
        )
        .unwrap();
        temp.save().unwrap();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A version 2 `.olean` whose root is a list of `n` cells, each a `List.cons` pointing to the
    /// next and laid out, as Lean's compactor lays objects out, after the object it points to:
    /// `lgz` recurses once per cell.
    fn long_list_olean(n: u64) -> Vec<u8> {
        const BASE: u64 = 1 << 16;
        let mut buf = b"olean".to_vec();
        buf.push(2); // version
        buf.push(1); // flags: GMP
        let mut lean_version = [0u8; 33];
        lean_version[..6].copy_from_slice(b"4.36.0");
        buf.extend_from_slice(&lean_version);
        buf.extend_from_slice(&[b'0'; 40]); // githash
        buf.extend_from_slice(&BASE.to_le_bytes());
        buf.extend_from_slice(&0u64.to_le_bytes()); // the root, set below
        let mut list = 1u64; // `List.nil`, the boxed scalar 0
        for i in 0..n {
            let cell = BASE + buf.len() as u64;
            buf.extend_from_slice(&0u32.to_le_bytes()); // rc
            buf.extend_from_slice(&24u16.to_le_bytes()); // cs_sz: the header and two fields
            buf.push(2); // num_fields
            buf.push(1); // tag: `List.cons`
            buf.extend_from_slice(&(i << 1 | 1).to_le_bytes()); // the head: the boxed `i`
            buf.extend_from_slice(&list.to_le_bytes()); // the tail
            list = cell;
        }
        buf[88..96].copy_from_slice(&list.to_le_bytes());
        buf
    }

    /// spec 004 FR26 (leangz 5431526): `leantar` packs on a thread, and unpacks on a pool, whose
    /// stacks hold `lgz`'s recursion along a list of 100,000 cells, on which the main thread's and
    /// rayon's default stacks overflow.
    #[test]
    fn a_long_list_packs_and_unpacks_on_leantar_s_threads() {
        let olean = long_list_olean(100_000);
        let packed = on_big_stack({
            let olean = olean.clone();
            move || {
                let mut packed = vec![];
                crate::leantar::lgz::compress(&[&olean], &mut packed);
                packed
            }
        });
        let (buf, ranges) = unpack_pool(Some(4), 1)
            .install(|| crate::leantar::lgz::decompress(std::io::Cursor::new(&packed), 1));
        assert!(buf[ranges[0].clone()] == olean[..]);
    }

    /// spec 004 FR26 (leangz 5431526): the unpacking pool has `--jobs` threads (all the CPUs' when
    /// it is missing or 0), but no more than there are archives, and at least one.
    #[test]
    fn the_unpacking_pool_has_no_more_threads_than_archives() {
        assert_eq!(unpack_pool(Some(8), 3).current_num_threads(), 3);
        assert_eq!(unpack_pool(Some(2), 5).current_num_threads(), 2);
        assert_eq!(unpack_pool(Some(4), 0).current_num_threads(), 1);
        let cpus: usize = std::thread::available_parallelism().map_or(1, Into::into);
        assert_eq!(unpack_pool(None, 2).current_num_threads(), cpus.min(2));
        assert_eq!(unpack_pool(Some(0), 2).current_num_threads(), cpus.min(2));
    }
}
