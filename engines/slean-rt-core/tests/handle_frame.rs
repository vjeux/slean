//! `IO.FS.Handle`'s entries over `#[abi(frame)]` (spec 003 FR19): this binary links slean-rt-core
//! alone, initializes its runtime (the handle class) and calls the C entries as compiled Lean code
//! does. (A binary of its own: the runtime's initialization sets the standard streams, which the
//! stand-in streams of `frame_stubs` cannot serve to io_frame's printing entries.)
#![cfg(feature = "abi")]

use slean_rt_core::io::*;
use slean_rt_core::lean::*;

mod frame_stubs;

/// The runtime initialized (its handle class and standard streams), once, the other tests waiting
/// for it.
fn init() {
    static ONCE: std::sync::Once = std::sync::Once::new();
    // SAFETY: the runtime's initialization, once per process.
    ONCE.call_once(|| unsafe { slean_rt_core::init::lean_initialize_runtime_module() });
}

/// A fresh Lean string of `s`.
fn s(s: &str) -> *mut lean_object {
    slean_rt_core::string::mk_string(s)
}

/// Whether the `IO` result `r` is a success (and releases it).
unsafe fn ok(r: *mut lean_object) -> bool {
    // SAFETY: an owned result.
    unsafe {
        let b = lean_io_result_is_ok(r);
        lean_dec(r);
        b
    }
}

/// A fresh `ByteArray` of `b`.
fn bytes(b: &[u8]) -> *mut lean_object {
    // SAFETY: a fresh byte array of `b.len()` bytes, all written.
    unsafe {
        let a = lean_alloc_sarray(1, b.len(), b.len());
        core::ptr::copy_nonoverlapping(b.as_ptr(), lean_sarray_cptr(a), b.len());
        a
    }
}

/// The owned `IO` result `r`'s value, retained (and `r` released); panics on an error.
unsafe fn value(r: *mut lean_object) -> *mut lean_object {
    // SAFETY: an owned result.
    unsafe {
        assert!(lean_io_result_is_ok(r));
        let v = lean_io_result_get_value(r);
        lean_inc(v);
        lean_dec(r);
        v
    }
}

/// spec 003 FR19: `IO.FS.Handle`'s entries over the frame (`putStr`, `write`, `flush`, `isTty`,
/// `getLine`, `read`, `rewind`, `truncate`, `lock`, `tryLock`, `unlock`): written bytes read back
/// line by line and in blocks (an empty block at the end of the file, which reading again finds
/// too), the file cut at the position, and an exclusive lock held against another handle's try.
#[test]
fn handles_read_write_lock_and_truncate() {
    init();
    let path = std::env::temp_dir().join(format!("slean-io-frame-handle-{}", std::process::id()));
    // SAFETY: the entries' Lean signatures: borrowed handles, strings and byte arrays, owned
    // results.
    unsafe {
        let p = s(&path.to_string_lossy());
        let h = value(lean_io_prim_handle_mk(p, 1));
        let line = s("first line\n");
        assert!(ok(lean_io_prim_handle_put_str(h, line)));
        let more = bytes(b"second\nthird");
        assert!(ok(lean_io_prim_handle_write(h, more)));
        assert!(ok(lean_io_prim_handle_flush(h)));
        assert_eq!(lean_io_prim_handle_is_tty(h), 0);
        lean_dec(h);
        assert_eq!(std::fs::read(&path).unwrap(), b"first line\nsecond\nthird");
        let h = value(lean_io_prim_handle_mk(p, 3));
        let l1 = value(lean_io_prim_handle_get_line(h));
        assert_eq!(lean_string_bytes(l1), b"first line\n");
        let l2 = value(lean_io_prim_handle_get_line(h));
        assert_eq!(lean_string_bytes(l2), b"second\n");
        assert_eq!(lean_io_prim_handle_is_eof(h), 0);
        let rest = value(lean_io_prim_handle_read(h, 100));
        assert_eq!(lean_sarray_size(rest), 5);
        // (`std::feof`, as io.cpp has it: set by the read that met the end, until the next one)
        assert_eq!(lean_io_prim_handle_is_eof(h), 1);
        for _ in 0..2 {
            let end = value(lean_io_prim_handle_read(h, 100));
            assert_eq!(lean_sarray_size(end), 0, "the end of the file");
            assert_eq!(lean_io_prim_handle_is_eof(h), 0);
            lean_dec(end);
        }
        assert!(ok(lean_io_prim_handle_rewind(h)));
        let first = value(lean_io_prim_handle_read(h, 5));
        assert_eq!(
            core::slice::from_raw_parts(lean_sarray_cptr(first), 5),
            b"first"
        );
        assert!(ok(lean_io_prim_handle_truncate(h)));
        assert_eq!(std::fs::metadata(&path).unwrap().len(), 5);
        let other = value(lean_io_prim_handle_mk(p, 0));
        assert!(ok(lean_io_prim_handle_lock(h, 1)));
        let r = value(lean_io_prim_handle_try_lock(other, 1));
        assert_eq!(r, lean_box(0), "held by the first handle");
        assert!(ok(lean_io_prim_handle_unlock(h)));
        let r = value(lean_io_prim_handle_try_lock(other, 1));
        assert_eq!(r, lean_box(1), "free again");
        assert!(ok(lean_io_prim_handle_unlock(other)));
        for o in [p, line, more, h, l1, l2, rest, first, other] {
            lean_dec(o);
        }
    }
    std::fs::remove_file(&path).unwrap();
}

/// spec 003 FR19: the standard streams over the frame: each is set up, a thread's own replaces it
/// (the replaced one returned) until set back.
#[test]
fn standard_streams_are_read_and_set() {
    init();
    // SAFETY: the entries' Lean signatures: owned streams in and out.
    unsafe {
        let out = lean_get_stdout();
        assert!(!out.is_null());
        let mine = lean_alloc_ctor(0, 0, 1);
        lean_inc(mine);
        let old = lean_get_set_stdout(mine);
        assert_eq!(old, out, "the default replaced");
        let now = lean_get_stdout();
        assert_eq!(now, mine);
        lean_dec(now);
        let back = lean_get_set_stdout(old);
        assert_eq!(back, mine, "this thread's own replaced");
        let again = lean_get_stdout();
        assert_eq!(again, out);
        for o in [out, back, again, mine] {
            lean_dec(o);
        }
        for (get, i) in [
            (
                lean_get_stdin as unsafe extern "C-unwind" fn() -> *mut lean_object,
                0,
            ),
            (lean_get_stderr, 2),
        ] {
            let st = get();
            assert!(!st.is_null(), "stream {i}");
            lean_dec(st);
        }
    }
}

/// spec 003 FR19: `Handle.mk`'s modes over the frame (a new file once, then refused; appending
/// after what is there; reading a missing file or a path holding a NUL byte refused), and
/// `createTempFile`/`createTempDir` (a handle on a new file whose writes land at its path, a new
/// directory).
#[test]
fn files_open_in_each_mode_and_temporaries_are_made() {
    init();
    let path = std::env::temp_dir().join(format!("slean-io-frame-modes-{}", std::process::id()));
    let _ = std::fs::remove_file(&path);
    // SAFETY: the entries' Lean signatures: borrowed strings and handles, owned results.
    unsafe {
        let p = s(&path.to_string_lossy());
        let h = value(lean_io_prim_handle_mk(p, 2));
        assert!(!ok(lean_io_prim_handle_mk(p, 2)), "exists already");
        let x = s("ab");
        assert!(ok(lean_io_prim_handle_put_str(h, x)));
        lean_dec(h);
        let h = value(lean_io_prim_handle_mk(p, 4));
        assert!(ok(lean_io_prim_handle_put_str(h, x)));
        lean_dec(h);
        assert_eq!(std::fs::read(&path).unwrap(), b"abab");
        std::fs::remove_file(&path).unwrap();
        assert!(!ok(lean_io_prim_handle_mk(p, 0)), "missing");
        let nul = s("a\0b");
        assert!(!ok(lean_io_prim_handle_mk(nul, 1)));
        let pair = value(lean_io_create_tempfile());
        let (th, tp) = (lean_ctor_get(pair, 0), lean_ctor_get(pair, 1));
        let tpath =
            std::path::PathBuf::from(String::from_utf8(lean_string_bytes(tp).to_vec()).unwrap());
        assert!(ok(lean_io_prim_handle_put_str(th, x)));
        assert!(ok(lean_io_prim_handle_flush(th)));
        assert_eq!(std::fs::read(&tpath).unwrap(), b"ab");
        std::fs::remove_file(&tpath).unwrap();
        let d = value(lean_io_create_tempdir());
        let dpath =
            std::path::PathBuf::from(String::from_utf8(lean_string_bytes(d).to_vec()).unwrap());
        assert!(dpath.is_dir());
        std::fs::remove_dir(&dpath).unwrap();
        for o in [p, x, nul, pair, d] {
            lean_dec(o);
        }
    }
}
