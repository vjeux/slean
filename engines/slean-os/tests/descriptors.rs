//! Descriptors that are pointed at nowhere while others use them ([`slean_os::descriptors`]), in a process of its own: another test may go by the numbers that are free.

use core::ffi::c_int;
use slean_os::descriptors::{Descriptor, flush, point_at_null, uses};
use std::io::Read as _;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering::SeqCst};

/// How many bytes were read by the descriptor `fd`, below 0 for an error.
fn reads(fd: c_int) -> i64 {
    let mut to = [0u8; 8];
    // SAFETY: room for as many.
    uses(fd, || unsafe {
        libc::read(fd, to.as_mut_ptr().cast(), 8) as i64
    })
}

/// The same of four bytes written there.
fn writes(fd: c_int) -> i64 {
    // SAFETY: 4 bytes.
    uses(fd, || unsafe {
        libc::write(fd, b"text".as_ptr().cast(), 4) as i64
    })
}

/// spec 044 FR46: a pipe's end that's pointed at nowhere is let go of, whether one of its threads reads there at that moment or none does: whoever has the other end finds this one gone. The number is still open, and what's
/// read there is at its end.
#[test]
fn what_is_pointed_at_nowhere_is_let_go_of() {
    let (its, mut other) = std::io::pipe().unwrap();
    let idle = Descriptor::of(its).unwrap();
    point_at_null(idle.number());
    assert_eq!(reads(idle.number()), 0);
    let gone = std::io::Write::write(&mut other, b"text").unwrap_err();
    assert_eq!(gone.kind(), std::io::ErrorKind::BrokenPipe);

    // (who reads the other pipe's end reads on, on Linux, until somebody writes)
    let (its, mut other) = std::io::pipe().unwrap();
    let read = Descriptor::of(its).unwrap();
    let number = read.number();
    let reader = std::thread::spawn(move || reads(number));
    std::thread::sleep(core::time::Duration::from_millis(50));
    point_at_null(number);
    if cfg!(target_os = "linux") {
        std::io::Write::write_all(&mut other, b"text").unwrap();
        assert_eq!(reader.join().unwrap(), 4);
    } else {
        assert!(reader.join().unwrap() <= 0);
        assert!(std::io::Write::write(&mut other, b"text").is_err());
    }
    assert_eq!(reads(number), 0);

    // An end that's written to: the reader sees the last writer go.
    let (mut other, its) = std::io::pipe().unwrap();
    let written = Descriptor::of(its).unwrap();
    assert_eq!(writes(written.number()), 4);
    point_at_null(written.number());
    let mut all = String::new();
    other.read_to_string(&mut all).unwrap();
    assert_eq!((all.as_str(), writes(written.number())), ("text", 4));
}

/// spec 044 FR46: what a C stream holds is written before that, and all of it, also where whoever reads it takes his time.
#[test]
fn what_a_stream_holds_is_written_first() {
    let (mut other, its) = std::io::pipe().unwrap();
    let number = Descriptor::of(its).unwrap().into_number();
    let (text, mut buffer) = (vec![b'x'; 1 << 20], vec![0u8; 2 << 20]);
    // SAFETY: a stream over a descriptor that it closes, a buffer that outlives it, and as many bytes as there are.
    let stream = unsafe {
        let stream = libc::fdopen(number, c"wb".as_ptr());
        let (to, all) = (buffer.as_mut_ptr().cast(), buffer.len());
        assert_eq!(libc::setvbuf(stream, to, libc::_IOFBF, all), 0);
        let wrote = libc::fwrite(text.as_ptr().cast(), 1, text.len(), stream);
        assert_eq!(wrote, text.len());
        stream
    };
    let reader = std::thread::spawn(move || {
        std::thread::sleep(core::time::Duration::from_millis(100));
        let mut all = Vec::new();
        other.read_to_end(&mut all).unwrap();
        all.len()
    });
    // SAFETY: open until it's closed here.
    unsafe {
        flush(stream.cast());
        point_at_null(number);
        libc::fclose(stream);
    }
    assert_eq!(reader.join().unwrap(), text.len());
}

/// spec 044 FR46: that's so for many at once, whatever others do there: 8 threads each let go of 200 pipes' ends at which another one reads, or is about to.
#[test]
fn many_are_let_go_of_at_once() {
    let lets_go = || {
        for _ in 0..200 {
            let (its, other) = std::io::pipe().unwrap();
            let read = Descriptor::of(its).unwrap();
            let number = read.number();
            let is_over = Arc::new(AtomicBool::new(false));
            let reader = {
                let is_over = is_over.clone();
                std::thread::spawn(move || {
                    let mut to = 0u8;
                    // SAFETY: room for as many.
                    let reads = || unsafe { libc::read(number, (&raw mut to).cast(), 1) };
                    uses(number, || (!is_over.load(SeqCst)).then(reads))
                })
            };
            is_over.store(true, SeqCst);
            point_at_null(number);
            // (a reader that had begun before, or on Windows just then, may read on until the end)
            drop(other);
            assert!(reader.join().unwrap().unwrap_or(0) <= 0);
            assert_eq!(reads(number), 0);
        }
    };
    let threads = [(); 8].map(|()| std::thread::spawn(lets_go));
    threads.into_iter().for_each(|t| t.join().unwrap());
}
