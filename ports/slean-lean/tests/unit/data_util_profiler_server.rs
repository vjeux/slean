//! Unit tests of `slean_lean::data::util::profiler_server`, moved from `src/data/util/profiler_server.rs` (the crate's library has no unit-test
//! target: spec 004 FR34).

#![allow(unused_imports)]

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::system::io::{
    SpawnArgs, SpawnArgsApi as _, Stdio, StdioConfig, StdioConfigApi as _,
};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::prelude::*;
use slean_lean::data::util::profiler_server::*;

mod tests {
    use super::*;

    /// spec 002 FR28: the profile server answers as Std.Http's `Response.ok |>.header!
    /// "Access-Control-Allow-Origin" "*" |>.json profile`, at the viewer URL Lean builds.
    #[test]
    fn the_profile_response_is_std_https() {
        let r = String::from_utf8(profile_response("{\"a\":1}")).unwrap();
        assert!(r.starts_with("HTTP/1.1 200 OK\r\n"), "{r}");
        assert!(r.contains("\r\nAccess-Control-Allow-Origin: *\r\n"), "{r}");
        assert!(r.contains("\r\nContent-Type: application/json\r\n"), "{r}");
        assert!(r.contains("\r\nContent-Length: 7\r\n"), "{r}");
        assert!(r.ends_with("\r\n\r\n{\"a\":1}"), "{r}");
        assert_eq!(
            viewer_url("http://127.0.0.1:4242/profile.json"),
            "https://profiler.firefox.com/from-url/http%3A%2F%2F127.0.0.1%3A4242%2Fprofile.json/"
        );
    }

    /// spec 002 FR28: a request's head is read up to its blank line, whatever its chunks.
    #[test]
    fn a_request_head_is_read_to_its_blank_line() {
        use std::io::Write;
        let l = std::net::TcpListener::bind(("127.0.0.1", 0)).unwrap();
        let addr = l.local_addr().unwrap();
        let client = std::thread::spawn(move || {
            let mut s = std::net::TcpStream::connect(addr).unwrap();
            s.write_all(b"GET /profile.json HTTP/1.1\r\nHost: x\r\n")
                .unwrap();
            s.write_all(b"\r\n").unwrap();
            let mut out = String::new();
            std::io::Read::read_to_string(&mut s, &mut out).unwrap();
            out
        });
        let (mut s, _) = l.accept().unwrap();
        read_request_head(&mut s).unwrap();
        s.write_all(&profile_response("[]")).unwrap();
        drop(s);
        assert!(client.join().unwrap().ends_with("\r\n\r\n[]"));
    }
}
