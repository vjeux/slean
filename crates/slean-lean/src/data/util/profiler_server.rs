//! Port of `Lean.Util.ProfilerServer` (`src/Lean/Util/ProfilerServer.lean`): serving a Firefox
//! Profiler profile over HTTP and opening it in the user's browser.

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::system::io::{
    SpawnArgs, SpawnArgsApi as _, Stdio, StdioConfig, StdioConfigApi as _,
};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::prelude::*;

/// `openInBrowser url`: best effort, the platform's "open this URL in the default browser"
/// command (`cmd /c start "" url`, `open url` or `xdg-open url`) with its output discarded, and
/// any error ignored (the URL is also printed for the user).
#[lean_obj::lean_export(
    "_private.Lean.Util.ProfilerServer.0.Lean.Firefox.openInBrowser",
    io,
    boxed
)]
pub fn open_in_browser(url: LString) -> Result<(), IoError> {
    let (cmd, args): (&str, Vec<LString>) = if cfg!(windows) {
        (
            "cmd",
            vec![
                LString::new("/c"),
                LString::new("start"),
                LString::new(""),
                url,
            ],
        )
    } else if cfg!(target_os = "macos") {
        ("open", vec![url])
    } else {
        ("xdg-open", vec![url])
    };
    let stdio = StdioConfig::mk(Stdio::Null, Stdio::Null, Stdio::Null);
    let spawn_args = SpawnArgs::mk(
        stdio.clone(),
        LString::new(cmd),
        LArray::from_vec(args),
        lean_types::Option::none(),
        LArray::new(),
        true,
        false,
    );
    // `try … catch _ => pure ()`.
    if let Ok(child) = lean_types::externs::init::system::io::spawn(spawn_args) {
        let _ = lean_types::externs::init::system::io::child_wait(&stdio, &child);
    }
    Ok(())
}

// `Profile.serve profile`: Lean serves the profile with Std.Http's server. slean's binary holds no
// Lean code (spec 002 FR28), so this serves it with std's TCP listener, answering the request as
// Std.Http's `Response.ok |>.header! "Access-Control-Allow-Origin" "*" |>.json profile` does.

/// A failed socket operation as Lean's `IO.userError`.
fn socket_error(e: std::io::Error) -> IoError {
    IoError::user_error(LString::new(&format!("trace.profiler.serve: {e}")))
}

/// The HTTP/1.1 response the handler builds: `200 OK`, `Access-Control-Allow-Origin: *`, the
/// `application/json` body (`Response.Builder.json`) and its length, and the end of the
/// connection.
fn profile_response(profile: &str) -> Vec<u8> {
    let mut r = format!(
        "HTTP/1.1 200 OK\r\nAccess-Control-Allow-Origin: *\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
        profile.len()
    )
    .into_bytes();
    r.extend_from_slice(profile.as_bytes());
    r
}

/// Reads a request's head (up to the blank line ending its headers): the handler ignores the
/// request, so its body, if any, is not read.
fn read_request_head(stream: &mut std::net::TcpStream) -> std::io::Result<()> {
    use std::io::Read;
    let mut head = Vec::new();
    let mut buf = [0u8; 4096];
    while !head.windows(4).any(|w| w == b"\r\n\r\n") {
        let n = stream.read(&mut buf)?;
        if n == 0 {
            break;
        }
        head.extend_from_slice(&buf[..n]);
    }
    Ok(())
}

/// The viewer's URL for the profile at `profile_url`: `https://profiler.firefox.com/from-url/`
/// and the profile's URL with `:` and `/` escaped.
fn viewer_url(profile_url: &str) -> String {
    let encoded = profile_url.replace(':', "%3A").replace('/', "%2F");
    format!("https://profiler.firefox.com/from-url/{encoded}/")
}

/// `Lean.Firefox.Profile.serve profile` (Lean/Util/ProfilerServer.lean): the JSON profile served
/// over HTTP on an ephemeral `127.0.0.1` port and opened at `https://profiler.firefox.com`; the
/// server shuts down once the profile was fetched.
#[lean_obj::lean_export("Lean.Firefox.Profile.serve", io, boxed)]
pub fn profile_serve(profile: LString) -> Result<(), IoError> {
    use std::io::Write;
    let listener = std::net::TcpListener::bind(("127.0.0.1", 0)).map_err(socket_error)?;
    let port = listener.local_addr().map_err(socket_error)?.port();
    let profile_url = format!("http://127.0.0.1:{port}/profile.json");
    let viewer_url = viewer_url(&profile_url);
    eprintln_spec(LString::new(&format!(
        "trace.profiler: serving profile at {profile_url}"
    )))?;
    eprintln_spec(LString::new(&format!(
        "trace.profiler: opening {viewer_url}"
    )))?;
    // Open the browser without blocking the server loop: `IO.asTask (prio := .dedicated)`.
    let open = Closure::from_fn_with(
        vec![LString::new(&viewer_url).into_obj()],
        1,
        |c, _world| {
            let _ = open_in_browser(LString::from_obj(c[0].clone()));
            Obj::new_ctor(1, [Obj::boxed(0)], 0).finish()
        },
    );
    let _ = lean_types::externs::init::system::io::base_io_as_task::<Obj>(
        open.into_obj(),
        Nat::small(9),
    );
    // The initial (and only) request: answered, then the server shuts down.
    let (mut stream, _) = listener.accept().map_err(socket_error)?;
    read_request_head(&mut stream).map_err(socket_error)?;
    stream
        .write_all(&profile_response(profile.as_str()))
        .and_then(|()| stream.flush())
        .map_err(socket_error)?;
    let _ = stream.shutdown(std::net::Shutdown::Write);
    Ok(())
}

/// `IO.eprintln s` (`String`'s, as `serve` specializes it): `IO.eprint (s.push '\n')`, the current
/// standard error stream's `putStr`.
fn eprintln_spec(s: LString) -> Result<Obj, IoError> {
    let mut t = s.as_str().to_string();
    t.push('\n');
    crate::data::data::stream_io::put_str(
        &lean_types::externs::init::system::io::get_stderr(),
        LString::new(&t),
    )?;
    Ok(Obj::boxed(0))
}

#[cfg(test)]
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
