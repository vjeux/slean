//! Port of Lake's `Lake.Util.Url` (`src/lake/Lake/Util/Url.lean`): URI encoding. `getUrl?` and
//! `getUrl` (which run curl) and the monadic `foldlUtf8M` are the original's. Lake code is not
//! under a heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::LString;

/// `Lake.hexEncodeByte`: an upper-case hex digit, `*` past 15.
pub fn hex_encode_byte(b: u8) -> char {
    match b {
        0..=9 => char::from(b'0' + b),
        10..=15 => char::from(b'A' + b - 10),
        _ => '*',
    }
}

fn escape_byte(b: u8, s: &mut String) {
    s.push('%');
    s.push(hex_encode_byte(b >> 4));
    s.push(hex_encode_byte(b & 0xF));
}

/// `Lake.uriEscapeByte b s`: `s` then `%XY`.
pub fn uri_escape_byte(b: u8, s: LString) -> LString {
    let mut out = s.as_str().to_string();
    escape_byte(b, &mut out);
    LString::new(&out)
}

fn escape_char(c: char, s: &mut String) {
    let mut buf = [0u8; 4];
    for &b in c.encode_utf8(&mut buf).as_bytes() {
        escape_byte(b, s);
    }
}

/// `Lake.uriEscapeChar c s`: `s` then each UTF-8 byte of `c` escaped.
pub fn uri_escape_char(c: char, s: LString) -> LString {
    let mut out = s.as_str().to_string();
    escape_char(c, &mut out);
    LString::new(&out)
}

/// `Lake.isUriUnreservedMark`: `-`, `_`, `.` or `~`.
pub fn is_uri_unreserved_mark(c: char) -> bool {
    matches!(c, '-' | '_' | '.' | '~')
}

fn encode_char(c: char, s: &mut String) {
    if c.is_ascii_alphanumeric() || is_uri_unreserved_mark(c) {
        s.push(c);
    } else {
        escape_char(c, s);
    }
}

/// `Lake.uriEncodeChar c s`: `s` then `c`, escaped unless it is alphanumeric or unreserved.
pub fn uri_encode_char(c: char, s: LString) -> LString {
    let mut out = s.as_str().to_string();
    encode_char(c, &mut out);
    LString::new(&out)
}

/// `Lake.uriEncode s init`: `init` then each character of `s` encoded.
pub fn uri_encode(s: &LString, init: LString) -> LString {
    let mut out = init.as_str().to_string();
    for c in s.as_str().chars() {
        encode_char(c, &mut out);
    }
    LString::new(&out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn uris_encode_as_lake_encodes_them() {
        let mut s = String::new();
        for c in "a b/é~".chars() {
            encode_char(c, &mut s);
        }
        assert_eq!(s, "a%20b%2F%C3%A9~");
        assert_eq!(hex_encode_byte(16), '*');
    }
}

/// `Lake.Internal.getCurl`: `CURL` from the environment, else `curl`.
pub fn get_curl() -> LString {
    use lean_types::containers::OptionApi;
    match lean_calls::init::system::io::get_env(&LString::new("CURL")).get() {
        Some(s) => s.clone(),
        None => LString::new("curl"),
    }
}

/// `Lake.getUrl url headers`: the body of a `GET` request of the URL (silent `curl`,
/// following redirects, with three retries), each header passed with `-H`.
pub fn get_url(
    url: LString,
    headers: &lean_obj::LArray<LString>,
    log: lean_obj::Obj,
) -> lean_obj::Obj {
    let mut args: Vec<String> = ["-s", "-L", "--retry", "3"]
        .iter()
        .map(|s| s.to_string())
        .collect();
    for h in headers.iter() {
        args.push("-H".to_string());
        args.push(h.as_str().to_string());
    }
    args.push(url.as_str().to_string());
    let curl = get_curl();
    let spawn = crate::util::proc::spawn_args(curl.as_str(), &args, None, vec![]);
    crate::util::proc::capture_proc(spawn, log)
}
