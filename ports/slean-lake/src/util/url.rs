//! Port of Lake's `Lake.Util.Url` (`src/lake/Lake/Util/Url.lean`): URI encoding. `getUrl?` and
//! `getUrl` (which run curl) and the monadic `foldlUtf8M` are the original's. Lake code is not
//! under a heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::{LString, Obj, Value};

/// `Lake.hexEncodeByte`: an upper-case hex digit, `*` past 15.
#[lean_obj::lean_export("Lake.hexEncodeByte", boxed)]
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
#[lean_obj::lean_export("Lake.uriEscapeByte", boxed)]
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
#[lean_obj::lean_export("Lake.uriEscapeChar", boxed)]
pub fn uri_escape_char(c: char, s: LString) -> LString {
    let mut out = s.as_str().to_string();
    escape_char(c, &mut out);
    LString::new(&out)
}

/// `Lake.isUriUnreservedMark`: `-`, `_`, `.` or `~`.
#[lean_obj::lean_export("Lake.isUriUnreservedMark", boxed)]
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
#[lean_obj::lean_export("Lake.uriEncodeChar", boxed)]
pub fn uri_encode_char(c: char, s: LString) -> LString {
    let mut out = s.as_str().to_string();
    encode_char(c, &mut out);
    LString::new(&out)
}

/// `Lake.uriEncode s init`: `init` then each character of `s` encoded.
#[lean_obj::lean_export("Lake.uriEncode", boxed)]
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
#[lean_obj::lean_export("Lake.Internal.getCurl", world, boxed)]
pub fn get_curl() -> LString {
    use lean_types::containers::OptionApi;
    match lean_types::externs::init::system::io::get_env(&LString::new("CURL")).get() {
        Some(s) => s.clone(),
        None => LString::new("curl"),
    }
}

/// `Lake.getUrl url headers`: the body of a `GET` request of the URL (silent `curl`,
/// following redirects, with three retries), each header passed with `-H`.
#[lean_obj::lean_export("Lake.getUrl", world, boxed)]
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

/// `getUrl?` within a running `LogIO` port: the body of a `GET` request (silent `curl` with its
/// JSON report on standard error, following redirects, three retries), `None` on a 404; any other
/// status or report is an error, failing at the position before the request.
pub(crate) fn get_url_q_in(
    log: &mut crate::util::elog::Log,
    url: &str,
    headers: &lean_obj::LArray<LString>,
) -> Result<Option<String>, crate::util::elog::Failed> {
    use lean_types::init::system::io::OutputApi;
    crate::util::elog::with_log_error_pos(log, |log| {
        let mut args: Vec<String> = ["-s", "-L", "-w", "%{stderr}%{json}\n", "--retry", "3"]
            .iter()
            .map(|s| s.to_string())
            .collect();
        for h in headers.iter() {
            args.push("-H".to_string());
            args.push(h.as_str().to_string());
        }
        args.push(url.to_string());
        let curl = get_curl();
        let spawn = crate::util::proc::spawn_args(curl.as_str(), &args, None, vec![]);
        let out = crate::util::proc::capture_proc_prime_in(log, &spawn)?;
        let (stdout, stderr) = (out.stdout().as_str(), out.stderr().as_str());
        let cache = crate::config::cache::json_parse(stderr)
            .and_then(|j| crate::util::json_object::json_object(&j));
        match cache {
            Ok(data) => {
                let code = match crate::config::cache::curl_response_code(&data) {
                    Ok(Some(code)) => code,
                    Ok(None) => {
                        return Err(log.error("curl's JSON output did not contain a response code"));
                    }
                    Err(e) => {
                        return Err(log.error(&format!(
                            "curl's JSON output contained an invalid JSON response code: {e}"
                        )));
                    }
                };
                if code == lean_obj::Nat::from_u64(200) {
                    Ok(Some(crate::util::elog::trim_ascii(stdout).to_string()))
                } else if code == lean_obj::Nat::from_u64(404) {
                    Ok(None)
                } else {
                    Err(log.error(&format!(
                        "failed to GET URL, error {code}; received:\n{stdout}"
                    )))
                }
            }
            Err(e) => Err(log.error(&format!("curl produced invalid JSON output: {e}"))),
        }
    })
}

/// `Lake.getUrl? url headers`: the body of a `GET` request, nothing on a 404.
#[lean_obj::lean_export("Lake.getUrl?", world, boxed)]
pub fn get_url_q(
    url: LString,
    headers: &lean_obj::LArray<LString>,
    log: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::containers::OptionApi;
    let mut log = crate::util::elog::Log::of(log);
    let r = get_url_q_in(&mut log, url.as_str(), headers)
        .map(|s| lean_types::Option::from_option(s.map(|s| LString::new(&s))).into_obj());
    log.finish(r)
}

// ----- `foldlUtf8M` (over the monad's `bind`; the continuations are paps of its exported
// lambdas, as compiled code builds them) and `foldlUtf8` (in `Id`)

lean_obj::import! {
    pap fn utf8_k0_pap(v: Obj, mask: Obj, or: Obj, f: Obj) -> lean_obj::closure::Closure = "l_Lake_foldlUtf8M___redArg___lam__0___boxed" / 5;
    pap fn utf8_k1_pap(v: Obj, mask: Obj, or: Obj, f: Obj, bind: Obj, k: Obj) -> lean_obj::closure::Closure = "l_Lake_foldlUtf8M___redArg___lam__1___boxed" / 7;
    pap fn utf8_k2_pap(v: Obj, f: Obj, bind: Obj) -> lean_obj::closure::Closure = "l_Lake_foldlUtf8M___redArg___lam__2___boxed" / 4;
    pap fn utf8_k3_pap(v: Obj, f: Obj) -> lean_obj::closure::Closure = "l_Lake_foldlUtf8M___redArg___lam__3___boxed" / 3;
    pap fn utf8_k4_pap(v: Obj, f: Obj, bind: Obj) -> lean_obj::closure::Closure = "l_Lake_foldlUtf8M___redArg___lam__4___boxed" / 4;
    pap fn utf8_pure_k_pap(f: Obj) -> lean_obj::closure::Closure = "l_Lake_foldlUtf8___redArg___lam__0___boxed" / 3;
}

/// `f s b` with the byte boxed.
fn step(f: &lean_obj::Obj, s: lean_obj::Obj, b: u8) -> lean_obj::Obj {
    lean_obj::closure::Closure::cast_ref(f).apply2(s, lean_obj::Obj::boxed(b as usize))
}

/// `bind x k`.
fn bind_k(bind: &lean_obj::Obj, x: lean_obj::Obj, k: lean_obj::Obj) -> lean_obj::Obj {
    use lean_obj::Obj;
    lean_obj::closure::Closure::cast_ref(bind).apply(vec![Obj::boxed(0), Obj::boxed(0), x, k])
}

/// `Lake.foldlUtf8M c f init`: `f` folded over the UTF-8 bytes of `c`, in the monad.
#[lean_obj::lean_export("Lake.foldlUtf8M", erased = [0, 1], boxed, red_arg(x2, x3, x4, x5), red_arg_boxed)]
pub fn foldl_utf8_m(
    monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    c: char,
    f: lean_obj::Obj,
    init: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_obj::Value;
    let v = c as u32;
    let bind = monad.as_obj().ctor().expect("a Monad").field(1).clone();
    let bv = || Obj::boxed(v as usize);
    if v <= 0x7f {
        step(&f, init, v as u8)
    } else if v <= 0x7ff {
        let k = utf8_k3_pap(bv(), f.clone()).into_obj();
        bind_k(&bind, step(&f, init, ((v >> 6) as u8) & 0x1f | 0xc0), k)
    } else if v <= 0xffff {
        let k = utf8_k4_pap(bv(), f.clone(), bind.clone()).into_obj();
        bind_k(&bind, step(&f, init, ((v >> 12) as u8) & 0x0f | 0xe0), k)
    } else {
        let k = utf8_k2_pap(bv(), f.clone(), bind.clone()).into_obj();
        bind_k(&bind, step(&f, init, ((v >> 18) as u8) & 0x07 | 0xf0), k)
    }
}

/// `Lake.foldlUtf8M._redArg._lam_0`: the last byte, `f s (v.toUInt8 &&& mask ||| or)`.
#[lean_obj::lean_export("Lake.foldlUtf8M._redArg._lam_0", boxed)]
pub fn foldl_utf8_m_lam_0(
    v: u32,
    mask: u8,
    or: u8,
    f: lean_obj::Obj,
    s: lean_obj::Obj,
) -> lean_obj::Obj {
    step(&f, s, (v as u8) & mask | or)
}

/// `Lake.foldlUtf8M._redArg._lam_1`: the byte of bits 6.., then `k`.
#[lean_obj::lean_export("Lake.foldlUtf8M._redArg._lam_1", boxed)]
pub fn foldl_utf8_m_lam_1(
    v: u32,
    mask: u8,
    or: u8,
    f: lean_obj::Obj,
    bind: lean_obj::Obj,
    k: lean_obj::Obj,
    s: lean_obj::Obj,
) -> lean_obj::Obj {
    bind_k(&bind, step(&f, s, ((v >> 6) as u8) & mask | or), k)
}

/// `Lake.foldlUtf8M._redArg._lam_2`: a 4-byte character's second byte, then its last two.
#[lean_obj::lean_export("Lake.foldlUtf8M._redArg._lam_2", boxed)]
pub fn foldl_utf8_m_lam_2(
    v: u32,
    f: lean_obj::Obj,
    bind: lean_obj::Obj,
    s: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_obj::Value;
    let bv = || Obj::boxed(v as usize);
    let (m, o) = (Obj::boxed(0x3f), Obj::boxed(0x80));
    let k1 = utf8_k0_pap(bv(), m.clone(), o.clone(), f.clone()).into_obj();
    let k2 = utf8_k1_pap(bv(), m, o, f.clone(), bind.clone(), k1).into_obj();
    bind_k(&bind, step(&f, s, ((v >> 12) as u8) & 0x3f | 0x80), k2)
}

/// `Lake.foldlUtf8M._redArg._lam_3`: a 2-byte character's last byte.
#[lean_obj::lean_export("Lake.foldlUtf8M._redArg._lam_3", boxed)]
pub fn foldl_utf8_m_lam_3(v: u32, f: lean_obj::Obj, s: lean_obj::Obj) -> lean_obj::Obj {
    step(&f, s, (v as u8) & 0x3f | 0x80)
}

/// `Lake.foldlUtf8M._redArg._lam_4`: a 3-byte character's second byte, then its last.
#[lean_obj::lean_export("Lake.foldlUtf8M._redArg._lam_4", boxed)]
pub fn foldl_utf8_m_lam_4(
    v: u32,
    f: lean_obj::Obj,
    bind: lean_obj::Obj,
    s: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_obj::Value;
    let k = utf8_k0_pap(
        Obj::boxed(v as usize),
        Obj::boxed(0x3f),
        Obj::boxed(0x80),
        f.clone(),
    )
    .into_obj();
    bind_k(&bind, step(&f, s, ((v >> 6) as u8) & 0x3f | 0x80), k)
}

/// `Lake.foldlUtf8 c f init`: `Id.run <| foldlUtf8M c (pure <| f · ·) init`.
#[lean_obj::lean_export("Lake.foldlUtf8", erased = [0], boxed, red_arg(x1, x2, x3), red_arg_boxed)]
pub fn foldl_utf8(c: char, f: lean_obj::Obj, init: lean_obj::Obj) -> lean_obj::Obj {
    use lean_obj::Value;
    let g = utf8_pure_k_pap(f).into_obj();
    foldl_utf8_m(
        slean_init::lean_globals::init::control::id::INST_MONAD
            .get()
            .clone(),
        c,
        g,
        init,
    )
}

/// `Lake.foldlUtf8._redArg._lam_0`: `fun s b => pure (f s b)` (`Id`).
#[lean_obj::lean_export("Lake.foldlUtf8._redArg._lam_0", boxed)]
pub fn foldl_utf8_lam_0(f: lean_obj::Obj, s: lean_obj::Obj, b: u8) -> lean_obj::Obj {
    step(&f, s, b)
}
