//! System.Uri's ports (slean-init's system lane) on Lean strings, through the runtime.

use lean_obj::LString;
use lean_types::OptionApi as _;
use lean_types::init::system::file_path::FilePathApi as _;
use slean_init::system::init::system::uri::{
    decode_uri, decode_uri_borrowed, file_uri_to_path_q_borrowed, unescape_uri_borrowed,
};

// Init is not linked: `String.fromUTF8!`'s panic path names this symbol (not reached here).
#[unsafe(no_mangle)]
pub extern "C" fn l_panic() -> *mut slean_rt::lean::lean_object {
    unreachable!("no invalid UTF-8 here")
}

/// spec 036 FR2: the borrowed forms Lean 4.35 and earlier call give what the owned ports give.
#[test]
fn borrowed_uri_ports_match_the_owned_ones() {
    let s = LString::new("file://host/a%20b/%C3%A9.lean");
    assert_eq!(
        decode_uri_borrowed(&s).as_str(),
        decode_uri(s.clone()).as_str()
    );
    assert_eq!(
        unescape_uri_borrowed(&s).as_str(),
        "file://host/a b/\u{e9}.lean"
    );
    let p = file_uri_to_path_q_borrowed(&s);
    let p = p.get().map(|p| p.to_string().as_str().to_string());
    assert_eq!(p.as_deref(), Some("/a b/\u{e9}.lean"));
    let none = file_uri_to_path_q_borrowed(&LString::new("http://x/y"));
    assert!(none.get().is_none());
}
