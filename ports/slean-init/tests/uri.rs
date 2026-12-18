//! System.Uri's ports (slean-init's system lane) on Lean strings, through the runtime.

use lean_obj::LString;
use lean_types::OptionApi as _;
use lean_types::init::system::file_path::FilePathApi as _;
use slean_init::system::init::system::uri::{decode_uri, file_uri_to_path_q, unescape_uri};

/// spec 036 FR2: the URI ports (their strings borrowed, as Lean's compiled code passes them)
/// decode escapes and turn `file://` URIs into paths.
#[test]
fn uri_ports_decode_and_turn_file_uris_into_paths() {
    let s = LString::new("file://host/a%20b/%C3%A9.lean");
    assert_eq!(decode_uri(&s).as_str(), "file://host/a b/\u{e9}.lean");
    assert_eq!(unescape_uri(&s).as_str(), "file://host/a b/\u{e9}.lean");
    let p = file_uri_to_path_q(&s);
    let p = p.get().map(|p| p.to_string().as_str().to_string());
    assert_eq!(p.as_deref(), Some("/a b/\u{e9}.lean"));
    let none = file_uri_to_path_q(&LString::new("http://x/y"));
    assert!(none.get().is_none());
}
