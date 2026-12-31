//! System.Uri's ports (slean-init's system lane) on Lean strings, through the runtime.

use lean_obj::LString;
use lean_types::OptionApi as _;
use lean_types::init::system::file_path::FilePathApi as _;
use slean_init::system::init::system::uri::{decode_uri, file_uri_to_path_q, unescape_uri};

/// `%XY` stands for a byte, the bytes for UTF-8 text; a `file:` URI's path is what follows its host. The
/// values are worked out by hand from `Init/System/Uri.lean`.
#[test]
fn uris_are_decoded_and_give_their_paths() {
    let s = || LString::new("file://host/a%20b/%C3%A9.lean");
    assert_eq!(decode_uri(s()).as_str(), "file://host/a b/\u{e9}.lean");
    assert_eq!(unescape_uri(s()).as_str(), "file://host/a b/\u{e9}.lean");
    let p = file_uri_to_path_q(s());
    let p = p.get().map(|p| p.to_string().as_str().to_string());
    let path = match cfg!(windows) {
        true => "\\a b\\\u{e9}.lean",
        false => "/a b/\u{e9}.lean",
    };
    assert_eq!(p.as_deref(), Some(path));
    let none = file_uri_to_path_q(LString::new("http://x/y"));
    assert!(none.get().is_none());
}
