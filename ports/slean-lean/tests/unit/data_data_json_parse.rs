//! Unit tests of `slean_lean::data::data::json_parse`, moved from `src/data/data/json_parse.rs` (the crate's library has no unit-test
//! target: spec 004 FR34).

#![allow(unused_imports)]

use lean_obj::{LArray, LString, Nat};
use lean_obj::{Obj, Value};
use lean_types::init::core::{Sigma, SigmaApi};
use lean_types::init::data::string::defs::{StringPos, StringPosApi};
use lean_types::init::prelude::{Except, ExceptApi};
use lean_types::init::prelude::{PUnit, PUnitApi, PosRaw, PosRawApi};
use lean_types::lean::data::json::basic::{Json, JsonApi, JsonNumber, JsonNumberApi};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::lean_std::data::tree_map::raw::basic::Raw;
use lean_types::lean_std::internal::parsec::basic::{
    Error as PError, ErrorApi, ParseResult, ParseResultApi,
};
use lean_types::{Boxed, BoxedApi, Prod, ProdApi};
use slean_lean::data::data::json::{from_int, shiftl, shiftr};
use slean_lean::data::data::json_parse::*;
use slean_rt::containers::TreeMapExt;

mod str_tests {
    use super::{E, P, Reader};

    /// spec 031 FR85 step 2.1: a [`Reader`]'s steps are the parser's: strings borrowed without
    /// escapes and decoded with them, booleans, any value, whitespace between, and a failed step
    /// (a control character in a string, another byte than the one expected).
    #[test]
    fn a_reader_reads_as_the_parser() {
        let mut r = Reader::new(" { \"a\" : \"x\\ny\", \"b\": [1, true] , \"c\":false } ");
        assert_eq!(r.eat(b'{'), Some(()));
        assert!(matches!(r.string(), Some(std::borrow::Cow::Borrowed("a"))));
        assert_eq!(r.eat(b':'), Some(()));
        assert_eq!(r.string().as_deref(), Some("x\ny"));
        assert_eq!(r.eat(b','), Some(()));
        assert_eq!(r.string().as_deref(), Some("b"));
        assert_eq!(r.eat(b':'), Some(()));
        assert!(r.value().is_some());
        assert_eq!(r.peek(), Some(b','));
        assert_eq!(r.eat(b','), Some(()));
        assert_eq!(r.string().as_deref(), Some("c"));
        assert_eq!(r.eat(b':'), Some(()));
        assert_eq!(r.boolean(), Some(false));
        assert_eq!(r.eat(b']'), None);
        assert_eq!(r.eat(b'}'), Some(()));
        assert!(r.at_end());
        assert_eq!(Reader::new("\"a\u{1}\"").string(), None);
        assert!(Reader::new("nul").value().is_none());
    }

    fn str_of(s: &str) -> (Result<String, String>, usize) {
        let mut p = P { s, pos: 0 };
        let r = p.str().map_err(|e| match e {
            E::Eof => "eof".to_string(),
            E::Other(m) => m,
        });
        (r, p.pos)
    }

    /// spec 031 FR85 step 2.1: `Json.Parser.str` takes runs of plain characters at once and
    /// reads exactly as one character at a time: escapes, non-ASCII characters, the closing
    /// quote's position, and its errors (a control character, the end of the input).
    #[test]
    fn json_strings_parse_as_leans() {
        assert_eq!(str_of("abc\" rest"), (Ok("abc".into()), 4));
        assert_eq!(str_of("\""), (Ok(String::new()), 1));
        assert_eq!(
            str_of(r#"a\"b\\c\/d\n\t\r\b\f\u0041\u00e9""#),
            (Ok("a\"b\\c/d\n\t\r\u{8}\u{c}A\u{e9}".into()), 33)
        );
        assert_eq!(str_of("é😀x\"").0, Ok("é😀x".into()));
        assert_eq!(str_of("😀\"").1, "😀\"".len());
        assert_eq!(str_of(r#"\ud83d\ude00""#).0, Ok("😀".into()));
        assert_eq!(str_of(r#"\ud83dx""#).0, Ok("\u{fffd}x".into()));
        assert_eq!(str_of("abc").0, Err("eof".into()));
        assert_eq!(
            str_of("a\u{1}b\"").0,
            Err("unexpected character in string".into())
        );
        assert_eq!(
            str_of("a\nb\"").0,
            Err("unexpected character in string".into())
        );
        assert_eq!(str_of(r#"\q""#).0, Err("illegal \\u escape".into()));
    }
}
