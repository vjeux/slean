//! spec 002 FR29 (DEC-14, zero C): the frontend lane's ports of Init.Prelude, Init.Meta.Defs,
//! Init.Data.ToString.Name, Init.Data.Repr, Init.Data.String.Extra and Init.Data.ByteArray.Extra
//! compute what stock Lean v4.36.0 computes. Every expected value below is the output of the same
//! call compiled by Lean v4.36.0 (`lean --run`): numeral, scientific, string and character literal
//! decoding, `Name.toString`'s `«»` escapes (tokens, macro scopes, inaccessible and pseudo-syntax
//! names), name surgery, macro scopes, quoting, line endings and de-indentation. On slean-rt alone.

use lean_obj::{LArray, LByteArray, LString, Nat, Value};
use lean_types::init::prelude::{
    MacroScopesViewApi, Name, NameApi, SourceInfo, SourceInfoApi, Syntax, TSyntaxApi,
};
use lean_types::prelude::*;
use lean_types::{BoxedApi, ListApi, ProdApi};
use slean_init::core_data::init::data::byte_array::extra::byte_array_to_uint64_le_bang;
use slean_init::core_data::init::data::repr::{
    char_quote, nat_repr_fast, nat_to_superscript_string, string_quote,
};
use slean_init::core_data::init::data::string::extra::{
    string_crlf_to_lf, string_remove_leading_spaces,
};
use slean_init::core_data::init::data::to_string::name::{
    escape_part, name_to_string, to_string_with_token_fn,
};
use slean_init::core_data::init::meta::defs as d;
use slean_init::core_data::init::prelude as p;
use slean_init::core_data::init::syntax::{syntax_set_arg, syntax_set_args};

// Init is not linked: the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
pub extern "C" fn lean_io_eprintln(
    _s: *mut slean_rt::lean::lean_object,
) -> *mut slean_rt::lean::lean_object {
    slean_rt::lean::lean_box(0)
}

fn s(x: &str) -> LString {
    LString::new(x)
}

/// The name of the string components `cs`.
fn name(cs: &[&str]) -> Name {
    cs.iter().fold(Name::anonymous(), |n, c| Name::str(n, s(c)))
}

fn num(n: Name, i: usize) -> Name {
    Name::num(n, Nat::small(i))
}

fn show(n: &Name) -> String {
    name_to_string(n.clone(), true).as_str().to_string()
}

fn opt_nat(o: lean_types::Option<Nat>) -> String {
    o.get().map_or("none".into(), |n| format!("some {n}"))
}

#[test]
fn nat_literals_decode_as_lean_does() {
    for (lit, want) in [
        ("0", "some 0"),
        ("00", "some 0"),
        ("0x1F", "some 31"),
        ("0X_a_b", "some 171"),
        ("0b101", "some 5"),
        ("0B1_0", "some 2"),
        ("0o17", "some 15"),
        ("0O8", "none"),
        ("123", "some 123"),
        ("1_000", "some 1000"),
        ("", "none"),
        ("a", "none"),
        ("0a", "none"),
        ("0x", "some 0"),
        ("12a", "none"),
    ] {
        assert_eq!(opt_nat(d::decode_nat_lit_val_q(&s(lit))), want, "{lit:?}");
    }
}

#[test]
fn scientific_literals_decode_as_lean_does() {
    for (lit, want) in [
        ("1.5", "some (15, true, 1)"),
        ("1e3", "some (1, false, 3)"),
        ("1.5e3", "some (15, false, 2)"),
        ("12.34e-1", "some (1234, true, 3)"),
        ("1_0.0_5E+2", "some (1005, false, 0)"),
        ("1e", "none"),
        ("1.", "some (1, true, 0)"),
        ("1.e2", "some (1, false, 2)"),
        ("0.001", "some (1, true, 3)"),
        ("1e-2", "some (1, true, 2)"),
        ("5", "none"),
        ("1.5e1", "some (15, false, 0)"),
        ("1.25e1", "some (125, true, 1)"),
        ("1e+0", "some (1, false, 0)"),
        ("1.2.3", "none"),
        ("1.5x", "none"),
    ] {
        let got = d::decode_scientific_lit_val_q(&s(lit));
        let got = got.get().map_or("none".into(), |r| {
            format!(
                "some ({}, {}, {})",
                r.fst(),
                r.snd().fst().get(),
                r.snd().snd()
            )
        });
        assert_eq!(got, want, "{lit:?}");
    }
}

#[test]
fn string_literals_decode_as_lean_does() {
    for (lit, want) in [
        ("\"abc\"", Some("abc")),
        ("\"a\\nb\\tc\\\\d\\\"e\\'f\"", Some("a\nb\tc\\d\"e'f")),
        ("\"\\x41\\u00e9\"", Some("Aé")),
        ("\"a\\\n   b\"", Some("ab")),
        ("r\"raw\\n\"", Some("raw\\n")),
        ("r#\"x\"y\"#", Some("x\"y")),
        ("\"bad\\q\"", None),
        ("\"unterminated", None),
        ("\"\"", Some("")),
    ] {
        let got = d::decode_str_lit(s(lit));
        assert_eq!(got.get().map(|v| v.as_str()), want, "{lit:?}");
    }
}

#[test]
fn literal_nodes_and_char_literals() {
    let info = SourceInfo::none();
    let lit = d::syntax_mk_lit(p::char_lit_kind(), s("'\\n'"), info.clone());
    let c = d::syntax_is_char_lit_q(lit.raw());
    assert_eq!(c.get().map(|b| b.get()), Some('\n' as u32));
    let n = d::syntax_mk_nat_lit(Nat::small(42), info.clone());
    assert_eq!(opt_nat(d::syntax_is_nat_lit_q(n.raw())), "some 42");
    assert_eq!(d::tsyntax_get_nat(&n).to_string(), "42");
    let h = d::syntax_mk_lit(p::hexnum_kind(), s("dead_BEEF"), info.clone());
    assert_eq!(d::tsyntax_get_hex_num_val(&h).to_string(), "3735928559");
    assert_eq!(d::tsyntax_get_hex_num_size(&h).to_string(), "8");
    let st = d::syntax_mk_lit(p::str_lit_kind(), s("\"a\\tb\""), info);
    assert_eq!(d::tsyntax_get_string(&st).as_str(), "a\tb");
    assert!(d::syntax_is_none(&p::mk_null_node(LArray::new())));
    assert!(!d::syntax_is_none(n.raw()));
}

#[test]
fn names_print_with_leans_escapes() {
    for (n, want, unescaped) in [
        (name(&["a", "b"]), "a.b", "a.b"),
        (name(&["a", "b c"]), "a.«b c»", "a.b c"),
        (name(&[""]), "«»", ""),
        (name(&["x", "1"]), "x.«1»", "x.1"),
        (num(name(&["a"]), 3), "a.3", "a.3"),
        (num(Name::anonymous(), 7), "7", "7"),
        (name(&["_"]), "_", "_"),
        (name(&["#x", "y"]), "#x.y", "#x.y"),
        (num(name(&["?m"]), 1), "?m.1", "?m.1"),
        (name(&["a", "b»c"]), "a.b»c", "a.b»c"),
        (
            num(name(&["a", "b", "_hyg"]), 3),
            "a.b._hyg.3",
            "a.b._hyg.3",
        ),
        (name(&["x✝"]), "x✝", "x✝"),
        (name(&["a.b"]), "«a.b»", "a.b"),
        (name(&["α"]), "α", "α"),
        (name(&["a₁"]), "a₁", "a₁"),
        (name(&["1a"]), "«1a»", "1a"),
        (name(&["fun"]), "fun", "fun"),
        (Name::anonymous(), "[anonymous]", "[anonymous]"),
    ] {
        assert_eq!(show(&n), want);
        assert_eq!(name_to_string(n, false).as_str(), unescaped);
    }
    for (part, want) in [
        ("b", Some("b")),
        ("b c", Some("«b c»")),
        ("", Some("«»")),
        ("b»c", None),
        ("x✝", Some("«x✝»")),
    ] {
        let got = escape_part(s(part), false);
        assert_eq!(got.get().map(|v| v.as_str()), want, "{part:?}");
    }
    // A component that would print as a token is escaped (`toStringWithToken`).
    let ab = to_string_with_token_fn(&name(&["a", "b"]), true, &mut |t| t.as_str() == "a.b");
    assert_eq!(ab.as_str(), "a.«b»");
    let a = to_string_with_token_fn(&name(&["a"]), true, &mut |t| t.as_str() == "a");
    assert_eq!(a.as_str(), "«a»");
}

#[test]
fn name_surgery_matches_lean() {
    let abc = name(&["a", "b", "c"]);
    let a1 = num(name(&["a"]), 1);
    let rows = [
        (abc.clone(), "a", "a.b.C", "a.b.c_x", "a.b.c_2", "a.b.pre_c"),
        (name(&["x"]), "x", "X", "x_x", "x_2", "pre_x"),
        (a1, "a", "a.1", "a.1._x", "a.1._2", "a.pre_.1"),
        (
            Name::anonymous(),
            "[anonymous]",
            "[anonymous]",
            "_x",
            "_2",
            "pre_",
        ),
    ];
    for (n, root, cap, after, idx, before) in rows {
        assert_eq!(show(&d::name_get_root(&n)), root);
        assert_eq!(show(&d::name_capitalize(n.clone())), cap);
        assert_eq!(show(&d::name_append_after(n.clone(), s("_x"))), after);
        assert_eq!(
            show(&d::name_append_index_after(n.clone(), Nat::small(2))),
            idx
        );
        assert_eq!(show(&d::name_append_before(n, s("pre_"))), before);
    }
    let ab = name(&["a", "b"]);
    assert_eq!(
        show(&d::name_replace_prefix(abc.clone(), &ab, &name(&["x"]))),
        "x.c"
    );
    assert_eq!(
        show(&d::name_replace_prefix(
            abc.clone(),
            &name(&["q"]),
            &name(&["x"])
        )),
        "a.b.c"
    );
    let erased = d::name_erase_suffix_q(abc.clone(), &name(&["b", "c"]));
    assert_eq!(erased.get().map(show).as_deref(), Some("a"));
    assert!(
        d::name_erase_suffix_q(abc, &name(&["c", "d"]))
            .get()
            .is_none()
    );
    assert!(d::name_is_inaccessible_user_name(Name::str(
        name(&["a"]),
        s("b✝")
    )));
    assert!(d::name_is_inaccessible_user_name(name(&["_inaccessible"])));
    assert!(!d::name_is_inaccessible_user_name(name(&["a"])));
}

#[test]
fn macro_scopes_match_lean() {
    let ctx = name(&["Foo", "Bar"]);
    let ms = p::add_macro_scope(ctx.clone(), name(&["x", "y"]), Nat::small(4));
    assert_eq!(show(&ms), "x.y._@.Foo.Bar._hyg.4");
    let ms2 = p::add_macro_scope(ctx, ms.clone(), Nat::small(5));
    assert_eq!(show(&ms2), "x.y._@.Foo.Bar._hyg.4.5");
    assert_eq!(show(&p::name_erase_macro_scopes(&ms)), "x.y");
    assert_eq!(show(&p::name_simp_macro_scopes(ms2.clone())), "x.y.4.5");
    let view = p::extract_macro_scopes(ms2);
    let scopes: Vec<String> = view.scopes().iter().map(|n| n.to_string()).collect();
    assert_eq!(scopes, ["4", "5"]);
    assert_eq!(show(view.ctx()), "Foo.Bar");
    assert_eq!(show(view.imported()), "[anonymous]");
    assert_eq!(show(view.name()), "x.y");
    assert_eq!(
        show(&p::name_append_core(&name(&["a", "b"]), name(&["c", "d"]))),
        "a.b.c.d"
    );
    assert_eq!(
        show(&d::name_append_after(ms, s("!"))),
        "x.y!._@.Foo.Bar._hyg.4"
    );
}

#[test]
fn quoting_matches_lean() {
    for (x, want) in [
        ("abc", "\"abc\""),
        ("a\nb", "\"a\\nb\""),
        ("\t'\"\\", "\"\\t'\\\"\\\\\""),
        ("\x01\x7f", "\"\\x01\\x7f\""),
        ("é∀", "\"é∀\""),
        ("", "\"\""),
    ] {
        assert_eq!(string_quote(s(x)).as_str(), want, "{x:?}");
    }
    for (c, want) in [
        ('a', "'a'"),
        ('\'', "'\\''"),
        ('"', "'\\\"'"),
        ('\n', "'\\n'"),
        ('\0', "'\\x00'"),
        ('∀', "'∀'"),
    ] {
        assert_eq!(char_quote(c).as_str(), want, "{c:?}");
    }
    let big = Nat::from_u64(1_234_567_890_123)
        .mul(&Nat::from_u64(1_000_000_000_000))
        .add(&Nat::from_u64(456_789_012_345));
    for (n, sup, dec) in [
        (Nat::small(0), "⁰", "0"),
        (Nat::small(7), "⁷", "7"),
        (
            big,
            "¹²³⁴⁵⁶⁷⁸⁹⁰¹²³⁴⁵⁶⁷⁸⁹⁰¹²³⁴⁵",
            "1234567890123456789012345",
        ),
    ] {
        assert_eq!(nat_to_superscript_string(n.clone()).as_str(), sup);
        assert_eq!(nat_repr_fast(n).as_str(), dec);
    }
}

#[test]
fn line_endings_and_deindentation_match_lean() {
    for (x, want) in [
        ("a\r\nb\r\n", "a\nb\n"),
        ("a\r\r\nb", "a\r\nb"),
        ("no", "no"),
        ("\r\n", "\n"),
        ("x\r", "x\r"),
    ] {
        assert_eq!(string_crlf_to_lf(&s(x)).as_str(), want, "{x:?}");
    }
    for (x, want) in [
        ("one line", "one line"),
        ("first\n  a\n    b\n  c", "first\na\n  b\nc"),
        // Lean's quirk: after a blank line, the next line's indentation is not counted.
        ("first\n\n    x\n  y", "first\n\n  x\ny"),
        ("first\n  \n  a\n    b", "first\n\na\nb"),
        ("f\n\ta\n\t\tb", "f\na\n\tb"),
        ("f\n   a\n   ", "f\na\n"),
        ("f\n   \nb", "f\n\nb"),
    ] {
        assert_eq!(string_remove_leading_spaces(s(x)).as_str(), want, "{x:?}");
    }
}

#[test]
fn little_endian_words_and_node_updates() {
    let bytes = LByteArray::from_slice(&[1, 2, 3, 4, 5, 6, 7, 8]);
    let bs = lean_types::ByteArray::from_obj(bytes.into_obj());
    assert_eq!(byte_array_to_uint64_le_bang(&bs), 578437695752307201);

    let a = p::mk_atom(s("a"));
    let b = p::mk_atom(s("b"));
    let node = p::mk_null_node(LArray::from_vec(vec![a.clone(), b.clone()]));
    let swapped = syntax_set_arg(node.clone(), &Nat::small(1), a.clone());
    assert!(d::syntax_struct_eq(
        &syntax_set_arg(swapped.clone(), &Nat::small(1), b.clone()),
        &node
    ));
    assert!(!d::syntax_struct_eq(&swapped, &node));
    // Out of bounds: unchanged.
    assert!(d::syntax_struct_eq(
        &syntax_set_arg(node.clone(), &Nat::small(5), a.clone()),
        &node
    ));
    let one = syntax_set_args(node.clone(), LArray::from_vec(vec![b.clone()]));
    assert_eq!(p::syntax_get_num_args(&one).to_string(), "1");
    let sep = d::syntax_mk_sep(
        &LArray::from_vec(vec![a.clone(), b.clone()]),
        p::mk_atom(s(",")),
    );
    assert_eq!(p::syntax_get_num_args(&sep).to_string(), "3");
    assert_eq!(d::syntax_get_sep_args(&sep).len(), 2);
    let group: Syntax = d::mk_group_node(LArray::new());
    assert!(p::syntax_is_of_kind(group, &p::group_kind()));
}
