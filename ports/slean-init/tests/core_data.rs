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

// ----- Batch 2: identifiers, name literals, strings, formats, instances -----

use lean_obj::closure::Closure;
use lean_types::init::data::format::basic::{FlattenBehavior, Format, FormatApi};
use lean_types::init::data::repr::ReprApi;
use lean_types::init::prelude::{
    BEq, BEqApi, HashableApi, PosRawApi, PreresolvedView, SubstringRawApi, SyntaxView,
};
use lean_types::{Boxed, List, Prod};
use slean_init::core_data::init::data::format::basic as fmt;
use slean_init::core_data::init::data::format::instances::string_to_format;
use slean_init::core_data::init::data::list::basic::list_is_suffix_of_q;
use slean_init::core_data::init::data::repr::repr_add_app_paren;
use slean_init::core_data::init::data::string::basic::{string_first_diff_pos, string_from_utf8_q};

fn render(f: Format) -> String {
    fmt::pretty(f, &fmt::def_width(), Nat::small(0), Nat::small(0))
        .as_str()
        .to_string()
}

#[test]
fn name_literals_split_and_decode_as_lean_does() {
    for (lit, name_str, parts) in [
        ("a.b", "a.b", vec!["a", "b"]),
        ("«a.b».c", "«a.b».c", vec!["«a.b»", "c"]),
        ("x.1.y", "x.1.y", vec!["x", "1", "y"]),
        ("«»", "«»", vec!["«»"]),
        ("a..b", "[anonymous]", vec![]),
        ("a.", "[anonymous]", vec![]),
        (".a", "[anonymous]", vec![]),
        ("1x", "[anonymous]", vec![]),
        ("α.β₁", "α.β₁", vec!["α", "β₁"]),
        ("«a»b", "[anonymous]", vec![]),
        ("a.«b", "[anonymous]", vec![]),
        (
            "foo.«bar baz».12",
            "foo.«bar baz».12",
            vec!["foo", "«bar baz»", "12"],
        ),
        ("_x.y?", "_x.y?", vec!["_x", "y?"]),
        ("a!.b'", "a!.b'", vec!["a!", "b'"]),
    ] {
        assert_eq!(show(&d::string_to_name(s(lit))), name_str, "{lit:?}");
        let split = d::syntax_split_name_lit(p::string_to_raw_substring(s(lit)));
        let got: Vec<String> = split
            .iter()
            .map(|ss| {
                let (b, e) = (
                    ss.start_pos().byte_idx().to_small().unwrap(),
                    ss.stop_pos().byte_idx().to_small().unwrap(),
                );
                ss.str().as_str()[b..e].to_string()
            })
            .collect();
        assert_eq!(got, parts, "{lit:?}");
    }
    for (lit, want) in [
        ("`a.b", Some("a.b")),
        ("`«x y».z", Some("«x y».z")),
        ("a.b", None),
        ("`", None),
        ("`1", Some("1")),
        ("`a.", None),
    ] {
        let got = d::syntax_decode_name_lit(s(lit));
        assert_eq!(got.get().map(show).as_deref(), want, "{lit:?}");
    }
}

#[test]
fn identifiers_tokens_and_quoted_names_match_lean() {
    assert!(d::syntax_is_token(s("fun"), p::mk_atom(s(" fun "))));
    assert!(!d::syntax_is_token(s("fu"), p::mk_atom(s("fun"))));
    let id = d::mk_ident(name(&["a", "b c"]));
    assert!(
        d::syntax_is_id_or_atom_q(id.raw().clone())
            .get()
            .map(|v| v.as_str())
            == Some("a.«b c»")
    );
    assert!(!d::syntax_is_token(
        s("fun"),
        d::mk_ident(name(&["fun"])).raw().clone()
    ));
    let c = d::mk_c_ident(name(&["Nat", "add"]));
    match c.raw().view() {
        SyntaxView::Ident {
            val, preresolved, ..
        } => {
            assert_eq!(show(val), "Nat.add._@._internal._hyg.0");
            let pre: Vec<String> = preresolved
                .iter()
                .map(|p| match p.view() {
                    PreresolvedView::Decl { n, fields } => {
                        format!("{} {}", show(n), fields.len())
                    }
                    _ => "namespace".into(),
                })
                .collect();
            assert_eq!(pre, ["Nat.add 0"]);
        }
        _ => panic!("an identifier"),
    }
    // `quoteNameMk `a.b`: `Name.mkStr (Name.mkStr Name.anonymous "a") "b"`.
    let q = d::quote_name_mk(name(&["a", "b"]));
    let app = name(&["Lean", "Parser", "Term", "app"]);
    assert!(p::syntax_is_of_kind(q.raw().clone(), &app));
    let f = p::syntax_get_arg(q.raw(), &Nat::small(0));
    assert_eq!(
        show(&p::syntax_get_id(&f)),
        "Lean.Name.mkStr._@._internal._hyg.0"
    );
    let args = p::syntax_get_arg(q.raw(), &Nat::small(1));
    assert_eq!(p::syntax_get_num_args(&args).to_string(), "2");
    let inner = p::syntax_get_arg(&args, &Nat::small(0));
    assert!(p::syntax_is_of_kind(inner.clone(), &app));
    let anon = p::syntax_get_arg(&p::syntax_get_arg(&inner, &Nat::small(1)), &Nat::small(0));
    assert_eq!(
        show(&p::syntax_get_id(&anon)),
        "Lean.Name.anonymous._@._internal._hyg.0"
    );
    let b = p::syntax_get_arg(&args, &Nat::small(1));
    assert_eq!(
        d::syntax_is_str_lit_q(&b).get().map(|v| v.as_str()),
        Some("b")
    );
    let q2 = d::quote_name_mk(num(name(&["x"]), 3));
    let n3 = p::syntax_get_arg(&p::syntax_get_arg(q2.raw(), &Nat::small(1)), &Nat::small(1));
    assert_eq!(opt_nat(d::syntax_is_nat_lit_q(&n3)), "some 3");
}

#[test]
fn strings_lists_hashes_and_instances_match_lean() {
    let pos = |a: &str, b: &str| string_first_diff_pos(&s(a), &s(b)).byte_idx().to_string();
    assert_eq!(pos("abcd", "abxd"), "2");
    assert_eq!(pos("ab", "abc"), "2");
    assert_eq!(pos("é", "e"), "0");
    let bytes = |b: &[u8]| lean_types::ByteArray::from_obj(LByteArray::from_slice(b).into_obj());
    let ok = string_from_utf8_q(bytes(&[0x61, 0xc3, 0xa9]));
    assert_eq!(ok.get().map(|v| v.as_str()), Some("aé"));
    assert!(string_from_utf8_q(bytes(&[0xff])).get().is_none());

    let nat_beq = BEq::<lean_obj::Obj>::mk(
        Closure::from_fn(2, |a| {
            let eq =
                Nat::from_obj(a[0].clone()).to_string() == Nat::from_obj(a[1].clone()).to_string();
            Boxed::new(eq).into_obj()
        })
        .into_obj(),
    );
    let list = |xs: &[usize]| {
        List::from_vec(
            xs.iter()
                .map(|&x| Nat::small(x).into_obj())
                .collect::<Vec<_>>(),
        )
    };
    let suffix = |a: &[usize], b: &[usize]| -> Option<Vec<String>> {
        list_is_suffix_of_q(nat_beq.clone(), list(a), list(b))
            .get()
            .map(|l| {
                l.iter()
                    .map(|x| Nat::from_obj(x.clone()).to_string())
                    .collect()
            })
    };
    assert_eq!(
        suffix(&[1, 2, 3], &[0, 1, 2, 3]),
        Some(vec!["0".to_string()])
    );
    assert_eq!(suffix(&[2, 3], &[3]), None);
    assert_eq!(suffix(&[], &[1]), Some(vec!["1".to_string()]));

    assert_eq!(render(string_to_format(s("a\nb\n"))), "a\nb\n");
    assert_eq!(
        render(repr_add_app_paren(
            Format::text(s("f x")),
            &Nat::small(1024)
        )),
        "(f x)"
    );
    assert_eq!(
        render(repr_add_app_paren(
            Format::text(s("f x")),
            &Nat::small(1023)
        )),
        "f x"
    );
}

/// The generator of random formats both sides run: Lean's `gen` (64-bit LCG, the same choices).
fn lcg(s: u64) -> u64 {
    s.wrapping_mul(6364136223846793005)
        .wrapping_add(1442695040888963407)
}

fn pick(s: u64, n: u64) -> u64 {
    (s >> 33) % n
}

fn gen_format(depth: u32, s: u64) -> (Format, u64) {
    let s = lcg(s);
    let k = pick(s, 12);
    if depth == 0 || k < 3 {
        let s2 = lcg(s);
        let f = match pick(s2, 8) {
            0 => Format::text(lean_obj::LString::new("ab")),
            1 => Format::text(lean_obj::LString::new("hello world")),
            2 => Format::line(),
            3 => Format::text(lean_obj::LString::new("x\ny")),
            4 => Format::align(false),
            5 => Format::align(true),
            6 => Format::text(lean_obj::LString::new("é∀")),
            _ => Format::nil(),
        };
        return (f, s2);
    }
    let (a, s) = gen_format(depth - 1, s);
    match k {
        3..=5 => {
            let (b, s) = gen_format(depth - 1, s);
            (Format::append(a, b), s)
        }
        6 => (Format::nest(lean_obj::Int::from_i64(2), a), s),
        7 => (Format::group(a, FlattenBehavior::AllOrNone), s),
        8 => (fmt::fill(a), s),
        9 => (Format::nest(lean_obj::Int::from_i64(-3), a), s),
        10 => (Format::tag(Nat::small(7), a), s),
        _ => (fmt::bracket(s_("("), a, s_(")")), s),
    }
}

fn s_(x: &str) -> lean_obj::LString {
    lean_obj::LString::new(x)
}

fn pretty_str(f: &Format, w: usize, indent: usize, column: usize) -> String {
    fmt::pretty(
        f.clone(),
        &Nat::small(w),
        Nat::small(indent),
        Nat::small(column),
    )
    .as_str()
    .to_string()
}

/// spec 002 FR29: `Format.pretty` renders as Lean v4.36.0 does: the digest of 4,300 renderings
/// of random formats (text with and without newlines, lines, forced and unforced aligns, nests
/// of both signs, groups, fill groups, tags, brackets; widths 0 to 120; varied indentation and
/// starting columns) equals the digest Lean computes over the same renderings (`mixHash` over
/// `String.hash`), and a few renderings are spelled out.
#[test]
fn format_pretty_matches_lean() {
    let mut h: u64 = 7;
    let mut seen = Vec::new();
    for seed in 0..400usize {
        let (f, _) = gen_format(7, seed as u64);
        for w in [0, 3, 8, 15, 30, 60, 120] {
            let out = pretty_str(&f, w, seed % 3, seed % 5);
            h = slean_base::hash::mix_hash(h, slean_base::hash::string_hash(out.as_bytes()));
            if seed % 97 == 5 && (w == 8 || w == 30) {
                seen.push(out);
            }
        }
    }
    assert_eq!(
        seen,
        [
            "(( ))x\n  y",
            "(( ))x\n  y",
            "",
            "",
            "\n   \né∀ab\n   \n((x\n     y))",
            " \né∀ab\n   \n((x\n     y))",
            " (x\ny)  ab\n   ",
            " (x\ny)  ab\n   ",
            "\n",
            "\n",
        ]
    );
    assert_eq!(h, 3460711816663916288);
    let mut h2: u64 = 11;
    for seed in 0..300usize {
        let (f, _) = gen_format(11, (seed * 7919 + 13) as u64);
        for w in [0, 10, 25, 50, 100] {
            let out = pretty_str(&f, w, seed % 4, seed % 7);
            h2 = slean_base::hash::mix_hash(h2, slean_base::hash::string_hash(out.as_bytes()));
        }
    }
    assert_eq!(h2, 1180673720208962504);
}

// ----- Std.Format.prettyM -----

/// A `StateM` over `(out, col)` as closures (`m α := σ → α × σ`), with the `MonadPrettyFormat`
/// instance the expected values were computed with: tags show as `<t|` and `>` in the output and
/// take no columns.
mod pm {
    use lean_obj::closure::Closure;
    use lean_obj::{LString, Nat, Obj, Value};

    fn pair(a: Obj, b: Obj) -> Obj {
        Obj::new_ctor(0, [a, b], 0).finish()
    }

    fn field(o: &Obj, i: usize) -> Obj {
        o.ctor().expect("a constructor").field(i).clone()
    }

    pub fn state(out: &str, col: usize) -> Obj {
        pair(LString::new(out).into_obj(), Nat::small(col).into_obj())
    }

    pub fn out(st: &Obj) -> String {
        LString::cast_ref(&field(st, 0)).as_str().to_string()
    }

    fn col(st: &Obj) -> usize {
        Nat::cast_ref(&field(st, 1))
            .to_small()
            .expect("a small column")
    }

    /// An action that maps the state with `f` and returns `()`.
    fn modify(f: impl Fn(&Obj) -> Obj + Send + Sync + 'static) -> Obj {
        Closure::from_fn(1, move |a| pair(Obj::boxed(0), f(&a[0]))).into_obj()
    }

    fn append(st: &Obj, s: &str, col: usize) -> Obj {
        state(&(out(st) + s), col)
    }

    /// The `Monad` and `MonadPrettyFormat` dictionaries.
    pub fn dicts() -> (Obj, Obj) {
        let pure = Closure::from_fn(2, |a| {
            Closure::from_fn_with(vec![a[1].clone()], 1, |c, s| {
                pair(c[0].clone(), s[0].clone())
            })
            .into_obj()
        });
        let bind = Closure::from_fn(4, |a| {
            Closure::from_fn_with(vec![a[2].clone(), a[3].clone()], 1, |c, s| {
                let r = Closure::cast_ref(&c[0]).apply1(s[0].clone());
                let k = Closure::cast_ref(&c[1]).apply1(field(&r, 0));
                Closure::cast_ref(&k).apply1(field(&r, 1))
            })
            .into_obj()
        });
        let applicative = Obj::new_ctor(
            0,
            [
                Obj::boxed(0),
                pure.into_obj(),
                Obj::boxed(0),
                Obj::boxed(0),
                Obj::boxed(0),
            ],
            0,
        )
        .finish();
        let monad = Obj::new_ctor(0, [applicative, bind.into_obj()], 0).finish();
        let push_output = Closure::from_fn(1, |a| {
            let s = LString::cast_ref(&a[0]).as_str().to_string();
            modify(move |st| append(st, &s, col(st) + s.chars().count()))
        });
        let push_newline = Closure::from_fn(1, |a| {
            let n = Nat::cast_ref(&a[0])
                .to_small()
                .expect("a small indentation");
            modify(move |st| append(st, &format!("\n{}", " ".repeat(n)), n))
        });
        let curr_column = Closure::from_fn(1, |a| pair(field(&a[0], 1), a[0].clone()));
        let start_tag = Closure::from_fn(1, |a| {
            let t = Nat::cast_ref(&a[0]).to_string();
            modify(move |st| append(st, &format!("<{t}|"), col(st)))
        });
        let end_tags = Closure::from_fn(1, |a| {
            let n = Nat::cast_ref(&a[0]).to_small().expect("a small count");
            modify(move |st| append(st, &">".repeat(n), col(st)))
        });
        let mpf = Obj::new_ctor(
            0,
            [
                push_output.into_obj(),
                push_newline.into_obj(),
                curr_column.into_obj(),
                start_tag.into_obj(),
                end_tags.into_obj(),
            ],
            0,
        )
        .finish();
        (monad, mpf)
    }
}

fn pretty_m_str(f: &Format, w: usize, indent: usize, column: usize) -> String {
    let (monad, mpf) = pm::dicts();
    let act = fmt::pretty_m(
        f.clone(),
        Nat::small(w),
        Nat::small(indent),
        lean_types::init::prelude::Monad::from_obj(monad),
        lean_types::init::data::format::basic::MonadPrettyFormat::from_obj(mpf),
    );
    let r = Closure::cast_ref(&act).apply1(pm::state("", column));
    pm::out(&r.ctor().expect("a pair").field(1).clone())
}

/// The same rendering through [`fmt::render`], whose state is Rust's own (`Format.pretty`'s and
/// `TaggedText.prettyTagged`'s loop).
fn render_str(f: &Format, w: usize, indent: usize, column: usize) -> String {
    struct Marks(String, Nat);
    impl fmt::Output for Marks {
        fn push_output(&mut self, s: &str) {
            self.0.push_str(s);
            self.1 = self.1.add(&Nat::small(s.chars().count()));
        }
        fn push_newline(&mut self, indent: &Nat) {
            let n = indent.to_small().expect("a small indentation");
            self.0 += &format!("\n{}", " ".repeat(n));
            self.1 = indent.clone();
        }
        fn column(&self) -> Nat {
            self.1.clone()
        }
        fn start_tag(&mut self, tag: &Nat) {
            self.0 += &format!("<{}|", tag.to_string());
        }
        fn end_tags(&mut self, count: usize) {
            self.0 += &">".repeat(count);
        }
    }
    let mut st = Marks(String::new(), Nat::small(column));
    fmt::render(f.clone(), &Nat::small(w), &Nat::small(indent), &mut st);
    st.0
}

/// spec 002 FR29: `Format.prettyM` renders as Lean v4.36.0 does in a monad of the caller's: over
/// a `StateM` whose `MonadPrettyFormat` writes tags out (`<t|`, `>`), the digests of 2,100
/// renderings of random formats of depth 7 (widths 0 to 120, varied indentation and starting
/// columns) and of 1,000 of depth 9 equal the ones Lean computes for the same renderings with the
/// same instance (`mixHash` over `String.hash`), and a few renderings are spelled out: tags open
/// and close around their items, and text, lines, aligns, nests, groups and fill groups break as
/// `Format.pretty` breaks them. Both the renderer over the monad's closures and the one over a state
/// of Rust's own.
#[test]
fn format_pretty_m_matches_lean() {
    for renderer in [pretty_m_str, render_str] {
        matches_lean(renderer);
    }
}

fn matches_lean(renderer: fn(&Format, usize, usize, usize) -> String) {
    let run = move || {
        let mut h: u64 = 7;
        let mut seen = Vec::new();
        for seed in 0..300usize {
            let (f, _) = gen_format(7, seed as u64);
            for w in [0, 3, 8, 15, 30, 60, 120] {
                let out = renderer(&f, w, seed % 3, seed % 5);
                h = slean_base::hash::mix_hash(h, slean_base::hash::string_hash(out.as_bytes()));
                if seed % 97 == 5 && (w == 8 || w == 30) {
                    seen.push(out);
                }
            }
        }
        let mut h2: u64 = 11;
        for seed in 0..200usize {
            let (f, _) = gen_format(9, (seed * 7919 + 13) as u64);
            for w in [0, 10, 25, 50, 100] {
                let out = renderer(&f, w, seed % 4, seed % 7);
                h2 = slean_base::hash::mix_hash(h2, slean_base::hash::string_hash(out.as_bytes()));
            }
        }
        (seen, h, h2)
    };
    // Each effect's continuation runs inside the previous bind here: a deep stack.
    let (seen, h, h2) = std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(run)
        .expect("a thread")
        .join()
        .expect("the renderings");
    assert_eq!(
        seen,
        [
            "<7|>(( ))x\n  y",
            "<7|>(( ))x\n  y",
            "",
            "",
            "\n   \né∀ab<7|\n   >\n((x\n     y))",
            " \né∀ab<7|\n   >\n((x\n     y))",
            " (x\ny)  ab<7|\n   >",
            " (x\ny)  ab<7|\n   >",
        ]
    );
    assert_eq!(h, 12380285855967949586);
    assert_eq!(h2, 5273813145473380526);
}

// ----- Std.HashMap and Std.HashSet -----

use slean_init::core_data::lean_std::data::hash_map::basic as hm;
use slean_init::core_data::lean_std::data::hash_set::basic as hs;

/// `Hashable Nat` as Lean's `instHashableNat` computes it (`UInt64.ofNat n`) for the small numbers used here.
fn nat_hashable() -> lean_types::init::prelude::Hashable<lean_obj::Obj> {
    lean_types::init::prelude::Hashable::mk(
        Closure::from_fn(1, |a| Boxed::new(nat_of(&a[0])).into_obj()).into_obj(),
    )
}

fn nat_beq() -> BEq<lean_obj::Obj> {
    BEq::mk(
        Closure::from_fn(2, |a| {
            let eq =
                Nat::from_obj(a[0].clone()).to_string() == Nat::from_obj(a[1].clone()).to_string();
            Boxed::new(eq).into_obj()
        })
        .into_obj(),
    )
}

fn nat_of(o: &lean_obj::Obj) -> u64 {
    Nat::cast_ref(o).to_u64().expect("a small number")
}

fn mixn(h: u64, n: u64) -> u64 {
    slean_base::hash::mix_hash(h, n)
}

/// spec 002 FR29: `Std.HashMap` and `Std.HashSet` keep Lean's buckets: over 300 random maps and
/// sets (inserts that replace, expansions from varied capacities, `filter`'s per-bucket
/// reversal, `groupByKey`'s `alter`, `ofList`, `insertIfNew`), the entries come out in Lean's
/// orders: the digest of every `toList`, `keys`, `toArray`, `fold`, `get?`, `contains` and size
/// equals the one Lean v4.36.0 computes for the same operations.
#[test]
fn hash_maps_and_sets_iterate_as_leans_do() {
    let beq = nat_beq();
    let hash = nat_hashable();
    let small = |n: u64| Nat::from_u64(n).into_obj();
    let mut h: u64 = 3;
    for seed in 0..300u64 {
        let mut s = seed;
        let mut m = hm::hash_map_empty_with_capacity(&beq, &hash, &Nat::from_u64(seed % 20));
        let n = seed % 70;
        for i in 0..n {
            s = lcg(s);
            let k = (s >> 33) % 97;
            m = hm::hash_map_insert(beq.clone(), hash.clone(), m, small(k), small(i));
        }
        for p in hm::hash_map_to_list(&beq, &hash, m.clone()).iter() {
            h = mixn(mixn(h, nat_of(p.fst())), nat_of(p.snd()));
        }
        let keep = Closure::from_fn(2, |a| {
            Boxed::new((nat_of(&a[0]) + nat_of(&a[1])) % 3 != 0).into_obj()
        });
        let m2 = hm::hash_map_filter(&beq, &hash, keep.into_obj(), m.clone());
        for p in hm::hash_map_to_list(&beq, &hash, m2.clone()).iter() {
            h = mixn(mixn(h, nat_of(p.fst())), nat_of(p.snd()));
        }
        for k in hm::hash_map_keys(&beq, &hash, m2.clone()).iter() {
            h = mixn(h, nat_of(k));
        }
        for p in hm::hash_map_to_array(&beq, &hash, m.clone()).iter() {
            h = mixn(mixn(h, nat_of(p.fst())), nat_of(p.snd()));
        }
        h = mixn(h, hm::hash_map_size(&beq, &hash, &m).to_u64().unwrap());
        h = mixn(h, hm::hash_map_size(&beq, &hash, &m2).to_u64().unwrap());
        h = mixn(h, u64::from(hm::hash_map_is_empty(&beq, &hash, &m)));
        for q in 0..97 {
            let v = hm::hash_map_get_q(beq.clone(), hash.clone(), &m, small(q));
            h = mixn(h, v.get().map_or(1000000, nat_of));
        }
        let xs: Vec<u64> = (0..n).map(|i| (i * 37 + seed) % 50).collect();
        let arr = || LArray::from_vec(xs.iter().map(|&x| small(x)).collect());
        let key = Closure::from_fn(1, |a| Nat::from_u64(nat_of(&a[0]) % 7).into_obj());
        let g = hm::array_group_by_key(beq.clone(), hash.clone(), key.into_obj(), arr());
        let g = lean_types::lean_std::data::hash_map::basic::HashMap::<lean_obj::Obj, lean_obj::Obj>::from_obj(g.into_obj());
        for p in hm::hash_map_to_list(&beq, &hash, g).iter() {
            h = mixn(h, nat_of(p.fst()));
            for v in LArray::<lean_obj::Obj>::cast_ref(p.snd()).iter() {
                h = mixn(h, nat_of(v));
            }
        }
        let pairs = List::from_vec(
            (0..n)
                .map(|i| Prod::new(small((i * 13) % 31), small(i)))
                .collect::<Vec<_>>(),
        );
        let ol = hm::hash_map_of_list(beq.clone(), hash.clone(), pairs);
        for p in hm::hash_map_to_list(&beq, &hash, ol).iter() {
            h = mixn(mixn(h, nat_of(p.fst())), nat_of(p.snd()));
        }
        let mut set = hs::hash_set_of_array(beq.clone(), hash.clone(), arr());
        for _ in 0..n {
            s = lcg(s);
            set = hs::hash_set_insert(beq.clone(), hash.clone(), set, small((s >> 33) % 61));
        }
        for k in hs::hash_set_to_list(&beq, &hash, set.clone()).iter() {
            h = mixn(h, nat_of(k));
        }
        for k in hs::hash_set_to_array(&beq, &hash, set.clone()).iter() {
            h = mixn(h, nat_of(k));
        }
        let even = Closure::from_fn(1, |a| Boxed::new(nat_of(&a[0]) % 2 == 0).into_obj());
        let hf = hs::hash_set_filter(&beq, &hash, even.into_obj(), set.clone());
        for k in hs::hash_set_to_list(&beq, &hash, hf).iter() {
            h = mixn(h, nat_of(k));
        }
        let step = Closure::from_fn(2, |a| {
            let acc = Boxed::<u64>::from_obj(a[0].clone()).get();
            Boxed::new(mixn(acc, nat_of(&a[1]) + 1)).into_obj()
        });
        let folded = hs::hash_set_fold(
            &beq,
            &hash,
            step.into_obj(),
            Boxed::new(h).into_obj(),
            set.clone(),
        );
        h = Boxed::<u64>::from_obj(folded).get();
        for q in 0..61 {
            let c = hs::hash_set_contains(beq.clone(), hash.clone(), &set, small(q));
            h = mixn(h, u64::from(c));
            let g = hs::hash_set_get_q(beq.clone(), hash.clone(), &set, small(q));
            h = mixn(h, g.get().map_or(7777, nat_of));
        }
        let e = hs::hash_set_empty_with_capacity(&beq, &hash, &Nat::from_u64(seed));
        h = mixn(h, hs::hash_set_to_list(&beq, &hash, e).len() as u64);
    }
    assert_eq!(h, 2932294326218974263);
}

/// spec 002 FR34: an update of an exclusive `Std.HashMap` or `Std.HashSet` changes its buckets in
/// place, as Lean's compiled `Raw₀.insert` and `insertIfNew` reuse them: the map's array of
/// buckets is the same object after `insert` (a new key, then a replaced value) and the set's
/// after `insert` (new, then present), and an update of a shared map leaves that map as it was.
/// (A copy of the buckets per update made filling a map quadratic in its size:
/// `Lean.ShareCommon.shareCommon` on a large proof term.)
#[test]
fn exclusive_hash_maps_and_sets_update_their_buckets_in_place() {
    let beq = nat_beq();
    let hash = nat_hashable();
    let small = |n: u64| Nat::from_u64(n).into_obj();
    let buckets = |m: &lean_obj::Obj| m.ctor().expect("a map").field(1).addr();
    let get =
        |m: &lean_types::lean_std::data::hash_map::basic::HashMap<lean_obj::Obj, lean_obj::Obj>,
         k: u64| {
            hm::hash_map_get_q(beq.clone(), hash.clone(), m, small(k))
                .get()
                .map(nat_of)
        };
    let m = hm::hash_map_empty_with_capacity(&beq, &hash, &Nat::from_u64(64));
    let b0 = buckets(m.as_obj());
    let m = hm::hash_map_insert(beq.clone(), hash.clone(), m, small(1), small(10));
    assert_eq!(buckets(m.as_obj()), b0, "a new key, in place");
    let m = hm::hash_map_insert(beq.clone(), hash.clone(), m, small(1), small(11));
    assert_eq!(buckets(m.as_obj()), b0, "a replaced value, in place");
    let kept = m.clone();
    let m2 = hm::hash_map_insert(beq.clone(), hash.clone(), m, small(2), small(20));
    assert_ne!(
        buckets(m2.as_obj()),
        buckets(kept.as_obj()),
        "a shared map's buckets, copied"
    );
    assert_eq!((get(&kept, 1), get(&kept, 2)), (Some(11), None));
    assert_eq!((get(&m2, 1), get(&m2, 2)), (Some(11), Some(20)));
    let s = hs::hash_set_empty_with_capacity(&beq, &hash, &Nat::from_u64(64));
    let b0 = buckets(s.as_obj());
    let s = hs::hash_set_insert(beq.clone(), hash.clone(), s, small(5));
    assert_eq!(buckets(s.as_obj()), b0, "a new element, in place");
    let s = hs::hash_set_insert(beq.clone(), hash.clone(), s, small(5));
    assert_eq!(buckets(s.as_obj()), b0, "an element already there");
    assert!(hs::hash_set_contains(
        beq.clone(),
        hash.clone(),
        &s,
        small(5)
    ));
}

/// spec 002 FR29: `Array.append`, `Array.eraseIdxIfInBounds` and `Array.repr` (its fill group
/// wrapping at the default width) give Lean v4.36.0's results.
#[test]
fn arrays_match_lean() {
    use slean_init::core_data::init::data::array::basic::{
        array_append, array_erase_idx_if_in_bounds, array_repr,
    };
    let arr =
        |xs: &[u64]| LArray::from_vec(xs.iter().map(|&x| Nat::from_u64(x).into_obj()).collect());
    let show_arr = |a: &LArray<lean_obj::Obj>| -> Vec<u64> { a.iter().map(nat_of).collect() };
    assert_eq!(show_arr(&array_append(arr(&[1, 2]), &arr(&[3]))), [1, 2, 3]);
    assert_eq!(
        show_arr(&array_erase_idx_if_in_bounds(
            arr(&[1, 2, 3]),
            Nat::small(1)
        )),
        [1, 3]
    );
    assert_eq!(
        show_arr(&array_erase_idx_if_in_bounds(
            arr(&[1, 2, 3]),
            Nat::small(5)
        )),
        [1, 2, 3]
    );
    let repr_nat = lean_types::init::data::repr::Repr::<lean_obj::Obj>::mk(
        Closure::from_fn(2, |a| {
            Format::text(s(&nat_of(&a[0]).to_string())).into_obj()
        })
        .into_obj(),
    );
    assert_eq!(render(array_repr(repr_nat.clone(), arr(&[]))), "#[]");
    assert_eq!(
        render(array_repr(repr_nat.clone(), arr(&[1, 2, 3]))),
        "#[1, 2, 3]"
    );
    let long: Vec<u64> = (0..60).collect();
    assert_eq!(
        render(array_repr(repr_nat, arr(&long))),
        "#[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, \
         25, 26, 27, 28, 29, 30, 31,\n  32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, \
         47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]"
    );
}

/// spec 002 FR29: `Name.reprPrec` (backquoted names, `mkStr`/`mkNum` applications once a
/// numeric component is involved, parentheses at application precedence), `Lean.versionString`
/// and `Lean.githash` give Lean v4.37.0's results.
#[test]
fn name_repr_and_version_match_lean() {
    let r = |n: Name, prec: usize| render(d::name_repr_prec(n, &Nat::small(prec)));
    let n1 = Name::str(num(name(&["x"]), 1), s("y"));
    assert_eq!(r(name(&["a", "b c"]), 0), "`a.«b c»");
    assert_eq!(
        r(n1.clone(), 0),
        "Lean.Name.mkStr (Lean.Name.mkNum `x 1) \"y\""
    );
    assert_eq!(
        r(n1, 1024),
        "(Lean.Name.mkStr (Lean.Name.mkNum `x 1) \"y\")"
    );
    assert_eq!(
        r(num(Name::anonymous(), 3), 1024),
        "(Lean.Name.mkNum Lean.Name.anonymous 3)"
    );
    assert_eq!(r(Name::anonymous(), 0), "Lean.Name.anonymous");
    assert_eq!(
        r(Name::str(num(num(name(&["a"]), 1), 2), s("q\"")), 0),
        "Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkNum `a 1) 2) \"q\\\"\""
    );
    assert_eq!(
        d::version_string().as_str(),
        slean_base::lean_release::VERSION
    );
    assert_eq!(d::githash().as_str(), slean_base::lean_release::GITHASH);
}

/// spec 002 FR29: the `Inhabited` defaults of `Name` and `Syntax`.
#[test]
fn prelude_instances_match_lean() {
    assert_eq!(
        show(&Name::from_obj(p::inst_inhabited_name().into_obj())),
        "[anonymous]"
    );
    assert!(p::syntax_is_missing(&Syntax::from_obj(
        p::inst_inhabited_syntax().into_obj()
    )));
}

/// spec 002 FR29: `Syntax.formatStx` (atoms quoted, identifiers backquoted, `<missing>`, null
/// nodes in brackets, kinds without `Lean.Parser.`, `..` past `maxDepth`, source positions with
/// `showInfo`) and `toString` of syntax (its rendering, wrapped at the default width) give Lean
/// v4.36.0's output.
#[test]
fn syntax_formats_as_lean_does() {
    use lean_types::init::prelude::{PosRaw, SubstringRaw};
    use slean_init::core_data::init::data::format::syntax::syntax_format_stx;
    let pos = |i: usize| PosRaw::mk(Nat::small(i));
    let src = s("  foo bar ");
    let sub = |b: usize, e: usize| SubstringRaw::mk(src.clone(), pos(b), pos(e));
    let orig = SourceInfo::original(sub(0, 2), pos(2), sub(5, 6), pos(5));
    let syn = SourceInfo::synthetic(pos(3), pos(7), true);
    let syn2 = SourceInfo::synthetic(pos(1), pos(4), false);
    let idf = Syntax::ident(
        orig,
        p::string_to_raw_substring(s("foo")),
        name(&["foo", "bar baz"]),
        List::nil(),
    );
    let a = Syntax::atom(syn, s("x\"y"));
    let inner = Syntax::node(
        syn2,
        p::null_kind(),
        LArray::from_vec(vec![
            a,
            Syntax::missing(),
            Syntax::atom(SourceInfo::none(), s("z")),
        ]),
    );
    let other = Syntax::node(SourceInfo::none(), name(&["Other", "kind"]), LArray::new());
    let stx = Syntax::node(
        SourceInfo::none(),
        name(&["Lean", "Parser", "Term", "app"]),
        LArray::from_vec(vec![idf, inner, other]),
    );
    // `toString stx`: its `formatStx` rendered at the default width.
    let to_string = |x: &Syntax| {
        render(syntax_format_stx(
            x.clone(),
            lean_types::Option::none(),
            false,
        ))
    };
    assert_eq!(
        to_string(&stx),
        "(Term.app `foo.«bar baz» [\"x\\\"y\" <missing> \"z\"] (Other.kind))"
    );
    let fmt = |depth: Option<usize>, info: bool| {
        let d = match depth {
            Some(d) => lean_types::Option::some(Nat::small(d)),
            None => lean_types::Option::none(),
        };
        render(syntax_format_stx(stx.clone(), d, info))
    };
    assert_eq!(
        fmt(Some(1), true),
        "(Term.app \"  \":2:`foo.«bar baz»:5:\" \" [..] (Other.kind))"
    );
    assert_eq!(fmt(Some(0), false), "(Term.app ..)");
    assert_eq!(
        fmt(None, true),
        "(Term.app \"  \":2:`foo.«bar baz»:5:\" \" [3!:\"x\\\"y\":7 <missing> \"z\"] (Other.kind))"
    );
    let big = Syntax::node(
        SourceInfo::none(),
        name(&["Lean", "Parser", "Term", "app"]),
        LArray::from_vec(
            (0..30)
                .map(|i| Syntax::atom(SourceInfo::none(), s(&format!("tok{i}"))))
                .collect(),
        ),
    );
    let want: String = std::iter::once("(Term.app".to_string())
        .chain((0..30).map(|i| format!("\n \"tok{i}\"")))
        .chain(std::iter::once(")".to_string()))
        .collect();
    assert_eq!(to_string(&big), want);
}

/// spec 002 FR29: `panic` returns its instance's default (after the runtime reports the message),
/// and `ByteArray.empty` is empty.
#[test]
fn panic_and_empty_byte_array() {
    let inst =
        lean_types::init::prelude::Inhabited::<lean_obj::Obj>::from_obj(Nat::small(5).into_obj());
    let v = p::panic(&inst, s("PANIC at test"));
    assert_eq!(nat_of(&v), 5);
    let e = p::byte_array_empty();
    assert!(LByteArray::cast_ref(e.as_obj()).as_slice().is_empty());
}

// ----- The monadic Array loops, over a writer monad -----

use lean_types::init::prelude::{
    Applicative, ApplicativeApi, Bind, BindApi, Functor, FunctorApi, Monad, MonadApi, Pure,
    PureApi, Seq, SeqApi, SeqLeft, SeqLeftApi, SeqRight, SeqRightApi,
};
use slean_init::core_data::init::data::array::basic as arr;

/// A writer monad: `m α = α × Array Nat`, `bind` concatenating the logs (only `pure` and `bind`
/// are used by the loops; the other fields are unreachable stand-ins).
fn writer() -> Monad<lean_obj::Obj> {
    let pair = |a: lean_obj::Obj, log: LArray<lean_obj::Obj>| {
        Prod::<lean_obj::Obj, lean_obj::Obj>::new(a, log.into_obj()).into_obj()
    };
    let pure = Closure::from_fn(2, move |mut a| pair(a.remove(1), LArray::new()));
    let bind = Closure::from_fn(4, move |mut a| {
        let k = a.remove(3);
        let x = Prod::<lean_obj::Obj, lean_obj::Obj>::from_obj(a.remove(2));
        let y = Prod::<lean_obj::Obj, lean_obj::Obj>::from_obj(
            Closure::cast_ref(&k).apply1(x.fst().clone()),
        );
        let mut log = LArray::<lean_obj::Obj>::from_obj(x.snd().clone());
        for e in LArray::<lean_obj::Obj>::cast_ref(y.snd()).iter() {
            log = log.push(e.clone());
        }
        pair(y.fst().clone(), log)
    });
    let unused = || Closure::from_fn(1, |_| panic!("not used by the loops")).into_obj();
    Monad::mk(
        Applicative::mk(
            Functor::mk(unused(), unused()),
            Pure::mk(pure.into_obj()),
            Seq::mk(unused()),
            SeqLeft::mk(unused()),
            SeqRight::mk(unused()),
        ),
        Bind::mk(bind.into_obj()),
    )
}

/// `(value, log)` of a writer computation.
fn run(x: lean_obj::Obj) -> (lean_obj::Obj, Vec<u64>) {
    let p = Prod::<lean_obj::Obj, lean_obj::Obj>::from_obj(x);
    let log = LArray::<lean_obj::Obj>::cast_ref(p.snd())
        .iter()
        .map(nat_of)
        .collect();
    (p.fst().clone(), log)
}

/// `tell n; pure v` in the writer monad.
fn tell(n: u64, v: lean_obj::Obj) -> lean_obj::Obj {
    Prod::<lean_obj::Obj, lean_obj::Obj>::new(
        v,
        LArray::from_vec(vec![Nat::from_u64(n).into_obj()]).into_obj(),
    )
    .into_obj()
}

/// spec 002 FR29: the `unsafe` implementations of `Array.foldlM`/`foldrM`'s loops, `forM`,
/// `filterM`, `forIn'`, `mapM` and `zipWithM` run their steps in Lean's order, each bound to the
/// next through the instance's `bind`, and clamp their bounds as Lean's do.
#[test]
fn monadic_array_loops_bind_in_leans_order() {
    let m = writer();
    let xs = || LArray::from_vec((1..=5u64).map(|x| Nat::from_u64(x).into_obj()).collect());
    // foldl: acc + x, logging x
    let add = Closure::from_fn(2, |a| {
        let x = nat_of(&a[1]);
        tell(x, Nat::from_u64(nat_of(&a[0]) + x).into_obj())
    });
    let (v, log) = run(arr::array_foldl_m_unsafe_fold(
        m.clone(),
        add.clone().into_obj(),
        xs(),
        1,
        4,
        Nat::small(100).into_obj(),
    ));
    assert_eq!((nat_of(&v), log), (109, vec![2, 3, 4]));
    // foldr: from the right
    let addr = Closure::from_fn(2, |a| {
        let x = nat_of(&a[0]);
        tell(x, Nat::from_u64(nat_of(&a[1]) * 10 + x).into_obj())
    });
    let (v, log) = run(arr::array_foldr_m_unsafe_fold(
        m.clone(),
        addr.into_obj(),
        xs(),
        5,
        2,
        Nat::small(0).into_obj(),
    ));
    assert_eq!((nat_of(&v), log), (543, vec![5, 4, 3]));
    // forM over [1, 3), then a stop past the end (clamped to the size)
    let log_it = Closure::from_fn(1, |a| tell(nat_of(&a[0]), lean_obj::Obj::boxed(0)));
    let (_, log) = run(arr::array_for_m(
        m.clone(),
        log_it.clone().into_obj(),
        xs(),
        &Nat::small(1),
        &Nat::small(3),
    ));
    assert_eq!(log, [2, 3]);
    let (_, log) = run(arr::array_for_m(
        m.clone(),
        log_it.into_obj(),
        xs(),
        &Nat::small(3),
        &Nat::small(99),
    ));
    assert_eq!(log, [4, 5]);
    // filterM: the odd ones, every test logged
    let odd = Closure::from_fn(1, |a| {
        let x = nat_of(&a[0]);
        tell(x, Boxed::new(x % 2 == 1).into_obj())
    });
    let (v, log) = run(arr::array_filter_m(
        m.clone(),
        odd.into_obj(),
        xs(),
        &Nat::small(0),
        &Nat::small(5),
    ));
    let kept: Vec<u64> = LArray::<lean_obj::Obj>::from_obj(v)
        .iter()
        .map(nat_of)
        .collect();
    assert_eq!((kept, log), (vec![1, 3, 5], vec![1, 2, 3, 4, 5]));
    // forIn': sum until past 5, `done` stopping the loop
    let step = Closure::from_fn(3, |a| {
        let (x, b) = (nat_of(&a[0]), nat_of(&a[2]));
        let s = Nat::from_u64(b + x).into_obj();
        // ForInStep.done (0) once past 5, else yield (1)
        let r = lean_obj::Obj::new_ctor(if b + x > 5 { 0 } else { 1 }, [s], 0).finish();
        tell(x, r)
    });
    let (v, log) = run(arr::array_for_in_prime_unsafe(
        m.clone(),
        xs(),
        Nat::small(0).into_obj(),
        step.clone().into_obj(),
    ));
    assert_eq!((nat_of(&v), log), (6, vec![1, 2, 3]));
    // forIn'Unsafe.loop on its own (compiled closed terms partially apply it): from index 1, up to
    // its bound `sz`, `done` stopping it, or the bound when nothing does
    let (v, log) = run(arr::array_for_in_prime_unsafe_loop(
        m.clone(),
        xs(),
        step.clone().into_obj(),
        4,
        1,
        Nat::small(0).into_obj(),
    ));
    assert_eq!((nat_of(&v), log), (9, vec![2, 3, 4]));
    let (v, log) = run(arr::array_for_in_prime_unsafe_loop(
        m.clone(),
        xs(),
        step.into_obj(),
        3,
        1,
        Nat::small(0).into_obj(),
    ));
    assert_eq!((nat_of(&v), log), (5, vec![2, 3]));
    // mapM: squares, in order
    let sq = Closure::from_fn(1, |a| {
        let x = nat_of(&a[0]);
        tell(x, Nat::from_u64(x * x).into_obj())
    });
    let (v, log) = run(arr::array_map_m_unsafe(m.clone(), sq.into_obj(), xs()));
    let got: Vec<u64> = LArray::<lean_obj::Obj>::from_obj(v)
        .iter()
        .map(nat_of)
        .collect();
    assert_eq!((got, log), (vec![1, 4, 9, 16, 25], vec![1, 2, 3, 4, 5]));
    // zipWithM: up to the shorter array
    let mul = Closure::from_fn(2, |a| {
        let (x, y) = (nat_of(&a[0]), nat_of(&a[1]));
        tell(x * 100 + y, Nat::from_u64(x * y).into_obj())
    });
    let ys = LArray::from_vec(vec![Nat::small(7).into_obj(), Nat::small(8).into_obj()]);
    let (v, log) = run(arr::array_zip_with_m(m, mul.into_obj(), xs(), ys));
    let got: Vec<u64> = LArray::<lean_obj::Obj>::from_obj(v)
        .iter()
        .map(nat_of)
        .collect();
    assert_eq!((got, log), (vec![7, 16], vec![107, 208]));
}

/// spec 002 FR29: `Std.HashMap.forM` runs `f k v` for each entry in `toList`'s order, through
/// the instance's `bind`.
#[test]
fn hash_map_for_m_visits_in_fold_order() {
    let beq = nat_beq();
    let hash = nat_hashable();
    let pairs = List::from_vec(
        (0..40u64)
            .map(|i| {
                Prod::new(
                    Nat::from_u64((i * 7) % 23).into_obj(),
                    Nat::from_u64(i).into_obj(),
                )
            })
            .collect::<Vec<_>>(),
    );
    let m = hm::hash_map_of_list(beq.clone(), hash.clone(), pairs);
    let want: Vec<u64> = hm::hash_map_to_list(&beq, &hash, m.clone())
        .iter()
        .map(|p| nat_of(p.fst()) * 1000 + nat_of(p.snd()))
        .collect();
    let f = Closure::from_fn(2, |a| {
        tell(
            nat_of(&a[0]) * 1000 + nat_of(&a[1]),
            lean_obj::Obj::boxed(0),
        )
    });
    let (_, log) = run(hm::hash_map_for_m(&beq, &hash, writer(), f.into_obj(), m));
    assert_eq!(log, want);
    assert_eq!(log.len(), 23);
}

/// spec 002 FR29: `Simp.neutralConfig` holds Lean v4.36.0's compiled values.
#[test]
fn meta_types_defaults_match_lean() {
    use lean_types::init::meta_types::SimpConfigApi;
    use slean_init::core_data::init::meta_types as mt;
    let n = mt::simp_neutral_config();
    assert_eq!(n.max_steps().to_string(), "100000");
    assert_eq!(n.max_discharge_depth().to_string(), "2");
    assert!(n.max_suggestions().get().is_none());
    let flags = [
        n.memoize(),
        n.zeta(),
        n.beta(),
        n.eta(),
        n.iota(),
        n.proj(),
        n.dsimp(),
        n.zeta_unused(),
        n.let_to_have(),
        n.index(),
        n.locals(),
        n.instances(),
    ];
    assert_eq!(
        flags,
        [
            true, false, false, false, false, false, true, false, false, true, false, false
        ]
    );
}

// ----- withRef, mkFreshId, MacroM's methods -----

/// A state monad: `m α = σ → α × σ`.
fn state_monad() -> Monad<lean_obj::Obj> {
    let pure = Closure::from_fn(2, |mut a| {
        let v = a.remove(1);
        Closure::from_fn_with(vec![v], 1, |c, mut s| {
            Prod::<lean_obj::Obj, lean_obj::Obj>::new(c[0].clone(), s.remove(0)).into_obj()
        })
        .into_obj()
    });
    let bind = Closure::from_fn(4, |mut a| {
        let k = a.remove(3);
        let x = a.remove(2);
        Closure::from_fn_with(vec![x, k], 1, |c, mut s| {
            let r = Prod::<lean_obj::Obj, lean_obj::Obj>::from_obj(
                Closure::cast_ref(&c[0]).apply1(s.remove(0)),
            );
            let next = Closure::cast_ref(&c[1]).apply1(r.fst().clone());
            Closure::cast_ref(&next).apply1(r.snd().clone())
        })
        .into_obj()
    });
    let unused = || Closure::from_fn(1, |_| panic!("not used")).into_obj();
    Monad::mk(
        Applicative::mk(
            Functor::mk(unused(), unused()),
            Pure::mk(pure.into_obj()),
            Seq::mk(unused()),
            SeqLeft::mk(unused()),
            SeqRight::mk(unused()),
        ),
        Bind::mk(bind.into_obj()),
    )
}

/// spec 002 FR29: `mkFreshId` returns the generator's current name and stores the next one;
/// `withRef` hands `MonadRef.withRef` its reference, or the current one when the reference has
/// no position; `withRef?` without a reference runs the action as it is.
#[test]
fn fresh_ids_and_refs_match_lean() {
    use lean_types::init::meta::defs::{MonadNameGenerator, MonadNameGeneratorApi};
    use lean_types::init::meta_types::{NameGenerator, NameGeneratorApi};
    use lean_types::init::prelude::{MonadRef, MonadRefApi};
    let m = state_monad();
    let get = Closure::from_fn(1, |mut s| {
        let s = s.remove(0);
        Prod::<lean_obj::Obj, lean_obj::Obj>::new(s.clone(), s).into_obj()
    });
    let set = Closure::from_fn(1, |mut a| {
        let g = a.remove(0);
        Closure::from_fn_with(vec![g], 1, |c, _| {
            Prod::<lean_obj::Obj, lean_obj::Obj>::new(lean_obj::Obj::boxed(0), c[0].clone())
                .into_obj()
        })
        .into_obj()
    });
    let gen_inst = MonadNameGenerator::<lean_obj::Obj>::mk(get.into_obj(), set.into_obj());
    let action = d::mk_fresh_id(m.clone(), gen_inst);
    let g0 = NameGenerator::mk(name(&["_uniq"]), Nat::small(1));
    let r = Prod::<lean_obj::Obj, lean_obj::Obj>::from_obj(
        Closure::cast_ref(&action).apply1(g0.into_obj()),
    );
    assert_eq!(show(Name::cast_ref(r.fst())), "_uniq.1");
    assert_eq!(NameGenerator::cast_ref(r.snd()).idx().to_string(), "2");

    // MonadRef over the state monad (the state is the current reference): `withRef r x` runs
    // `x` with `r` as the state, and `x` returns the state.
    let get_ref = Closure::from_fn(1, |mut s| {
        let s = s.remove(0);
        Prod::<lean_obj::Obj, lean_obj::Obj>::new(s.clone(), s).into_obj()
    });
    let with_ref = Closure::from_fn(3, |mut a| {
        let x = a.remove(2);
        let r = a.remove(1);
        Closure::from_fn_with(vec![x, r], 1, |c, mut s| {
            let old = s.remove(0);
            let out = Prod::<lean_obj::Obj, lean_obj::Obj>::from_obj(
                Closure::cast_ref(&c[0]).apply1(c[1].clone()),
            );
            Prod::<lean_obj::Obj, lean_obj::Obj>::new(out.fst().clone(), old).into_obj()
        })
        .into_obj()
    });
    let ref_inst = MonadRef::<lean_obj::Obj>::mk(get_ref.into_obj(), with_ref.into_obj());
    let read_state = Closure::from_fn(1, |mut s| {
        let s = s.remove(0);
        Prod::<lean_obj::Obj, lean_obj::Obj>::new(s.clone(), s).into_obj()
    })
    .into_obj();
    let pos = |i: usize| lean_types::init::prelude::PosRaw::mk(Nat::small(i));
    let positioned = Syntax::atom(SourceInfo::synthetic(pos(1), pos(2), false), s("new"));
    let unpositioned = p::mk_atom(s("plain"));
    let old = p::mk_atom(s("old"));
    let run_with = |r: Syntax| {
        let act = p::with_ref(m.clone(), ref_inst.clone(), r, read_state.clone());
        let out = Prod::<lean_obj::Obj, lean_obj::Obj>::from_obj(
            Closure::cast_ref(&act).apply1(old.clone().into_obj()),
        );
        d::syntax_is_id_or_atom_q(Syntax::from_obj(out.fst().clone()))
            .get()
            .map(|v| v.as_str().to_string())
    };
    assert_eq!(run_with(positioned).as_deref(), Some("new"));
    assert_eq!(run_with(unpositioned).as_deref(), Some("old"));
    let same = p::with_ref_q(m, ref_inst, lean_types::Option::none(), read_state.clone());
    assert!(same.ptr_eq(&read_state));
}

/// spec 002 FR29: `MacroM`'s `getCurrNamespace`, `hasDecl`, `expandMacro?` and
/// `resolveGlobalName` call the context's methods with the context and state;
/// `throwUnsupported` throws `unsupportedSyntax`.
#[test]
fn macro_methods_are_the_contexts() {
    use lean_types::init::prelude::{
        Context, ContextApi, Exception, Methods, MethodsApi, Result as Res, ResultApi, State,
        StateApi,
    };
    let ok = |v: lean_obj::Obj, s: lean_obj::Obj| {
        Res::<lean_obj::Obj, lean_obj::Obj, lean_obj::Obj>::ok(v, s).into_obj()
    };
    let methods = Methods::mk(
        Closure::from_fn(3, move |mut a| {
            let s = a.remove(2);
            let stx = a.remove(0);
            ok(lean_types::Option::some(stx).into_obj(), s)
        })
        .into_obj(),
        Closure::from_fn(2, move |mut a| {
            ok(name(&["Cur", "Ns"]).into_obj(), a.remove(1))
        })
        .into_obj(),
        Closure::from_fn(3, move |mut a| {
            let s = a.remove(2);
            let n = Name::from_obj(a.remove(0));
            ok(Boxed::new(show(&n) == "Nat.add").into_obj(), s)
        })
        .into_obj(),
        Closure::from_fn(3, |_| panic!("resolveNamespace is not called")).into_obj(),
        Closure::from_fn(3, move |mut a| {
            let s = a.remove(2);
            let n = Name::from_obj(a.remove(0));
            let alt = Prod::<lean_obj::Obj, lean_obj::Obj>::new(
                n.into_obj(),
                List::<lean_obj::Obj>::nil().into_obj(),
            );
            ok(List::from_vec(vec![alt.into_obj()]).into_obj(), s)
        })
        .into_obj(),
    );
    let ctx = Context::mk(
        methods.into_obj(),
        name(&["M"]),
        Nat::small(0),
        Nat::small(0),
        Nat::small(512),
        Syntax::missing(),
    );
    let st = State::mk(Nat::small(7), List::nil(), List::nil());
    let value = |r: lean_obj::Obj| -> lean_obj::Obj {
        let c = r.ctor().expect("a result");
        assert_eq!(c.tag(), 0, "ok");
        c.field(0).clone()
    };
    let ns = p::macro_get_curr_namespace(&ctx, st.clone());
    assert_eq!(show(Name::cast_ref(&value(ns.into_obj()))), "Cur.Ns");
    let has = p::macro_has_decl(name(&["Nat", "add"]), &ctx, st.clone());
    assert_eq!(value(has.into_obj()).unbox(), Some(1));
    let exp = p::macro_expand_macro_q(p::mk_atom(s("x")), &ctx, st.clone());
    assert!(
        lean_types::Option::<Syntax>::from_obj(value(exp.into_obj()))
            .get()
            .is_some()
    );
    let res = p::macro_resolve_global_name(name(&["f"]), &ctx, st.clone());
    assert_eq!(
        List::<lean_obj::Obj>::from_obj(value(res.into_obj())).len(),
        1
    );
    let thrown = p::macro_throw_unsupported(&ctx, st).into_obj();
    let c = thrown.ctor().expect("a result");
    assert_eq!(c.tag(), 1, "error");
    let e = Exception::cast_ref(c.field(0));
    assert_eq!(
        e.obj().ctor().map_or(Some(1), |_| None),
        Some(1),
        "unsupportedSyntax is a scalar"
    );
}

/// A macro context whose `expandMacro?` turns a `M.m` node into the numeral `42` and leaves
/// everything else; the given recursion depths.
fn macro_ctx(depth: usize, max: usize) -> lean_types::init::prelude::Context {
    use lean_types::init::prelude::{
        Context, ContextApi, Methods, MethodsApi, Result as Res, ResultApi,
    };
    let ok = |v: lean_obj::Obj, s: lean_obj::Obj| {
        Res::<lean_obj::Obj, lean_obj::Obj, lean_obj::Obj>::ok(v, s).into_obj()
    };
    let unused = || Closure::from_fn(3, |_| panic!("not called")).into_obj();
    let methods = Methods::mk(
        Closure::from_fn(3, move |mut a| {
            let s = a.remove(2);
            let stx = Syntax::from_obj(a.remove(0));
            let out = if p::syntax_is_of_kind(stx, &name(&["M", "m"])) {
                lean_types::Option::some(
                    d::syntax_mk_num_lit(LString::new("42"), SourceInfo::none())
                        .raw()
                        .clone(),
                )
            } else {
                lean_types::Option::none()
            };
            ok(out.into_obj(), s)
        })
        .into_obj(),
        Closure::from_fn(2, |_| panic!("not called")).into_obj(),
        unused(),
        unused(),
        unused(),
    );
    Context::mk(
        methods.into_obj(),
        name(&["M"]),
        Nat::small(0),
        Nat::small(depth),
        Nat::small(max),
        Syntax::missing(),
    )
}

/// spec 002 FR29: `expandMacros` expands nested macros (not under `by` blocks, whose kind its
/// default predicate rejects), stops at the maximum recursion depth with Lean's message, and
/// `evalPrec` returns a numeral's value or fails with `unexpected precedence`.
#[test]
fn macros_expand_and_precedences_evaluate() {
    use lean_types::init::prelude::{State, StateApi};
    let st = || State::mk(Nat::small(0), List::nil(), List::nil());
    let m = |k: &[&str], args: Vec<Syntax>| {
        Syntax::node(SourceInfo::none(), name(k), LArray::from_vec(args))
    };
    let leaf = || m(&["M", "m"], vec![]);
    let tree = m(
        &["T", "root"],
        vec![
            leaf(),
            m(&["Lean", "Parser", "Term", "byTactic"], vec![leaf()]),
            p::mk_atom(s("a")),
        ],
    );
    let keep_all = Closure::from_fn(1, |_| Boxed::new(true).into_obj());
    let r = d::expand_macros(tree, keep_all.into_obj(), macro_ctx(0, 64), st()).into_obj();
    let c = r.ctor().expect("a result");
    assert_eq!(c.tag(), 0);
    let out = Syntax::cast_ref(c.field(0));
    assert_eq!(
        opt_nat(d::syntax_is_nat_lit_q(&p::syntax_get_arg(
            out,
            &Nat::small(0)
        ))),
        "some 42"
    );
    let by = p::syntax_get_arg(out, &Nat::small(1));
    assert!(p::syntax_is_of_kind(
        p::syntax_get_arg(&by, &Nat::small(0)),
        &name(&["M", "m"])
    ));
    // At the maximum depth: the error at the node.
    let deep = m(&["T", "x"], vec![leaf()]);
    let keep_all = Closure::from_fn(1, |_| Boxed::new(true).into_obj());
    let r = d::expand_macros(deep, keep_all.into_obj(), macro_ctx(3, 3), st()).into_obj();
    let c = r.ctor().expect("a result");
    assert_eq!(c.tag(), 1, "an error");
    let e = c.field(0).ctor().expect("Exception.error");
    assert_eq!(
        LString::cast_ref(e.field(1)).as_str(),
        p::max_rec_depth_error_message().as_str()
    );
    // evalPrec
    let r = d::eval_prec(leaf(), &macro_ctx(0, 64), st()).into_obj();
    let c = r.ctor().expect("a result");
    assert_eq!((c.tag(), nat_of(c.field(0))), (0, 42));
    let r = d::eval_prec(p::mk_atom(s("x")), &macro_ctx(0, 64), st()).into_obj();
    let c = r.ctor().expect("a result");
    assert_eq!(c.tag(), 1);
    let e = c.field(0).ctor().expect("Exception.error");
    assert_eq!(
        LString::cast_ref(e.field(1)).as_str(),
        "unexpected precedence"
    );
}

/// spec 002 FR29: `appendConfig` joins the items of an `optConfig`, of a `config` and of the null
/// nodes around them into one `optConfig`; `instInhabitedOfMonad` is `pure default`.
#[test]
fn configs_append_and_monadic_defaults() {
    let node = |k: &[&str], args: Vec<Syntax>| {
        Syntax::node(SourceInfo::none(), name(k), LArray::from_vec(args))
    };
    let item = |x: &str| {
        node(
            &["Lean", "Parser", "Tactic", "configItem"],
            vec![p::mk_atom(s(x))],
        )
    };
    let opt = node(
        &["Lean", "Parser", "Tactic", "optConfig"],
        vec![p::mk_null_node(LArray::from_vec(vec![
            item("a"),
            item("b"),
        ]))],
    );
    let cfg = node(
        &["Lean", "Parser", "Tactic", "config"],
        vec![p::mk_atom(s("c"))],
    );
    let wrapped = p::mk_null_node(LArray::from_vec(vec![cfg]));
    let r = d::tactic_append_config(opt, wrapped);
    assert!(p::syntax_is_of_kind(
        r.raw().clone(),
        &name(&["Lean", "Parser", "Tactic", "optConfig"])
    ));
    let items = p::syntax_get_arg(r.raw(), &Nat::small(0));
    let kinds: Vec<String> = p::syntax_get_args(&items)
        .iter()
        .map(|x| show(&p::syntax_get_kind(x.clone())))
        .collect();
    assert_eq!(
        kinds,
        [
            "Lean.Parser.Tactic.configItem",
            "Lean.Parser.Tactic.configItem",
            "Lean.Parser.Tactic.config"
        ]
    );
    let d0 = p::inst_inhabited_of_monad(
        writer(),
        lean_types::init::prelude::Inhabited::from_obj(Nat::small(9).into_obj()),
    );
    let (v, log) = run(d0.into_obj());
    assert_eq!((nat_of(&v), log), (9, vec![]));
}

/// spec 002 FR29: `List.get?Internal` and `List.lengthTRAux`, and a bucket's `AssocList.get?`,
/// `contains` and `foldlM` (entries in list order) and `Raw₀.insert` (`HashMap.insert`'s
/// insertion), as Lean defines them.
#[test]
fn list_lookups_and_buckets_match_lean() {
    use lean_types::lean_std::data::d_hash_map::internal::assoc_list::basic::{
        AssocList, AssocListApi,
    };
    use slean_init::core_data::init::get_elem::list_get_q_internal;
    use slean_init::core_data::lean_std::data::d_hash_map::internal::assoc_list::basic as al;
    use slean_init::core_data::lean_std::data::d_hash_map::internal::defs::raw0_insert;
    let l = List::from_vec([7u64, 8, 9].map(|n| Nat::from_u64(n).into_obj()).to_vec());
    let get = |i: Nat| match list_get_q_internal(&l, i).get() {
        Some(x) => Some(nat_of(x)),
        None => None,
    };
    assert_eq!(get(Nat::small(1)), Some(8));
    assert_eq!(get(Nat::small(3)), None);
    assert_eq!(get(Nat::from_u64(u64::MAX).add(&Nat::small(1))), None);
    assert_eq!(p::list_length_tr_aux(&l, Nat::small(4)).to_string(), "7");

    let n = |x: u64| Nat::from_u64(x).into_obj();
    let bucket = AssocList::<lean_obj::Obj, lean_obj::Obj>::cons(
        n(1),
        n(10),
        AssocList::cons(n(2), n(20), AssocList::cons(n(1), n(30), AssocList::nil())),
    );
    let got = |k: u64| {
        al::assoc_list_get_q(nat_beq(), n(k), bucket.clone())
            .get()
            .map(nat_of)
    };
    assert_eq!((got(1), got(2), got(3)), (Some(10), Some(20), None));
    assert!(al::assoc_list_contains(nat_beq(), n(2), bucket.clone()));
    assert!(!al::assoc_list_contains(nat_beq(), n(5), bucket.clone()));
    // foldlM: `d + k * v` after logging each key, in list order.
    let f = Closure::from_fn(3, |a| {
        let (d, k, v) = (nat_of(&a[0]), nat_of(&a[1]), nat_of(&a[2]));
        tell(k, Nat::from_u64(d + k * v).into_obj())
    });
    let (v, log) = run(al::assoc_list_foldl_m(
        writer(),
        f.into_obj(),
        n(5),
        bucket.clone(),
    ));
    assert_eq!((nat_of(&v), log), (5 + 10 + 40 + 30, vec![1, 2, 1]));

    // Raw₀.insert is HashMap.insert's insertion: the same buckets entry for entry.
    let (beq, hash) = (nat_beq(), nat_hashable());
    let mut m = hm::hash_map_empty_with_capacity(&beq, &hash, &Nat::small(4));
    let mut r = m.clone().into_obj();
    for (i, k) in [5u64, 3, 5, 9, 12, 3, 40, 41, 42].iter().enumerate() {
        m = hm::hash_map_insert(beq.clone(), hash.clone(), m, n(*k), n(i as u64));
        r = raw0_insert(beq.clone(), hash.clone(), r, n(*k), n(i as u64));
    }
    let pairs = |x: lean_obj::Obj| -> Vec<(u64, u64)> {
        hm::hash_map_to_list(
            &beq,
            &hash,
            lean_types::lean_std::data::hash_map::basic::HashMap::from_obj(x),
        )
        .iter()
        .map(|p| (nat_of(p.fst()), nat_of(p.snd())))
        .collect()
    };
    assert_eq!(pairs(r), pairs(m.into_obj()));
}

/// spec 002 FR29: Init.Prelude's compiled instance lambdas (MacroM's default methods, its
/// MonadQuotation and MonadRef fields, UnexpandM's, `min` on Nat) return what Lean's do.
#[test]
fn prelude_instance_lambdas_match_lean() {
    use lean_types::init::prelude::{
        ContextApi, Result as Res, ResultApi, ResultView, State, StateApi,
    };
    let st = || State::mk(Nat::small(0), List::nil(), List::nil()).into_obj();
    let ctx = macro_ctx(2, 64).into_obj();
    let ok_val = |r: lean_obj::Obj| -> lean_obj::Obj {
        match Res::<lean_obj::Obj, lean_obj::Obj, lean_obj::Obj>::from_obj(r).view() {
            ResultView::Ok { a0, .. } => a0.clone(),
            _ => panic!("an error"),
        }
    };
    let stx = Syntax::missing().into_obj();
    assert!(
        lean_types::Option::<lean_obj::Obj>::from_obj(ok_val(p::macro_default_expand_macro_q_lam(
            &stx,
            &ctx,
            st()
        )))
        .get()
        .is_none()
    );
    assert_eq!(
        show(&Name::from_obj(ok_val(
            p::macro_default_get_curr_namespace_lam(&ctx, st())
        ))),
        "[anonymous]"
    );
    assert_eq!(
        ok_val(p::macro_default_has_decl_lam(&stx, &ctx, st())).unbox(),
        Some(0)
    );
    assert_eq!(
        List::<lean_obj::Obj>::from_obj(ok_val(p::macro_default_resolve_lam(&stx, &ctx, st())))
            .iter()
            .count(),
        0
    );
    assert_eq!(
        List::<lean_obj::Obj>::from_obj(ok_val(p::macro_default_resolve_global_name_lam(
            &stx,
            &ctx,
            st()
        )))
        .iter()
        .count(),
        0
    );
    assert_eq!(
        nat_of(&ok_val(p::macro_get_curr_macro_scope_lam(&ctx, st()))),
        0
    );
    assert_eq!(
        show(&Name::from_obj(ok_val(p::macro_get_context_lam(
            &ctx,
            st()
        )))),
        "M"
    );
    assert!(p::syntax_is_missing(&Syntax::from_obj(ok_val(
        p::macro_get_ref_lam(&ctx, &Nat::small(0).into_obj(), st())
    ))));
    // withRef: `x` sees the new reference.
    let x = Closure::from_fn(2, |mut a| {
        let s = a.remove(1);
        let c = lean_types::init::prelude::Context::from_obj(a.remove(0));
        Res::<lean_obj::Obj, lean_obj::Obj, lean_obj::Obj>::ok(c.r#ref().clone().into_obj(), s)
            .into_obj()
    });
    let atom = p::mk_atom(s("r"));
    let r = ok_val(p::macro_with_ref_lam(
        atom.clone().into_obj(),
        x.into_obj(),
        &ctx,
        st(),
    ));
    assert!(
        matches!(Syntax::from_obj(r).view(), SyntaxView::Atom { val, .. } if val.as_str() == "r")
    );
    // UnexpandM: `withRef` replaces the reference, `withFreshMacroScope` keeps it.
    let echo = || Closure::from_fn(2, |a| a[0].clone()).into_obj();
    assert_eq!(
        nat_of(&p::unexpand_with_ref_lam(
            Nat::small(7).into_obj(),
            echo(),
            &Nat::small(1).into_obj(),
            Nat::small(0).into_obj()
        )),
        7
    );
    assert_eq!(
        nat_of(&p::unexpand_with_fresh_macro_scope_lam(
            echo(),
            &Nat::small(3).into_obj(),
            Nat::small(0).into_obj()
        )),
        3
    );
    let (a, b) = (Nat::small(4).into_obj(), Nat::small(9).into_obj());
    assert_eq!(
        (
            nat_of(&p::inst_min_nat_lam(&a, &b)),
            nat_of(&p::inst_min_nat_lam(&b, &a))
        ),
        (4, 4)
    );
}

/// spec 002 FR29: Init.Meta.Defs' compiled `Quote` lambdas build the syntax Lean's do (expected
/// strings: stock Lean v4.36.0's `toString (quote x : Term).raw`), and the coercion and `GetElem`
/// lambdas of Init.Meta.Defs, Init.MetaTypes and Init.GetElem.
#[test]
fn quote_and_coercion_lambdas_match_lean() {
    use lean_types::init::meta_types::{Occurrences, OccurrencesView};
    use slean_init::core_data::init::data::format::syntax::syntax_format_stx;
    use slean_init::core_data::init::get_elem::syntax_get_elem_lam;
    use slean_init::core_data::init::meta_types::inst_coe_list_nat_occurrences_lam;
    let show_stx = |x: lean_obj::Obj| {
        render(syntax_format_stx(
            Syntax::from_obj(x),
            lean_types::Option::none(),
            false,
        ))
    };
    assert_eq!(
        show_stx(d::inst_quote_name_lam(name(&["foo", "bar"]).into_obj())),
        "(Term.quotedName (name \"`foo.bar\"))"
    );
    assert_eq!(
        show_stx(d::inst_quote_name_lam(name(&["foo", "a b"]).into_obj())),
        "(Term.quotedName (name \"`foo.«a b»\"))"
    );
    assert_eq!(
        show_stx(d::inst_quote_name_lam(
            Name::num(name(&["x"]), Nat::small(3)).into_obj()
        )),
        "(Term.app\n `Lean.Name.mkNum._@._internal._hyg.0\n [(Term.app `Lean.Name.mkStr._@._internal._hyg.0 [`Lean.Name.anonymous._@._internal._hyg.0 (str \"\\\"x\\\"\")]) (num \"3\")])"
    );
    assert_eq!(
        show_stx(d::inst_quote_nat_lam(Nat::small(42).into_obj())),
        "(num \"42\")"
    );
    assert_eq!(
        show_stx(d::inst_quote_char_lam('x' as u32)),
        "(char \"'x'\")"
    );
    assert_eq!(
        show_stx(d::inst_quote_bool_lam(1)),
        "`Bool.true._@._internal._hyg.0"
    );
    assert_eq!(
        show_stx(d::inst_quote_bool_lam(0)),
        "`Bool.false._@._internal._hyg.0"
    );
    let ab = p::string_to_raw_substring(s("ab"));
    assert_eq!(
        show_stx(d::inst_quote_raw_lam(ab.into_obj())),
        "(Term.app `String.toRawSubstring'._@._internal._hyg.0 [(str \"\\\"ab\\\"\")])"
    );
    let id = p::mk_atom(s("f")).into_obj();
    assert_eq!(nat_of(&d::tsyntax_coe_lam(&Nat::small(5).into_obj())), 5);
    let decl_id = Syntax::from_obj(d::ident_to_decl_id_lam(id));
    assert!(p::syntax_is_of_kind(
        decl_id.clone(),
        &name(&["Lean", "Parser", "Command", "declId"])
    ));
    assert_eq!(p::syntax_get_num_args(&decl_id).to_string(), "2");
    let occ = Occurrences::from_obj(inst_coe_list_nat_occurrences_lam(
        List::from_vec(vec![Nat::small(2).into_obj()]).into_obj(),
    ));
    assert!(matches!(occ.view(), OccurrencesView::Pos { .. }));
    let node = Syntax::node(
        SourceInfo::none(),
        name(&["k"]),
        LArray::from_vec(vec![p::mk_atom(s("a")), p::mk_atom(s("b"))]),
    );
    let second = Syntax::from_obj(syntax_get_elem_lam(
        &node.into_obj(),
        &Nat::small(1).into_obj(),
    ));
    assert!(matches!(second.view(), SyntaxView::Atom { val, .. } if val.as_str() == "b"));
}

/// spec 002 FR29: Init.Data.Repr's compiled instance lambdas render as stock Lean v4.36.0's
/// `repr` does (`'a'`, `'\n'`, `()`, `{ byteIdx := 3 }`, `"ab".toRawSubstring`, `"a\"b"`, the
/// fixed-width numbers' extremes); `instReprPUnit`'s is `PUnit.unit` as its IR says.
#[test]
fn repr_instance_lambdas_match_lean() {
    use slean_init::core_data::init::data::repr as r;
    let fmt = |o: lean_obj::Obj| render(Format::from_obj(o));
    let prec = Nat::small(0).into_obj();
    assert_eq!(fmt(r::inst_repr_char_lam('a' as u32, &prec)), "'a'");
    assert_eq!(fmt(r::inst_repr_char_lam('\n' as u32, &prec)), "'\\n'");
    assert_eq!(
        fmt(r::inst_repr_unit_lam(Nat::small(0).into_obj(), &prec)),
        "()"
    );
    assert_eq!(
        fmt(r::inst_repr_punit_lam(Nat::small(0).into_obj(), &prec)),
        "PUnit.unit"
    );
    assert_eq!(
        fmt(r::inst_repr_pos_raw_lam(Nat::small(3).into_obj(), &prec)),
        "{ byteIdx := 3 }"
    );
    assert_eq!(
        fmt(r::inst_repr_substring_raw_lam(
            p::string_to_raw_substring(s("ab")).into_obj(),
            &prec
        )),
        "\"ab\".toRawSubstring"
    );
    assert_eq!(
        fmt(r::inst_repr_string_lam(s("a\"b").into_obj(), &prec)),
        "\"a\\\"b\""
    );
    assert_eq!(fmt(r::inst_repr_uint8_lam(255, &prec)), "255");
    assert_eq!(fmt(r::inst_repr_uint16_lam(65535, &prec)), "65535");
    assert_eq!(fmt(r::inst_repr_uint32_lam(u32::MAX, &prec)), "4294967295");
    assert_eq!(
        fmt(r::inst_repr_uint64_lam(u64::MAX, &prec)),
        "18446744073709551615"
    );
    assert_eq!(fmt(r::inst_repr_usize_lam(7, &prec)), "7");
}

/// spec 002 FR29: the compiled lambdas of Init.Data.ToString.Basic's, Init.Data.Hashable's and
/// Init.Data.Format's instances agree with stock Lean v4.36.0 (`toString (some "a b")` is
/// `(some (a b))`, `hash ((1 : Nat), (2 : Nat))` is 16582581243253999004, ...).
#[test]
fn to_string_hashable_and_format_lambdas_match_lean() {
    use slean_init::core_data::init::data::format::basic as fb;
    use slean_init::core_data::init::data::format::instances::inst_to_format_pos_raw_lam;
    use slean_init::core_data::init::data::format::syntax as fs;
    use slean_init::core_data::init::data::hashable::inst_hashable_prod_lam;
    use slean_init::core_data::init::data::to_string::basic as ts;
    let st = |o: lean_obj::Obj| LString::from_obj(o).as_str().to_string();
    assert_eq!(st(ts::inst_to_string_bool_lam(1)), "true");
    assert_eq!(st(ts::inst_to_string_bool_lam(0)), "false");
    let id = || Closure::from_fn(1, |a| a[0].clone()).into_obj();
    let nat_str = || Closure::from_fn(1, |a| s(&nat_of(&a[0]).to_string()).into_obj()).into_obj();
    let some = |x: lean_obj::Obj| lean_types::Option::some(x).into_obj();
    assert_eq!(
        st(ts::inst_to_string_option_lam(
            id(),
            some(s("a b").into_obj())
        )),
        "(some (a b))"
    );
    assert_eq!(
        st(ts::inst_to_string_option_lam(
            id(),
            some(s("[x y]").into_obj())
        )),
        "(some [x y])"
    );
    assert_eq!(
        st(ts::inst_to_string_option_lam(
            nat_str(),
            some(Nat::small(5).into_obj())
        )),
        "(some 5)"
    );
    assert_eq!(
        st(ts::inst_to_string_option_lam(
            id(),
            lean_types::Option::<lean_obj::Obj>::none().into_obj()
        )),
        "none"
    );
    let pair =
        Prod::<lean_obj::Obj, lean_obj::Obj>::new(Nat::small(1).into_obj(), s("x y").into_obj());
    assert_eq!(
        st(ts::inst_to_string_prod_lam(
            nat_str(),
            id(),
            pair.into_obj()
        )),
        "(1, x y)"
    );
    assert_eq!(st(ts::inst_to_string_string_lam(&s("q").into_obj())), "q");
    let h = || nat_hashable().into_obj();
    let p12 = Prod::<lean_obj::Obj, lean_obj::Obj>::new(
        Nat::small(1).into_obj(),
        Nat::small(2).into_obj(),
    );
    assert_eq!(
        inst_hashable_prod_lam(h(), h(), p12.into_obj()),
        16582581243253999004
    );
    let pbig = Prod::<lean_obj::Obj, lean_obj::Obj>::new(
        Nat::small(123456789).into_obj(),
        Nat::small(987654321).into_obj(),
    );
    assert_eq!(
        inst_hashable_prod_lam(h(), h(), pbig.into_obj()),
        8318846314971339648
    );
    // `text "ab" ++ line ++ "c"` through the Format lambdas, rendered by `instToStringFormat`.
    let f = fb::format_inst_append_lam(
        fb::format_inst_append_lam(
            fb::inst_to_format_string_lam(s("ab").into_obj()),
            Format::line().into_obj(),
        ),
        fb::format_inst_coe_string_lam(s("c").into_obj()),
    );
    assert_eq!(st(ts::inst_to_string_format_lam(f.clone())), "ab\nc");
    assert_eq!(st(fs::syntax_inst_to_string_lam(f)), "ab\nc");
    assert_eq!(
        render(Format::from_obj(inst_to_format_pos_raw_lam(
            Nat::small(12).into_obj()
        ))),
        "12"
    );
    let atom = p::mk_atom(s("tok")).into_obj();
    assert_eq!(
        render(Format::from_obj(fs::syntax_inst_to_format_lam(atom))),
        "\"tok\""
    );
}

/// spec 002 FR29: `Name.toString`'s specialized `toStringWithSep` (no token parts) escapes as
/// `Name.toString` does, joins with the separator, and prints `[anonymous]` and numerals.
#[test]
fn name_to_string_with_sep_spec_matches_lean() {
    use slean_init::core_data::init::data::to_string::name::to_string_with_sep_no_tokens as spec;
    let st = |o: lean_obj::Obj| LString::from_obj(o).as_str().to_string();
    let n = Name::num(name(&["a", "b c"]), Nat::small(3));
    assert_eq!(
        st(spec(&s(".").into_obj(), 1, n.clone().into_obj())),
        "a.«b c».3"
    );
    assert_eq!(
        st(spec(&s(".").into_obj(), 0, n.clone().into_obj())),
        "a.b c.3"
    );
    assert_eq!(
        st(spec(&s("::").into_obj(), 1, name(&["x", "y"]).into_obj())),
        "x::y"
    );
    assert_eq!(
        st(spec(&s(".").into_obj(), 1, Name::anonymous().into_obj())),
        "[anonymous]"
    );
    assert_eq!(
        st(spec(
            &s(".").into_obj(),
            1,
            Name::num(Name::anonymous(), Nat::small(7)).into_obj()
        )),
        "7"
    );
}

/// spec 002 FR29: `Bool.toNat`, `Option.isNone`, `compareOn` and the `Ord Bool`/`Ord Nat`
/// lambdas (`Ordering` as its constructor index), as Lean computes them.
#[test]
fn small_init_functions_match_lean() {
    use lean_types::init::data::ord::basic::Ord;
    use slean_init::core_data::init::data::{bool as b, option::basic as o, ord::basic as ord};
    assert_eq!(
        (
            b::bool_to_nat(true).to_string(),
            b::bool_to_nat(false).to_string()
        ),
        ("1".into(), "0".into())
    );
    assert!(o::option_is_none(&lean_types::Option::none()));
    assert!(!o::option_is_none(&lean_types::Option::some(
        Nat::small(1).into_obj()
    )));
    assert_eq!(
        (
            ord::inst_ord_bool_lam(0, 1),
            ord::inst_ord_bool_lam(1, 1),
            ord::inst_ord_bool_lam(1, 0)
        ),
        (0, 1, 2)
    );
    let n = |x: u64| Nat::from_u64(x).into_obj();
    assert_eq!(
        (
            ord::inst_ord_nat_lam(&n(2), &n(3)),
            ord::inst_ord_nat_lam(&n(3), &n(3)),
            ord::inst_ord_nat_lam(&n(4), &n(3))
        ),
        (0, 1, 2)
    );
    let cmp = Closure::from_fn(2, |a| {
        let (x, y) = (nat_of(&a[0]), nat_of(&a[1]));
        lean_obj::Obj::boxed((x.cmp(&y) as i8 + 1) as usize)
    });
    let neg = Closure::from_fn(1, |a| Nat::from_u64(100 - nat_of(&a[0])).into_obj());
    // compareOn (100 - ·) 3 5 compares 97 with 95: gt.
    assert_eq!(
        ord::compare_on(Ord::from_obj(cmp.into_obj()), neg.into_obj(), n(3), n(5)),
        2
    );
}

/// spec 002 FR29: Init.Core's `flip` and `BEq (α × β)`'s lambda, and Init.Data.String's
/// `List.asString`, `String.toSlice`, `String.decLE` and the `min`/`max` lambdas.
#[test]
fn core_and_string_functions_match_lean() {
    use lean_types::init::data::string::defs::SliceApi;
    use slean_init::core_data::init::core as c;
    use slean_init::core_data::init::data::string::{bootstrap, compare, defs};
    let n = |x: u64| Nat::from_u64(x).into_obj();
    let sub = Closure::from_fn(2, |a| {
        Nat::from_u64(nat_of(&a[0]) - nat_of(&a[1])).into_obj()
    });
    // flip (· - ·) 3 10 = 10 - 3
    assert_eq!(nat_of(&c::flip(sub.into_obj(), n(3), n(10))), 7);
    let pr = |a: u64, b: u64| Prod::<lean_obj::Obj, lean_obj::Obj>::new(n(a), n(b)).into_obj();
    let beq = || nat_beq().into_obj();
    assert_eq!(c::inst_beq_prod_lam(beq(), beq(), pr(1, 2), pr(1, 2)), 1);
    assert_eq!(c::inst_beq_prod_lam(beq(), beq(), pr(1, 2), pr(1, 3)), 0);
    let chars = List::from_vec(
        ['a', 'é', 'z']
            .iter()
            .map(|&ch| lean_types::Boxed::new(ch as u32))
            .collect(),
    );
    assert_eq!(bootstrap::list_as_string(chars).as_str(), "aéz");
    let sl = defs::string_to_slice(s("héllo"));
    assert_eq!(
        (sl.str().as_str(), nat_of(sl.end_exclusive().as_obj())),
        ("héllo", 6)
    );
    assert!(compare::string_dec_le(&s("ab"), &s("b")));
    assert!(!compare::string_dec_le(&s("b"), &s("ab")));
    let (b, ab) = (s("b").into_obj(), s("ab").into_obj());
    assert_eq!(
        LString::from_obj(compare::string_min_lam(&b, &ab)).as_str(),
        "ab"
    );
    assert_eq!(
        LString::from_obj(compare::string_max_lam(&b, &ab)).as_str(),
        "b"
    );
}

/// spec 002 FR29: Init.Data.List.Control's `forM`, `anyM` (stopping at the first `true`) and
/// `mapM.loop` run their effects in order through the monad; `List.toString` is `[a, b, c]`;
/// `Array.instFunctor`'s `mapConst` and the coercion lambda.
#[test]
fn list_control_and_small_lambdas_match_lean() {
    use slean_init::core_data::init::coe::coe_apply_lam;
    use slean_init::core_data::init::data::array::basic::array_inst_functor_map_const_lam;
    use slean_init::core_data::init::data::list::control as lc;
    use slean_init::core_data::init::data::to_string::extra::list_to_string;
    let l = List::from_vec([3u64, 1, 4].map(|x| Nat::from_u64(x).into_obj()).to_vec());
    let f = Closure::from_fn(1, |a| tell(nat_of(&a[0]), lean_obj::Obj::boxed(0)));
    let (_, log) = run(lc::list_for_m(writer(), l.clone(), f.into_obj()));
    assert_eq!(log, vec![3, 1, 4]);
    // anyM (· == 1) logs 3 then 1 and stops.
    let p = Closure::from_fn(1, |a| {
        let x = nat_of(&a[0]);
        tell(x, lean_types::Boxed::new(x == 1).into_obj())
    });
    let (v, log) = run(lc::list_any_m(writer(), p.into_obj(), l.clone()));
    assert_eq!((v.unbox(), log), (Some(1), vec![3, 1]));
    let double = Closure::from_fn(1, |a| {
        tell(nat_of(&a[0]), Nat::from_u64(2 * nat_of(&a[0])).into_obj())
    });
    let (v, log) = run(lc::list_map_m_loop(
        writer(),
        double.into_obj(),
        l.clone(),
        List::nil(),
    ));
    let v: Vec<u64> = List::<lean_obj::Obj>::from_obj(v)
        .iter()
        .map(nat_of)
        .collect();
    assert_eq!((v, log), (vec![6, 2, 8], vec![3, 1, 4]));
    let ts = lean_types::init::data::to_string::basic::ToString::<lean_obj::Obj>::from_obj(
        Closure::from_fn(1, |a| s(&nat_of(&a[0]).to_string()).into_obj()).into_obj(),
    );
    assert_eq!(list_to_string(ts.clone(), l.clone()).as_str(), "[3, 1, 4]");
    assert_eq!(list_to_string(ts.clone(), List::nil()).as_str(), "[]");
    let arr = LArray::from_vec(vec![Nat::small(1).into_obj(), Nat::small(2).into_obj()]).into_obj();
    let consts = LArray::<lean_obj::Obj>::from_obj(array_inst_functor_map_const_lam(
        Nat::small(9).into_obj(),
        arr,
    ));
    assert_eq!(consts.iter().map(nat_of).collect::<Vec<_>>(), vec![9, 9]);
    let succ = Closure::from_fn(1, |a| Nat::from_u64(nat_of(&a[0]) + 1).into_obj());
    assert_eq!(
        nat_of(&coe_apply_lam(succ.into_obj(), Nat::small(41).into_obj())),
        42
    );
}

/// spec 002 FR29: `Name.mkStr5`…`mkStr8`, `SourceInfo.getTrailing?`, `withTheReader` (the
/// instance's `withReader`) and `evalOptPrio` (1000 without a priority).
#[test]
fn bootstrap_prelude_helpers_match_lean() {
    use lean_types::init::prelude::{PosRaw, State, StateApi, SubstringRaw};
    let a = || s("a");
    assert_eq!(
        show(&p::name_mk_str5(a(), s("b"), s("c"), s("d"), s("e"))),
        "a.b.c.d.e"
    );
    assert_eq!(
        show(&p::name_mk_str8(
            a(),
            s("b"),
            s("c"),
            s("d"),
            s("e"),
            s("f"),
            s("g"),
            s("h")
        )),
        "a.b.c.d.e.f.g.h"
    );
    let pos = |i: usize| PosRaw::mk(Nat::small(i));
    let src = s("ab  ");
    let sub = |b: usize, e: usize| SubstringRaw::mk(src.clone(), pos(b), pos(e));
    let orig = SourceInfo::original(sub(0, 0), pos(0), sub(2, 4), pos(2));
    assert!(p::source_info_get_trailing_q(&orig).get().is_some());
    assert!(
        p::source_info_get_trailing_q(&SourceInfo::none())
            .get()
            .is_none()
    );
    // withReader applies the function to the context: here `x` is the context itself.
    let with_reader = Closure::from_fn(3, |a| {
        let (f, x) = (a[1].clone(), a[2].clone());
        Closure::cast_ref(&f).apply1(x)
    });
    let inc = Closure::from_fn(1, |a| Nat::from_u64(nat_of(&a[0]) + 1).into_obj());
    let r = p::with_the_reader(
        lean_types::init::prelude::MonadWithReaderOf::from_obj(with_reader.into_obj()),
        inc.into_obj(),
        Nat::small(4).into_obj(),
    );
    assert_eq!(nat_of(&r), 5);
    let st = || State::mk(Nat::small(0), List::nil(), List::nil());
    let r = d::eval_opt_prio(lean_types::Option::none(), &macro_ctx(0, 64), st()).into_obj();
    let c = r.ctor().expect("a result");
    assert_eq!((c.tag(), nat_of(c.field(0))), (0, 1000));
}

/// spec 002 FR29: the public literal-decoder helpers agree with stock Lean v4.36.0
/// (`decodeQuotedChar "\\n" ⟨1⟩ = some ('\n', ⟨2⟩)`, `decodeStringGap "\\\n  x" ⟨1⟩ = some ⟨4⟩`, ...),
/// and `setHeadInfoAux`/`setTailInfoAux` find no token in an empty node.
#[test]
fn literal_decoder_helpers_match_lean() {
    use lean_types::BoxedApi;
    use lean_types::init::prelude::{PosRaw, PosRawApi};
    let pos = |i: usize| PosRaw::mk(Nat::small(i));
    let qc = |src: &str| {
        d::syntax_decode_quoted_char(&s(src), &pos(1))
            .get()
            .map(|p| {
                (
                    char::from_u32(p.fst().get()).unwrap(),
                    nat_of(p.snd().byte_idx().as_obj()),
                )
            })
    };
    assert_eq!(qc("\\n"), Some(('\n', 2)));
    assert_eq!(qc("\\x41"), Some(('A', 4)));
    assert_eq!(qc("\\q"), None);
    let cl = |src: &str| {
        d::syntax_decode_char_lit(&s(src))
            .get()
            .map(|c| char::from_u32(c.get()).unwrap())
    };
    assert_eq!((cl("'a'"), cl("'\\t'")), (Some('a'), Some('\t')));
    let lit = d::syntax_decode_str_lit_aux(s("\"ab\\n\""), pos(1), s(""));
    assert_eq!(
        lit.get().map(|x| x.as_str().to_string()),
        Some("ab\n".to_string())
    );
    let gap = d::syntax_decode_string_gap(s("\\\n  x"), &pos(1));
    assert_eq!(gap.get().map(|p| nat_of(p.byte_idx().as_obj())), Some(4));
    let empty = Syntax::node(SourceInfo::none(), name(&["k"]), LArray::from_vec(vec![]));
    assert!(
        d::syntax_set_head_info_aux(SourceInfo::none(), empty.clone())
            .get()
            .is_none()
    );
    assert!(
        d::syntax_set_tail_info_aux(SourceInfo::none(), empty)
            .get()
            .is_none()
    );
}

/// spec 002 FR29: `Substring.Raw`'s exported implementations agree with stock Lean v4.36.0 on
/// `"héllo world".toRawSubstring` (drop, isEmpty, get, prev, front, extract, all, takeWhile, ==,
/// nextn, repair, substrEq).
#[test]
fn substring_impls_match_lean() {
    use lean_types::init::prelude::{PosRaw, PosRawApi, SubstringRaw, SubstringRawApi};
    use slean_init::core_data::init::data::string::substring as sb;
    let ss = || p::string_to_raw_substring(s("héllo world"));
    let pos = |i: usize| PosRaw::mk(Nat::small(i));
    let st = |x: SubstringRaw| sb::substring_to_string_impl(x).as_str().to_string();
    let idx = |p: PosRaw| nat_of(p.byte_idx().as_obj());
    assert_eq!(
        st(sb::substring_drop_impl(ss(), Nat::small(2))),
        "llo world"
    );
    assert!(!sb::substring_is_empty_impl(ss()));
    assert_eq!(
        char::from_u32(sb::substring_get_impl(ss(), pos(1))),
        Some('é')
    );
    assert_eq!(idx(sb::substring_prev_impl(ss(), pos(3))), 1);
    assert_eq!(char::from_u32(sb::substring_front_impl(ss())), Some('h'));
    assert_eq!(st(sb::substring_extract_impl(ss(), pos(1), pos(5))), "éll");
    // Char.isAlpha: ASCII letters only.
    let is_alpha = || {
        Closure::from_fn(1, |a| {
            let c = char::from_u32(a[0].unbox().unwrap() as u32).unwrap();
            lean_types::Boxed::new(c.is_ascii_alphabetic()).into_obj()
        })
        .into_obj()
    };
    assert!(!sb::substring_all_impl(ss(), is_alpha()));
    assert_eq!(st(sb::substring_take_while_impl(ss(), is_alpha())), "h");
    assert!(sb::substring_beq_impl(ss(), ss()));
    assert!(!sb::substring_beq_impl(
        ss(),
        p::string_to_raw_substring(s("héllo"))
    ));
    assert_eq!(idx(sb::substring_nextn(&ss(), Nat::small(3), pos(0))), 4);
    let bad = SubstringRaw::mk(s("abc"), pos(1), pos(7));
    assert_eq!(idx(sb::substring_repair(bad).stop_pos().clone()), 3);
    assert!(sb::string_pos_raw_substr_eq(
        &s("xabc"),
        pos(1),
        &s("abcd"),
        pos(0),
        &Nat::small(3)
    ));
}

/// spec 002 FR29: the exported `String.Internal` implementations of Init.Data.String's TakeDrop,
/// Search, Defs, Iterate and PosRaw agree with stock Lean v4.36.0 (`dropImpl "hé" 9` is empty,
/// `frontImpl ""` is `'A'`, `posOfImpl "héllo" 'z'` is the end, ...).
#[test]
fn string_internal_impls_match_lean() {
    use lean_types::init::prelude::{PosRaw, PosRawApi};
    use slean_init::core_data::init::data::string::{
        defs, iterate, pos_raw, search, take_drop as td,
    };
    let st = |x: LString| x.as_str().to_string();
    let pos = |i: usize| PosRaw::mk(Nat::small(i));
    let idx = |p: PosRaw| nat_of(p.byte_idx().as_obj());
    assert_eq!(st(td::string_drop_impl(s("héllo"), Nat::small(2))), "llo");
    assert_eq!(st(td::string_drop_impl(s("hé"), Nat::small(9))), "");
    assert_eq!(
        st(td::string_drop_right_impl(s("héllo"), Nat::small(2))),
        "hél"
    );
    assert!(td::string_is_prefix_of_impl(s("hé"), s("héllo")));
    assert_eq!(st(td::string_trim_impl(s(" \t a b \n"))), "a b");
    let is_a = Closure::from_fn(1, |a| {
        lean_types::Boxed::new(a[0].unbox() == Some('a' as usize)).into_obj()
    });
    assert_eq!(
        idx(td::string_next_while_impl(
            s("aaéb"),
            is_a.into_obj(),
            pos(0)
        )),
        2
    );
    assert_eq!(idx(search::string_pos_of_impl(s("héllo"), 'l')), 3);
    assert_eq!(idx(search::string_pos_of_impl(s("héllo"), 'z')), 6);
    assert!(search::string_contains_impl(s("héllo"), 'é'));
    let is_upper = Closure::from_fn(1, |a| {
        let c = char::from_u32(a[0].unbox().unwrap() as u32).unwrap();
        lean_types::Boxed::new(c.is_ascii_uppercase()).into_obj()
    });
    assert!(!search::string_any_impl(s("héllo"), is_upper.into_obj()));
    assert_eq!(
        (
            search::string_front_impl(s("")),
            search::string_front_impl(s("é"))
        ),
        ('A', 'é')
    );
    assert_eq!(
        st(defs::string_pushn_impl(s("a"), 'é', Nat::small(3))),
        "aééé"
    );
    assert!(defs::string_is_empty_impl(s("")));
    let dot = Closure::from_fn(2, |a| {
        let acc = LString::from_obj(a[0].clone());
        let c = char::from_u32(a[1].unbox().unwrap() as u32).unwrap();
        LString::new(&format!("{}{c}.", acc.as_str())).into_obj()
    });
    assert_eq!(
        st(iterate::string_foldl_impl(dot.into_obj(), s(""), s("ab"))),
        "a.b."
    );
    assert_eq!(idx(pos_raw::string_pos_min_impl(pos(3), pos(5))), 3);
    assert_eq!(idx(pos_raw::string_pos_sub_impl(pos(3), pos(5))), 0);
}

/// spec 002 FR29: `Raw₀.contains`, `insertIfNew` (an existing key keeps its value),
/// `Const.get?` and `filter` agree with the `HashMap` operations Lean defines over them;
/// `numBucketsForCapacity 10` is 13.
#[test]
fn raw0_operations_match_hash_map() {
    use slean_init::core_data::lean_std::data::d_hash_map::internal::defs as rd;
    let (beq, hash) = (nat_beq(), nat_hashable());
    let n = |x: u64| Nat::from_u64(x).into_obj();
    let mut m = hm::hash_map_empty_with_capacity(&beq, &hash, &Nat::small(4)).into_obj();
    for (k, v) in [(5u64, 1u64), (3, 2), (5, 3), (9, 4)] {
        m = rd::raw0_insert_if_new(beq.clone(), hash.clone(), m, n(k), n(v));
    }
    assert!(rd::raw0_contains(beq.clone(), hash.clone(), &m, n(9)));
    assert!(!rd::raw0_contains(beq.clone(), hash.clone(), &m, n(7)));
    assert_eq!(
        rd::raw0_const_get_q(beq.clone(), hash.clone(), &m, n(5))
            .get()
            .map(nat_of),
        Some(1)
    );
    let odd_key = Closure::from_fn(2, |a| {
        lean_types::Boxed::new(nat_of(&a[0]) % 2 == 1).into_obj()
    });
    let f = rd::raw0_filter(odd_key.into_obj(), m.clone());
    let keys: Vec<u64> = hm::hash_map_keys(
        &beq,
        &hash,
        lean_types::lean_std::data::hash_map::basic::HashMap::from_obj(f),
    )
    .iter()
    .map(nat_of)
    .collect();
    let mut sorted = keys.clone();
    sorted.sort();
    assert_eq!(sorted, vec![3, 5, 9]);
    assert_eq!(
        rd::num_buckets_for_capacity(&Nat::small(10)).to_string(),
        "13"
    );
}

/// spec 002 FR29: `Char.quoteCore` (a `'` escaped only outside strings), `Nat.superDigitChar`,
/// `Nat.toSuperDigitsAux`, `reprStr`, the list basics (`reverse`, `appendTR`, `isEmpty`,
/// `range`) and `Name.toStringWithSep` as Lean defines them.
#[test]
fn repr_list_and_name_basics_match_lean() {
    use lean_types::BoxedApi;
    use slean_init::core_data::init::data::list::basic as lb;
    use slean_init::core_data::init::data::repr as r;
    use slean_init::core_data::init::data::to_string::name::name_to_string_with_sep;
    assert_eq!(r::char_quote_core('\'', false).as_str(), "\\'");
    assert_eq!(r::char_quote_core('\'', true).as_str(), "'");
    assert_eq!(r::char_quote_core('\u{1}', true).as_str(), "\\x01");
    assert_eq!(
        (
            r::nat_super_digit_char(&Nat::small(3)),
            r::nat_super_digit_char(&Nat::small(12))
        ),
        ('³', '*')
    );
    let sd: String = r::nat_to_super_digits_aux(Nat::small(105), List::nil())
        .iter()
        .map(|c| char::from_u32(c.get()).unwrap())
        .collect();
    assert_eq!(sd, "¹⁰⁵");
    let repr_nat = lean_types::init::data::repr::Repr::<lean_obj::Obj>::mk(
        Closure::from_fn(2, |a| {
            Format::text(s(&nat_of(&a[0]).to_string())).into_obj()
        })
        .into_obj(),
    );
    assert_eq!(
        r::repr_str(repr_nat, Nat::small(42).into_obj()).as_str(),
        "42"
    );
    let l = |xs: &[u64]| List::from_vec(xs.iter().map(|&x| Nat::from_u64(x).into_obj()).collect());
    let v = |x: List<lean_obj::Obj>| x.iter().map(nat_of).collect::<Vec<_>>();
    assert_eq!(v(lb::list_reverse(l(&[1, 2, 3]))), vec![3, 2, 1]);
    assert_eq!(v(lb::list_append_tr(l(&[1, 2]), l(&[3]))), vec![1, 2, 3]);
    assert!(lb::list_is_empty(&l(&[])) && !lb::list_is_empty(&l(&[1])));
    let range: Vec<u64> = lb::list_range(Nat::small(4))
        .iter()
        .map(|n| n.to_u64().unwrap())
        .collect();
    assert_eq!(range, vec![0, 1, 2, 3]);
    let no_tokens = Closure::from_fn(1, |_| lean_types::Boxed::new(false).into_obj());
    assert_eq!(
        name_to_string_with_sep(&s("::"), true, name(&["a", "b c"]), no_tokens.into_obj()).as_str(),
        "a::«b c»"
    );
}

/// spec 002 FR29: `String.Slice.isNat` (underscores only between digits), `toNat!` and
/// `trimAscii` as Lean's docstring examples say.
#[test]
fn slice_numbers_and_trim_match_lean() {
    use lean_types::init::data::string::defs::SliceApi;
    use slean_init::core_data::init::data::string::{defs::string_to_slice, slice as sl};
    let sl_of = |t: &str| string_to_slice(s(t));
    assert!(sl::slice_is_nat(&sl_of("1_000")));
    assert!(
        !sl::slice_is_nat(&sl_of("_1"))
            && !sl::slice_is_nat(&sl_of("1_"))
            && !sl::slice_is_nat(&sl_of(""))
    );
    assert!(!sl::slice_is_nat(&sl_of("-587")) && !sl::slice_is_nat(&sl_of("0xff")));
    assert_eq!(
        sl::slice_to_nat_bang(&sl_of("100_000_000")).to_string(),
        "100000000"
    );
    let t = sl::slice_trim_ascii(sl_of("  ab \n"));
    assert_eq!(
        (
            nat_of(t.start_inclusive().as_obj()),
            nat_of(t.end_exclusive().as_obj())
        ),
        (2, 4)
    );
    let e = sl::slice_trim_ascii(sl_of("   "));
    assert_eq!(
        nat_of(e.start_inclusive().as_obj()),
        nat_of(e.end_exclusive().as_obj())
    );
}

/// spec 002 FR29: `List.forIn'.loop` runs `f` on each element through the monad until a `done`
/// step, and its continuation lambda goes on after `yield`.
#[test]
fn list_for_in_loop_stops_at_done() {
    use lean_types::init::core::{ForInStep, ForInStepApi};
    use slean_init::core_data::init::data::list::control as lc;
    let l = List::from_vec(
        [3u64, 1, 4, 1]
            .map(|x| Nat::from_u64(x).into_obj())
            .to_vec(),
    );
    // f a _ b: log a; done (b + 100) at 4, else yield (b + a).
    let f = Closure::from_fn(3, |a| {
        let (x, b) = (nat_of(&a[0]), nat_of(&a[2]));
        let step: ForInStep<lean_obj::Obj> = if x == 4 {
            ForInStep::done(Nat::from_u64(b + 100).into_obj())
        } else {
            ForInStep::r#yield(Nat::from_u64(b + x).into_obj())
        };
        tell(x, step.into_obj())
    });
    let (v, log) = run(lc::list_for_in_prime_loop(
        writer(),
        &l,
        f.into_obj(),
        &l,
        Nat::small(0).into_obj(),
    ));
    assert_eq!((nat_of(&v), log), (104, vec![3, 1, 4]));
}

/// spec 002 FR29: the bucket helpers the hash maps' compiled code calls: `AssocList.length`,
/// `AssocList.filter.go` (kept entries consed onto the accumulator, so reversed), `computeSize`'s
/// step, `Raw₀.filter`'s step, `Raw₀.expand.go` (every entry reinserted, none lost) and
/// `HashMap.toArray`'s push step.
#[test]
fn hash_map_bucket_helpers_match_lean() {
    use lean_types::lean_std::data::d_hash_map::internal::assoc_list::basic::{
        AssocList, AssocListApi,
    };
    use slean_init::core_data::lean_std::data::d_hash_map::internal::{
        assoc_list::basic as al, defs as rd,
    };
    use slean_init::core_data::lean_std::data::hash_map::basic as hmb;
    let n = |x: u64| Nat::from_u64(x).into_obj();
    let bucket = |xs: &[u64]| {
        xs.iter()
            .rev()
            .fold(AssocList::<lean_obj::Obj, lean_obj::Obj>::nil(), |t, &k| {
                AssocList::cons(n(k), n(k * 10), t)
            })
    };
    let keys = |l: &AssocList<lean_obj::Obj, lean_obj::Obj>| {
        let mut out = vec![];
        let mut l = l.clone();
        while let lean_types::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListView::Cons { key, tail, .. } = l.view() {
            out.push(nat_of(key));
            let t = tail.clone();
            l = t;
        }
        out
    };
    assert_eq!(
        nat_of(al::assoc_list_length(&bucket(&[1, 2, 3])).as_obj()),
        3
    );
    let odd = Closure::from_fn(2, |a| {
        lean_types::Boxed::new(nat_of(&a[0]) % 2 == 1).into_obj()
    });
    let kept = al::assoc_list_filter_go(
        odd.clone().into_obj(),
        AssocList::nil(),
        bucket(&[1, 2, 3, 5]),
    );
    assert_eq!(keys(&kept), vec![5, 3, 1]);
    let f = rd::raw0_filter_lam_0(odd.into_obj(), bucket(&[1, 2, 3]).into_obj());
    assert_eq!(keys(&AssocList::from_obj(f)), vec![3, 1]);
    assert_eq!(
        nat_of(&rd::compute_size_lam_0(&n(4), &bucket(&[7, 8]).into_obj())),
        6
    );
    let source = lean_obj::LArray::from_vec(vec![bucket(&[1, 2]), bucket(&[3])]);
    let target = lean_types::init::prelude::Subtype::from_obj(
        lean_obj::LArray::from_vec(vec![AssocList::<lean_obj::Obj, lean_obj::Obj>::nil(); 4])
            .into_obj(),
    );
    let out = rd::raw0_expand_go(nat_hashable(), Nat::small(0), source, target);
    let out = lean_obj::LArray::<AssocList<lean_obj::Obj, lean_obj::Obj>>::from_obj(out.into_obj());
    let mut all: Vec<u64> = out.iter().flat_map(|b| keys(b)).collect();
    all.sort();
    assert_eq!(all, vec![1, 2, 3]);
    let arr = hmb::hash_map_to_array_lam_0(
        lean_obj::LArray::<lean_obj::Obj>::new().into_obj(),
        n(1),
        n(2),
    );
    assert_eq!(lean_obj::LArray::<lean_obj::Obj>::from_obj(arr).len(), 1);
}

/// spec 002 FR29: Init.Meta.Defs' private literal decoders as compiled code calls them
/// (`decodeHexDigit`, `decodeHexLitAux`, `decodeDecimalLitAux`, `splitNameLitAux` with its
/// components last first) and Init.Data.String.Extra's `findLeadingSpacesSize` and
/// `removeNumLeadingSpaces`.
#[test]
fn meta_decoders_and_leading_spaces_match_lean() {
    use lean_types::init::prelude::{PosRaw, PosRawApi, SubstringRawApi};
    use slean_init::core_data::init::data::string::extra as ex;
    use slean_init::core_data::init::meta::defs as d;
    let p0 = PosRaw::mk(Nat::small(0));
    let hd = d::syntax_decode_hex_digit(&s("a1"), &p0);
    let (v, j) = hd
        .get()
        .map(|pr| {
            (
                nat_of(pr.fst().as_obj()),
                nat_of(pr.snd().byte_idx().as_obj()),
            )
        })
        .unwrap();
    assert_eq!((v, j), (10, 1));
    assert!(d::syntax_decode_hex_digit(&s("x"), &p0).get().is_none());
    assert_eq!(
        d::syntax_decode_hex_lit_aux(&s("ff_1"), p0.clone(), Nat::small(0))
            .get()
            .map(|n| n.to_string()),
        Some("4081".into())
    );
    assert_eq!(
        d::syntax_decode_decimal_lit_aux(&s("1_234"), p0.clone(), Nat::small(0))
            .get()
            .map(|n| n.to_string()),
        Some("1234".into())
    );
    assert!(
        d::syntax_decode_decimal_lit_aux(&s("12a"), p0.clone(), Nat::small(0))
            .get()
            .is_none()
    );
    let ss = slean_init::core_data::init::prelude::string_to_raw_substring(s("a.«b c».3"));
    let parts: Vec<String> = d::syntax_split_name_lit_aux(ss, List::nil())
        .iter()
        .map(|p| {
            let t = p.str().as_str().to_string();
            let (b, e) = (
                nat_of(p.start_pos().byte_idx().as_obj()) as usize,
                nat_of(p.stop_pos().byte_idx().as_obj()) as usize,
            );
            t[b..e].to_string()
        })
        .collect();
    assert_eq!(parts, vec!["3", "«b c»", "a"]);
    assert_eq!(
        nat_of(ex::string_find_leading_spaces_size(s("x\n  a\n    b")).as_obj()),
        2
    );
    assert_eq!(
        ex::string_remove_num_leading_spaces(Nat::small(2), &s("  a\n    b")).as_str(),
        "a\n  b"
    );
}

/// spec 002 FR29: the name printer's private helpers as compiled code calls them
/// (`needsNoEscapeAsciiRest`, `maybeEscape`, `maybePseudoSyntax`, `toString`'s specialized
/// `toStringWithToken`) and Init.Meta.Defs' copies agree with `Name.toString`.
#[test]
fn name_printer_helpers_match_lean() {
    use slean_init::core_data::init::data::to_string::name as nm;
    use slean_init::core_data::init::meta::defs as d;
    assert!(nm::name_needs_no_escape_ascii_rest(
        &s("ab_1"),
        Nat::small(0)
    ));
    assert!(!nm::name_needs_no_escape_ascii_rest(
        &s("a b"),
        Nat::small(0)
    ));
    assert!(nm::name_needs_no_escape_ascii_rest(
        &s("a b"),
        Nat::small(9)
    ));
    assert_eq!(
        nm::name_maybe_escape(true, s("b c"), false).as_str(),
        "«b c»"
    );
    assert_eq!(nm::name_maybe_escape(true, s("bc"), true).as_str(), "«bc»");
    assert_eq!(
        nm::name_maybe_escape(false, s("b c"), false).as_str(),
        "b c"
    );
    assert!(nm::name_maybe_pseudo_syntax(&name(&["_"])));
    assert!(nm::name_maybe_pseudo_syntax(&name(&["#1", "x"])));
    assert!(!nm::name_maybe_pseudo_syntax(&name(&["a"])));
    let n = name(&["a", "b c"]);
    let t = nm::name_to_string_with_token_no_tokens(n.clone().into_obj(), 1);
    assert_eq!(LString::from_obj(t).as_str(), "a.«b c»");
    let t = d::meta_name_to_string_with_token_no_tokens(n.into_obj(), 1);
    assert_eq!(LString::from_obj(t).as_str(), "a.«b c»");
}

/// spec 002 FR29: String.Slice's position functions on `"héllo"`'s slice (offsets: h 0, é 1-2,
/// l 3, l 4, o 5, end 6) and `Pos.Raw.substrEq.loop`.
#[test]
fn slice_positions_match_lean() {
    use lean_types::init::data::string::defs::SlicePos;
    use lean_types::init::prelude::{PosRaw, PosRawApi};
    use slean_init::core_data::init::data::string::{
        defs::string_to_slice, find_pos as fp, slice as sl, substring as sb,
    };
    let sc = string_to_slice(s("héllo"));
    let p = |i: usize| SlicePos::from_obj(Nat::small(i).into_obj());
    let off = |p: SlicePos| nat_of(p.as_obj());
    let raw = |i: usize| PosRaw::mk(Nat::small(i));
    assert_eq!(
        sl::slice_pos_get_q(&sc, &p(1)).get().map(|c| c.get()),
        Some('é' as u32)
    );
    assert!(sl::slice_pos_get_q(&sc, &p(6)).get().is_none());
    assert_eq!(off(sl::slice_pos_next(&sc, &p(1))), 3);
    assert!(sl::slice_pos_next_q(&sc, &p(6)).get().is_none());
    assert_eq!(off(sl::slice_pos_nextn(&sc, p(0), Nat::small(2))), 3);
    assert_eq!(off(sl::slice_pos_nextn(&sc, p(0), Nat::small(99))), 6);
    assert!(!sl::pos_raw_is_valid_for_slice(&sc, &raw(2)));
    assert!(
        sl::pos_raw_is_valid_for_slice(&sc, &raw(3))
            && sl::pos_raw_is_valid_for_slice(&sc, &raw(6))
    );
    // a slice walked character by character: each step decodes one character (1 to 4 bytes),
    // whatever follows it
    let long = format!("{}é€😀z", "ab".repeat(5000));
    let sl_long = string_to_slice(s(&long));
    let (mut i, mut got) = (0usize, String::new());
    while let Some(c) = sl::slice_pos_get_q(&sl_long, &p(i)).get() {
        got.push(char::from_u32(c.get()).unwrap());
        i = off(sl::slice_pos_next(&sl_long, &p(i))) as usize;
    }
    assert_eq!(got, long);
    assert_eq!(i, long.len());
    assert_eq!(
        sl::slice_pos_get_q(&sl_long, &p(10002))
            .get()
            .map(|c| c.get()),
        Some('€' as u32)
    );
    // not a character's start (inside `é`): 'A', as before
    assert_eq!(
        sl::slice_pos_get_q(&sl_long, &p(10001))
            .get()
            .map(|c| c.get()),
        Some('A' as u32)
    );
    assert_eq!(off(fp::slice_pos_le(&sc, raw(2))), 1);
    assert_eq!(off(fp::slice_pos_le(&sc, raw(99))), 6);
    assert_eq!(off(fp::slice_pos_prevn(&sc, p(5), Nat::small(2))), 3);
    assert_eq!(off(fp::slice_pos_prevn(&sc, p(3), Nat::small(1))), 1);
    assert_eq!(off(fp::slice_pos_prevn(&sc, p(3), Nat::small(9))), 0);
    assert!(sb::string_pos_raw_substr_eq_loop(
        &s("héllo"),
        &s("xhéllo"),
        raw(0),
        raw(1),
        &raw(6)
    ));
    assert!(!sb::string_pos_raw_substr_eq_loop(
        &s("héllo"),
        &s("xhello"),
        raw(0),
        raw(1),
        &raw(6)
    ));
}

/// spec 002 FR29: `SepArray.getElems` (every other entry from the first) and
/// `Substring.Raw.toName` (a name literal's name, anonymous otherwise).
#[test]
fn sep_array_elems_and_substring_to_name_match_lean() {
    use lean_types::init::prelude::{SepArray, SepArrayApi};
    use slean_init::core_data::init::meta::defs as d;
    use slean_init::core_data::init::prelude as p;
    let a = |t: &str| p::mk_atom(s(t));
    let sa = SepArray::mk(lean_obj::LArray::from_vec(vec![
        a("x"),
        a(","),
        a("y"),
        a(","),
        a("z"),
    ]));
    let elems = d::sep_array_get_elems(&s(","), &sa);
    assert_eq!(elems.len(), 3);
    let n = d::substring_raw_to_name(p::string_to_raw_substring(s("a.«b c»")));
    assert_eq!(n, name(&["a", "b c"]));
    let bad = d::substring_raw_to_name(p::string_to_raw_substring(s("a..b")));
    assert_eq!(bad, Name::anonymous());
}

/// spec 002 FR29: Init.Prelude's instance builders build their dictionaries from paps of the
/// instances' lambdas: `EStateM.instMonad`'s `pure`, `instBEqOfDecidableEq`'s `beq`,
/// `instMonadRefOfMonadLiftOfMonadFunctor`'s lifted `getRef` and `withRef`, and
/// `ReaderT.instMonad`'s `pure` and `bind` over a hand-built identity monad.
#[test]
fn instance_builders_match_lean() {
    use lean_obj::Obj;
    use slean_init::core_data::init::prelude as p;
    let field = |o: &Obj, i: usize| o.ctor().unwrap().field(i).clone();
    let n = |x: u64| Nat::from_u64(x).into_obj();
    let e = || Obj::boxed(0);
    // EStateM.instMonad: `pure a s = .ok a s`.
    let m = p::e_state_m_inst_monad().into_obj();
    let pure = field(&field(&m, 0), 1);
    let r = Closure::cast_ref(&pure).apply(vec![e(), n(5), n(9)]);
    let c = r.ctor().unwrap();
    assert_eq!(
        (
            c.tag(),
            nat_of(&c.field(0).clone()),
            nat_of(&c.field(1).clone())
        ),
        (0, 5, 9)
    );
    // instBEqOfDecidableEq over `Nat.decEq`.
    let dec_eq = Closure::from_fn(2, |a| {
        lean_types::Boxed::new(nat_of(&a[0]) == nat_of(&a[1])).into_obj()
    });
    let beq = p::inst_beq_of_decidable_eq(dec_eq.into_obj()).into_obj();
    assert_eq!(Closure::cast_ref(&beq).apply2(n(3), n(3)).unbox(), Some(1));
    assert_eq!(Closure::cast_ref(&beq).apply2(n(3), n(4)).unbox(), Some(0));
    // MonadRef lifted through an identity `monadLift` and `monadMap`.
    let lift = Closure::from_fn(2, |a| a[1].clone()).into_obj();
    let map = Closure::from_fn(3, |a| {
        Closure::cast_ref(&a[1]).apply2(Obj::boxed(0), a[2].clone())
    })
    .into_obj();
    let with_ref = Closure::from_fn(3, |a| {
        lean_types::Prod::<Obj, Obj>::new(a[1].clone(), a[2].clone()).into_obj()
    })
    .into_obj();
    let r = Obj::new_ctor(0, [n(42), with_ref], 0).finish();
    let d = p::inst_monad_ref_of_monad_lift_of_monad_functor(lift, map, r);
    assert_eq!(nat_of(&field(&d, 0)), 42);
    let pr = Closure::cast_ref(&field(&d, 1)).apply(vec![e(), n(1), n(2)]);
    assert_eq!((nat_of(&field(&pr, 0)), nat_of(&field(&pr, 1))), (1, 2));
    // ReaderT over the identity monad: `pure a r = a`, `bind x f r = f (x r) r`.
    let id_map = Closure::from_fn(4, |a| Closure::cast_ref(&a[2]).apply1(a[3].clone())).into_obj();
    let id_pure = Closure::from_fn(2, |a| a[1].clone()).into_obj();
    let id_bind = Closure::from_fn(4, |a| Closure::cast_ref(&a[3]).apply1(a[2].clone())).into_obj();
    let functor = Obj::new_ctor(0, [id_map.clone(), id_map], 0).finish();
    let seq = Closure::from_fn(4, |a| Obj::boxed(0)).into_obj();
    let app = Obj::new_ctor(0, [functor, id_pure, seq.clone(), seq.clone(), seq], 0).finish();
    let id_monad = Obj::new_ctor(0, [app, id_bind], 0).finish();
    let rm = p::reader_t_inst_monad_red_arg(id_monad);
    let r_pure = field(&field(&rm, 0), 1);
    assert_eq!(
        nat_of(&Closure::cast_ref(&r_pure).apply(vec![e(), n(7), n(100)])),
        7
    );
    let x = Closure::from_fn(1, |a| Nat::from_u64(nat_of(&a[0]) + 1).into_obj()).into_obj();
    let f = Closure::from_fn(2, |a| {
        Nat::from_u64(nat_of(&a[0]) * 10 + nat_of(&a[1])).into_obj()
    })
    .into_obj();
    let r_bind = field(&rm, 1);
    assert_eq!(
        nat_of(&Closure::cast_ref(&r_bind).apply(vec![e(), e(), x, f, n(3)])),
        43
    );
    // Array.appendList.
    let a = slean_init::core_data::init::data::array::basic::array_append_list(
        lean_obj::LArray::from_vec(vec![n(1)]),
        List::from_vec(vec![n(2), n(3)]),
    );
    assert_eq!(a.iter().map(nat_of).collect::<Vec<_>>(), vec![1, 2, 3]);
}

/// spec 002 FR29: `Task.mapList` maps `f` over its tasks' results in order: through
/// `Task.pure` for no tasks, `Task.map` for one and `Task.bind`s before it for more.
#[test]
fn task_map_list_maps_the_results_in_order() {
    use lean_obj::Obj;
    use slean_init::core_data::init::task as t;
    lean_obj::import! {
        fn task_pure(a: Obj) -> Obj = "lean_task_pure";
        fn task_get_own(t: Obj) -> Obj = "lean_task_get_own";
    }
    let n = |x: u64| Nat::from_u64(x).into_obj();
    // f xs = the digits of xs read as a number (order-sensitive).
    let f = Closure::from_fn(1, |a| {
        let xs: Vec<u64> = List::<Obj>::from_obj(a[0].clone())
            .iter()
            .map(nat_of)
            .collect();
        Nat::from_u64(xs.iter().fold(0, |acc, d| acc * 10 + d)).into_obj()
    })
    .into_obj();
    let run = |tasks: Vec<Obj>| {
        let r = t::task_map_list(f.clone(), List::from_vec(tasks).into_obj(), n(0), 1);
        nat_of(&task_get_own(r))
    };
    assert_eq!(run(vec![]), 0);
    assert_eq!(run(vec![task_pure(n(7))]), 7);
    assert_eq!(
        run(vec![task_pure(n(1)), task_pure(n(2)), task_pure(n(3))]),
        123
    );
}

/// spec 002 FR29: `Name`'s computed-field overrides (`Lean.Name.str._override`, `num._override`,
/// `hash._override`, which start-up needs) build the same names, with the same hash, as
/// `Name.str`/`Name.num` and `Hashable Name`.
#[test]
fn name_overrides_build_names_with_their_hash() {
    use slean_init::core_data::init::prelude as p;
    let a = p::name_str_override(Name::anonymous(), s("a"));
    let a1 = p::name_num_override(a.clone(), Nat::small(1));
    let expected = Name::num(Name::str(Name::anonymous(), s("a")), Nat::small(1));
    assert_eq!(
        p::name_hash_override(&a1),
        lean_types::derive::Hashable::hash(&expected)
    );
    assert_eq!(
        p::name_hash_override(&a),
        lean_types::derive::Hashable::hash(&Name::str(Name::anonymous(), s("a")))
    );
    assert_ne!(p::name_hash_override(&a), p::name_hash_override(&a1));
}

/// spec 002 FR17: `instBEqOption.beq` (Init/Core.lean's `deriving instance BEq for Option`),
/// lean-types' hand-written derived instance for it (derive_hand.rs): two `none`s, or two `some`s
/// whose values the elements' `BEq` instance (its `beq` closure) finds equal.
#[test]
fn derived_option_beq_compares_through_its_elements_instance() {
    use lean_types::init::prelude::{BEq, BEqApi};
    let digit = |o: &lean_obj::Obj| Nat::cast_ref(o).to_u64().unwrap() % 10;
    let same_digit = Closure::from_fn(2, move |a| {
        lean_obj::Obj::boxed(usize::from(digit(&a[0]) == digit(&a[1])))
    });
    let inst = || BEq::<lean_obj::Obj>::mk(same_digit.clone().into_obj());
    let some = |n: u64| lean_types::Option::some(Nat::from_u64(n).into_obj());
    let none = lean_types::Option::<lean_obj::Obj>::none;
    let beq = slean_init::core_data::init::core::derived::inst_beq_option_beq;
    assert!(beq(inst(), none(), none()));
    assert!(beq(inst(), some(3), some(13)));
    assert!(!beq(inst(), some(3), some(4)));
    assert!(!beq(inst(), some(3), none()));
    assert!(!beq(inst(), none(), some(3)));
}

// ---- spec 002 FR28/FR29: the Init and Std functions slean's Rust calls, ported. The expected
// values are stock Lean v4.36.0's (`lean --run`). ----

/// A closure of two boxed numbers comparing them with `f` (a `Bool`).
fn nat_rel(f: fn(usize, usize) -> bool) -> lean_obj::Obj {
    lean_obj::closure::Closure::from_fn(2, move |a| {
        lean_obj::Obj::boxed(f(a[0].unbox().unwrap(), a[1].unbox().unwrap()) as usize)
    })
    .into_obj()
}

fn nats(xs: &[usize]) -> lean_obj::Obj {
    LArray::from_vec(xs.iter().map(|&x| lean_obj::Obj::boxed(x)).collect()).into_obj()
}

fn unboxed(a: lean_obj::Obj) -> Vec<usize> {
    LArray::<lean_obj::Obj>::from_obj(a)
        .iter()
        .map(|x| x.unbox().unwrap())
        .collect()
}

/// spec 002 FR29: `Array.qsort` sorts as Lean's quicksort does: the same median-of-three
/// partitions (so the same order of equivalent elements), bounds clamped to the array.
#[test]
fn array_qsort_sorts_as_lean_does() {
    use slean_init::core_data::init::data::array::q_sort::basic::array_qsort_red_arg as qsort;
    let lt = || nat_rel(|a, b| a < b);
    let n = |x: usize| lean_obj::Obj::boxed(x);
    let xs = [5, 3, 9, 1, 5, 7, 2, 8, 6, 4, 0];
    assert_eq!(
        unboxed(qsort(nats(&xs), lt(), n(0), n(10))),
        [0, 1, 2, 3, 4, 5, 5, 6, 7, 8, 9]
    );
    assert_eq!(
        unboxed(qsort(nats(&xs), lt(), n(2), n(6))),
        [5, 3, 1, 2, 5, 7, 9, 8, 6, 4, 0]
    );
    assert_eq!(
        unboxed(qsort(nats(&[]), lt(), n(0), n(0))),
        Vec::<usize>::new()
    );
    assert_eq!(
        unboxed(qsort(nats(&[4, 3, 2, 1]), lt(), n(10), n(20))),
        [4, 3, 2, 1]
    );
    assert_eq!(
        unboxed(qsort(nats(&[4, 3, 2, 1]), lt(), n(1), n(100))),
        [4, 1, 2, 3]
    );
    // Equivalent elements (keys 10 * k + tag, compared by k) end in Lean's order.
    let by_key = nat_rel(|a, b| a / 10 < b / 10);
    assert_eq!(
        unboxed(qsort(nats(&[30, 11, 32, 13, 24]), by_key, n(0), n(4))),
        [13, 11, 24, 30, 32]
    );
}

/// spec 002 FR29: `Array.compareLex` orders arrays lexicographically, a prefix first.
#[test]
fn array_compare_lex_orders_as_lean_does() {
    use slean_init::core_data::init::data::ord::array::array_compare_lex_go_red_arg as go;
    let cmp = || {
        lean_obj::closure::Closure::from_fn(2, |a| {
            let (x, y) = (a[0].unbox().unwrap(), a[1].unbox().unwrap());
            lean_obj::Obj::boxed((x.cmp(&y) as i8 + 1) as usize)
        })
        .into_obj()
    };
    let c = |a: &[usize], b: &[usize]| go(cmp(), &nats(a), &nats(b), lean_obj::Obj::boxed(0));
    // `Ordering`: lt 0, eq 1, gt 2.
    assert_eq!(c(&[1, 2, 3], &[1, 2, 4]), 0);
    assert_eq!(c(&[1, 2], &[1, 2, 0]), 0);
    assert_eq!(c(&[1, 2, 0], &[1, 2]), 2);
    assert_eq!(c(&[1, 2], &[1, 2]), 1);
    assert_eq!(c(&[2], &[1, 9]), 2);
}

/// spec 002 FR29: `ByteArray.toList`, `String.capitalize`, `List.flatMapTR.go`.
#[test]
fn byte_lists_capitalization_and_flat_maps_are_leans() {
    use slean_init::core_data::init::data::byte_array::basic::byte_array_to_list;
    use slean_init::core_data::init::data::list::r#impl::list_flat_map_tr_go;
    use slean_init::core_data::init::data::string::modify::string_capitalize_impl;
    let bs = lean_types::ByteArray::from_obj(LByteArray::from_slice(&[0, 1, 255, 128]).into_obj());
    let l: Vec<u8> = byte_array_to_list(&bs).iter().map(|b| b.get()).collect();
    assert_eq!(l, [0, 1, 255, 128]);
    for (x, want) in [
        ("orange", "Orange"),
        ("ORANGE", "ORANGE"),
        ("", ""),
        ("éa", "éa"),
        ("a", "A"),
        ("1x", "1x"),
    ] {
        assert_eq!(string_capitalize_impl(s(x)).as_str(), want);
    }
    // `[2, 3, 2].flatMap List.range`.
    let range = lean_obj::closure::Closure::from_fn(1, |a| {
        let n = a[0].unbox().unwrap();
        lean_types::List::from_vec((0..n).map(lean_obj::Obj::boxed).collect()).into_obj()
    });
    let xs = lean_types::List::from_vec([2, 3, 2].map(lean_obj::Obj::boxed).to_vec());
    let r = list_flat_map_tr_go(range.into_obj(), xs, LArray::from_vec(vec![]));
    let r: Vec<usize> = r.iter().map(|x| x.unbox().unwrap()).collect();
    assert_eq!(r, [0, 1, 0, 1, 2, 0, 1]);
}

/// spec 002 FR29: `Float.ofScientific`/`Float32.ofScientific` and `Float.ofNat`/`Float32.ofNat`
/// give stock Lean's bits: exact fast cases, the model's correctly rounded slow cases (ties to
/// even), overflow to `+∞`, subnormals, underflow to `+0`, and the range checks. spec 002 FR35: with as many digits as
/// the power of ten, whatever the exponent is.
#[test]
fn of_scientific_rounds_as_lean_does() {
    use slean_init::core_data::init::data::of_scientific as o;
    let big = |s: &str| {
        // A number from its decimal digits.
        s.bytes().fold(Nat::small(0), |acc, d| {
            acc.mul(&Nat::small(10))
                .add(&Nat::small((d - b'0') as usize))
        })
    };
    let cases: [(&str, bool, usize, u64, u32); 15] = [
        ("0", false, 0, 0, 0),
        ("1", false, 0, 4607182418800017408, 1065353216),
        ("15", true, 1, 4609434218613702656, 1069547520),
        ("123456789", true, 4, 4668012723080132769, 1178658487),
        ("1", true, 400, 0, 0),
        (
            "17976931348623157",
            false,
            292,
            9218868437227405311,
            2139095040,
        ),
        (
            "17976931348623159",
            false,
            292,
            9218868437227405312,
            2139095040,
        ),
        ("2", false, 308, 9218868437227405312, 2139095040),
        ("5", true, 324, 1, 0),
        ("3", true, 324, 1, 0),
        ("24703282292062328", true, 340, 1, 0),
        (
            "9007199254740993",
            false,
            0,
            4845873199050653696,
            1509949440,
        ),
        ("123", false, 2049, 9218868437227405312, 2139095040),
        ("1", true, 5000, 0, 0),
        (
            "12345678901234567890123456789",
            true,
            10,
            4877717327635671425,
            1569263752,
        ),
    ];
    for (m, s, e, f64_bits, f32_bits) in cases {
        let d = o::float_of_scientific(big(m), s, Nat::small(e));
        let f = o::float32_of_scientific(big(m), s, Nat::small(e));
        assert_eq!(
            (d.to_bits(), f.to_bits()),
            (f64_bits, f32_bits),
            "{m} {s} {e}"
        );
    }
    for e in [22, 23, 65_535, 65_536, 65_537, 655_359, 655_360, 655_361] {
        // 1, 3, a tenth and ten, each as the quotient of two numbers with about `e` digits.
        let p = Nat::small(10).pow(&Nat::small(e));
        let cases = [
            (p.clone(), e, 1.0, 1.0),
            (p.mul(&Nat::small(3)), e, 3.0, 3.0),
            (p.clone(), e + 1, 0.1, 0.1),
            (p, e - 1, 10.0, 10.0),
        ];
        for (m, e, d, f) in cases {
            let e = Nat::small(e);
            assert_eq!(o::float_of_scientific(m.clone(), true, e.clone()), d);
            assert_eq!(o::float32_of_scientific(m, true, e), f);
        }
    }
    let pow2 = |k: usize| Nat::small(2).pow(&Nat::small(k));
    let nats: [(Nat, u64, u32); 6] = [
        (Nat::small(0), 0, 0),
        (Nat::small(1), 4607182418800017408, 1065353216),
        (Nat::small(16777217), 4715268810125344768, 1266679808),
        (big("9007199254740993"), 4845873199050653696, 1509949440),
        (pow2(1024), 9218868437227405312, 2139095040),
        (pow2(128), 5183643171103440896, 2139095040),
    ];
    for (n, f64_bits, f32_bits) in nats {
        let (d, f) = (o::float_of_nat(n.clone()), o::float32_of_nat(n));
        assert_eq!((d.to_bits(), f.to_bits()), (f64_bits, f32_bits));
    }
}

/// spec 002 FR29: `Subarray.get` and `Subarray.drop` (`#[10, ..., 15][1:5]`).
#[test]
fn subarrays_drop_and_get_as_lean_does() {
    use slean_init::core_data::init::data::array::subarray::split::subarray_drop_red_arg;
    use slean_init::core_data::init::data::array::subarray::subarray_get_red_arg;
    let n = |x: usize| lean_obj::Obj::boxed(x);
    let sub =
        || lean_obj::Obj::new_ctor(0, [nats(&[10, 11, 12, 13, 14, 15]), n(1), n(5)], 0).finish();
    let elems = |s: &lean_obj::Obj| {
        let c = s.ctor().unwrap();
        let (a, b) = (c.field(1).unbox().unwrap(), c.field(2).unbox().unwrap());
        (a..b)
            .map(|i| subarray_get_red_arg(s, &n(i - a)).unbox().unwrap())
            .collect::<Vec<_>>()
    };
    assert_eq!(elems(&subarray_drop_red_arg(sub(), &n(2))), [13, 14]);
    assert_eq!(
        elems(&subarray_drop_red_arg(sub(), &n(10))),
        Vec::<usize>::new()
    );
    assert_eq!(subarray_get_red_arg(&sub(), &n(2)).unbox(), Some(13));
}

/// spec 002 FR29: `Std.TreeMap`/`Std.TreeSet`'s `isEmpty` and `toList` (in key order).
#[test]
fn tree_maps_and_sets_list_as_lean_does() {
    use slean_init::core_data::lean_std::data::tree_map::basic as tm;
    use slean_init::core_data::lean_std::data::tree_set::basic as ts;
    use slean_rt::containers::tree_map::raw;
    let cmp = |a: &lean_obj::Obj, b: &lean_obj::Obj| a.unbox().cmp(&b.unbox());
    let m = (0..20usize).fold(raw::empty(), |m, i| {
        raw::insert(
            &cmp,
            m,
            lean_obj::Obj::boxed((i * 7) % 20),
            lean_obj::Obj::boxed(i),
        )
    });
    let unit = lean_obj::Obj::boxed(0);
    let tmap = |o: lean_obj::Obj| lean_types::lean_std::data::tree_map::basic::TreeMap::from_obj(o);
    let l: Vec<(usize, usize)> = tm::tree_map_to_list(&unit, tmap(m.clone()))
        .iter()
        .map(|p| (p.fst().unbox().unwrap(), p.snd().unbox().unwrap()))
        .collect();
    let want: Vec<(usize, usize)> = (0..20).map(|k| (k, (k * 3) % 20)).collect();
    assert_eq!(l, want);
    assert!(!tm::tree_map_is_empty(&unit, &tmap(m)));
    assert!(tm::tree_map_is_empty(&unit, &tmap(raw::empty())));
    let s = [5usize, 1, 4, 1, 3].iter().fold(raw::empty(), |s, &k| {
        raw::insert(&cmp, s, lean_obj::Obj::boxed(k), lean_obj::Obj::boxed(0))
    });
    let tset = |o: lean_obj::Obj| lean_types::lean_std::data::tree_set::basic::TreeSet::from_obj(o);
    let l: Vec<usize> = ts::tree_set_to_list(&unit, tset(s.clone()))
        .iter()
        .map(|k| k.unbox().unwrap())
        .collect();
    assert_eq!(l, [1, 3, 4, 5]);
    assert!(!ts::tree_set_is_empty(&unit, &tset(s)));
}

/// spec 002 FR29: `mapMonoMImp.go` (`Array.mapMonoM`'s implementation) stores `f`'s results from
/// index `i` on, and returns the array itself when every result is pointer-equal to its element.
#[test]
fn map_mono_m_keeps_unchanged_elements() {
    use lean_obj::Obj;
    use lean_obj::closure::Closure;
    use slean_init::core_data::init::data::array::basic_aux::map_mono_m_imp_go;
    // The identity monad: `pure a = a`, `bind x f = f x`.
    let id_monad = || {
        let id_map =
            Closure::from_fn(4, |a| Closure::cast_ref(&a[2]).apply1(a[3].clone())).into_obj();
        let id_pure = Closure::from_fn(2, |a| a[1].clone()).into_obj();
        let id_bind =
            Closure::from_fn(4, |a| Closure::cast_ref(&a[3]).apply1(a[2].clone())).into_obj();
        let functor = Obj::new_ctor(0, [id_map.clone(), id_map], 0).finish();
        let seq = Closure::from_fn(4, |_| Obj::boxed(0)).into_obj();
        let app = Obj::new_ctor(0, [functor, id_pure, seq.clone(), seq.clone(), seq], 0).finish();
        lean_types::init::prelude::Monad::from_obj(Obj::new_ctor(0, [app, id_bind], 0).finish())
    };
    // Odd numbers times ten, even ones returned as they are.
    let f = || {
        Closure::from_fn(1, |a| {
            let n = a[0].unbox().unwrap();
            if n % 2 == 0 {
                a[0].clone()
            } else {
                Obj::boxed(n * 10)
            }
        })
        .into_obj()
    };
    let go = |i: usize, xs: Obj, f: Obj| {
        map_mono_m_imp_go(id_monad(), f, Nat::small(i), LArray::from_obj(xs))
    };
    assert_eq!(unboxed(go(0, nats(&[1, 2, 3, 4]), f())), [10, 2, 30, 4]);
    assert_eq!(unboxed(go(2, nats(&[1, 2, 3, 4]), f())), [1, 2, 30, 4]);
    let evens = nats(&[2, 4, 6]);
    assert!(go(0, evens.clone(), f()).ptr_eq(&evens));
}

// ---- spec 002 FR28/FR29: more Init functions slean's Rust calls, ported. Expected values are
// stock Lean v4.36.0's (`lean --run`) where they are not plain arithmetic. ----

/// The identity monad's dictionary: `pure a = a`, `bind x f = f x`.
fn id_monad_obj() -> lean_obj::Obj {
    use lean_obj::Obj;
    use lean_obj::closure::Closure;
    let id_map = Closure::from_fn(4, |a| Closure::cast_ref(&a[2]).apply1(a[3].clone())).into_obj();
    let id_pure = Closure::from_fn(2, |a| a[1].clone()).into_obj();
    let id_bind = Closure::from_fn(4, |a| Closure::cast_ref(&a[3]).apply1(a[2].clone())).into_obj();
    let functor = Obj::new_ctor(0, [id_map.clone(), id_map], 0).finish();
    let seq = Closure::from_fn(4, |_| Obj::boxed(0)).into_obj();
    let app = Obj::new_ctor(0, [functor, id_pure, seq.clone(), seq.clone(), seq], 0).finish();
    Obj::new_ctor(0, [app, id_bind], 0).finish()
}

/// spec 002 FR29: Init.Prelude's `id`, `Function.const`/`comp`, `EStateM.get`, `ReaderT.read`,
/// `liftM`, `instMonadLiftT`, `modify`, `List.map`, `Option.map`, the decidable equalities and
/// `Macro.withFreshMacroScope`.
#[test]
fn prelude_functions_compute_as_lean_does() {
    use lean_obj::Obj;
    use lean_obj::closure::Closure;
    use lean_types::init::prelude::{
        ContextApi as _, Monad, MonadLiftT, MonadState, ResultView, StateApi as _,
    };
    let n = |x: usize| Obj::boxed(x);
    let succ = || Closure::from_fn(1, |a| Obj::boxed(a[0].unbox().unwrap() + 1)).into_obj();
    let double = || Closure::from_fn(1, |a| Obj::boxed(a[0].unbox().unwrap() * 2)).into_obj();
    assert_eq!(p::id(&n(7)).unbox(), Some(7));
    assert_eq!(p::function_const(&n(1), &n(2)).unbox(), Some(1));
    // `(succ ∘ double) 5 = 11`.
    assert_eq!(p::function_comp(succ(), double(), n(5)).unbox(), Some(11));
    match p::estate_m_get(n(3)).view() {
        ResultView::Ok { a0, a1 } => assert_eq!((a0.unbox(), a1.unbox()), (Some(3), Some(3))),
        _ => panic!("EStateM.get: not ok"),
    }
    assert_eq!(
        p::reader_t_read(Monad::from_obj(id_monad_obj()), &n(9)).unbox(),
        Some(9)
    );
    let lift = MonadLiftT::from_obj(
        Closure::from_fn(2, |a| Obj::boxed(a[1].unbox().unwrap() + 100)).into_obj(),
    );
    assert_eq!(p::lift_m(lift, n(1)).unbox(), Some(101));
    let lift_id = p::inst_monad_lift_t();
    assert_eq!(
        Closure::cast_ref(lift_id.as_obj())
            .apply2(Obj::boxed(0), n(4))
            .unbox(),
        Some(4)
    );
    // `modify f` through a `MonadState` whose `modifyGet` runs on the state 20.
    let modify_get = Closure::from_fn(2, |a| {
        let p = Closure::cast_ref(&a[1]).apply1(Obj::boxed(20));
        let c = p.ctor().unwrap();
        // `(PUnit.unit, f 20)`: the new state.
        c.field(1).clone()
    })
    .into_obj();
    let st = MonadState::from_obj(Obj::new_ctor(0, [n(0), n(0), modify_get], 0).finish());
    assert_eq!(p::modify(st, succ()).unbox(), Some(21));
    assert_eq!(
        p::option_map(succ(), lean_types::Option::some(n(1)))
            .get()
            .map(|x| x.unbox()),
        Some(Some(2))
    );
    assert!(
        p::option_map(succ(), lean_types::Option::none())
            .get()
            .is_none()
    );
    assert!(p::bool_dec_eq(true, true) && !p::bool_dec_eq(true, false));
    assert!(p::inst_decidable_eq_string(&s("ab"), &s("ab")));
    assert!(!p::inst_decidable_eq_string(&s("ab"), &s("abc")));
    let raw = |i: usize| lean_types::init::prelude::PosRaw::from_obj(Nat::small(i).into_obj());
    assert!(
        p::inst_decidable_eq_raw(&raw(3), &raw(3)) && !p::inst_decidable_eq_raw(&raw(3), &raw(4))
    );
    // `withFreshMacroScope x`: `x` sees the state's macro scope (5) as `currMacroScope`, and the
    // state goes on with 6.
    let ctx = lean_types::init::prelude::Context::from_obj(
        Obj::new_ctor(
            0,
            [
                n(0),
                Name::anonymous().into_obj(),
                n(1),
                n(0),
                n(512),
                Obj::boxed(0),
            ],
            0,
        )
        .finish(),
    );
    let st = lean_types::init::prelude::State::from_obj(
        Obj::new_ctor(0, [n(5), Obj::boxed(0), Obj::boxed(0)], 0).finish(),
    );
    let x = Closure::from_fn(2, |a| {
        let ctx = lean_types::init::prelude::Context::cast_ref(&a[0]);
        Obj::new_ctor(
            0,
            [ctx.curr_macro_scope().clone().into_obj(), a[1].clone()],
            0,
        )
        .finish()
    })
    .into_obj();
    match p::macro_with_fresh_macro_scope(x, &ctx, st).view() {
        ResultView::Ok { a0, a1 } => {
            assert_eq!(a0.unbox(), Some(5));
            assert_eq!(a1.macro_scope().to_small(), Some(6));
        }
        _ => panic!("withFreshMacroScope: not ok"),
    }
}

/// spec 002 FR29: the coercion chain's instances apply the instance they wrap; `Option`'s,
/// `Ord`'s, `ToString UInt8`'s and `Array`'s functions.
#[test]
fn coercions_options_orders_and_arrays_compute_as_lean_does() {
    use lean_obj::Obj;
    use lean_obj::closure::Closure;
    use slean_init::core_data::init::coe;
    use slean_init::core_data::init::data::array::basic as ab;
    use slean_init::core_data::init::data::option::basic as ob;
    use slean_init::core_data::init::data::ord::basic as ord;
    let n = |x: usize| Obj::boxed(x);
    let succ = || Closure::from_fn(1, |a| Obj::boxed(a[0].unbox().unwrap() + 1)).into_obj();
    let c = coe::inst_coe_tc_of_coe_1(lean_types::init::coe::Coe::from_obj(succ()));
    let c = coe::inst_coe_otc_of_coe_tc(c);
    let c = coe::inst_coe_htc_of_coe_otc(c);
    let c = coe::inst_coe_htct_of_coe_htc(c);
    assert_eq!(
        Closure::cast_ref(c.as_obj()).apply1(n(41)).unbox(),
        Some(42)
    );
    let some = |x: usize| lean_types::Option::some(n(x));
    assert!(ob::option_is_some(&some(1)) && !ob::option_is_some(&lean_types::Option::none()));
    let f = || {
        Closure::from_fn(1, |a| {
            lean_types::Option::some(Obj::boxed(a[0].unbox().unwrap() * 3)).into_obj()
        })
        .into_obj()
    };
    assert_eq!(
        ob::option_bind(some(2), f()).get().map(|x| x.unbox()),
        Some(Some(6))
    );
    assert!(
        ob::option_bind(lean_types::Option::none(), f())
            .get()
            .is_none()
    );
    let handle =
        || Closure::from_fn(1, |_| lean_types::Option::some(Obj::boxed(0)).into_obj()).into_obj();
    assert_eq!(
        ob::option_try_catch(&some(4), handle())
            .get()
            .map(|x| x.unbox()),
        Some(Some(4))
    );
    assert_eq!(
        ob::option_try_catch(&lean_types::Option::none(), handle())
            .get()
            .map(|x| x.unbox()),
        Some(Some(0))
    );
    // `compareLex`, `lexOrd` (`compare (1, 2) (1, 3) = .lt`, stock Lean).
    let cmp = || {
        Closure::from_fn(2, |a| {
            let (x, y) = (a[0].unbox().unwrap(), a[1].unbox().unwrap());
            Obj::boxed((x.cmp(&y) as i8 + 1) as usize)
        })
        .into_obj()
    };
    let parity = || {
        Closure::from_fn(2, |a| {
            Obj::boxed(
                ((a[0].unbox().unwrap() % 2).cmp(&(a[1].unbox().unwrap() % 2)) as i8 + 1) as usize,
            )
        })
        .into_obj()
    };
    assert_eq!(ord::compare_lex(parity(), cmp(), n(3), n(5)), 0);
    assert_eq!(ord::compare_lex(parity(), cmp(), n(4), n(1)), 0);
    let lex = ord::lex_ord(
        lean_types::init::data::ord::basic::Ord::from_obj(cmp()),
        lean_types::init::data::ord::basic::Ord::from_obj(cmp()),
    );
    let pair = |a: usize, b: usize| lean_types::Prod::<Obj, Obj>::new(n(a), n(b)).into_obj();
    let c = |x: Obj, y: Obj| Closure::cast_ref(lex.as_obj()).apply2(x, y).unbox();
    assert_eq!(c(pair(1, 2), pair(1, 3)), Some(0));
    assert_eq!(c(pair(2, 0), pair(1, 9)), Some(2));
    assert_eq!(c(pair(1, 2), pair(1, 2)), Some(1));
    assert_eq!(
        LString::from_obj(
            slean_init::core_data::init::data::to_string::basic::inst_to_string_uint8_lam(255)
        )
        .as_str(),
        "255"
    );
    // Arrays: `map`, `singleton`, `isEqvAux` (from the last element down), `instBEq`.
    let arr = |xs: &[usize]| LArray::from_vec(xs.iter().map(|&x| n(x)).collect());
    let m = ab::array_map(succ(), arr(&[1, 2, 3]));
    assert_eq!(
        m.iter().map(|x| x.unbox().unwrap()).collect::<Vec<_>>(),
        [2, 3, 4]
    );
    assert_eq!(
        ab::array_singleton(n(8))
            .iter()
            .map(|x| x.unbox().unwrap())
            .collect::<Vec<_>>(),
        [8]
    );
    let seen = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    let log = seen.clone();
    let eq = Closure::from_fn(2, move |a| {
        log.lock().unwrap().push(a[0].unbox().unwrap());
        Obj::boxed((a[0].unbox() == a[1].unbox()) as usize)
    })
    .into_obj();
    assert!(ab::array_is_eqv_aux(
        &arr(&[1, 2, 3]),
        &arr(&[1, 2, 3]),
        eq,
        Nat::small(3)
    ));
    assert_eq!(*seen.lock().unwrap(), [3, 2, 1]);
    let beq =
        || Closure::from_fn(2, |a| Obj::boxed((a[0].unbox() == a[1].unbox()) as usize)).into_obj();
    let inst = ab::array_inst_beq(lean_types::init::prelude::BEq::from_obj(beq()));
    let b = |x: &[usize], y: &[usize]| {
        Closure::cast_ref(inst.as_obj())
            .apply2(arr(x).into_obj(), arr(y).into_obj())
            .unbox()
    };
    assert_eq!(
        (b(&[1, 2], &[1, 2]), b(&[1, 2], &[1, 3]), b(&[1], &[1, 1])),
        (Some(1), Some(0), Some(0))
    );
}

/// spec 002 FR29: `Bool.repr`, `Prod.repr` (through `instReprTupleOfRepr` and
/// `instReprProdOfReprTuple`), `Std.Format.joinSep` and `instToFormatArray`, printed as stock
/// Lean prints them: `(1, 2, 3)`, `#[1, 2, 3]`, `#[]`, `1, 2, 3`.
#[test]
fn reprs_and_formats_print_as_lean_does() {
    use lean_obj::Obj;
    use lean_obj::closure::Closure;
    use lean_types::init::data::format::basic::{Format, FormatApi as _, ToFormat};
    use slean_init::core_data::init::data::format::basic::{join_sep, pretty};
    use slean_init::core_data::init::data::format::instances::inst_to_format_array;
    use slean_init::core_data::init::data::repr as r;
    let show = |f: Format| {
        pretty(f, &Nat::small(120), Nat::small(0), Nat::small(0))
            .as_str()
            .to_string()
    };
    assert_eq!(show(r::bool_repr(true, &Nat::small(0))), "true");
    assert_eq!(show(r::bool_repr(false, &Nat::small(0))), "false");
    let nat_repr = || {
        Closure::from_fn(2, |a| {
            Format::text(LString::new(&a[0].unbox().unwrap().to_string())).into_obj()
        })
        .into_obj()
    };
    let repr_nat = || lean_types::init::data::repr::Repr::from_obj(nat_repr());
    let tuple = r::inst_repr_tuple_of_repr(repr_nat());
    let inner = r::inst_repr_prod_of_repr_tuple(repr_nat(), tuple.clone());
    let _ = inner;
    // `(1, 2, 3)`: `Prod.repr` over `1` and the tuple `(2, 3)`.
    let tuple23 = {
        // `ReprTuple (Nat × Nat)` (`Prod.reprTuple`): `reprTuple (a, b) xs = repr b :: repr a :: xs`.
        let f = Closure::from_fn(2, |a| {
            let p = lean_types::Prod::<Obj, Obj>::cast_ref(&a[0]);
            let t =
                |x: &Obj| Format::text(LString::new(&x.unbox().unwrap().to_string())).into_obj();
            let xs = Obj::new_ctor(1, [t(p.fst()), a[1].clone()], 0).finish();
            Obj::new_ctor(1, [t(p.snd()), xs], 0).finish()
        });
        lean_types::init::data::repr::ReprTuple::from_obj(f.into_obj())
    };
    let n = |x: usize| Obj::boxed(x);
    let p123 = lean_types::Prod::new(
        n(1),
        lean_types::Prod::<Obj, Obj>::new(n(2), n(3)).into_obj(),
    );
    assert_eq!(
        show(r::prod_repr(repr_nat(), tuple23, p123, &Nat::small(0))),
        "(1, 2, 3)"
    );
    let p23 = lean_types::Prod::new(n(2), n(3));
    assert_eq!(
        show(r::prod_repr(repr_nat(), tuple, p23, &Nat::small(0))),
        "(2, 3)"
    );
    let to_format = || {
        ToFormat::from_obj(
            Closure::from_fn(1, |a| {
                Format::text(LString::new(&a[0].unbox().unwrap().to_string())).into_obj()
            })
            .into_obj(),
        )
    };
    let l = |xs: &[usize]| List::from_vec(xs.iter().map(|&x| n(x)).collect());
    assert_eq!(
        show(join_sep(
            to_format(),
            l(&[1, 2, 3]),
            Format::text(LString::new(", "))
        )),
        "1, 2, 3"
    );
    assert_eq!(
        show(join_sep(
            to_format(),
            l(&[]),
            Format::text(LString::new(", "))
        )),
        ""
    );
    let arr_fmt = inst_to_format_array(to_format());
    let fa = |xs: &[usize]| {
        let a = LArray::from_vec(xs.iter().map(|&x| n(x)).collect());
        show(Format::from_obj(
            Closure::cast_ref(arr_fmt.as_obj()).apply1(a.into_obj()),
        ))
    };
    assert_eq!(fa(&[1, 2, 3]), "#[1, 2, 3]");
    assert_eq!(fa(&[]), "#[]");
}

/// spec 002 FR29: `List.mapTR`, `String.Slice`'s `beq`, `Pos.get!`, `Pos.next!` and `pos!` (an
/// invalid offset: the panic and the start), `Lean.isIdRest`, the `Quote` coercion instance and
/// `ReaderT`'s `Alternative` (over `Option`).
#[test]
fn lists_slices_identifiers_and_readers_compute_as_lean_does() {
    use lean_obj::Obj;
    use lean_obj::closure::Closure;
    use lean_types::init::data::string::defs::{Slice, SliceApi as _, SlicePos, StringPos};
    use slean_init::core_data::init::data::list::basic as lb;
    use slean_init::core_data::init::data::string::slice as sl;
    let n = |x: usize| Obj::boxed(x);
    let double = || Closure::from_fn(1, |a| Obj::boxed(a[0].unbox().unwrap() * 2)).into_obj();
    let l = |xs: &[usize]| List::from_vec(xs.iter().map(|&x| n(x)).collect());
    let v = |l: List<Obj>| l.iter().map(|x| x.unbox().unwrap()).collect::<Vec<_>>();
    assert_eq!(v(lb::list_map_tr(double(), l(&[1, 2, 3]))), [2, 4, 6]);
    assert_eq!(
        v(lb::list_map_tr_loop(double(), l(&[3]), l(&[2, 1]))),
        [1, 2, 6]
    );
    let spos = |i: usize| StringPos::from_obj(Nat::small(i).into_obj());
    let slice = |t: &str, b: usize, e: usize| Slice::mk(s(t), spos(b), spos(e));
    assert!(sl::slice_beq(&slice("xaby", 1, 3), &slice("ab", 0, 2)));
    assert!(!sl::slice_beq(&slice("xaby", 1, 3), &slice("ac", 0, 2)));
    let pos = |i: usize| SlicePos::from_obj(Nat::small(i).into_obj());
    let ab = slice("aéb", 0, 4);
    assert_eq!(sl::slice_pos_get_bang(&ab, &pos(1)), 'é');
    assert_eq!(sl::slice_pos_get_bang(&ab, &pos(4)), 'A');
    assert_eq!(
        sl::slice_pos_next_bang(&ab, &pos(1)).as_obj().unbox(),
        Some(3)
    );
    assert_eq!(
        sl::slice_pos_next_bang(&ab, &pos(4)).as_obj().unbox(),
        Some(0)
    );
    let raw = |i: usize| lean_types::init::prelude::PosRaw::from_obj(Nat::small(i).into_obj());
    assert_eq!(sl::slice_pos_bang(&ab, &raw(1)).as_obj().unbox(), Some(1));
    assert_eq!(sl::slice_pos_bang(&ab, &raw(2)).as_obj().unbox(), Some(0));
    assert_eq!(sl::slice_pos_bang(&ab, &raw(4)).as_obj().unbox(), Some(4));
    use slean_init::core_data::init::data::to_string::name::is_id_rest;
    assert!(
        is_id_rest('a')
            && is_id_rest('9')
            && is_id_rest('\'')
            && is_id_rest('?')
            && is_id_rest('α')
    );
    assert!(is_id_rest('₁') && !is_id_rest('λ') && !is_id_rest('.') && !is_id_rest(' '));
    // `Quote` through a coercion: `coe (quote a)`.
    let quote = lean_types::init::meta::defs::Quote::from_obj(double());
    let coe = lean_types::init::coe::CoeHTCT::from_obj(
        Closure::from_fn(1, |a| Obj::boxed(a[0].unbox().unwrap() + 1)).into_obj(),
    );
    let q = slean_init::core_data::init::meta::defs::inst_quote_of_coe_htct(
        &Name::anonymous(),
        &Name::anonymous(),
        quote,
        coe,
    );
    assert_eq!(Closure::cast_ref(q.as_obj()).apply1(n(5)).unbox(), Some(11));
    // `Alternative (ReaderT ρ Option)`: `failure r = none`, `(fun _ => none) <|> (fun _ r => some r)`
    // at 5 is `some 5`.
    let none = || Obj::boxed(0);
    let some = |x: Obj| Obj::new_ctor(1, [x], 0).finish();
    let opt_failure = Closure::from_fn(1, |_| Obj::boxed(0)).into_obj();
    let opt_or_else = Closure::from_fn(3, |a| {
        if a[1].unbox() == Some(0) {
            Closure::cast_ref(&a[2]).apply1(Obj::boxed(0))
        } else {
            a[1].clone()
        }
    })
    .into_obj();
    let alt = lean_types::init::control::basic::Alternative::from_obj(
        Obj::new_ctor(0, [Obj::boxed(0), opt_failure, opt_or_else], 0).finish(),
    );
    let ra = slean_init::core_data::init::control::reader::reader_t_inst_alternative_of_monad(
        alt,
        lean_types::init::prelude::Monad::from_obj(id_monad_obj()),
    );
    let c = ra.as_obj().ctor().unwrap();
    assert_eq!(
        Closure::cast_ref(c.field(1))
            .apply2(Obj::boxed(0), n(5))
            .unbox(),
        Some(0)
    );
    let x1 = Closure::from_fn(1, |_| Obj::boxed(0)).into_obj();
    let x2 = Closure::from_fn(2, move |a| Obj::new_ctor(1, [a[1].clone()], 0).finish()).into_obj();
    let r = Closure::cast_ref(c.field(2)).apply(vec![Obj::boxed(0), x1, x2, n(5)]);
    assert_eq!(r.ctor().map(|c| c.field(0).unbox()), Some(Some(5)));
    let _ = (none(), some(n(0)));
}

/// spec 002 FR28/FR29: the compiled lambdas the generated instances close over (un-translated by
/// 4a9355ac7), ported from their instances' source: `Hashable`, `Ord`, `ToString`, `Max`/`Min`,
/// `Option`'s monad and alternative, `String.Pos.Raw` arithmetic, `Repr Nat`, `Functor List`.
#[test]
fn instance_lambdas_compute_as_their_instances_do() {
    use lean_obj::Obj;
    use lean_obj::closure::Closure;
    use slean_init::core_data::init::data::{
        bool as b, hashable as h, list::control as lc, option::basic as o, ord::basic as ord,
        repr as r, string::pos_raw as pr, to_string::basic as tb, to_string::extra as te,
    };
    use slean_init::core_data::init::prelude as pl;
    let n = |x: usize| Obj::boxed(x);
    // Hashable: `true` 11, `false` 13, `Int.ofNat 5` 10, `Int.negSucc 2` (-3) 5, `()` 11.
    assert_eq!(
        (h::inst_hashable_bool_lam(1), h::inst_hashable_bool_lam(0)),
        (11, 13)
    );
    let int = |v: i64| lean_obj::Int::from_i64(v).into_obj();
    assert_eq!(h::inst_hashable_int_lam(&int(5)), 10);
    assert_eq!(h::inst_hashable_int_lam(&int(-3)), 5);
    assert_eq!(h::inst_hashable_int_lam(&int(-1)), 1);
    assert_eq!(h::inst_hashable_punit_lam(n(0)), 11);
    assert_eq!(h::inst_hashable_uint64_lam(u64::MAX), u64::MAX);
    // Ord: `Ordering` indices.
    assert_eq!(
        (
            ord::inst_ord_char_lam(97, 98),
            ord::inst_ord_char_lam(98, 98)
        ),
        (0, 1)
    );
    assert_eq!(ord::inst_ord_int_lam(&int(-1), &int(2)), 0);
    assert_eq!(ord::inst_ord_int_lam(&int(7), &int(-7)), 2);
    assert_eq!(ord::inst_ord_ordering_lam(2).unbox(), Some(2));
    // Max/Min.
    assert_eq!(
        (b::bool_inst_max_lam(0, 1), b::bool_inst_min_lam(1, 0)),
        (1, 0)
    );
    assert_eq!(
        (pl::inst_max_uint32_lam(3, 9), pl::inst_min_uint32_lam(3, 9)),
        (9, 3)
    );
    // ToString.
    let st = |o: Obj| LString::from_obj(o).as_str().to_string();
    assert_eq!(st(tb::inst_to_string_char_lam('é' as u32)), "é");
    assert_eq!(st(tb::inst_to_string_punit_lam(n(0))), "()");
    assert_eq!(
        st(tb::inst_to_string_uint64_lam(u64::MAX)),
        "18446744073709551615"
    );
    assert_eq!(st(tb::inst_to_string_usize_lam(42)), "42");
    let uint8_to_string = Closure::from_fn(1, |a| {
        LString::new(&a[0].unbox().unwrap().to_string()).into_obj()
    });
    let bs = LByteArray::from_slice(&[1, 2, 3]).into_obj();
    assert_eq!(
        st(te::inst_to_string_byte_array_lam(
            uint8_to_string.into_obj(),
            &bs
        )),
        "[1, 2, 3]"
    );
    // Option: `pure`, `seq`, `seqLeft`, `seqRight`, `orElse`, `failure`, `mapConst`, `throw`.
    let some = |x: Obj| Obj::new_ctor(1, [x], 0).finish();
    let val = |o: &Obj| o.ctor().map(|c| c.field(0).unbox().unwrap());
    let thunk = |r: Option<usize>| {
        Closure::from_fn(1, move |_| match r {
            Some(v) => Obj::new_ctor(1, [Obj::boxed(v)], 0).finish(),
            None => Obj::boxed(0),
        })
        .into_obj()
    };
    let succ = Closure::from_fn(1, |a| Obj::boxed(a[0].unbox().unwrap() + 1)).into_obj();
    assert_eq!(val(&o::inst_monad_option_pure_lam(n(5))), Some(5));
    assert_eq!(
        val(&o::inst_monad_option_seq_lam(some(succ), thunk(Some(4)))),
        Some(5)
    );
    assert_eq!(
        val(&o::inst_monad_option_seq_lam(n(0), thunk(Some(4)))),
        None
    );
    assert_eq!(
        val(&o::inst_monad_option_seq_left_lam(&some(n(1)), thunk(None))),
        None
    );
    assert_eq!(
        val(&o::inst_monad_option_seq_left_lam(
            &some(n(1)),
            thunk(Some(9))
        )),
        Some(1)
    );
    assert_eq!(
        val(&o::inst_monad_option_seq_right_lam(
            &some(n(1)),
            thunk(Some(9))
        )),
        Some(9)
    );
    assert_eq!(
        val(&o::inst_alternative_option_or_else_lam(
            &n(0),
            thunk(Some(2))
        )),
        Some(2)
    );
    assert_eq!(
        val(&o::inst_alternative_option_or_else_lam(
            &some(n(3)),
            thunk(Some(2))
        )),
        Some(3)
    );
    assert_eq!(o::inst_alternative_option_failure_lam().unbox(), Some(0));
    assert_eq!(
        val(&o::inst_functor_option_map_const_lam(n(7), some(n(1)))),
        Some(7)
    );
    assert_eq!(
        o::inst_monad_except_of_unit_option_throw_lam(n(0)).unbox(),
        Some(0)
    );
    // `String.Pos.Raw` arithmetic: `'é'` is 2 bytes, `'€'` 3, `'😀'` 4; `"héllo"` 6.
    let nat = |o: Obj| Nat::from_obj(o).to_small().unwrap();
    assert_eq!(nat(pr::inst_hadd_raw_char_lam(&n(3), 'é' as u32)), 5);
    assert_eq!(nat(pr::inst_hadd_char_raw_lam('€' as u32, &n(1))), 4);
    assert_eq!(nat(pr::inst_hsub_raw_char_lam(&n(10), '😀' as u32)), 6);
    assert_eq!(nat(pr::inst_hsub_raw_char_lam(&n(1), '😀' as u32)), 0);
    let hello = s("héllo").into_obj();
    assert_eq!(nat(pr::inst_hadd_raw_string_lam(&n(1), &hello)), 7);
    assert_eq!(nat(pr::inst_hadd_string_raw_lam(&hello, &n(2))), 8);
    assert_eq!(nat(pr::inst_hsub_raw_string_lam(&n(9), &hello)), 3);
    // `Repr Nat`, `Nat.reprArray`'s loop, `Functor List`'s `mapConst`.
    let text = |o: Obj| {
        let f = lean_types::init::data::format::basic::Format::from_obj(o);
        slean_init::core_data::init::data::format::basic::pretty(
            f,
            &Nat::small(120),
            Nat::small(0),
            Nat::small(0),
        )
        .as_str()
        .to_string()
    };
    assert_eq!(text(r::inst_repr_nat_lam(n(42), &n(0))), "42");
    let l = |xs: Vec<Obj>| List::from_vec(xs).into_obj();
    let out = r::list_map_tr_loop_usize_repr_spec(l(vec![n(3), n(20)]), l(vec![s("x").into_obj()]));
    let out: Vec<String> = List::<Obj>::from_obj(out)
        .iter()
        .map(|x| LString::cast_ref(x).as_str().to_string())
        .collect();
    assert_eq!(out, ["x", "3", "20"]);
    let k = lc::list_inst_functor_map_const_lam(n(7), l(vec![n(1), n(2), n(3)]));
    let k: Vec<usize> = List::<Obj>::from_obj(k)
        .iter()
        .map(|x| x.unbox().unwrap())
        .collect();
    assert_eq!(k, [7, 7, 7]);
}

/// spec 002 FR7/FR28: FR53's translated helpers and the other Init lanes' instance lambdas,
/// ported from their Lean source: `StateT`'s derived `mapConst`/`seq`/`seqLeft`/`seqRight` and
/// `MonadExceptOf`, `ReaderT`'s `Applicative`/`Functor`/`MonadExceptOf`, `EStateM`'s,
/// `MonadStateOf` liftings, `Macro.throwError`, `List.filterTR.loop`, `List.repr`,
/// `List.get!Internal`, `Array.toSubarray`, and the `Repr`/`ToString`/`Max`/`Min`/`Ord` lambdas of
/// `Int`, `Rat`, `Int8`..`ISize`, `UInt*`, `Sign`, `FilePath`, `TaskState`.
#[test]
fn translated_helpers_compute_as_their_source_does() {
    use lean_obj::closure::Closure;
    use lean_obj::{Int, Obj};
    use slean_init::arith::init::data as ar;
    use slean_init::core_data::init::control::{state as st, state_ref as sr};
    use slean_init::core_data::init::{get_elem as ge, prelude as pl};
    let n = |x: usize| Obj::boxed(x);
    let un = |p: &Obj| {
        let c = p.ctor().unwrap();
        (c.field(0).unbox(), c.field(1).unbox())
    };
    let m = id_monad_obj();
    // StateT over Id: `mapConst 7 x 1` with `x s = (s, s + 1)` is `(7, 2)`.
    let x = Closure::from_fn(1, move |a| {
        let s = a[0].unbox().unwrap();
        Obj::new_ctor(0, [Obj::boxed(s), Obj::boxed(s + 1)], 0).finish()
    })
    .into_obj();
    assert_eq!(
        un(&st::state_monad_lam_1(m.clone(), n(7), x.clone(), n(1))),
        (Some(7), Some(2))
    );
    // `seq f x 1` with `f s = (succ, s * 10)`, `x () s = (s, s + 1)`: `(11, 11)`.
    let f = Closure::from_fn(1, |a| {
        let succ = Closure::from_fn(1, |b| Obj::boxed(b[0].unbox().unwrap() + 1)).into_obj();
        Obj::new_ctor(0, [succ, Obj::boxed(a[0].unbox().unwrap() * 10)], 0).finish()
    })
    .into_obj();
    let xu = Closure::from_fn(2, |a| {
        let s = a[1].unbox().unwrap();
        Obj::new_ctor(0, [Obj::boxed(s), Obj::boxed(s + 1)], 0).finish()
    })
    .into_obj();
    assert_eq!(
        un(&st::state_monad_lam_4(m.clone(), f, xu.clone(), n(1))),
        (Some(11), Some(11))
    );
    // `seqLeft x y 1`: `x 1 = (1, 2)`, `y () 2 = (2, 3)`: `(1, 3)`; `seqRight`: `(2, 3)`.
    assert_eq!(
        un(&st::state_monad_lam_7(
            m.clone(),
            x.clone(),
            xu.clone(),
            n(1)
        )),
        (Some(1), Some(3))
    );
    assert_eq!(
        un(&st::state_monad_lam_9(
            m.clone(),
            x.clone(),
            xu.clone(),
            n(1)
        )),
        (Some(2), Some(3))
    );
    // `throw` lifted: `throw e s` binds the base `throw e` (here: `e` itself) to `(e, s)`.
    let exc = Obj::new_ctor(
        0,
        [
            Closure::from_fn(2, |a| a[1].clone()).into_obj(),
            Closure::from_fn(3, |a| Closure::cast_ref(&a[2]).apply1(a[1].clone())).into_obj(),
        ],
        0,
    )
    .finish();
    assert_eq!(
        un(&st::state_except_lam_1(exc.clone(), m.clone(), n(4), n(9))),
        (Some(4), Some(9))
    );
    // `tryCatch x c s` with the handler applied to `x s`: `c (x s) s`.
    let c = Closure::from_fn(2, |a| {
        Obj::new_ctor(0, [a[0].clone(), a[1].clone()], 0).finish()
    })
    .into_obj();
    let r = st::state_except_lam_3(exc.clone(), x.clone(), c.clone(), n(5));
    let inner = r.ctor().unwrap().field(0).clone();
    assert_eq!(un(&inner), (Some(5), Some(6)));
    // StateRefT': `tryCatch x c r` runs the handler on `x r` with `r`.
    let r2 = sr::state_ref_except_lam_2(exc.clone(), x.clone(), c, n(3));
    assert_eq!(r2.ctor().unwrap().field(1).unbox(), Some(3));
    // ReaderT: `seq f x r` through the base `seq` (Id's: `f <*> x ()`), `map f x r`.
    let seq = Closure::from_fn(4, |a| {
        let g = a[2].clone();
        let xv = Closure::cast_ref(&a[3]).apply1(Obj::boxed(0));
        Closure::cast_ref(&g).apply1(xv)
    })
    .into_obj();
    let fr = Closure::from_fn(1, |a| {
        let r = a[0].unbox().unwrap();
        Closure::from_fn_with(vec![Obj::boxed(r)], 1, |c, b| {
            Obj::boxed(b[0].unbox().unwrap() + c[0].unbox().unwrap())
        })
        .into_obj()
    })
    .into_obj();
    let xr = Closure::from_fn(2, |a| Obj::boxed(a[1].unbox().unwrap() * 2)).into_obj();
    assert_eq!(pl::reader_app_lam_4(seq, fr, xr, n(5)).unbox(), Some(15));
    // EStateM: `seqLeft x y s` keeps `x`'s value; an error result passes through.
    let ok = |a: usize, s: usize| Obj::new_ctor(0, [Obj::boxed(a), Obj::boxed(s)], 0).finish();
    let xs = Closure::from_fn(1, move |a| {
        Obj::new_ctor(0, [Obj::boxed(1), Obj::boxed(a[0].unbox().unwrap() + 1)], 0).finish()
    })
    .into_obj();
    let ys = Closure::from_fn(2, move |a| {
        Obj::new_ctor(0, [Obj::boxed(2), Obj::boxed(a[1].unbox().unwrap() + 1)], 0).finish()
    })
    .into_obj();
    assert_eq!(
        un(&pl::estate_monad_lam_2(xs.clone(), ys.clone(), n(0))),
        un(&ok(1, 2))
    );
    assert_eq!(
        un(&pl::estate_monad_lam_0(n(9), xs.clone(), n(0))),
        un(&ok(9, 1))
    );
    let err = Closure::from_fn(1, |a| {
        Obj::new_ctor(1, [Obj::boxed(7), a[0].clone()], 0).finish()
    })
    .into_obj();
    let r = pl::estate_monad_lam_2(err, ys, n(0));
    assert_eq!(r.ctor().unwrap().tag(), 1);
    // `Macro.throwError msg ctx s`: `error (.error ctx.ref msg) s`.
    let ctx = Obj::new_ctor(0, [n(0), n(0), n(0), n(0), n(0), n(42)], 0).finish();
    let r = pl::macro_throw_error_red_arg(s("boom").into_obj(), &ctx, n(1));
    let rc = r.ctor().unwrap();
    assert_eq!((rc.tag(), rc.field(1).unbox()), (1, Some(1)));
    assert_eq!(rc.field(0).ctor().unwrap().field(0).unbox(), Some(42));
    // Lists and arrays.
    let l = |xs: &[usize]| List::from_vec(xs.iter().map(|&x| Obj::boxed(x)).collect()).into_obj();
    let v = |o: Obj| {
        List::<Obj>::from_obj(o)
            .iter()
            .map(|x| x.unbox().unwrap())
            .collect::<Vec<_>>()
    };
    let even =
        Closure::from_fn(1, |a| Obj::boxed((a[0].unbox().unwrap() % 2 == 0) as usize)).into_obj();
    assert_eq!(
        v(
            slean_init::core_data::init::data::list::basic::list_filter_tr_loop_red_arg(
                even,
                l(&[1, 2, 3, 4]),
                l(&[0])
            )
        ),
        [0, 2, 4]
    );
    assert_eq!(
        ge::list_get_bang_internal_red_arg(&n(0), &l(&[5, 6, 7]), n(2)).unbox(),
        Some(7)
    );
    let sub = slean_init::core_data::init::data::array::subarray::array_to_subarray_red_arg(
        LArray::from_vec(vec![n(1), n(2), n(3)]).into_obj(),
        n(5),
        n(9),
    );
    let sc = sub.ctor().unwrap();
    assert_eq!(
        (sc.field(1).unbox(), sc.field(2).unbox()),
        (Some(3), Some(3))
    );
    let text = |o: Obj| {
        let f = lean_types::init::data::format::basic::Format::from_obj(o);
        slean_init::core_data::init::data::format::basic::pretty(
            f,
            &Nat::small(120),
            Nat::small(0),
            Nat::small(0),
        )
        .as_str()
        .to_string()
    };
    let nat_repr = Closure::from_fn(2, |a| {
        lean_types::init::data::format::basic::Format::text(LString::new(
            &a[0].unbox().unwrap().to_string(),
        ))
        .into_obj()
    })
    .into_obj();
    let lr = slean_init::core_data::init::data::repr::list_repr_red_arg;
    assert_eq!(text(lr(nat_repr.clone(), l(&[1, 2, 3]))), "[1, 2, 3]");
    assert_eq!(text(lr(nat_repr, l(&[]))), "[]");
    // Numbers: `Repr Int` parenthesizes a negative at application precedence.
    let int = |v: i64| Int::from_i64(v).into_obj();
    assert_eq!(
        text(ar::int::repr::int_inst_repr_lam(&int(-5), &n(1024))),
        "(-5)"
    );
    assert_eq!(
        text(ar::int::repr::int_inst_repr_lam(&int(-5), &n(0))),
        "-5"
    );
    assert_eq!(
        text(ar::s_int::basic::inst_repr_int8_lam(0xff, &n(1024))),
        "(-1)"
    );
    let st_ = |o: Obj| LString::from_obj(o).as_str().to_string();
    assert_eq!(
        st_(ar::s_int::basic::inst_to_string_int16_lam(0x8000)),
        "-32768"
    );
    assert_eq!(
        st_(ar::s_int::basic::inst_to_string_isize_lam(usize::MAX)),
        "-1"
    );
    let rat = |num: i64, den: usize| {
        Obj::new_ctor(
            0,
            [Int::from_i64(num).into_obj(), Nat::small(den).into_obj()],
            0,
        )
        .finish()
    };
    assert_eq!(
        st_(ar::rat::basic::inst_to_string_rat_lam(rat(-3, 4))),
        "-3/4"
    );
    assert_eq!(st_(ar::rat::basic::inst_to_string_rat_lam(rat(5, 1))), "5");
    assert_eq!(
        text(ar::rat::basic::inst_repr_rat_lam(rat(-3, 4), &n(0))),
        "(-3 : Rat)/4"
    );
    assert!(Int::from_obj(ar::int::basic::int_inst_max_lam(&int(-2), &int(3))) == Int::from_i64(3));
    assert_eq!(
        (
            ar::u_int::basic::inst_max_uint16_lam(3, 9),
            ar::u_int::basic::inst_min_uint64_lam(3, 9)
        ),
        (9, 3)
    );
    use ar::float::model::unpacked::sign as sg;
    assert_eq!(
        (
            sg::sign_inst_mul_lam(0, 0),
            sg::sign_inst_mul_lam(0, 1),
            sg::sign_inst_neg_lam(1),
            sg::sign_inst_ord_lam(0, 1)
        ),
        (1, 0, 0, 0)
    );
    use slean_init::system::init::system::{file_path as fp, io};
    assert_eq!(
        text(fp::inst_repr_file_path_lam(s("a/b").into_obj(), &n(1024))),
        "(FilePath.mk \"a/b\")"
    );
    assert_eq!(
        (
            io::inst_max_task_state_lam(0, 2),
            io::inst_min_task_state_lam(0, 2)
        ),
        (2, 0)
    );
    let some_c = |c: char| Obj::new_ctor(1, [Obj::boxed(c as usize)], 0).finish();
    assert_eq!(
        (
            fp::option_char_beq_spec(&some_c(':'), &some_c(':')),
            fp::option_char_beq_spec(&some_c(':'), &n(0))
        ),
        (1, 0)
    );
}

/// spec 002 FR28: the lambdas Init.Notation's, Init.Prelude's and Init.GrindInstances.Ring.Int's
/// generated constants close over compute as their instances do: `TSyntax.raw`, `fun k => [k]`,
/// `HAdd`/`Pow`/`SMul` through the class's operation, `nsmul n i = (n : Int) * i`.
#[test]
fn notation_prelude_and_grind_lambdas_compute_as_their_instances_do() {
    use lean_obj::closure::Closure;
    use lean_obj::{Int, Obj};
    use slean_init::core_data::init::{grind_instances, notation, prelude as pl};
    let s = Obj::boxed(7);
    assert_eq!(
        notation::inst_coe_out_tsyntax_syntax_lam(&s).unbox(),
        Some(7)
    );
    let l = notation::inst_coe_syntax_node_kind_syntax_node_kinds_lam(Obj::boxed(3));
    let v: Vec<_> = List::<Obj>::from_obj(l).iter().map(|x| x.unbox()).collect();
    assert_eq!(v, [Some(3)]);
    let add = Closure::from_fn(2, |a| {
        Obj::boxed(a[0].unbox().unwrap() + a[1].unbox().unwrap())
    })
    .into_obj();
    assert_eq!(
        pl::inst_hadd_lam(add.clone(), Obj::boxed(2), Obj::boxed(3)).unbox(),
        Some(5)
    );
    assert_eq!(
        pl::inst_pow_nat_lam(add.clone(), Obj::boxed(2), Obj::boxed(4)).unbox(),
        Some(6)
    );
    assert_eq!(
        pl::inst_smul_of_mul_lam(add, Obj::boxed(1), Obj::boxed(1)).unbox(),
        Some(2)
    );
    let r = grind_instances::ring::int::inst_comm_ring_int_lam(
        Nat::small(3).into_obj(),
        &Int::from_i64(-4).into_obj(),
    );
    assert!(Int::from_obj(r) == Int::from_i64(-12));
}

/// spec 002 FR28: v4.37's new Init/Std definitions compute as their Lean sources do:
/// `Dyadic.toRat` (Init/Data/Dyadic/Basic.lean), the offsets' scalar `HDiv`/`HMul` instances
/// (Std/Time/Date/Unit/Day.lean, … : `Int.tdiv` and `Int.mul` of the value) and `Duration`'s
/// (Std/Time/Duration.lean: on the nanoseconds).
#[test]
fn v4_37_instances_compute_as_their_sources_do() {
    use lean_obj::{Int, Obj};
    use lean_types::init::data::dyadic::basic::Dyadic;
    use lean_types::lean_std::time::duration::Duration;
    use lean_types::lean_std::time::internal::unit_val::UnitVal;
    use lean_types::prelude::*;
    use slean_init::core_data::init::data::dyadic::basic as dy;
    use slean_init::system::lean_std::time::{duration, instances as ti};
    let i = |v: i64| Int::from_i64(v);
    let rat = |d: Dyadic| {
        let r = dy::dyadic_to_rat(d);
        (r.num().to_i64().unwrap(), r.den().to_u64().unwrap())
    };
    // 0, 3/4 (`ofOdd 3 2`), 12 (`ofOdd 3 (-2)`).
    assert_eq!(rat(Dyadic::zero()), (0, 1));
    assert_eq!(rat(Dyadic::of_odd(i(3), i(2))), (3, 4));
    assert_eq!(rat(Dyadic::of_odd(i(3), i(-2))), (12, 1));
    // `Int.tdiv` rounds toward zero: -7 / 2 = -3.
    let int_of = |o: Obj| Int::from_obj(o).to_i64().unwrap();
    assert_eq!(
        int_of(ti::day_inst_hdiv_offset_int_aux_1(
            &i(-7).into_obj(),
            &i(2).into_obj()
        )),
        -3
    );
    assert_eq!(
        int_of(ti::hour_inst_hdiv_offset_nat_aux_1(
            &i(-7).into_obj(),
            Nat::small(2).into_obj()
        )),
        -3
    );
    assert_eq!(
        int_of(ti::second_inst_hmul_nat_offset_aux_1(
            Nat::small(3).into_obj(),
            &i(-5).into_obj()
        )),
        -15
    );
    assert_eq!(
        int_of(ti::week_inst_hmul_offset_int_aux_1(
            &i(4).into_obj(),
            &i(-2).into_obj()
        )),
        -8
    );
    // A duration of 3.5 s: halved, 1.75 s; tripled, 10.5 s.
    let d = duration::of_nanoseconds(&UnitVal::from_obj(i(3_500_000_000).into_obj())).into_obj();
    let parts = |o: Obj| {
        let d = Duration::from_obj(o);
        let s = Int::cast_ref(d.second().as_obj()).to_i64().unwrap();
        (s, Int::cast_ref(d.nano()).to_i64().unwrap())
    };
    assert_eq!(
        parts(ti::duration_inst_hdiv_nat_lam_0(
            &d,
            Nat::small(2).into_obj()
        )),
        (1, 750_000_000)
    );
    assert_eq!(
        parts(ti::duration_inst_hdiv_int_lam_0(&d, &i(-2).into_obj())),
        (-1, -750_000_000)
    );
    assert_eq!(
        parts(ti::duration_inst_hmul_nat_lam_0(
            Nat::small(3).into_obj(),
            &d
        )),
        (10, 500_000_000)
    );
    assert_eq!(
        parts(ti::duration_inst_hmul_nat_1_lam_0(
            &d,
            Nat::small(3).into_obj()
        )),
        (10, 500_000_000)
    );
}

/// spec 002 FR28: the functions and compiled lambdas of the Init modules elaborator core swapped
/// whole compute as their Lean sources do: Dyadic arithmetic (Init/Data/Dyadic/Basic.lean),
/// `Char.succ?`/`succMany?` skipping the surrogates, character range sizes, `ByteArray`'s
/// lexicographic order, `String.Pos.Raw`'s min/max, the unsigned `Ord`s, `instOrdOfDecidableLE`.
#[test]
fn swapped_init_modules_functions_compute_as_their_sources_do() {
    use dyadic::basic as dy;
    use lean_obj::closure::Closure;
    use lean_obj::{Int, Obj};
    use lean_types::init::data::dyadic::basic::{Dyadic, DyadicView};
    use slean_init::core_data::init::data::{byte_array, char, dyadic, ord, order, range, string};
    let parts = |d: &Dyadic| match d.view() {
        DyadicView::Zero => None,
        DyadicView::OfOdd { n, k } => Some((n.to_i64().unwrap(), k.to_i64().unwrap())),
    };
    let i = |v: i64| Int::from_i64(v);
    // 12 = 3 * 2^2: `ofOdd 3 (-2)`; 0 is `zero`.
    assert_eq!(parts(&dy::dyadic_of_int(&i(12))), Some((3, -2)));
    assert_eq!(parts(&dy::dyadic_of_int(&i(0))), None);
    // 1 + 1/2 = 3/2: `ofOdd 3 1`; 3/2 - 3/2 = 0; (3/2) * (3/2) = 9/4.
    let half = dy::dyadic_shift_right(dy::dyadic_of_int(&i(1)), &i(1));
    let three_halves = dy::dyadic_add(dy::dyadic_of_int(&i(1)), half);
    assert_eq!(parts(&three_halves), Some((3, 1)));
    assert_eq!(
        parts(&dy::dyadic_sub(three_halves.clone(), three_halves.clone())),
        None
    );
    assert_eq!(
        parts(&dy::dyadic_mul(&three_halves, three_halves.clone())),
        Some((9, 2))
    );
    assert_eq!(
        parts(&dy::dyadic_pow(three_halves.clone(), Nat::small(3))),
        Some((27, 3))
    );
    assert_eq!(
        parts(&dy::dyadic_pow(Dyadic::zero(), Nat::small(0))),
        Some((1, 0))
    );
    assert_eq!(parts(&dy::dyadic_neg(three_halves.clone())), Some((-3, 1)));
    assert_eq!(
        parts(&dy::dyadic_shift_left(three_halves, &i(3))),
        Some((3, -2))
    );
    // 1/2 + 1/4 = 3/4 (different precisions), 6 + 1/2 = 13/2.
    let quarter = dy::dyadic_shift_right(dy::dyadic_of_int(&i(1)), &i(2));
    let h = dy::dyadic_shift_right(dy::dyadic_of_int(&i(1)), &i(1));
    assert_eq!(parts(&dy::dyadic_add(h.clone(), quarter)), Some((3, 2)));
    assert_eq!(
        parts(&dy::dyadic_add(dy::dyadic_of_int(&i(6)), h)),
        Some((13, 1))
    );
    // Characters around the surrogates.
    let c = |v: u32| std::char::from_u32(v).unwrap();
    let some_val = |o: lean_types::Option<lean_types::Boxed<u32>>| {
        o.into_obj()
            .ctor()
            .map(|k| k.field(0).unbox().unwrap() as u32)
    };
    use char::ordinal as co;
    assert_eq!(some_val(co::char_succ_q(c(0xd7fe))), Some(0xd7ff));
    assert_eq!(some_val(co::char_succ_q(c(0xd7ff))), Some(0xe000));
    assert_eq!(some_val(co::char_succ_q(c(0x10ffff))), None);
    assert_eq!(
        some_val(co::char_succ_many_q(&Nat::small(2), c(0xd7fe))),
        Some(0xe000)
    );
    assert_eq!(
        some_val(co::char_succ_many_q(&Nat::small(1), c(0x10ffff))),
        None
    );
    let n = |o: Obj| Nat::from_obj(o).to_u64().unwrap();
    use range::polymorphic::char as rc;
    assert_eq!(n(rc::char_has_size_lam(0xd7ff, 0xe000)), 2);
    assert_eq!(n(rc::char_has_size_1_lam(0x61, 0x63)), 2);
    assert_eq!(n(rc::char_has_size_2_lam(0x10ffff)), 1);
    // ByteArray's lexicographic order.
    let ba = |b: &[u8]| lean_types::ByteArray::from_obj(LByteArray::from_slice(b).into_obj());
    use byte_array::lex as bl;
    assert!(bl::byte_array_inst_decidable_lt(&ba(&[1, 2]), &ba(&[1, 3])));
    assert!(bl::byte_array_inst_decidable_lt(&ba(&[1]), &ba(&[1, 0])));
    assert!(bl::byte_array_inst_decidable_le(&ba(&[2]), &ba(&[2])));
    assert!(!bl::byte_array_inst_decidable_le(&ba(&[3]), &ba(&[2, 9])));
    let (x, y) = (ba(&[1]).into_obj(), ba(&[0, 5]).into_obj());
    let bytes = |o: Obj| LByteArray::cast_ref(&o).as_slice().to_vec();
    assert_eq!(bytes(bl::byte_array_linear_order_min_lam(&x, &y)), [0, 5]);
    assert_eq!(bytes(bl::byte_array_linear_order_max_lam(&x, &y)), [1]);
    // String.Pos.Raw and the unsigned orders.
    use string::order_instances as so;
    assert_eq!(
        n(so::pos_raw_linear_order_min_lam(
            &Obj::boxed(3),
            &Obj::boxed(5)
        )),
        3
    );
    assert_eq!(
        n(so::pos_raw_linear_order_max_lam(
            &Obj::boxed(3),
            &Obj::boxed(5)
        )),
        5
    );
    assert_eq!(
        (
            ord::u_int::uint8_inst_ord_lam(1, 2),
            ord::u_int::uint64_inst_ord_lam(7, 7),
            ord::u_int::usize_inst_ord_lam(9, 2)
        ),
        (0, 1, 2)
    );
    let le =
        Closure::from_fn(2, |a| Obj::boxed((a[0].unbox() <= a[1].unbox()) as usize)).into_obj();
    let cmp = |a, b| {
        order::package_factories::inst_ord_of_decidable_le_lam(
            le.clone(),
            Obj::boxed(a),
            Obj::boxed(b),
        )
    };
    assert_eq!((cmp(1, 2), cmp(2, 2), cmp(3, 2)), (0, 1, 2));
}

/// spec 002 FR29: `String.fromUTF8Lossy` on its docstring's examples: an invalid byte and the
/// continuation bytes right after it become one `�` (a surrogate's three bytes one `�`, where
/// Rust's `from_utf8_lossy` gives three).
#[test]
fn from_utf8_lossy_replaces_each_failure_and_its_continuations_once() {
    use slean_init::core_data::init::data::string::lossy::from_utf8_lossy_str as lossy;
    assert_eq!(lossy(&[0x4C, 0xE2, 0x88, 0x83, 0x4E]), "L∃N");
    assert_eq!(lossy(&[0x61, 0xFF, 0x62]), "a\u{FFFD}b");
    assert_eq!(lossy(&[0x61, 0xE2, 0x88, 0x62]), "a\u{FFFD}b");
    assert_eq!(lossy(&[0x61, 0xED, 0xA0, 0x80, 0x62]), "a\u{FFFD}b");
    assert_eq!(lossy(&[0x61, 0x80, 0x80, 0x80, 0x62]), "a\u{FFFD}b");
    assert_eq!(lossy(&[0xFF, 0xFF]), "\u{FFFD}\u{FFFD}");
    assert_eq!(lossy(&[0xE2, 0x41]), "\u{FFFD}A");
    assert_eq!(lossy(&[0x61, 0xE2, 0x88]), "a\u{FFFD}");
    assert_eq!(lossy(b""), "");
}

/// spec 036 FR3: v4.37's `lean_nat_extended_gcd_fallback` (the `@[export]` of
/// Init/Data/Nat/ExtendedGcd.lean's private `extendedGcdFallback`), which the runtime's
/// `Nat.extendedGcd` falls back to and compiled code may call by name: defined (a program naming it
/// links), its arguments owned, and its results `extendedGcd.go a 1 0 b 0 1`'s: the docstring's
/// examples, the zero cases, and numbers past 2^64.
#[test]
fn extended_gcd_fallback_is_exported_as_lean_computes_it() {
    use lean_types::init::data::nat::extended_gcd::{ExtendedGcdResult, ExtendedGcdResultApi as _};
    lean_obj::import! {
        fn fallback(a: Nat, b: Nat) -> ExtendedGcdResult = "lean_nat_extended_gcd_fallback";
    }
    let r = |a: Nat, b: Nat| {
        let r = fallback(a, b);
        format!("{} {} {}", r.gcd(), r.coeff_a(), r.coeff_b())
    };
    let n = Nat::from_u64;
    assert_eq!(r(n(240), n(46)), "2 -9 47");
    assert_eq!(r(n(0), n(19)), "19 0 1");
    assert_eq!(r(n(19), n(0)), "19 1 0");
    assert_eq!(r(n(0), n(0)), "0 0 1");
    let p70 = n(1).shiftl(&n(70));
    assert_eq!(r(n(3).mul(&p70), n(5).mul(&p70)), format!("{p70} 2 -1"));
}

/// spec 001 FR1: `lean_list_to_array` and `lean_array_to_list_impl` (the `@[export]`s of
/// `List.toArrayImpl` and `Array.toListImpl`, which stock's object.cpp calls for `Array.mk` and the
/// `Array.toList` projection, the element type erased, and a program linked against slean's
/// `libleanshared` may name): defined, consuming their argument, the elements in order.
#[test]
fn list_array_conversions_are_exported() {
    use lean_obj::{LArray, Obj};
    use lean_types::{List, ListApi as _};
    lean_obj::import! {
        fn to_array(erased: Obj, xs: List<Obj>) -> LArray<Obj> = "lean_list_to_array";
        fn to_list(erased: Obj, xs: LArray<Obj>) -> List<Obj> = "lean_array_to_list_impl";
    }
    let elems = || (1..=3u64).map(|i| Nat::from_u64(i).into_obj());
    let list = List::from_vec(elems().collect());
    let arr = to_array(Obj::boxed(0), list);
    let small = |o: &Obj| o.unbox();
    assert_eq!(
        arr.iter().map(small).collect::<Vec<_>>(),
        [Some(1), Some(2), Some(3)]
    );
    let back = to_list(Obj::boxed(0), arr);
    assert_eq!(
        back.iter().map(small).collect::<Vec<_>>(),
        [Some(1), Some(2), Some(3)]
    );
}

/// spec 002 FR35: pushing more characters than memory holds ends the process as it does in Lean, out
/// of memory. (2^64 characters were read as none.)
#[test]
fn pushing_more_than_memory_holds_is_out_of_memory() {
    const CHILD: &str = "SLEAN_PUSHN_CHILD";
    if let Ok(e) = std::env::var(CHILD) {
        let n = Nat::small(2).pow(&Nat::small(e.parse().unwrap()));
        let s = slean_init::core_data::init::data::string::defs::string_pushn_impl(
            LString::new("x"),
            'a',
            n,
        );
        unreachable!("a string of {} bytes", s.as_bytes().len());
    }
    for e in ["63", "64", "128"] {
        let out = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "pushing_more_than_memory_holds_is_out_of_memory"])
            .env(CHILD, e)
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(1), "2^{e}: {stderr}");
        assert!(stderr.contains("out of memory"), "2^{e}: {stderr}");
    }
}

/// spec 002 FR36: `Array.groupByKey` counts a group as Lean does, by whether its bucket still has the
/// key once the group is updated, for a `BEq` that is no equality (`<` here; the size and the groups
/// are stock Lean v4.36.0's).
#[test]
fn groups_are_counted_by_the_keys_their_buckets_have() {
    use lean_obj::closure::Closure;
    use slean_init::core_data::lean_std::data::hash_map::basic::array_group_by_key;
    let n = |o: &lean_obj::Obj| o.unbox().unwrap();
    let less = Closure::from_fn(2, |a| {
        lean_obj::Obj::boxed((a[0].unbox() < a[1].unbox()) as usize)
    });
    let same_hash = Closure::from_fn(1, |_| lean_types::Boxed::<u64>::new(0).into_obj());
    let by_three = Closure::from_fn(1, |a| lean_obj::Obj::boxed(a[0].unbox().unwrap() % 3));
    let m = array_group_by_key(
        lean_types::init::prelude::BEq::from_obj(less.into_obj()),
        lean_types::init::prelude::Hashable::from_obj(same_hash.into_obj()),
        by_three.into_obj(),
        LArray::from_vec([0, 1, 2, 3, 4, 5, 7].map(lean_obj::Obj::boxed).to_vec()),
    );
    let m = m.into_obj();
    let c = m.ctor().unwrap();
    let mut groups = Vec::new();
    let mut l = LArray::<lean_obj::Obj>::cast_ref(c.field(1)).as_slice()[0].clone();
    while let Some(cell) = l.clone().ctor() {
        let xs = LArray::<lean_obj::Obj>::cast_ref(cell.field(1));
        groups.push((n(cell.field(0)), xs.iter().map(n).collect::<Vec<_>>()));
        l = cell.field(2).clone();
    }
    assert_eq!(n(c.field(0)), 1);
    assert_eq!(
        groups,
        [(1, vec![7]), (2, vec![3, 4, 5]), (2, vec![0, 1, 2])]
    );
}

/// spec 036 FR3: Init.Data.Nat.ExtendedGcd's derived instances (`deriving Repr, DecidableEq,
/// Inhabited`, instantiated from lean-types' derives by slean-init's `derived` line) answer as
/// stock v4.37.0's do (`#eval`): the structure's repr at any precedence and its decidable
/// equality. With them the module's initializer has its table row (no init gap).
#[test]
fn extended_gcd_result_instances_are_stock_s() {
    use lean_types::init::data::nat::extended_gcd::{ExtendedGcdResult, ExtendedGcdResultApi as _};
    lean_obj::import! {
        fn repr(x: ExtendedGcdResult, prec: &Nat) -> Format = "l_Nat_instReprExtendedGcdResult_repr";
        fn dec_eq(x: &ExtendedGcdResult, y: &ExtendedGcdResult) -> bool = "l_Nat_instDecidableEqExtendedGcdResult_decEq";
        fn fallback(a: Nat, b: Nat) -> ExtendedGcdResult = "lean_nat_extended_gcd_fallback";
    }
    let r = |a: u64, b: u64| fallback(Nat::from_u64(a), Nat::from_u64(b));
    assert_eq!(
        render(repr(r(240, 46), &Nat::small(0))),
        "{ gcd := 2, coeffA := -9, coeffB := 47 }"
    );
    assert_eq!(
        render(repr(r(3, 5), &Nat::small(1024))),
        "{ gcd := 1, coeffA := 2, coeffB := -1 }"
    );
    let mk = |g: u64, a: i64, b: i64| {
        ExtendedGcdResult::mk(
            Nat::from_u64(g),
            lean_obj::Int::from_i64(a),
            lean_obj::Int::from_i64(b),
        )
    };
    assert!(dec_eq(&r(240, 46), &mk(2, -9, 47)));
    assert!(!dec_eq(&r(240, 46), &mk(2, -9, 48)));
}
