//! Tests of the generated safe views: constructors take owned values and
//! read back through checked views; a wrong shape panics instead of reading out of bounds.

use lean_obj::{LArray, LString, Lean, Nat, Obj, Value};
use lean_types::init::prelude::{LEApi, SourceInfo, Syntax, SyntaxView};
use lean_types::lean::data::position::Position;
use lean_types::lean::server::test::runner::GetGoToLocationParamsApi;
use lean_types::prelude::*;
use lean_types::{Boxed, List, Option, Prod};
// The runtime's big-number C entries, which lean-obj's `Nat` calls, linked into the test binary.
use slean_rt_full as _;

// Init is not linked: the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
pub extern "C" fn lean_io_eprintln(
    _s: *mut slean_rt::lean::lean_object,
) -> *mut slean_rt::lean::lean_object {
    slean_rt::lean::lean_box(0)
}

/// spec 016 FR1, FR4: owned-only constructors, getters, and updates that leave other holders' values alone.
#[test]
fn structure_constructor_getters_and_updates() {
    let p = Position::mk(Nat::small(3), Nat::small(14));
    assert_eq!(
        (p.line().to_small(), p.column().to_small()),
        (Some(3), Some(14))
    );
    let shared = p.clone();
    let q = p.with_column(Nat::small(15));
    assert_eq!(q.column().to_small(), Some(15));
    // The other holder of the shared object keeps its value.
    assert_eq!(shared.column().to_small(), Some(14));
    let v = q.view();
    assert_eq!(v.line.to_small(), Some(3));
}

/// spec 016 FR2: views destructure by checked shape.
#[test]
fn inductive_constructors_and_views() {
    let a = Syntax::atom(SourceInfo::none(), LString::new("by"));
    match a.view() {
        SyntaxView::Atom { val, .. } => assert_eq!(val.as_str(), "by"),
        _ => panic!("not an atom"),
    }
    assert!(matches!(Syntax::missing().view(), SyntaxView::Missing));
    let args = LArray::from_vec(vec![a.clone(), Syntax::missing()]);
    let n = Syntax::node(SourceInfo::none(), Lean::from_obj(Obj::boxed(0)), args);
    match n.view() {
        SyntaxView::Node { args, .. } => assert_eq!(args.len(), 2),
        _ => panic!("not a node"),
    }
}

/// spec 016 FR3: a wrong shape panics with the type's name.
#[test]
#[should_panic(expected = "Position: not a Position")]
fn a_wrong_shape_panics() {
    let s = LString::new("not a position").into_obj();
    let _ = Lean::<lean_types::lean::data::position::kinds::Position>::from_obj(s).line();
}

/// spec 016: the hand-written containers.
#[test]
fn containers() {
    let l: List<LString> = List::from_vec(vec![LString::new("a"), LString::new("b")]);
    assert_eq!(l.iter().map(|s| s.as_str()).collect::<Vec<_>>(), ["a", "b"]);
    assert!(List::<LString>::nil().is_nil());
    let o: Option<Nat> = Option::some(Nat::small(5));
    assert_eq!(o.get().and_then(|n| n.to_small()), Some(5));
    assert!(Option::<Nat>::none().get().is_none());
    let p: Prod<Nat, LString> = Prod::new(Nat::small(1), LString::new("x"));
    assert_eq!((p.fst().to_small(), p.snd().as_str()), (Some(1), "x"));
    assert!(Boxed::<bool>::new(true).get());
    assert_eq!(Boxed::<u64>::new(u64::MAX).get(), u64::MAX);
    assert_eq!(Boxed::<f64>::new(2.5).get(), 2.5);
    assert_eq!(Boxed::<u32>::new(7).get(), 7);
    let _ = Obj::boxed(0);
}

/// spec 016 FR2: a structure whose fields are all erased (a `Prop`-valued class such as `LE`) is
/// the boxed scalar of its constructor at runtime, which its view and `matches` accept.
#[test]
fn fieldless_structures_are_boxed_scalars() {
    use lean_obj::Kind;
    use lean_types::init::prelude::{LE, kinds};
    let le: LE<lean_obj::Obj> = LE::mk();
    assert_eq!(le.obj().unbox(), Some(0));
    let _ = le.view();
    assert!(kinds::LE::<lean_obj::Obj>::matches(le.obj()));
}

/// spec 016 FR5: a scalar field of a constructor with a `usize` field sits past it, where
/// compiled Lean reads it (`GetGoToLocationParams` is a `GoToKind` and a `USize`).
#[test]
fn scalars_follow_usize_fields() {
    use lean_types::lean::server::go_to::GoToKind;
    use lean_types::lean::server::test::runner::GetGoToLocationParams;
    let p = GetGoToLocationParams::mk(GoToKind::Type, 2);
    assert_eq!((p.kind(), p.info()), (GoToKind::Type, 2));
    let c = p.obj().ctor().expect("a constructor object");
    assert_eq!((c.usize(0), c.u8(8)), (2, GoToKind::Type as u8));
    let q = p.with_kind(GoToKind::Definition);
    assert_eq!((q.kind(), q.info()), (GoToKind::Definition, 2));
}

/// spec 002 FR20: a one-field configuration structure over a `Bool` (`ConstructorConfig`) is its
/// boxed field; its wrapper carries the descriptor: one field, read and replaced whole.
#[test]
fn bool_config_wrapper_descriptor() {
    use lean_types::derive_config::{ConfigTy, LeanConfig, LeanConfigTy};
    use lean_types::init::tactics::ConstructorConfigCfg;
    let d = <ConstructorConfigCfg as LeanConfig>::config_desc();
    assert_eq!(
        d.name,
        slean_base::name!("Lean.Parser.Tactic.ConstructorConfig")
    );
    assert_eq!(d.fields.len(), 1);
    let f = &d.fields[0];
    assert_eq!(
        (f.name, f.proj.text()),
        ("first", "Lean.Parser.Tactic.ConstructorConfig.first")
    );
    assert!(matches!(f.ty, ConfigTy::Bool));
    let on = Obj::boxed(1);
    assert_eq!((f.get)(&on).unbox(), Some(1));
    assert_eq!((f.set)(Obj::boxed(0), on).unbox(), Some(1));
    let c = ConstructorConfigCfg::from_obj(Obj::boxed(1));
    assert!(c.view());
    assert!(!ConstructorConfigCfg::from_obj(Obj::boxed(0)).view());
    let ConfigTy::Ind(ind) = <ConstructorConfigCfg as LeanConfigTy>::TY else {
        panic!("a structure's descriptor");
    };
    let ind = ind();
    assert_eq!(ind.ctors.len(), 1);
    assert_eq!(
        ind.ctors[0].name,
        slean_base::name!("Lean.Parser.Tactic.ConstructorConfig.mk")
    );
    assert_eq!((ind.ctors[0].mk)(vec![Obj::boxed(1)]).unbox(), Some(1));
}

/// spec 002 FR34: a structure's `update_<f>` and a trivial structure's `into_<f>` hand the field
/// over exclusive when the structure was, so an update of it after is in place (the same array);
/// a shared structure's field is copied and its other holder keeps the old one.
#[test]
fn field_updates_take_the_field_out() {
    use lean_types::lean::elab::doc_string::builtin::{DocCode, DocCodeApi as _};
    use lean_types::lean::util::profiler::{FrameTable, FrameTableApi as _};
    let t = FrameTable::mk(
        LArray::new(),
        LArray::from_vec(vec![Nat::small(1)]),
        LArray::new(),
        LArray::new(),
        LArray::new(),
        LArray::new(),
        LArray::new(),
        LArray::new(),
        LArray::new(),
        LArray::new(),
        Nat::small(1),
    );
    let depths = t.inline_depth().as_obj().addr();
    let t = t.update_inline_depth(|d| d.set(0, Nat::small(2)));
    assert_eq!(
        t.inline_depth().as_obj().addr(),
        depths,
        "exclusive: in place"
    );
    let kept = t.clone();
    let t = t.update_inline_depth(|d| d.set(0, Nat::small(3)));
    assert_ne!(t.inline_depth().as_obj().addr(), depths, "shared: copied");
    assert_eq!(kept.inline_depth().get(0).and_then(Nat::to_small), Some(2));
    assert_eq!(t.inline_depth().get(0).and_then(Nat::to_small), Some(3));
    let code = DocCode::mk(LArray::from_vec(vec![Prod::new(
        LString::new("a"),
        Option::none(),
    )]));
    let parts = code.code().as_obj().addr();
    let c = code.into_code();
    assert_eq!(c.as_obj().addr(), parts);
    assert!(
        c.as_obj().is_exclusive(),
        "the trivial structure's field, given up exclusive"
    );
}

/// spec 002 FR45: Lean's object of a name and the name that slean keeps have one another's parts, hash and text, whatever size
/// the numbers are.
#[test]
fn an_object_and_a_kept_name_are_one_name() {
    use lean_types::init::prelude::{Name, NameApi as _};
    use lean_types::names;
    use slean_base::names::{Name as Kept, Part};
    let big = "340282366920938463463374607431768211456";
    for parts in [
        &[][..],
        &[Part::Str("Nat"), Part::Str("add")],
        &[Part::Str("a.b"), Part::Num(0), Part::Str("")],
        &[Part::Num(u64::MAX), Part::Str("x»y"), Part::Num(7)],
        &[
            Part::Big("18446744073709551616"),
            Part::Str("«"),
            Part::Big(big),
            Part::Num(1),
        ],
        // (numbers below zero, which `unsafe` code makes, and those with the same digits)
        &[Part::Str("x"), Part::Big("-5"), Part::Str("y")],
        &[Part::Str("x"), Part::Num(5), Part::Str("y")],
        &[Part::Big("-18446744073709551621")],
        &[Part::Big("18446744073709551621")],
        // (spec 010 FR84: a string that is no text, and what it reads like)
        &[Part::of_bytes(b"\xffnd"), Part::Str("x")],
        &[Part::Str("And"), Part::Str("x")],
        &[Part::Str("x"), Part::of_bytes(b"a b\xc3")],
        // (spec 014 FR78: numbers that Lean never makes so, which are others than those with the same digits)
        &[Part::Str("x"), Part::Big("+5"), Part::Str("y")],
        &[Part::Str("x"), Part::Big("+05")],
        &[Part::Big("+"), Part::Big("+0")],
        &[Part::Big("+018446744073709551616"), Part::Num(0)],
    ] {
        let kept: Kept = parts.iter().copied().collect();
        let object = parts
            .iter()
            .fold(Name::anonymous(), |n, p| names::with(n, *p));
        assert!(names::parts(&object, |found| found == parts), "{kept:?}");
        assert_eq!(names::kept(&object), kept);
        assert_eq!(names::kept(&names::object(&kept)), kept);
        assert_eq!(object.hash(), kept.lean_hash());
        assert_eq!(object.to_string(), kept.to_string());
        let last = parts.iter().rev().find_map(|p| p.reading());
        assert_eq!(names::last_text(&object), last.as_deref());
    }
}

/// spec 002 FR45, spec 014 FR78: an object is the name `lit` of slean's source, or one that slean keeps, just where Lean says so: not where a number in it is an object that Lean never makes so, and not
/// where it holds another hash. (By a list under such a name, `#print axioms` left a `sorry` out: Jan 1, 2027.)
#[test]
fn an_object_is_a_name_of_the_source_where_lean_says_so() {
    use lean_obj::{LString, Nat};
    use lean_types::init::prelude::{Name, NameApi as _};
    use lean_types::names;
    use slean_base::name;
    let lit = name!("_private.Lean.Util.CollectAxioms.0.Lean.exportedAxiomsExt");
    let with_zero = |zero: Nat| {
        let of = |n: Name, text: &str| Name::str(n, LString::new(text));
        let before = ["_private", "Lean", "Util", "CollectAxioms"];
        let before = before.iter().fold(Name::anonymous(), |n, text| of(n, text));
        of(of(Name::num(before, zero), "Lean"), "exportedAxiomsExt")
    };
    let usual = with_zero(Nat::from_u64(0));
    let kept = slean_base::names::Name::from(lit);
    assert!(usual == names::of(lit));
    assert!(names::is(&usual, lit) && names::is_kept(&usual, &kept));
    assert_eq!(names::kept(&usual), kept);
    let forms = [&[][..], &[0], &[0, 0]].map(|limbs| with_zero(Nat::object_with(false, limbs)));
    let below_zero = with_zero(Nat::object_with(true, &[0]));
    let of_hash = names::holding(usual.clone(), 42);
    let others: Vec<Name> = forms.into_iter().chain([below_zero, of_hash]).collect();
    for (i, other) in others.iter().enumerate() {
        assert!(usual != *other, "{i}");
        assert!(!names::is(other, lit), "{i}");
        assert!(!names::is_kept(other, &kept), "{i}");
        let own = names::kept(other);
        assert!(own != kept && names::is_kept(other, &own) && names::object(&own) == *other);
        for (j, next) in others.iter().enumerate() {
            assert_eq!(other == next, i == j, "{i} {j}");
            assert_eq!(own == names::kept(next), i == j, "{i} {j}");
        }
    }
    // (Lean goes by the hash of the whole name, and not by that of what it begins with)
    let below = Name::str(
        names::holding(names::of(name!("Lean")), 42),
        LString::new("x"),
    );
    assert!(names::holding(below, names::of(name!("Lean.x")).hash()) == names::of(name!("Lean.x")));
}

/// spec 014 FR78: a name stands for its prefix and its number where Lean makes it of the two, and nowhere else.
#[test]
fn a_numbered_name_is_the_one_that_lean_makes() {
    use lean_obj::{LString, Nat};
    use lean_types::init::prelude::{Name, NameApi as _};
    use lean_types::names;
    let x = Name::str(Name::anonymous(), LString::new("x"));
    let of = |n: Nat| Name::num(x.clone(), n);
    for n in [0, 5, 1 << 63, u64::MAX] {
        let usual = of(Nat::from_u64(n));
        assert!(names::numbered(&usual).is_some_and(|(pre, k)| *pre == x && k == n));
        assert!(names::is_as_made(&usual));
        let odd = names::holding(usual, 42);
        assert!(names::numbered(&odd).is_none() && !names::is_as_made(&odd));
        // (made of a prefix that holds another hash)
        let below = Name::num(names::holding(x.clone(), 42), Nat::from_u64(n));
        assert!(names::is_as_made(&below) && names::numbered(&below).is_some());
    }
    for limbs in [&[5][..], &[1 << 63, 0], &[0, 1]] {
        assert!(names::numbered(&of(Nat::object_with(false, limbs))).is_none());
    }
    assert!(names::numbered(&x).is_none() && names::numbered(&Name::anonymous()).is_none());
}
