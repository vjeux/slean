//! Generated views on objects built in Rust (slean-rt's allocator): structures, inductives,
//! enumerations, scalar fields, functional updates and containers.

use lean_abi::init::prelude::{SourceInfo, SourceInfoView, Syntax, SyntaxView};
use lean_abi::lean::data::position::Position;
use lean_abi::lean::expr::BinderInfo;
use lean_abi::{Array, BoxScalar, Boxed, Handle, List, Nat, Option, Str};

#[test]
fn structure_fields_and_updates() {
    let p = Position::mk(Nat::from_u64(3), Nat::from_u64(7));
    assert_eq!(p.line().small(), Some(3));
    assert_eq!(p.column().small(), Some(7));
    // Shared: the update copies, the original keeps its value.
    let q = p.clone().with_line(Nat::from_u64(10));
    assert_eq!(q.line().small(), Some(10));
    assert_eq!(p.line().small(), Some(3));
    // Exclusive: updated in place.
    let raw = q.as_raw();
    let r = q.with_column(Nat::from_u64(11));
    assert_eq!(r.as_raw(), raw);
    assert_eq!((r.line().small(), r.column().small()), (Some(10), Some(11)));
}

#[test]
fn inductive_views() {
    let atom = Syntax::atom(SourceInfo::none(), Str::new("foo"));
    match atom.view() {
        SyntaxView::Atom { info, val } => {
            assert!(matches!(info.view(), SourceInfoView::None));
            assert_eq!(val.as_str(), "foo");
        }
        _ => panic!("expected an atom"),
    }
    assert!(matches!(Syntax::missing().view(), SyntaxView::Missing));
    let node = Syntax::node(
        SourceInfo::none(),
        lean_abi::init::prelude::Name::anonymous(),
        Array::empty().push(atom.clone()),
    );
    match node.view() {
        SyntaxView::Node { args, .. } => assert_eq!(args.len(), 1),
        _ => panic!("expected a node"),
    }
}

#[test]
fn enums_and_containers() {
    assert_eq!(BinderInfo::from_repr(2), BinderInfo::StrictImplicit);
    let b = Boxed::new(BinderInfo::InstImplicit);
    assert_eq!(b.get(), BinderInfo::InstImplicit);
    assert_eq!(
        unsafe { BinderInfo::unbox_obj(BinderInfo::Implicit.box_obj()) },
        BinderInfo::Implicit
    );
    let l = List::cons(Nat::from_u64(1), List::cons(Nat::from_u64(2), List::nil()));
    assert_eq!(
        l.iter().map(|n| n.small().unwrap()).collect::<Vec<_>>(),
        vec![1, 2]
    );
    let o = Option::some(Str::new("x"));
    assert_eq!(o.get().map(|s| s.as_str()), Some("x"));
    assert!(Option::<Str>::none().get().is_none());
}

/// Defined by Lean's `Init`, which unit tests do not link (slean-rt's panic path references it).
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_io_eprintln(
    _s: *mut lean_abi::lean_object,
) -> *mut lean_abi::lean_object {
    panic!("lean_io_eprintln: Init is not linked into this test")
}

#[test]
fn container_operations() {
    let a = Array::from_vec(vec![Nat::from_u64(1), Nat::from_u64(2), Nat::from_u64(3)]);
    assert_eq!(a.back().and_then(|n| n.small()), Some(3));
    let b = a.extract(1, 10);
    assert_eq!(
        b.iter().map(|n| n.small().unwrap()).collect::<Vec<_>>(),
        vec![2, 3]
    );
    let c = a.clone().append(&b).shrink(4);
    assert_eq!(
        c.iter().map(|n| n.small().unwrap()).collect::<Vec<_>>(),
        vec![1, 2, 3, 2]
    );
    assert_eq!(c.pop().len(), 3);
    let l = List::from_vec(vec![Nat::from_u64(1)]).append(List::from_vec(vec![Nat::from_u64(2)]));
    assert_eq!(
        l.iter().map(|n| n.small().unwrap()).collect::<Vec<_>>(),
        vec![1, 2]
    );
    assert!(List::<Nat>::nil().is_nil());
    assert!(Nat::from_u64(2) == Nat::from_u64(2) && Nat::from_u64(2).le(&Nat::from_u64(3)));
    assert_eq!(Nat::from_u64(u64::MAX).to_usize_saturating(), usize::MAX);
}

/// The reference count of an object.
fn rc<T: Handle>(x: &T) -> i32 {
    unsafe { (*x.as_raw()).m_rc }
}

#[test]
fn constructors_take_exactly_their_arguments_references() {
    // `Obj::ctor` used to release the caller's references after storing them (a use after free).
    let s = Str::new("foo");
    assert_eq!(rc(&s), 1);
    let atom = Syntax::atom(SourceInfo::none(), s.clone());
    assert_eq!(rc(&s), 2);
    let p = Position::mk(Nat::from_u64(u64::MAX), Nat::from_u64(1));
    // Allocate, then read back: dangling fields would show here.
    let filler: Vec<Str> = (0..1000)
        .map(|i| Str::new(&format!("filler {i}")))
        .collect();
    match atom.view() {
        SyntaxView::Atom { val, .. } => assert_eq!(val.as_str(), "foo"),
        _ => panic!("expected an atom"),
    }
    assert_eq!(rc(p.line()), 1);
    let l = List::cons(s.clone(), List::nil());
    let o = Option::some(s.clone());
    let pr = lean_abi::Prod::new(s.clone(), s.clone());
    assert_eq!(rc(&s), 6);
    drop((atom, l, o, pr, filler));
    assert_eq!(rc(&s), 1);
}
