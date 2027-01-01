//! What Lean's objects are made of, for a constant that no store can hold (spec 014 FR98).
//!
//! A number below zero, a string that is no text, a variable past 2^32 or a term that says something else of itself than its parts make has no place in a store
//! ([`crate::names::Unfit`], [`crate::nbe_bridge`]'s `Reader::unsupported`): something else stands there, and no check goes by it. But a constant can
//! have one: added without a check, or written over since it got in. What stands for such a constant is taken of its objects,
//! and is never what stands for one that a store holds.

use lean_obj::graph::{Node, node};
use lean_obj::{Nat, Obj, Value as _};
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::ConstantInfo;
use lean_types::lean::expr::Expr;
use slean_base::hash::table::FxHashMap;
use slean_base::hash::{Digest, digest};
use slean_rt::lean::LeanMPZ;
use slean_term::decl::{self, Parts};
use std::convert::Infallible;
use std::sync::atomic::{AtomicU64, Ordering};

/// What each digest here is made of begins with. What is written of a store's terms never does: a name begins with how many
/// parts it has, a constant and a term with its kind ([`slean_kernel::fingerprint`]).
const OF_OBJECTS: [u8; 8] = [0xff; 8];

// What an object says without its parts, as [`made_of`] has it.

const ARRAY: u8 = 2;

fn says_scalar(all: &mut Vec<u8>, word: u64) {
    all.push(0);
    all.extend(word.to_le_bytes());
}

fn says_ctor(all: &mut Vec<u8>, tag: u8, scalars: &[u8]) {
    all.extend([1, tag]);
    all.extend((scalars.len() as u64).to_le_bytes());
    all.extend_from_slice(scalars);
}

/// (`bytes` with the 0 behind the text)
fn says_text(all: &mut Vec<u8>, bytes: &[u8]) {
    all.push(4);
    all.extend_from_slice(bytes);
}

/// What [`made_of`] says of an object that isn't in memory, by what it is and what its parts are made of. None of the kinds that no list of axioms has.
pub(crate) enum Object<'a> {
    Scalar(u64),
    Ctor(u8, &'a [u8], &'a [Digest]),
    Array(&'a [Digest]),
    Text(&'a str),
}

impl Object<'_> {
    pub(crate) fn made_of(self) -> Digest {
        let mut all = OF_OBJECTS.to_vec();
        let mut parts: &[Digest] = &[];
        match self {
            Object::Scalar(n) => says_scalar(&mut all, n << 1 | 1),
            Object::Ctor(tag, scalars, its) => {
                says_ctor(&mut all, tag, scalars);
                parts = its;
            }
            Object::Array(its) => {
                all.push(ARRAY);
                parts = its;
            }
            Object::Text(text) => says_text(&mut all, &[text.as_bytes(), &[0]].concat()),
        }
        parts.iter().for_each(|p| all.extend(p));
        digest(&all)
    }
}

/// What stands for all that `o` is made of: the same for two objects that are made of the same, however each shares its parts.
/// Each part is read once, and without recursion: a term can be nested deep. (`lean_obj::graph::Walk` gives up on numbers.)
pub(crate) fn made_of(o: &Obj) -> Digest {
    let mut known: FxHashMap<usize, Digest> = FxHashMap::default();
    let mut todo = vec![o];
    while let Some(&at) = todo.last() {
        if known.contains_key(&at.addr()) {
            todo.pop();
            continue;
        }
        let of = node(at);
        let parts = match of {
            Node::Ctor { fields, .. } | Node::Array(fields) => fields,
            _ => &[],
        };
        let waits = todo.len();
        todo.extend(parts.iter().filter(|p| !known.contains_key(&p.addr())));
        if todo.len() > waits {
            continue;
        }
        let mut all = OF_OBJECTS.to_vec();
        match of {
            Node::Scalar(word) => says_scalar(&mut all, word as u64),
            Node::Ctor { tag, scalars, .. } => says_ctor(&mut all, tag, scalars),
            Node::Array(_) => all.push(ARRAY),
            Node::ScalarArray { elem, data } => {
                all.extend([3, elem]);
                all.extend_from_slice(data);
            }
            Node::String(bytes) => says_text(&mut all, bytes),
            Node::Opaque(tag) if tag == LeanMPZ => {
                let n = Nat::cast_ref(at);
                all.extend([5, u8::from(n.is_below_zero())]);
                let limbs = n.limbs().unwrap_or_default();
                limbs.iter().for_each(|l| all.extend(l.to_le_bytes()));
            }
            // No constant has another kind (a closure, a reference). What that says can change: it's never the same.
            _ => {
                static OTHERS: AtomicU64 = AtomicU64::new(0);
                all.push(6);
                all.extend(OTHERS.fetch_add(1, Ordering::Relaxed).to_le_bytes());
            }
        }
        parts.iter().for_each(|p| all.extend(known[&p.addr()]));
        known.insert(at.addr(), digest(&all));
        todo.pop();
    }
    known[&o.addr()]
}

/// `c` with what each of its parts is made of in the part's place.
pub(crate) fn constant(c: &ConstantInfo) -> decl::ConstantInfo<Digest, Digest, Digest> {
    let Ok(c) = slean_leanobj::decl::constant(c).map(&mut MadeOf);
    c
}

struct MadeOf;

impl Parts<&Name, &Expr, &Nat> for MadeOf {
    type Name = Digest;
    type Expr = Digest;
    type Count = Digest;
    type Error = Infallible;
    fn name(&mut self, n: &Name) -> Result<Digest, Infallible> {
        Ok(made_of(n.obj()))
    }
    fn expr(&mut self, e: &Expr) -> Result<Digest, Infallible> {
        Ok(made_of(e.obj()))
    }
    fn count(&mut self, c: &Nat, _: &'static str) -> Result<Digest, Infallible> {
        Ok(made_of(c.as_obj()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_obj::{LArray, LString};
    use lean_types::List;
    use lean_types::lean::declaration::{AxiomVal, ConstantInfoApi, ConstantVal, TheoremVal};
    use lean_types::lean::expr::{Literal, LiteralApi};
    use lean_types::prelude::*;
    use slean_olean::agree::shown;

    fn below_zero(limbs: &[u64]) -> Nat {
        lean_obj::retype(Nat::from_limbs(limbs).to_int().neg())
    }

    fn pair(a: Obj, b: Obj) -> Obj {
        Obj::new_ctor(0, [a, b], 0).finish()
    }

    /// spec 014 FR98: what stands for an object is the same for one made apart of the same, and for no other.
    #[test]
    fn an_object_is_known_by_what_it_is_made_of() {
        let text = |s: &str| LString::new(s).into_obj();
        let bytes = |b: &[u8]| LString::from_bytes(b).into_obj();
        let array = |a: Vec<Obj>| LArray::from_vec(a).into_obj();
        let number = |n: Nat| n.into_obj();
        let all = || {
            vec![
                Obj::boxed(0),
                Obj::boxed(1),
                number(Nat::from_limbs(&[0, 1])),
                number(Nat::from_limbs(&[1, 1])),
                number(Nat::from_limbs(&[0, 0, 1])),
                number(below_zero(&[0, 1])),
                number(below_zero(&[1, 1])),
                text(""),
                text("a"),
                text("A"),
                bytes(&[0xff]),
                bytes(&[0xfe]),
                array(vec![]),
                array(vec![text("a")]),
                array(vec![text("a"), text("a")]),
                array(vec![Obj::boxed(0), Obj::boxed(1)]),
                pair(Obj::boxed(0), Obj::boxed(1)),
                pair(Obj::boxed(1), Obj::boxed(0)),
                pair(pair(text("a"), text("b")), text("c")),
                pair(text("a"), pair(text("b"), text("c"))),
                Obj::new_ctor(1, [Obj::boxed(0), Obj::boxed(1)], 0).finish(),
                Obj::new_ctor(0, [text("a")], 8).u8(0, 1).finish(),
                Obj::new_ctor(0, [text("a")], 8).u8(0, 2).finish(),
                Obj::new_ctor(0, [text("a")], 8).u8(1, 1).finish(),
            ]
        };
        let (here, there) = (all(), all());
        for (i, a) in here.iter().enumerate() {
            for (j, b) in there.iter().enumerate() {
                assert_eq!(made_of(a) == made_of(b), i == j, "{i} and {j}");
            }
        }
        // One part that both have is what two are.
        let a = text("a");
        assert_eq!(
            made_of(&pair(a.clone(), a)),
            made_of(&pair(text("a"), text("a")))
        );
        // As deep as a term can be, and with more ways to its parts than anyone counts.
        let deep = |first: &str| (0..200_000).fold(text(first), |o, _| pair(o, Obj::boxed(0)));
        assert_eq!(made_of(&deep("a")), made_of(&deep("a")));
        assert_ne!(made_of(&deep("a")), made_of(&deep("b")));
        let wide = |first: &str| (0..200).fold(text(first), |o, _| pair(o.clone(), o));
        assert_eq!(made_of(&wide("a")), made_of(&wide("a")));
        assert_ne!(made_of(&wide("a")), made_of(&wide("b")));
    }

    /// spec 014 FR98, FR99: an axiom may stand for a theorem that no store can hold, where a module shows it, only if it says
    /// the same.
    #[test]
    fn an_axiom_stands_for_an_unfit_theorem_only_if_it_says_the_same() {
        let c = || Name::str(Name::anonymous(), LString::new("c"));
        let says = |n: Nat| ConstantVal::mk(c(), List::nil(), Expr::lit(Literal::nat_val(n)));
        let minus = |low| says(below_zero(&[low, 1]));
        let axiom = |v, is_unsafe| ConstantInfo::axiom_info(AxiomVal::mk(v, is_unsafe));
        let all = List::from_vec(vec![c()]);
        let proof = Expr::lit(Literal::nat_val(Nat::from_u64(0)));
        let theorem = ConstantInfo::thm_info(TheoremVal::mk(minus(5), proof, all));
        let stands = |a: ConstantInfo| shown(&constant(&a), &constant(&theorem));
        assert!(stands(theorem.clone()) && stands(axiom(minus(5), false)));
        assert!(!stands(axiom(minus(6), false)) && !stands(axiom(minus(5), true)));
        assert!(!stands(axiom(says(Nat::from_limbs(&[5, 1])), false)));
    }
}
