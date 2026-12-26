//! Lean's names and the names of a store, each made of the other: the one place that does it, for the
//! kernel and for `Meta` (spec 014 FR20).
//!
//! **A store spells a name as Lean does.** The anonymous name is [`NameId::ANONYMOUS`], a component is its
//! string or its number, of any size ([`NameNumber`]). So whoever filled a store (this module, or the
//! reader of an `.olean`, a pack or an export), two names have one id exactly when they are one name to
//! Lean, and a constant is found by the name it was declared by.
//!
//! There were three spellings. The kernel's stores took the anonymous name for a variable that no term
//! reads, so the constant of that name was the string `"\0"` there, and a name whose first string begins
//! with a NUL got one more in front. An export's store was read back as if it did the same, and an axiom
//! named `propext` with a NUL in front became `propext`. `Meta`'s stores cut a number from 2^64 on to
//! 2^64 - 1.

use lean_obj::{Int, LString, Nat, Value};
use lean_types::init::prelude::{Name, NameApi as _, NameView as LName};
use slean_base::names::Part;
use slean_kernel::said::NameIn;
use slean_term::{NameId, NameNumber, NameView, Terms, TermsMut};
use smallvec::SmallVec;
use std::collections::HashMap;
use std::hash::BuildHasher;

/// Why a name of Lean's is none of a store's. Only unsafe code makes such a name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unfit {
    /// A string of 4 GiB or more: a store's strings have 32-bit lengths.
    LongString,
    /// A number below zero, an `Int` cast to `Nat`: another number to Lean than the one its digits say.
    NegativeNumber,
    /// A string whose bytes are no UTF-8, made with a false proof, by `unsafe` code or by C code (spec 010 FR84).
    NoText,
    /// The hash that the name's object has with it isn't its own ([`NameIds::BY_HASH`]).
    AnotherHash,
}

impl Unfit {
    /// What the kernel says of a declaration that names one (DIFFERENCES.md).
    pub const fn reason(self) -> &'static str {
        match self {
            Unfit::LongString => "a string of 4 GiB or more",
            Unfit::NegativeNumber => "a name with a negative number",
            Unfit::NoText => "a string that is no UTF-8",
            Unfit::AnotherHash => "a name with a wrong hash",
        }
    }
}

/// The text of `s`, as a store holds one.
pub fn text(s: &LString) -> Result<&str, Unfit> {
    s.is_text().then_some(()).ok_or(Unfit::NoText)?;
    let s = s.as_str();
    slean_term::number(s.len(), u32::MAX).ok_or(Unfit::LongString)?;
    Ok(s)
}

/// What remembers the ids of name objects, by their addresses.
pub trait NameIds {
    /// Whether a name whose object has another hash than its own is refused. Lean's maps find a name by that hash, and it
    /// compares two names by it first: one with another is another name there, whatever its text says.
    const BY_HASH: bool = false;
    /// The id of the name object at `addr`.
    fn known(&self, addr: usize) -> Option<NameId>;
    /// Remembers that `n` has the id `id`. As long as it does, `n` must be alive: another object may get
    /// the address of a freed one.
    fn remember(&mut self, n: &Name, id: NameId);
}

/// Remembers nothing.
impl NameIds for () {
    fn known(&self, _: usize) -> Option<NameId> {
        None
    }
    fn remember(&mut self, _: &Name, _: NameId) {}
}

/// Keeps the names it remembers.
impl<S: BuildHasher> NameIds for HashMap<usize, (lean_obj::Obj, NameId), S> {
    #[inline]
    fn known(&self, addr: usize) -> Option<NameId> {
        self.get(&addr).map(|&(_, id)| id)
    }
    #[inline]
    fn remember(&mut self, n: &Name, id: NameId) {
        self.insert(n.as_obj().addr(), (n.as_obj().clone(), id));
    }
}

/// What remembers Lean's objects for the names of a store.
pub trait NameObjs {
    /// The object of `id`.
    fn known(&self, id: NameId) -> Option<Name>;
    /// Remembers that `id` is `n`.
    fn remember(&mut self, id: NameId, n: &Name);
}

/// Remembers nothing.
impl NameObjs for () {
    fn known(&self, _: NameId) -> Option<Name> {
        None
    }
    fn remember(&mut self, _: NameId, _: &Name) {}
}

impl<S: BuildHasher> NameObjs for HashMap<NameId, Name, S> {
    #[inline]
    fn known(&self, id: NameId) -> Option<Name> {
        self.get(&id).cloned()
    }
    #[inline]
    fn remember(&mut self, id: NameId, n: &Name) {
        self.insert(id, n.clone());
    }
}

/// Whether `n` is a name in an imported constant that isn't shown to mean the file's (spec 014 FR102): the check has no such constant.
pub(crate) fn is_a_module_s(st: &impl Terms, n: NameId) -> bool {
    matches!(st.name_view(n), NameView::Num(_, NameNumber::Of(_)))
}

/// The id of Lean's `n` in `st`.
#[inline]
pub fn name_id<T: TermsMut>(st: &mut T, n: &Name, ids: &mut impl NameIds) -> Result<NameId, Unfit> {
    // (the anonymous name is a boxed scalar)
    if n.as_obj().is_scalar() {
        return Ok(NameId::ANONYMOUS);
    }
    match ids.known(n.as_obj().addr()) {
        Some(id) => Ok(id),
        None => new_name_id(st, n, ids),
    }
}

/// [`name_id`] of a name whose id is not known.
fn new_name_id<T: TermsMut, I: NameIds>(
    st: &mut T,
    n: &Name,
    ids: &mut I,
) -> Result<NameId, Unfit> {
    // The name and its prefixes, down to one whose id is known.
    let mut chain: SmallVec<[&Name; 8]> = SmallVec::new();
    let (mut at, mut id) = (n, NameId::ANONYMOUS);
    while let LName::Str { pre, .. } | LName::Num { pre, .. } = at.view() {
        if let Some(known) = ids.known(at.as_obj().addr()) {
            id = known;
            break;
        }
        chain.push(at);
        at = pre;
    }
    for c in chain.into_iter().rev() {
        id = match c.view() {
            LName::Str { str, .. } => st.mk_name_str(id, text(str)?),
            LName::Num { i, .. } => match i.as_obj().unbox() {
                Some(k) => st.mk_name_num(id, k as u64),
                None => match Int::cast_ref(i.as_obj()).parts() {
                    Some((false, limbs)) => st.mk_name_num_of_limbs(id, limbs),
                    _ => return Err(Unfit::NegativeNumber),
                },
            },
            LName::Anonymous => unreachable!("a name with a prefix"),
        };
        if I::BY_HASH && c.hash() != st.name_hash(id) {
            return Err(Unfit::AnotherHash);
        }
        ids.remember(c, id);
    }
    Ok(id)
}

/// Whether a store can hold Lean's `n`, each of whose objects says its own hash ([`NameIds::BY_HASH`]).
pub fn is_held(n: &Name) -> bool {
    let mut at = n;
    while let LName::Str { pre, .. } | LName::Num { pre, .. } = at.view() {
        let part = match at.view() {
            LName::Str { str, .. } => text(str).ok().map(Part::Str),
            LName::Num { i, .. } if i.is_below_zero() => None,
            LName::Num { i, .. } => Some(match i.to_u64() {
                Some(n) => Part::Num(n),
                // (a name's hash is the same for all of them in Lean, too)
                None => Part::Big(PAST_64_BITS),
            }),
            LName::Anonymous => None,
        };
        if part.is_none_or(|part| slean_base::names::hash(pre.hash(), part) != at.hash()) {
            return false;
        }
        at = pre;
    }
    true
}

/// The last part of Lean's `n`, with what's before it as `at`, and the hash that the name's object has with it: what a constant's text is held
/// against ([`crate::in_memory`]), which has none with a number below zero.
#[inline]
pub(crate) fn last_part<'a, T>(n: &'a Name, at: impl Fn(&'a Name) -> T) -> Option<NameIn<'a, T>> {
    use slean_term::form::NameView as Part;
    let says = match n.view() {
        LName::Anonymous => Part::Anonymous,
        LName::Str { pre, str } => Part::Str(at(pre), str.as_bytes()),
        LName::Num { pre, i } => Part::Num(at(pre), crate::in_memory::number(i)?),
    };
    Some((says, n.hash()))
}

/// What stands for Lean's `n` ([`slean_kernel::fingerprint::Fingerprint::name`]), as a store would hold it; or, where none can, for what its
/// objects are made of.
pub(crate) fn says(n: &Name) -> slean_base::hash::Digest {
    match is_held(n) {
        true => lean_types::names::parts(n, slean_kernel::fingerprint::name_of),
        false => crate::unfit::made_of(n.obj()),
    }
}

/// The digits of a number from 2^64 on: all of these have one hash.
const PAST_64_BITS: &str = "18446744073709551616";

/// Lean's name for `id`, a name of `st`.
pub fn name_obj<T: Terms>(st: &T, id: NameId, objs: &mut impl NameObjs) -> Name {
    if id == NameId::ANONYMOUS {
        return Name::anonymous();
    }
    if let Some(n) = objs.known(id) {
        return n;
    }
    // The name and its prefixes, down to one whose object is known.
    let mut chain: SmallVec<[NameId; 8]> = SmallVec::new();
    let (mut at, mut n) = (id, Name::anonymous());
    while let NameView::Str(pre, _) | NameView::Num(pre, _) = st.name_view(at) {
        if let Some(known) = objs.known(at) {
            n = known;
            break;
        }
        chain.push(at);
        at = pre;
    }
    for id in chain.into_iter().rev() {
        n = match st.name_view(id) {
            NameView::Str(_, s) => Name::str(n, LString::new(st.str(s))),
            NameView::Num(_, NameNumber::Small(k)) => Name::num(n, Nat::from_u64(k)),
            // (Lean's name is the one before it)
            NameView::Num(_, NameNumber::Of(_)) => n,
            NameView::Num(_, k) => Name::num(n, Nat::from_limbs(&st.name_number_limbs(k))),
            NameView::Anonymous => unreachable!("a name with a prefix"),
        };
        objs.remember(id, &n);
    }
    n
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_obj::Obj;
    use slean_base::hash::table::FxHashMap;

    fn of(parts: &[Result<&str, &[u64]>]) -> Name {
        parts.iter().fold(Name::anonymous(), |p, c| match c {
            Ok(s) => Name::str(p, LString::new(s)),
            Err(limbs) => Name::num(p, Nat::from_limbs(limbs)),
        })
    }

    /// Names that a spelling of its own could take for one another.
    fn names() -> Vec<Name> {
        let one = |c| of(&[c]);
        let mut all = vec![Name::anonymous()];
        let strings = [
            "",
            "\0",
            "\0\0",
            "\0anonymous",
            "[anonymous]",
            "propext",
            "\0propext",
            "0",
            "1",
            "a.b",
            "18446744073709551616",
            "x",
        ];
        all.extend(strings.map(|s| one(Ok(s))));
        let numbers: [&[u64]; 9] = [
            &[],
            &[1],
            &[1 << 63],
            &[u64::MAX],
            &[0, 1],
            &[1, 1],
            &[17],
            &[0, 0, 1],
            &[u64::MAX, u64::MAX],
        ];
        all.extend(numbers.map(|n| one(Err(n))));
        for c in strings.map(Ok).into_iter().chain(numbers.map(Err)) {
            all.push(of(&[Ok("x"), c]));
            all.push(of(&[Err(&[0, 1]), c]));
            all.push(of(&[Ok("\0"), c, Ok("P")]));
        }
        all
    }

    /// spec 014 FR20, FR78: every name has an id of its own, in a store and in an overlay on it, which
    /// finds the store's; and is given back as the name it was.
    #[test]
    fn a_name_is_itself_in_a_store_and_back() {
        let all = names();
        let store = slean_term::Store::new();
        let half = all.len() / 2;
        let held: Vec<NameId> = {
            let mut b = store.builder();
            let ids = all[..half].iter();
            ids.map(|n| name_id(&mut b, n, &mut ()).expect("fits"))
                .collect()
        };
        let frozen = store.freeze();
        let mut l = frozen.local();
        let mut ids: FxHashMap<usize, (lean_obj::Obj, NameId)> = FxHashMap::default();
        let got: Vec<NameId> = (all.iter())
            .map(|n| name_id(&mut l, n, &mut ids).expect("fits"))
            .collect();
        assert_eq!(got[..half], held);
        assert_eq!(got[0], NameId::ANONYMOUS);
        let mut objs: FxHashMap<NameId, Name> = FxHashMap::default();
        for (i, (n, &id)) in all.iter().zip(&got).enumerate() {
            assert_eq!(got.iter().position(|&x| x == id), Some(i), "one id each");
            assert_eq!(
                name_id(&mut l, n, &mut ()),
                Ok(id),
                "with a memo or without"
            );
            assert_eq!(l.name_hash(id), n.hash(), "Lean's hash");
            assert!(name_obj(&l, id, &mut ()) == *n);
            assert!(name_obj(&l, id, &mut objs) == *n);
            assert!(name_obj(&l, id, &mut objs) == *n);
        }
    }

    /// spec 014 FR20: the ids are those of a store that a file's reader filled with the same names.
    #[test]
    fn a_name_has_the_id_the_readers_give_it() {
        let store = slean_term::Store::new();
        let mut b = store.builder();
        for n in names() {
            let mut parts = Vec::new();
            let mut at = n.clone();
            while let LName::Str { pre, .. } | LName::Num { pre, .. } = at.view() {
                let pre = pre.clone();
                parts.push(std::mem::replace(&mut at, pre));
            }
            let id = parts
                .iter()
                .rev()
                .fold(NameId::ANONYMOUS, |p, n| match n.view() {
                    LName::Str { str, .. } => b.mk_name_str(p, str.as_str()),
                    LName::Num { i, .. } => b.mk_name_num_of_digits(p, &i.to_string()),
                    LName::Anonymous => unreachable!("a component"),
                });
            assert_eq!(name_id(&mut b, &n, &mut ()), Ok(id));
        }
    }

    /// spec 014 FR20: a negative number is refused. By its digits it would be the same number without
    /// the sign, and two names would have one id.
    #[test]
    fn a_name_with_a_negative_number_is_refused() {
        let store = slean_term::Store::new();
        let mut b = store.builder();
        let n = Nat::from_limbs(&[0, 64]);
        let minus = Name::num(of(&[Ok("x")]), lean_obj::retype(n.to_int().neg()));
        let plus = Name::num(of(&[Ok("x")]), n);
        assert!(name_id(&mut b, &plus, &mut ()).is_ok());
        assert_eq!(name_id(&mut b, &minus, &mut ()), Err(Unfit::NegativeNumber));
        let below = Name::str(minus, LString::new("y"));
        assert_eq!(name_id(&mut b, &below, &mut ()), Err(Unfit::NegativeNumber));
    }

    /// spec 014 FR98: where names go by their hashes, one whose object has another than its own is refused, and so is one below
    /// it, each time it is asked for; every other name has its own, whatever is in it. Else it's what its text says.
    #[test]
    fn a_name_with_another_hash_is_refused_where_it_counts() {
        #[derive(Default)]
        struct ByHash(FxHashMap<usize, (Obj, NameId)>);
        impl NameIds for ByHash {
            const BY_HASH: bool = true;
            fn known(&self, addr: usize) -> Option<NameId> {
                self.0.known(addr)
            }
            fn remember(&mut self, n: &Name, id: NameId) {
                self.0.remember(n, id);
            }
        }
        let store = slean_term::Store::new();
        let mut b = store.builder();
        let ids = &mut ByHash::default();
        for n in names() {
            assert_eq!(name_id(&mut b, &n, ids), name_id(&mut b, &n, &mut ()));
        }
        let text = LString::new("x").into_obj();
        let odd = Obj::new_ctor(1, [Obj::boxed(0), text], 8).u64(0, 12345);
        let odd = Name::from_obj(odd.finish());
        let below = Name::str(odd.clone(), LString::new("y"));
        for n in [&odd, &below, &odd, &below] {
            assert_eq!(name_id(&mut b, n, ids), Err(Unfit::AnotherHash));
        }
        let x = of(&[Ok("x")]);
        assert_eq!(name_id(&mut b, &odd, &mut ()), name_id(&mut b, &x, ids));
    }

    /// spec 010 FR84: a name with a string that is no UTF-8 is refused, so that it can't have the id of the name that it
    /// reads like.
    #[test]
    fn a_name_that_is_no_text_is_refused() {
        let store = slean_term::Store::new();
        let mut b = store.builder();
        let bad = LString::from_bytes(b"x\xff");
        let read_alike = of(&[Ok(bad.as_str())]);
        assert!(name_id(&mut b, &read_alike, &mut ()).is_ok());
        let name = Name::str(Name::anonymous(), bad.clone());
        assert_eq!(name_id(&mut b, &name, &mut ()), Err(Unfit::NoText));
        let below = Name::str(name, LString::new("y"));
        assert_eq!(name_id(&mut b, &below, &mut ()), Err(Unfit::NoText));
        assert_eq!(text(&bad), Err(Unfit::NoText));
    }
}
