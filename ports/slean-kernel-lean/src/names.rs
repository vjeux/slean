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

use lean_obj::{LString, Nat, Value};
use lean_types::init::prelude::{Name, NameApi as _, NameView as LName};
use slean_base::names::Part;
use slean_base::number::NatForm;
use slean_kernel::said::{NameIn, Number};
use slean_pages::{ByRow, Place};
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
    /// A number in another form than Lean's ([`NatForm::Another`]): another one to Lean, too, than the one its digits say.
    AnotherForm,
    /// A boxed number where a name is asked for: the anonymous name is the 0 alone.
    NoName,
    /// A string whose bytes are no UTF-8, made with a false proof, by `unsafe` code or by C code (spec 010 FR84).
    NoText,
    /// The hash that the name's object has with it isn't its own ([`NameIds::BY_HASH`]).
    AnotherHash,
    /// A level or a term whose object says something else of it than its parts do ([`lean_types::computed::expr_is_as_it_says`]).
    AnotherWord,
}

impl Unfit {
    /// What the kernel says of a declaration that names one (DIFFERENCES.md).
    pub const fn reason(self) -> &'static str {
        match self {
            Unfit::LongString => "a string of 4 GiB or more",
            Unfit::NegativeNumber => "a name with a negative number",
            Unfit::AnotherForm => "a number in a form that Lean never makes",
            Unfit::NoName => "a number where a name should be",
            Unfit::NoText => "a string that is no UTF-8",
            Unfit::AnotherHash => "a name with a wrong hash",
            Unfit::AnotherWord => "a term whose object says something else than its parts",
        }
    }
}

/// The number that Lean's `n` is: the one place where its digits are read. An object that is another number to Lean than the one that they say is refused
/// ([`NatForm`]): two of Lean's numbers would be one of a store's.
#[inline]
pub(crate) fn number(n: &Nat) -> Result<Number<'_>, Unfit> {
    let Some((below_zero, limbs)) = n.parts() else {
        return Ok(Number::Small(n.low_u64()));
    };
    match (NatForm::of(below_zero, limbs), limbs) {
        (NatForm::Leans, [n]) => Ok(Number::Small(*n)),
        (NatForm::Leans, limbs) => Ok(Number::Big(limbs.into())),
        (NatForm::BelowZero, _) => Err(Unfit::NegativeNumber),
        (NatForm::Another, _) => Err(Unfit::AnotherForm),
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
    /// The same of a name of a file by its row ([`name_id_by_row`]), whose object is at `addr`, or will be, and is never freed.
    fn remember_at(&mut self, _addr: usize, _id: NameId) {}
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

/// The id of Lean's `n` in `st`.
#[inline]
pub fn name_id<T: TermsMut>(st: &mut T, n: &Name, ids: &mut impl NameIds) -> Result<NameId, Unfit> {
    // (the anonymous name is a boxed scalar)
    if let Some(n) = n.as_obj().unbox() {
        return (n == 0).then_some(NameId::ANONYMOUS).ok_or(Unfit::NoName);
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
            LName::Num { i, .. } => match number(i)? {
                Number::Small(k) => st.mk_name_num(id, k),
                Number::Big(limbs) => st.mk_name_num_of_limbs(id, &limbs),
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

/// The id in `st` of the name `n` of a file, by its rows: no object is read for it. (These have no other hash than their own,
/// [`NameIds::BY_HASH`]: it's worked out of the name's parts as an object is made.)
pub fn name_id_by_row<T: TermsMut>(
    st: &mut T,
    rows: &ByRow,
    n: Place<NameId>,
    ids: &mut impl NameIds,
) -> Result<NameId, slean_pack::raw::Error> {
    use slean_term::form::NameView as Row;
    let mut chain: SmallVec<[_; 8]> = SmallVec::new();
    let (mut at, mut id) = (n, NameId::ANONYMOUS);
    loop {
        if let Some(known) = ids.known(at.at()) {
            id = known;
            break;
        }
        let row = rows.name(at)?;
        let (Row::Str(before, _) | Row::Num(before, _)) = row else {
            break;
        };
        chain.push((at.at(), row));
        at = before;
    }
    for (addr, row) in chain.into_iter().rev() {
        id = match row {
            Row::Str(_, s) => st.mk_name_str(id, rows.tables().str(s.0)?),
            Row::Num(_, k) => st.mk_name_num(id, k),
            Row::Anonymous => unreachable!("a name with a prefix"),
        };
        ids.remember_at(addr, id);
    }
    Ok(id)
}

/// Whether a store can hold Lean's `n`, each of whose objects says its own hash ([`NameIds::BY_HASH`]).
pub fn is_held(n: &Name) -> bool {
    let mut at = n;
    while let LName::Str { pre, .. } | LName::Num { pre, .. } = at.view() {
        let part = match at.view() {
            LName::Str { str, .. } => text(str).ok().map(Part::Str),
            LName::Num { i, .. } => number(i).ok().map(|i| match i {
                Number::Small(i) => Part::Num(i),
                // (a name's hash is the same for all of them in Lean, too)
                Number::Big(_) => Part::Big(PAST_64_BITS),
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
/// against ([`crate::in_memory`]), which has none with a number that isn't in Lean's form.
#[inline]
pub(crate) fn last_part<'a, T>(n: &'a Name, at: impl Fn(&'a Name) -> T) -> Option<NameIn<'a, T>> {
    use slean_term::form::NameView as Part;
    let says = match n.view() {
        LName::Anonymous => Part::Anonymous,
        LName::Str { pre, str } => Part::Str(at(pre), str.as_bytes()),
        LName::Num { pre, i } => Part::Num(at(pre), number(i).ok()?),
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

/// Names, each once: who goes through the names of many constants tells them apart by their numbers.
#[derive(Default)]
pub struct NamesOnce {
    /// Each with the number of its prefix, the first one's own being 1: the anonymous name, which isn't here, has 0.
    all: Vec<(Name, u32)>,
    by_hash: HashMap<u64, SmallVec<[u32; 1]>, slean_base::hash::table::FxBuildHasher>,
}

impl NamesOnce {
    /// The name with this number.
    pub fn object(&self, number: u32) -> Name {
        let before = (number as usize).checked_sub(1);
        before.map_or_else(Name::anonymous, |i| self.all[i].0.clone())
    }

    /// The number of `n`.
    pub fn number(&mut self, n: &Name) -> u32 {
        let prefix = match n.view() {
            LName::Str { pre, .. } | LName::Num { pre, .. } => pre,
            _ => return 0,
        };
        match self.find(n.hash(), |(there, _)| there == n) {
            Some(number) => number,
            None => {
                let prefix = self.number(prefix);
                self.put(n.clone(), prefix)
            }
        }
    }

    fn find(&self, hash: u64, is: impl Fn(&(Name, u32)) -> bool) -> Option<u32> {
        let mut its = self.by_hash.get(&hash)?.iter();
        its.find(|number| is(&self.all[**number as usize - 1]))
            .copied()
    }

    fn put(&mut self, n: Name, prefix: u32) -> u32 {
        let hash = n.hash();
        self.all.push((n, prefix));
        let number = u32::try_from(self.all.len()).expect("a store numbers its names with 32 bits");
        self.by_hash.entry(hash).or_default().push(number);
        number
    }
}

impl slean_kernel::said::Names for NamesOnce {
    type Name = u32;

    fn anonymous(&mut self) -> u32 {
        0
    }

    fn name(&mut self, (n, hash): NameIn<'_, u32>) -> Option<u32> {
        use slean_term::form::NameView as Node;
        let (prefix, part) = match n {
            Node::Str(prefix, s) => (prefix, Part::of_bytes(s)),
            Node::Num(prefix, Number::Small(i)) => (prefix, Part::Num(i)),
            Node::Num(_, Number::Big(_)) | Node::Anonymous => return None,
        };
        let is = |(there, before): &(Name, u32)| {
            *before == prefix
                && match (there.view(), part) {
                    (LName::Str { str, .. }, Part::Str(s)) => str.as_bytes() == s.as_bytes(),
                    (LName::Num { i, .. }, Part::Num(j)) => number(i) == Ok(Number::Small(j)),
                    _ => false,
                }
        };
        self.find(hash, is).or_else(|| {
            let n = lean_types::names::with(self.object(prefix), part);
            // (a text has the hash that belongs to its name)
            (n.hash() == hash).then(|| self.put(n, prefix))
        })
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

    /// spec 014 FR99: a name has one number, whether it's asked for by its object or by its parts, and each number is one name's. (By its parts a name
    /// with a number from 2^64 on has none.)
    #[test]
    fn a_name_has_one_number() {
        use slean_kernel::said::Names as _;
        use slean_term::form::NameView as Node;
        fn by_parts(once: &mut NamesOnce, n: &Name) -> Option<u32> {
            let (n, prefix) = match n.view() {
                LName::Str { pre, str } => {
                    let prefix = by_parts(once, pre)?;
                    ((Node::Str(prefix, str.as_bytes()), n.hash()), prefix)
                }
                LName::Num { pre, i } => {
                    let prefix = by_parts(once, pre)?;
                    let i = i.to_u64().map(Number::Small);
                    let i = i.unwrap_or_else(|| Number::Big(vec![0, 1].into()));
                    ((Node::Num(prefix, i), n.hash()), prefix)
                }
                _ => return Some(once.anonymous()),
            };
            assert!((prefix as usize) <= once.all.len());
            once.name(n)
        }
        fn fits(n: &Name) -> bool {
            match n.view() {
                LName::Str { pre, .. } => fits(pre),
                LName::Num { pre, i } => fits(pre) && i.to_u64().is_some(),
                _ => true,
            }
        }
        let all = names();
        for by_parts_first in [false, true] {
            let mut once = NamesOnce::default();
            let mut got = Vec::new();
            for n in &all {
                let parts = by_parts_first.then(|| by_parts(&mut once, n));
                let number = once.number(n);
                let parts = parts.unwrap_or_else(|| by_parts(&mut once, n));
                assert_eq!(parts, fits(n).then_some(number), "{n}");
                assert_eq!(once.number(n), number);
                assert!(once.object(number) == *n);
                got.push(number);
            }
            let first = |n: &u32| got.iter().position(|m| m == n);
            assert!(got.iter().enumerate().all(|(i, n)| first(n) == Some(i)));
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

    /// spec 014 FR20, FR78: to Lean a number that's an object is another one than the scalar with its value, and one with zeros above its digits another one than that
    /// without: a name that has one is none of a store's, nor is one below it. Nothing takes it for the name that its digits say, which has the same hash: neither a constant's
    /// fingerprint nor who numbers names. (`x.5` and `x.«5»`, both taken for one, proved `False`: Jan 1, 2027.)
    #[test]
    fn a_name_with_a_number_in_another_form_is_another_name() {
        use slean_kernel::said::Names as _;
        use slean_term::form::NameView as Node;
        let store = slean_term::Store::new();
        let mut b = store.builder();
        let mut once = NamesOnce::default();
        let x = || of(&[Ok("x")]);
        // (a file says the hash by itself: what has zeros above its digits can come from one)
        let of_hash = |i: Nat, hash| {
            let name = Obj::new_ctor(2, [x().into_obj(), i.into_obj()], 8);
            Name::from_obj(name.u64(0, hash).finish())
        };
        for limbs in [
            &[5][..],
            &[0],
            &[],
            &[(1 << 63) - 1],
            &[5, 0],
            &[1 << 63, 0],
            &[0, 1, 0],
        ] {
            let usual = Name::num(x(), Nat::from_limbs(limbs));
            let odd = of_hash(Nat::object_with(false, limbs), usual.hash());
            assert!(usual != odd, "{limbs:?}");
            let below = |n: &Name| Name::str(n.clone(), LString::new("y"));
            for (usual, odd) in [(usual.clone(), odd.clone()), (below(&usual), below(&odd))] {
                assert!(name_id(&mut b, &usual, &mut ()).is_ok(), "{limbs:?}");
                let got = name_id(&mut b, &odd, &mut ());
                assert_eq!(got, Err(Unfit::AnotherForm), "{limbs:?}");
                assert!(is_held(&usual) && !is_held(&odd), "{limbs:?}");
                assert_ne!(says(&usual), says(&odd), "{limbs:?}");
                assert_eq!(says(&odd), crate::unfit::made_of(odd.obj()));
                assert_ne!(once.number(&usual), once.number(&odd), "{limbs:?}");
            }
            assert!(last_part(&odd, |_| ()).is_none() && last_part(&usual, |_| ()).is_some());
        }
        // (asked for by its parts, the usual one is found, whichever of the two was there first)
        let [odd, usual] = [Nat::object_with(false, &[7]), Nat::from_u64(7)];
        let [odd, usual] = [odd, usual].map(|i| Name::num(x(), i));
        let prefix = once.number(&x());
        let first = once.number(&odd);
        let found = once.name((Node::Num(prefix, Number::Small(7)), usual.hash()));
        assert!(found.is_some_and(|found| found != first && once.object(found) == usual));
    }

    /// spec 014 FR20: a boxed number where a name should be is none but the 0, the anonymous name.
    #[test]
    fn a_boxed_number_is_no_name() {
        let store = slean_term::Store::new();
        let mut b = store.builder();
        let name = |n| Name::from_obj(Obj::boxed(n));
        assert_eq!(name_id(&mut b, &name(0), &mut ()), Ok(NameId::ANONYMOUS));
        assert_eq!(name_id(&mut b, &name(5), &mut ()), Err(Unfit::NoName));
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
