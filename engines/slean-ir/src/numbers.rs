//! spec 043 FR38: where a program's own code sees the number of one of its command's fresh names.
//!
//! Lean's compiler makes a program's code out of its library's too: a lookup in a map is compiled again for the program's keys, or stands in the middle of
//! its function. So a load of a name's hash, or of what a map's object holds, is the program's own code, and nobody hears of it. The interpreter and just-in-time code
//! tell here, in a process that records what commands read ([`watch`]):
//!
//! - **where a function reads a field of a map's object** ([`looks_into`]) that says something of where a key is ([`FORMS`]), if one of the command's names is a key
//!   in the map from there on. Whoever goes through a map in its order, or learns where a key is, does that. It's asked of the object, by its form: a `case` would
//!   name the type, but where Lean's compiler knows the constructor there's none. And it's asked of all that's below, since a walk can end at another key, whose
//!   place goes by where that name is;
//! - **where a function gets a word that a hash may be in** ([`sees`]): the load of a word from an object, and a call that gives one, with its arguments. A function
//!   that gives a word itself leaves the question to its caller for all that's a part of its parameters, which the caller has: that's how a structure's hash is
//!   made. For anything else, a name that it has made or taken out of a reference, it tells itself ([`How`]). The same goes for some of Lean's own ([`ANSWERS`]).
//! - **where a function reads the next number out of a generator of names**, one of [`FORMS`] too, and does anything with it but to count on ([`Counts`]), as every copy of Lean's
//!   `mkFreshId` does; and where it makes a generator with a number that it has from elsewhere ([`made_anew`]), since the commands below may count on from there. (Whether a
//!   command leaves one that was there before is asked at its end: slean-lean's `kept::Given`.)
//!
//! **A function that only looks a key up shows nothing** ([`is_look`]), wherever the key is in the map: it finds it, puts it in or takes it out. These are Lean's
//! own functions, by their names ([`LOOKS`]), and the copies that Lean's compiler makes of them for a program, by the names that it gives them. A program's own
//! function counts as one that shows, whatever it does.

use crate::abi::{self, Obj};
use crate::code::{FxMap, FxSet};
use crate::field_reads;
use crate::jit::constructor_header_rest;
use crate::name::Name;
use crate::types::{Arg, Decl, Expr, FnBody, Instr, IrType, Param, Terminal, VarId};
use slean_base::hash::table::FxHashSet;
use slean_base::name;
use slean_base::names::{self, NameLit, Part};
use slean_base::sync::OnceLock;
use std::sync::atomic::{AtomicBool, Ordering};

/// The objects of a map's that say something of where a key is: a constructor of Lean's, by its name and by the second half of its objects' header, and those of its
/// fields that do. (The one behind its last is for what it has beside objects. How many keys there are isn't there: that's the same wherever they are. Nor is a list of a
/// table's, which nobody gets at but by the table, or an entry of a node's.)
struct Form {
    name: NameLit,
    header: u32,
    fields: &'static [u32],
    of: Of,
}

/// What an object of a form is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Of {
    AMap,
    /// A generator of names: a prefix, the next number, and a list of those above it in one of auxiliary declarations.
    Generator,
}

const fn held(field: u8, first: u8, last: u8, boxed: abi::Boxed) -> abi::Held {
    abi::Held {
        field,
        first,
        last,
        boxed,
        a_files: false,
    }
}

const FORMS: [Form; 9] = [
    Form {
        of: Of::Generator,
        ..form(name!("Lean.NameGenerator.mk"), 0, 2, false, &[1])
    },
    Form {
        of: Of::Generator,
        ..form(name!("Lean.DeclNameGenerator.mk"), 0, 3, false, &[1, 2])
    },
    form(name!("Std.DHashMap.Raw.mk"), 0, 2, false, &[1]),
    form(
        name!("Std.DTreeMap.Internal.Impl.inner"),
        0,
        5,
        false,
        &[1, 2, 3, 4],
    ),
    form(
        name!("Lean.PersistentHashMap.Node.entries"),
        0,
        1,
        false,
        &[0],
    ),
    form(
        name!("Lean.PersistentHashMap.Node.collision"),
        1,
        2,
        false,
        &[0, 1],
    ),
    form(name!("Lean.RBNode.node"), 1, 4, true, &[0, 1, 2, 3, 4]),
    form(name!("Lean.Meta.DiscrTree.Trie.node"), 1, 2, false, &[1]),
    // (before Lean 4.36)
    form(name!("Lean.Meta.DiscrTree.Trie.node"), 0, 2, false, &[1]),
];

const fn form(name: NameLit, tag: u32, objs: u32, others: bool, fields: &'static [u32]) -> Form {
    let size = 8 + 8 * objs as usize + if others { 8 } else { 0 };
    let header = constructor_header_rest(tag, objs, size);
    Form {
        name,
        header,
        fields,
        of: Of::AMap,
    }
}

/// Lean's functions that only look a key up in a map, put one in or take it out, and those that these are made of, by what stands before their last words: what
/// they give says nothing of where a key is in there. (None that calls a function of a program's that makes something of a value, as `alter` does: such a
/// function stands in the middle of the copy that's made for it, and nobody could tell what it does from the lookup.)
const LOOKS: [(NameLit, &str); 12] = [
    (
        name!("Std.DHashMap.Internal.«Raw₀»"),
        "insert insertIfNew get? get getD get! getEntry? getEntry getEntryD getEntry! getKey? getKey \
         getKeyD getKey! contains erase containsThenInsert containsThenInsertIfNew getThenInsertIfNew? \
         reinsertAux expand expandIfNecessary",
    ),
    (name!("Std.DHashMap.Internal.«Raw₀».expand"), "go"),
    (
        name!("Std.DHashMap.Internal.«Raw₀».Const"),
        "get? get getD get! getThenInsertIfNew?",
    ),
    (
        name!("Std.DHashMap.Internal.AssocList"),
        "get? get getD get! getCast? getCast getCastD getCast! getEntry? getEntry getEntryD getEntry! \
         getKey? getKey getKeyD getKey! contains replace erase",
    ),
    (
        name!("Lean.PersistentHashMap"),
        "isEmpty insertAux insert insertAtCollisionNode insertAtCollisionNodeAux mkCollisionNode find? \
         findAux findAtAux find! findD findEntry? findEntryAux findEntryAtAux findKeyD findKeyDAux \
         findKeyDAtAux contains containsAux containsAtAux erase eraseAux",
    ),
    (name!("Lean.PersistentHashMap.Node"), "isEmpty"),
    (name!("Lean.PersistentHashMap.insertAux"), "traverse"),
    (
        name!("Lean.PersistentHashSet"),
        "insert contains erase find?",
    ),
    (
        name!("Std.DTreeMap.Internal.Impl"),
        "insert insert! insertIfNew insertIfNew! erase erase! containsThenInsert containsThenInsert! \
         containsThenInsertIfNew containsThenInsertIfNew! getThenInsertIfNew? getThenInsertIfNew?! glue \
         glue! link link! link2 link2! insertMin insertMin! insertMax insertMax! balance balance! \
         balanceL balanceL! balanceR balanceR! balanceLErase balanceRErase bin singleL singleR doubleL doubleR rotateL rotateR isEmpty size contains get? get \
         getD get! getKey? getKey getKeyD getKey! getEntry? getEntry getEntryD getEntry!",
    ),
    (
        name!("Std.DTreeMap.Internal.Impl.Const"),
        "insert insert! get? get getD get! getThenInsertIfNew? getThenInsertIfNew?!",
    ),
    (
        name!("Lean.RBNode"),
        "find findCore ins insert setBlack setRed balance1 balance2 del erase appendTrees balLeft \
         balRight",
    ),
    (
        name!("Lean.RBMap"),
        "insert find? findD find! findCore? contains erase isEmpty",
    ),
];

/// Those that put a map's cells into a larger table, and the walks over a cell's list that they do it with.
const EXPAND: [NameLit; 2] = [
    name!("Std.DHashMap.Internal.«Raw₀».expand"),
    name!("Std.DHashMap.Internal.«Raw₀».expand.go"),
];
const WALKS: [NameLit; 2] = [
    name!("Std.DHashMap.Internal.AssocList.foldl"),
    name!("Std.DHashMap.Internal.AssocList.foldlM"),
];

/// Lean's functions whose answer says something of an order, which is for their caller to ask about: how two names or two terms compare, by their hashes or
/// their numbers, and what a map is like, for those that change it. (A lookup shows nothing of either.)
const ANSWERS: [NameLit; 23] = [
    name!("Lean.Name.cmp"),
    name!("Lean.Name.lt"),
    name!("Lean.Name.quickCmp"),
    name!("Lean.Name.quickCmpImpl"),
    name!("Lean.Name.quickCmpAux"),
    name!("Lean.Name.quickLt"),
    name!("Lean.Expr.lt"),
    name!("Lean.Expr.quickLt"),
    name!("Lean.Expr.quickComp"),
    name!("Lean.Level.normLt"),
    name!("Lean.Level.normLtAux"),
    name!("Lean.Meta.DiscrTree.Key.lt"),
    name!("Lean.IR.declLt"),
    name!("Lean.Compiler.LCNF.declLt"),
    name!("Lean.Compiler.LCNF.UnreachableBranches.decLt"),
    name!("Std.DTreeMap.Internal.Impl.minView"),
    name!("Std.DTreeMap.Internal.Impl.minView!"),
    name!("Std.DTreeMap.Internal.Impl.maxView"),
    name!("Std.DTreeMap.Internal.Impl.maxView!"),
    name!("Lean.RBNode.isRed"),
    name!("Lean.RBNode.isBlack"),
    name!("Lean.PersistentHashMap.isUnaryNode"),
    name!("Lean.PersistentHashMap.isUnaryEntries"),
];

/// The types that these are of, one of which each of their names has.
const MAPS: [&str; 7] = [
    "Raw₀",
    "AssocList",
    "PersistentHashMap",
    "PersistentHashSet",
    "Impl",
    "RBNode",
    "RBMap",
];

fn words(n: NameLit) -> impl Iterator<Item = &'static str> {
    n.parts().filter_map(|p| match p {
        Part::Str(s) => Some(s),
        _ => None,
    })
}

/// The names above as a function's code has them.
struct Known {
    looks: FxHashSet<names::Name>,
    expand: [names::Name; 2],
    walks: [names::Name; 2],
    answers: FxHashSet<names::Name>,
    /// The constructors of [`FORMS`].
    of_a_map: FxHashSet<names::Name>,
    /// The last words of `answers`, and those of the types that `looks` and `walks` are of ([`has`]).
    last_of_answers: FxHashSet<&'static str>,
    maps: FxHashSet<&'static str>,
    /// What counts on from a number, what makes a name of a prefix and a number, and [`GENERATORS`].
    add: names::Name,
    names_one: names::Name,
    generators: [names::Name; 2],
}

fn known() -> &'static Known {
    static KNOWN: OnceLock<Known> = OnceLock::new();
    KNOWN.get_or_init(|| Known {
        looks: LOOKS
            .into_iter()
            .flat_map(|(before, last)| {
                let before = names::Name::from(before);
                let word = move |last| before.with(Part::Str(last));
                last.split_ascii_whitespace().map(word)
            })
            .collect(),
        expand: EXPAND.map(Into::into),
        walks: WALKS.map(Into::into),
        answers: ANSWERS.into_iter().map(Into::into).collect(),
        of_a_map: FORMS.iter().map(|form| form.name.into()).collect(),
        last_of_answers: ANSWERS
            .into_iter()
            .filter_map(|n| words(n).last())
            .collect(),
        maps: MAPS.into_iter().collect(),
        add: name!("Nat.add").into(),
        names_one: name!("Lean.Name.num._override").into(),
        generators: GENERATORS.map(Into::into),
    })
}

/// What's asked of an object, and of the number that the command's fresh names begin with.
#[derive(Clone, Copy)]
pub struct Asks {
    /// Whether it has a name in it whose number is this one or a higher one.
    pub has_number: fn(Obj, u64) -> bool,
    /// Whether it's one of a map's in which such a name is a key.
    pub is_a_key: fn(Obj, u64) -> bool,
    /// Whether it's the generator that the file's own auxiliary declarations are counted with.
    pub is_auxiliary: fn(Obj) -> bool,
    /// Of a name: whether the command's fresh names begin with it, and whether the file's own auxiliary declarations' do.
    pub begins_names: fn(Obj) -> [bool; 2],
}

/// Who answers, in a process that records what commands read.
static ASKS: OnceLock<Asks> = OnceLock::new();

/// Whether code was compiled that would have had something to tell.
static COMPILED: AtomicBool = AtomicBool::new(false);

/// From now on the interpreter tells, and the code that's compiled ([`sees`], [`looks_into`]); `asks` is the same at each call. Whether all of them do: not where
/// code was compiled before that has something to tell.
pub fn watch(asks: Asks) -> bool {
    let _ = ASKS.set(asks);
    !COMPILED.load(Ordering::SeqCst)
}

/// Whether anybody is told.
#[inline]
pub(crate) fn is_watched() -> bool {
    ASKS.get().is_some()
}

/// The same for code about to be compiled that has something to tell.
pub(crate) fn is_to_tell() -> bool {
    // (noted before it's asked: `watch` sees the mark, or this sees who says it)
    is_watched() || {
        COMPILED.store(true, Ordering::SeqCst);
        is_watched()
    }
}

/// A program's code gets a word out of `o`, a borrowed object or a number, in which its hash may be, or an answer about an order that `o` is in: where it has one of
/// the command's fresh names in it, that one's number shows.
#[cold]
pub(crate) extern "C-unwind" fn sees(o: Obj) {
    shows_if(o, |asks| asks.has_number);
}

/// A program's code reads a field of `o`, a borrowed object all of whose parts are there: where that's one of a map's, and one of the command's fresh names is a key in
/// it, that one's number shows.
#[cold]
pub(crate) extern "C-unwind" fn looks_into(o: Obj) {
    shows_if(o, |asks| asks.is_a_key);
    if ASKS.get().is_some_and(|asks| (asks.is_auxiliary)(o)) {
        slean_base::numbers::auxiliary_shows();
    }
}

/// The same of field `i` of one that may have lost another part, so that nobody can look at anything but what the field holds. That's all there is to see but for a
/// tree's node, which counts as one that has such a key.
#[cold]
pub(crate) extern "C-unwind" fn looks_into_opened(o: Obj, i: u32) {
    // SAFETY: a live object, whose field `i` holds what's live.
    let (held, objs) = unsafe { (abi::lean_ctor_get(o, i), (*o).m_other) };
    // SAFETY: a live object, or a number.
    let is_number = abi::lean_is_scalar(held) || unsafe { (*held).m_tag } == abi::LeanMPZ;
    match objs {
        // (it may be a generator's, of whatever prefix)
        2 if is_number => {
            let from = slean_base::numbers::from();
            // SAFETY: a number, borrowed.
            let n = unsafe { abi::lean_uint64_of_nat(held) };
            if from.is_some_and(|first| !abi::lean_is_scalar(held) || n >= first) {
                slean_base::numbers::shows();
            }
        }
        3 => slean_base::numbers::auxiliary_shows(),
        _ => match is_all_in_one_field(objs.into()) {
            true => sees(held),
            false => cannot_look(),
        },
    }
}

/// Something of an object is read that can say where a key is, or whose hash is in it, and nobody can look: it counts as if one of the command's numbers showed.
#[cold]
pub(crate) extern "C-unwind" fn cannot_look() {
    if slean_base::numbers::from().is_some() {
        slean_base::numbers::shows();
    }
}

/// Whether one of a map's objects with so many object fields, by its form, has all that says where a key is in one of them, an array: all but a tree's.
fn is_all_in_one_field(objs: u32) -> bool {
    objs <= 2
}

fn shows_if(o: Obj, asks: fn(&Asks) -> fn(Obj, u64) -> bool) {
    if !abi::lean_is_scalar(o)
        && let Some(first) = slean_base::numbers::from()
        && ASKS.get().is_some_and(|its| asks(its)(o, first))
    {
        slean_base::numbers::shows();
    }
}

/// The headers of the objects whose field `i` says something of where a key is, or what the next number is ([`FORMS`]), what such an object is, and what its fields hold then: many
/// objects have the header of a pair, of a list's cell, or of what an action gives.
pub(crate) fn of_a_map(i: u32) -> impl Iterator<Item = (u32, Of, Vec<abi::Held>)> {
    use abi::{Boxed, LeanArray, LeanMPZ};
    let its = FORMS.iter().filter(move |form| form.fields.contains(&i));
    its.map(move |form| {
        let here = i as u8;
        let holds = match form.of {
            // (a name that isn't anonymous, and a number, or numbers)
            Of::Generator if i == 1 => vec![
                held(0, 1, 2, Boxed::None),
                held(here, LeanMPZ, LeanMPZ, Boxed::Any),
            ],
            Of::Generator => vec![held(0, 2, 2, Boxed::None), held(here, 1, 1, Boxed::None)],
            Of::AMap if is_all_in_one_field(form.header >> 16 & 0xff) => {
                vec![held(here, LeanArray, LeanArray, Boxed::None)]
            }
            Of::AMap => vec![],
        };
        (form.header, form.of, holds)
    })
}

/// Whether field `i` of `o` says something of where a key is, if it's one of a map's, or is a generator's number: for the interpreter, before it asks more ([`looks_into`]).
///
/// # Safety
/// `o` is a live constructor's object, and its field `i`, where it has it, holds what's live; so do the others, unless it's `opened`.
#[inline]
pub(crate) unsafe fn may_be(o: Obj, i: u32, opened: bool) -> Option<Of> {
    // SAFETY: the caller's word.
    let header = unsafe { field_reads::header_at(o) };
    let has_its_form = FORMS
        .iter()
        .any(|form| form.header == header && form.fields.contains(&i));
    if !has_its_form {
        return None;
    }
    let holds = |all: &[abi::Held]| {
        let mut asked = all.iter().filter(|h| !opened || u32::from(h.field) == i);
        // SAFETY: an object with that header has these fields, and the caller's word.
        asked.all(|h| unsafe { h.is_in(o) })
    };
    of_a_map(i)
        .find(|(its, _, all)| header == *its && holds(all))
        .map(|(_, of, _)| of)
}

/// Whether whoever has called the function at `f`, compiled code in the form that a closure has, asks by himself about what it says
/// ([`slean_base::numbers::asks_itself`]): 1 or 0.
pub(crate) extern "C-unwind" fn asked(f: usize) -> u32 {
    slean_base::numbers::is_asked(|called| called == f).into()
}

/// The constructors of the two generators: that of fresh names, and that of auxiliary declarations'.
const GENERATORS: [NameLit; 2] = [
    name!("Lean.NameGenerator.mk"),
    name!("Lean.DeclNameGenerator.mk"),
];

fn makes_a_generator(c: &crate::types::CtorInfo) -> bool {
    matches!(c.size, 2 | 3) && known().generators.contains(&*c.name)
}

/// The kinds of generators, a bit for each ([`Counts::on`]): that of fresh names, and that of auxiliary declarations'.
const OF_FRESH: u8 = 1;
const OF_AUXILIARY: u8 = 2;
/// Of a number of which nothing is made.
const ANY_KIND: u8 = 7;

/// The kind whose objects have so many fields.
fn kind(fields: u32) -> u8 {
    match fields {
        2 => OF_FRESH,
        3 => OF_AUXILIARY,
        _ => 0,
    }
}

/// The headers that the objects of generators of these `kinds` have.
pub(crate) fn headers_of(kinds: u8) -> impl Iterator<Item = u32> {
    let its = FORMS.iter().filter(|form| form.of == Of::Generator);
    its.map(|form| form.header)
        .filter(move |header| kind(header >> 16 & 0xff) & kinds != 0)
}

/// Code reads a number, or those above it, of the object `o`, only counts on from there, and makes what's right for a generator of one of these `kinds` ([`Counts::on`]). Where `o` is none of them, the number shows.
///
/// # Safety
/// `o` is a live constructor's object.
pub(crate) unsafe fn counts_on(o: Obj, kinds: u8) {
    // SAFETY: the caller's word.
    let header = unsafe { field_reads::header_at(o) };
    if kinds != 0 && headers_of(kinds).all(|its| its != header) {
        counts_on_otherwise();
    }
}

/// The same, where it's none of them. Which number that is nobody knows: a generator's of the other kind, or any at all.
#[cold]
pub(crate) extern "C-unwind" fn counts_on_otherwise() {
    slean_base::numbers::shows();
    slean_base::numbers::auxiliary_shows();
}

/// The first field, which could be a prefix, if code makes an object of `c` and `ys` there that isn't made as a generator ([`made_like_one`]).
pub(crate) fn like_one<'a>(c: &crate::types::CtorInfo, ys: &'a [Arg]) -> Option<&'a Arg> {
    let prefix = ys.first().filter(|y| y.var().is_some());
    prefix.filter(|_| c.size >= 2 && !makes_a_generator(c))
}

/// The header's second half of a name that's made of another one and a word, or a number.
pub(crate) const NAMES: [u32; 2] = [
    constructor_header_rest(1, 2, 8 + 8 * 2 + 8),
    constructor_header_rest(2, 2, 8 + 8 * 2 + 8),
];

/// Code makes such an object, a pair or a program's own structure, with `prefix` as its first field, or puts that into the first field of one in its cell. Whoever takes it for a generator, by unsafe code or field by field, has one that goes on
/// from any number, which it may also get later, and nobody could tell it from the command's own, whose prefix it has. So where that's the prefix of the command's names it counts as a generator that's made anew ([`made_anew`]).
pub(crate) extern "C-unwind" fn made_like_one(prefix: Obj) {
    // (a name that isn't the anonymous one)
    // SAFETY: a live object.
    let header = (!abi::lean_is_scalar(prefix)).then(|| unsafe { field_reads::header_at(prefix) });
    if header.is_some_and(|header| NAMES.contains(&header)) {
        made_anew(prefix);
    }
}

/// What a function's code does with the numbers of generators.
#[derive(Default)]
pub(crate) struct Counts {
    /// The variables with a generator's number, or with the list of those above it, that the code only counts on from: it adds something to the number, puts either back into its place beside the same
    /// generator's prefix, makes a name of that prefix and the number, and counts who holds it. What comes of that is as far from where the command began as it was, and the name has the number in it.
    /// (Any other use sees the number.)
    ///
    /// Each with the kinds of generators that it may be read of for that ([`headers_of`]), or 0 where nothing is made of it: nobody knows an auxiliary declaration's name by its form, so a number that goes into a name has
    /// to be a generator's of fresh ones.
    pub on: FxMap<VarId, u8>,
    /// Whether it makes a generator of anything else: with a number that it has from elsewhere, or under another prefix.
    pub anew: bool,
}

impl Counts {
    pub fn of(body: &FnBody) -> Counts {
        let (mut bodies, mut next) = (vec![body], 0);
        while let Some(b) = bodies.get(next).copied() {
            bodies.extend(b.inner());
            next += 1;
        }
        let instrs = || bodies.iter().flat_map(|b| &b.instrs);
        let adds = |e: &Expr| match e {
            Expr::Fap(f, ys) if **f == known().add => match ys[..] {
                [Arg::Var(n), m] => Some((n, m)),
                _ => None,
            },
            _ => None,
        };
        let made = |e: &Expr| matches!(e, Expr::Ctor(c, _) | Expr::Reuse(_, c, ..) if makes_a_generator(c));
        // (a number that's counted on from goes into one of these in the end)
        let names_one = |e: &Expr| matches!(e, Expr::Fap(f, _) if **f == known().names_one);
        let is_one = |i: &Instr| matches!(i, Instr::Vdecl(_, _, e) if made(e) || names_one(e));
        if !instrs().any(is_one) {
            return Counts::default();
        }
        let mut parts: FxMap<VarId, (u32, VarId)> = FxMap::default();
        let mut params: FxMap<u32, &Vec<Param>> = FxMap::default();
        let mut bound = FxSet::default();
        // (a variable that's bound twice, as a pass of slean's may leave it, is two: nothing is known of it)
        let mut is_known = true;
        for i in instrs() {
            match i {
                Instr::Vdecl(x, _, e) => {
                    is_known &= bound.insert(*x);
                    if let Expr::Proj(k, y) = e {
                        parts.insert(*x, (*k, *y));
                    }
                }
                Instr::Jdecl(j, ps, _) => {
                    is_known &= params.insert(*j, ps).is_none();
                    is_known &= ps.iter().all(|p| bound.insert(p.x));
                }
                _ => {}
            }
        }
        if !is_known {
            let anew = instrs().any(|i| matches!(i, Instr::Vdecl(_, _, e) if made(e)));
            return Counts {
                on: FxMap::default(),
                anew,
            };
        }
        let mut given: FxMap<VarId, Vec<Arg>> = FxMap::default();
        for b in &bodies {
            if let Terminal::Jmp(j, ys) = &b.term {
                let ps = params.get(j).map_or(&[][..], |ps| ps);
                for (p, y) in ps.iter().zip(ys) {
                    given.entry(p.x).or_default().push(*y);
                }
            }
        }
        // (which object a join point's parameter is, where each jump that gives it one gives the same)
        let mut same: FxMap<VarId, VarId> = FxMap::default();
        let is = |same: &FxMap<VarId, VarId>, mut x: VarId| {
            while let Some(y) = same.get(&x) {
                x = *y;
            }
            x
        };
        while given.iter().fold(false, |more, (p, ys)| {
            let of = ys.iter().filter_map(|y| y.var()).map(|y| is(&same, y));
            let of: FxSet<VarId> = of.filter(|y| y != p).collect();
            let mut of = of.into_iter();
            match (of.next(), of.next()) {
                (Some(y), None) if !same.contains_key(p) => same.insert(*p, y).is_none() | more,
                _ => more,
            }
        }) {}
        let part = |x: VarId| parts.get(&x).map(|(k, y)| (*k, is(&same, *y)));
        // Each with the field that it has, and of which generator: grown from the reads, and then less whatever is used otherwise.
        let mut its: FxMap<VarId, (u32, VarId)> = FxMap::default();
        let read = parts.keys().filter_map(|x| Some((*x, part(*x)?)));
        its.extend(read.filter(|(_, (k, _))| matches!(k, 1 | 2)));
        loop {
            let mut more: Vec<(VarId, (u32, VarId))> = Vec::new();
            for i in instrs() {
                if let Instr::Vdecl(x, _, e) = i
                    && let Some((n, m)) = adds(e)
                    && let Some(of @ (1, _)) = its.get(&n)
                    && !m.var().is_some_and(|m| its.contains_key(&m))
                    && !its.contains_key(x)
                {
                    more.push((*x, *of));
                }
            }
            for (p, ys) in &given {
                let mut of = ys.iter().map(|y| y.var().and_then(|y| its.get(&y)));
                if let Some(Some(first)) = of.next()
                    && of.all(|one| one == Some(first))
                    && !its.contains_key(p)
                {
                    more.push((*p, *first));
                }
            }
            if more.is_empty() {
                break;
            }
            its.extend(more);
        }
        let prefix_of = |y: &Arg, g: VarId| y.var().and_then(part) == Some((0, g));
        // (the variables that `x` only goes on into, and the kinds of generators that it may be of by what's made of it; or `None` where the code does something else with it)
        let goes_into = |x: VarId, (k, g): (u32, VarId)| -> Option<(Vec<VarId>, u8)> {
            let (mut into, mut kinds) = (Vec::new(), ANY_KIND);
            let is_x = |y: &Arg| y.var() == Some(x);
            for i in instrs() {
                let mut uses = false;
                i.uses(&mut |y| uses |= y == x);
                if !uses {
                    continue;
                }
                let fine = match i {
                    Instr::Inc { .. } | Instr::Dec { .. } => true,
                    Instr::Set(cell, at, _) => *at == k && *cell != x && is(&same, *cell) == g,
                    Instr::Vdecl(_, _, Expr::Ctor(c, ys) | Expr::Reuse(_, c, _, ys)) => {
                        let mut others = (0..).zip(ys).filter(|(at, _)| *at != k);
                        kinds &= kind(c.size);
                        makes_a_generator(c)
                            && ys.first().is_some_and(|p| prefix_of(p, g))
                            && others.all(|(_, y)| !is_x(y))
                            && !matches!(i, Instr::Vdecl(_, _, Expr::Reuse(cell, ..)) if *cell == x)
                    }
                    Instr::Vdecl(y, _, e) => match e {
                        Expr::Fap(f, ys) if **f == known().names_one => {
                            kinds &= OF_FRESH;
                            k == 1
                                && matches!(&ys[..], [p, n] if prefix_of(p, g) && is_x(n) && !is_x(p))
                        }
                        e => adds(e).is_some_and(|(n, m)| {
                            into.push(*y);
                            n == x && m.var() != Some(x)
                        }),
                    },
                    _ => false,
                };
                if !fine {
                    return None;
                }
            }
            for b in &bodies {
                match &b.term {
                    Terminal::Jmp(j, ys) => {
                        let ps = params.get(j).map_or(&[][..], |ps| ps);
                        into.extend(ps.iter().zip(ys).filter(|(_, y)| is_x(y)).map(|(p, _)| p.x));
                    }
                    end => {
                        let mut uses = false;
                        end.uses(&mut |y| uses |= y == x);
                        if uses {
                            return None;
                        }
                    }
                }
            }
            Some((into, kinds))
        };
        // (one whose prefix is changed in its cell makes other names from there on)
        let renamed: FxSet<VarId> = instrs()
            .filter_map(|i| match i {
                Instr::Set(cell, 0, _) => Some(is(&same, *cell)),
                _ => None,
            })
            .collect();
        let mut used: Vec<(VarId, Option<(Vec<VarId>, u8)>)> = its
            .iter()
            .map(|(x, of)| {
                let into = (!renamed.contains(&of.1)).then(|| goes_into(*x, *of));
                (*x, into.flatten())
            })
            .collect();
        loop {
            // (what's made of a sum is made of the number that something was added to)
            let kinds_of: FxMap<VarId, u8> = (used.iter())
                .filter_map(|(x, into)| Some((*x, into.as_ref()?.1)))
                .collect();
            let mut is_as_it_was = true;
            for (into, kinds) in used.iter_mut().filter_map(|(_, into)| into.as_mut()) {
                let of = into.iter().filter_map(|y| kinds_of.get(y));
                let less = of.fold(*kinds, |a, b| a & b);
                is_as_it_was &= less == *kinds;
                *kinds = less;
            }
            let fine = |into: &Option<(Vec<VarId>, u8)>| {
                (into.as_ref()).is_some_and(|(into, kinds)| {
                    *kinds != 0 && into.iter().all(|y| its.contains_key(y))
                })
            };
            let not: Vec<VarId> = (used.iter())
                .filter(|(x, into)| its.contains_key(x) && !fine(into))
                .map(|(x, _)| *x)
                .collect();
            if not.is_empty() && is_as_it_was {
                break;
            }
            for x in not {
                its.remove(&x);
            }
        }
        let goes_on = |ys: &[Arg]| {
            let g = ys
                .first()
                .and_then(|p| part(p.var()?))
                .filter(|(k, _)| *k == 0);
            g.is_some_and(|(_, g)| {
                (1..).zip(&ys[1..]).all(|(k, y)| {
                    y.var()
                        .is_some_and(|y| its.get(&y) == Some(&(k, g)) || part(y) == Some((k, g)))
                })
            })
        };
        let anew = instrs().any(|i| match i {
            Instr::Vdecl(_, _, Expr::Ctor(c, ys) | Expr::Reuse(_, c, _, ys)) => {
                makes_a_generator(c) && !goes_on(ys)
            }
            _ => false,
        });
        let on = used.into_iter().filter_map(|(x, into)| {
            let (_, kinds) = into.filter(|_| its.contains_key(&x))?;
            Some((x, if kinds == ANY_KIND { 0 } else { kinds }))
        });
        Counts {
            on: on.collect(),
            anew,
        }
    }
}

/// Whether the function `d` makes a generator anew ([`Counts::anew`]): then it stays a function of its own, whose code tells of that ([`made_anew`], [`set_anew`]).
pub(crate) fn makes_anew(d: Option<&Decl>) -> bool {
    let is = |d: &Decl| matches!(d, Decl::Fdecl { body, .. } if Counts::of(body).anew);
    d.is_some_and(is) && is_to_tell()
}

/// The prefix, if code that makes generators anew makes one of `c` and `ys` there.
pub(crate) fn prefix_of_one<'a>(c: &crate::types::CtorInfo, ys: &'a [Arg]) -> Option<&'a Arg> {
    makes_a_generator(c).then(|| ys.first()).flatten()
}

/// Code makes a generator anew, with the prefix `p`. Nobody knows which number it goes on from, so where its names are made as the command's own are, one of their numbers shows. (One whose names are made
/// otherwise counts for itself, and none stays behind the command: whoever goes on from there asks for the prefix itself.)
pub(crate) extern "C-unwind" fn made_anew(p: Obj) {
    if let Some(asks) = ASKS.get().filter(|_| !abi::lean_is_scalar(p)) {
        let [fresh, auxiliary] = (asks.begins_names)(p);
        if fresh {
            slean_base::numbers::shows();
        }
        if auxiliary {
            slean_base::numbers::auxiliary_shows();
        }
    }
}

/// The same code puts something into a field of the object `o` in its cell, which may be a generator, and may have lost its prefix.
pub(crate) extern "C-unwind" fn set_anew(o: Obj) {
    // SAFETY: a live constructor's object.
    let header = unsafe { field_reads::header_at(o) };
    let is = |form: &&Form| form.of == Of::Generator && form.header == header;
    match FORMS.iter().find(is).map(|form| form.fields.len()) {
        Some(1) => slean_base::numbers::shows(),
        Some(_) => slean_base::numbers::auxiliary_shows(),
        None => {}
    }
}

/// Whether the constructor `name` is one of a map's whose objects say something of where a key is ([`FORMS`]).
pub(crate) fn is_of_a_map(name: &Name) -> bool {
    known().of_a_map.contains(&**name)
}

/// Of what it sees a function tells by itself.
#[derive(Debug)]
pub(crate) enum How {
    /// Of nothing: it's a lookup, or it says something of an order, which is for its caller to ask about ([`ANSWERS`]).
    Nothing,
    /// Of all; but where it has the form that a closure has, of these variables only if whoever has called it doesn't ask by himself.
    All(FxSet<VarId>),
    /// Of all but these variables, its parameters and their parts: it gives a word, and its caller, who has them, asks about it.
    BesideItsOwn(FxSet<VarId>),
}

/// Whether a function tells of what it sees of a variable.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Tells {
    No,
    Yes,
    /// Not where whoever has called it asks by himself ([`slean_base::numbers::asks_itself`]).
    UnlessAsked,
}

impl How {
    /// Of the function `f`; `its_own`: what [`its_own`] says of it.
    pub fn of(f: &Name, its_own: Option<&FxSet<VarId>>, is_look: impl FnOnce() -> bool) -> How {
        match its_own {
            _ if is_an_answer(f) || is_look() => How::Nothing,
            Some(its) if !is_a_closures(f) => How::BesideItsOwn(its.clone()),
            its => How::All(its.cloned().unwrap_or_default()),
        }
    }

    /// Whether it tells of the number in a generator that it has, whose ever that is: nobody else would, for the generator has no name in it that one could ask about later.
    pub fn tells_of_generators(&self) -> bool {
        !matches!(self, How::Nothing)
    }

    /// Whether it tells of what it sees of the variable `x`.
    pub fn tells_of(&self, x: VarId) -> Tells {
        match self {
            How::Nothing => Tells::No,
            How::All(its) if its.contains(&x) => Tells::UnlessAsked,
            How::BesideItsOwn(its) if its.contains(&x) => Tells::No,
            How::All(_) | How::BesideItsOwn(_) => Tells::Yes,
        }
    }
}

/// Whether `f` has the form that a closure has.
fn is_a_closures(f: &Name) -> bool {
    f.last_str() == Some("_boxed")
}

/// Of a function `f` that gives a word, or has the form that a closure has: its parameters, and the variables that have a part of one, by projections alone, all of which
/// its caller has. (Not one that a join point is given, which may be another at each jump.)
pub(crate) fn its_own(
    f: &Name,
    params: &[Param],
    result: &IrType,
    body: &FnBody,
) -> Option<FxSet<VarId>> {
    if *result != IrType::UInt64 && !is_a_closures(f) {
        return None;
    }
    // (what each variable is a part of, as often as it's bound)
    let mut bound: Vec<(VarId, Option<VarId>)> = Vec::new();
    let mut todo = vec![body];
    while let Some(b) = todo.pop() {
        for i in &b.instrs {
            match i {
                Instr::Vdecl(x, _, Expr::Proj(_, y)) => bound.push((*x, Some(*y))),
                Instr::Vdecl(x, _, _) => bound.push((*x, None)),
                Instr::Jdecl(_, ps, _) => bound.extend(ps.iter().map(|p| (p.x, None))),
                _ => {}
            }
        }
        todo.extend(b.inner());
    }
    let its = params.iter().map(|p| p.x);
    let mut its: FxSet<VarId> = its.chain(bound.iter().map(|(x, _)| *x)).collect();
    while bound.iter().fold(false, |less, (x, of)| {
        let is = of.is_some_and(|y| its.contains(&y));
        !is && its.remove(x) || less
    }) {}
    Some(its)
}

/// Whether what the function `f` says is something of an order ([`ANSWERS`]), for its caller to ask about. (Not in the form that a closure has: whoever applies one
/// doesn't know what it is.)
fn is_an_answer(f: &Name) -> bool {
    has(f, &known().last_of_answers)
        && !is_a_closures(f)
        && known().answers.contains(&*general(f).0)
}

/// Whether what the function `f` gives, whose result is a word where `gives_a_word` says so, is for its caller to ask about: that word, in which a hash may be, or
/// something of an order.
pub(crate) fn is_for_its_caller(f: &Name, gives_a_word: bool) -> bool {
    gives_a_word || is_an_answer(f)
}

/// Whether one of the words `any` is a part of the name `f`: asked of every function that code calls, before anybody takes the name apart ([`general`]).
fn has(f: &Name, any: &FxHashSet<&'static str>) -> bool {
    f.parts()
        .any(|p| matches!(p, Part::Str(s) if any.contains(s)))
}

/// The function that `f` is made of, if Lean's compiler made it ([`slean_base::compilers_names::made_of`]), without the module that it's private in; the
/// name that it's declared by; and, where it's a copy, the function that that was made for.
fn general(f: &Name) -> (Name, Name, Option<Name>) {
    let parts: Vec<Part<'_>> = f.parts().collect();
    let name = |of: &[usize]| of.iter().map(|&i| parts[i]).collect::<Name>();
    let (of, copied_for) = match slean_base::compilers_names::copied(&parts) {
        Some((of, copied_for)) => (of, copied_for.map(|f| name(&f))),
        None => ((0..parts.len()).collect(), None),
    };
    let declared = name(&of);
    let private = of
        .first()
        .is_some_and(|&i| parts[i] == Part::Str("_private"));
    let end = of.iter().position(|&i| private && parts[i] == Part::Num(0));
    let own = end.map_or(&of[..], |end| &of[end + 1..]);
    (name(own), declared, copied_for)
}

/// Whether the function `f` only looks a key up ([`LOOKS`]): where `is_leans` says that the function it's made of is Lean's library's here, and `is_declared` that
/// nobody declared a function of `f`'s name, which the compiler gives.
pub fn is_look(
    f: &Name,
    is_leans: impl Fn(&Name) -> bool,
    is_declared: impl Fn(&Name) -> bool,
) -> bool {
    let known = known();
    if !has(f, &known.maps) {
        return false;
    }
    let (own, declared, copied_for) = general(f);
    let is = known.looks.contains(&*own)
        || known.walks.contains(&*own)
            && copied_for.is_some_and(|f| known.expand.contains(&*general(&f).0));
    is && is_leans(&declared) && (*declared == **f || !is_declared(f))
}

/// Whether the function `f`, a lookup, would show something in the middle of `by`, which isn't one: then it stays a function of its own.
pub(crate) fn shows_in(by: &Name, f: &Name, is_look: impl Fn(&Name) -> bool) -> bool {
    is_look(f) && is_to_tell() && !is_look(by)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn looks(f: &str, declared: &[&str]) -> bool {
        let is_leans = |g: &Name| !g.to_string().starts_with("Mine");
        is_look(&Name::from_dotted(f), is_leans, |f| {
            declared.iter().any(|d| Name::from_dotted(d) == *f)
        })
    }

    /// spec 043 FR38: a lookup in a map is known by its name, in the copies that the compiler makes of it for a program, too; nothing else is one: no walk, but the one
    /// that puts a map's cells into a larger table, no function of a program's, and none that calls one with a value.
    #[test]
    fn a_lookup_is_known_by_its_name() {
        let cell = "Std.DHashMap.Internal.AssocList";
        for f in [
            "Std.DHashMap.Internal.AssocList.contains",
            "Std.DHashMap.Internal.AssocList.contains._redArg",
            "Std.DHashMap.Internal.AssocList.get?._at_.Mine.f.spec_0",
            "Std.DHashMap.Internal.AssocList.get?._at_.Mine.f.spec_0._redArg._boxed",
            "Std.DHashMap.Internal.Raw₀.insert._at_.Mine.f.spec_3",
            "Std.DHashMap.Internal.Raw₀.expand.go._at_.Std.DHashMap.Internal.Raw₀.expand._at_.Mine.f.spec_0.spec_1",
            "Lean.PersistentHashMap.findAux._at_.Lean.PersistentHashMap.find?._at_.Mine.f.spec_0.spec_1",
            "_private.Lean.Data.PersistentHashMap.0.Lean.PersistentHashMap.insertAux.traverse",
            "Std.DTreeMap.Internal.Impl.insert._at_.Mine.f.spec_0",
        ] {
            assert!(looks(f, &["Mine.f"]), "{f}");
        }
        for f in [
            "Mine.f".to_string(),
            "Mine.f._lam_0".into(),
            "Mine.contains._at_.Mine.f.spec_0".into(),
            format!("{cell}.foldl"),
            format!("{cell}.foldl._at_.Mine.f.spec_0"),
            format!("{cell}.foldlM._at_.Mine.expand.spec_0"),
            format!("{cell}.alter._at_.Mine.f.spec_0"),
            "Std.DHashMap.Internal.Raw₀.modify._at_.Mine.f.spec_0".into(),
            "Std.DHashMap.Internal.Raw₀.Const.insertMany._at_.Mine.f.spec_0".into(),
            "Std.DTreeMap.Internal.Impl.foldl".into(),
            "Std.DTreeMap.Internal.Impl.minView".into(),
        ] {
            assert!(!looks(&f, &["Mine.f"]), "{f}");
        }
        let moved = format!(
            "{cell}.foldlM._at_.Std.DHashMap.Internal.Raw₀.expand.go._at_.Mine.f.spec_0.spec_1"
        );
        assert!(looks(&moved, &[]));
        // (each of them has a type's name in it, without which nobody looks further)
        let of_a_map = |n: NameLit| words(n).any(|w| MAPS.contains(&w));
        assert!(LOOKS.iter().all(|l| of_a_map(l.0)) && WALKS.into_iter().all(of_a_map));
        // (one that somebody declares under the name of a copy is his own)
        let mine = "Std.DHashMap.Internal.AssocList.contains._at_.Mine.f.spec_0";
        assert!(looks(mine, &["Mine.f"]) && !looks(mine, &["Mine.f", mine]));
    }

    /// spec 043 FR38: whose answer is for the caller to ask about: a word's, and Lean's comparisons'; in the form that a closure has it's nobody's.
    #[test]
    fn an_answer_is_for_whoever_called() {
        let is = |f: &str, word| is_for_its_caller(&Name::from_dotted(f), word);
        assert!(is("Mine.hash", true) && !is("Mine.hash._boxed", false) && !is("Mine.lt", false));
        assert!(is("Lean.Name.quickCmp", false) && !is("Lean.Name.quickCmp._boxed", false));
        assert!(is(
            "_private.Lean.Data.Name.0.Lean.Name.quickCmpImpl",
            false
        ));
        assert!(!is("Mine.quickCmp", false) && !is("Lean.Name.beq", false));
    }

    /// spec 043 FR38: a function that gives a word leaves to its caller what's a part of its parameters by projections, and nothing else: what a call gave, what a
    /// loop's turn brings, a part of one of these. Any other function leaves nothing.
    #[test]
    fn a_function_that_gives_a_word_leaves_its_parameters_parts_to_its_caller() {
        let object = IrType::TObject;
        let param = |x| Param {
            x,
            borrow: true,
            ty: object.clone(),
        };
        let bind = |x, e| Instr::Vdecl(x, object.clone(), e);
        let call = |x| Expr::Fap(Name::from_dotted("Mine.make"), vec![Arg::Var(x)]);
        let end = |x| FnBody {
            instrs: vec![bind(9, Expr::Proj(0, x))],
            term: Terminal::Ret(Arg::Var(9)),
        };
        let body = FnBody {
            instrs: vec![
                bind(3, Expr::Proj(1, 1)),
                bind(4, Expr::Proj(0, 3)),
                bind(5, call(4)),
                bind(6, Expr::Proj(0, 5)),
                Instr::Jdecl(1, vec![param(7)], end(7)),
                bind(8, Expr::Ap(4, vec![Arg::Erased])),
            ],
            term: Terminal::Jmp(1, vec![Arg::Var(3)]),
        };
        let params = [param(1), param(2)];
        let tells = |f: &str, result: &IrType, look| {
            let f = Name::from_dotted(f);
            let its = its_own(&f, &params, result, &body);
            let how = How::of(&f, its.as_ref(), || look);
            (1..=9).map(|x| how.tells_of(x)).collect::<Vec<_>>()
        };
        use Tells::{No, UnlessAsked, Yes};
        let but_for_its_own = |its| [vec![its; 4], vec![Yes; 5]].concat();
        let (word, truth) = (IrType::UInt64, IrType::UInt8);
        assert_eq!(tells("Mine.hash", &word, false), but_for_its_own(No));
        assert_eq!(tells("Mine.f", &truth, false), vec![Yes; 9]);
        assert_eq!(tells("Mine.f", &truth, true), vec![No; 9]);
        assert_eq!(tells("Lean.Name.quickCmp", &truth, false), vec![No; 9]);
        // (a closure's form, whoever's: its caller can't know what it gives)
        for f in ["Mine.hash._boxed", "Lean.Name.quickCmp._boxed"] {
            assert_eq!(tells(f, &object, false), but_for_its_own(UnlessAsked));
        }
    }

    /// The constructor `name` of `fields`, `x` being what it makes.
    fn makes(x: VarId, name: &str, fields: &[VarId]) -> Instr {
        let info = crate::types::CtorInfo {
            name: Name::from_dotted(name),
            cidx: 0,
            size: fields.len() as u32,
            usize: 0,
            ssize: 0,
        };
        let fields = fields.iter().map(|y| Arg::Var(*y)).collect();
        Instr::Vdecl(x, IrType::Object, Expr::Ctor(info, fields))
    }

    fn reads(x: VarId, i: u32, y: VarId) -> Instr {
        Instr::Vdecl(x, IrType::TObject, Expr::Proj(i, y))
    }

    fn call(x: VarId, f: &str, ys: &[VarId]) -> Instr {
        let ys = ys.iter().map(|y| Arg::Var(*y)).collect();
        Instr::Vdecl(x, IrType::TObject, Expr::Fap(Name::from_dotted(f), ys))
    }

    /// What's counted on from in this code, which returns `x`, and whether it makes a generator anew.
    fn counts(instrs: Vec<Instr>, x: VarId) -> (Vec<VarId>, bool) {
        let counts = Counts::of(&FnBody {
            instrs,
            term: Terminal::Ret(Arg::Var(x)),
        });
        let mut on: Vec<VarId> = counts.on.into_keys().collect();
        on.sort_unstable();
        (on, counts.anew)
    }

    const FRESH: &str = "Lean.NameGenerator.mk";
    const AUXILIARY: &str = "Lean.DeclNameGenerator.mk";
    const NAMED: &str = "Lean.Name.num._override";

    /// spec 043 FR38: a generator's number is counted on from, and shows to nobody, where the code adds something to it, puts that beside the same prefix, and makes a name of the two. `x_1` is the
    /// generator, `x_2` its prefix, `x_3` its number, `x_9` anything else.
    #[test]
    fn who_only_counts_on_sees_no_number() {
        let begin = || vec![reads(2, 0, 1), reads(3, 1, 1)];
        let with = |more: Vec<Instr>, x| counts([begin(), more].concat(), x);
        let add = |x, n, m| call(x, "Nat.add", &[n, m]);
        // (`mkFreshId`, and one that counts on by any other number)
        let fresh = || {
            vec![
                call(4, NAMED, &[2, 3]),
                add(5, 3, 9),
                makes(6, FRESH, &[2, 5]),
            ]
        };
        assert_eq!(with(fresh(), 6), (vec![3, 5], false));
        // its number, or the one that comes of it, goes elsewhere
        for more in [
            vec![call(7, "Mine.f", &[3])],
            vec![call(7, "Mine.f", &[5])],
            vec![makes(7, "Prod.mk", &[3, 9])],
            vec![call(7, "Nat.add", &[9, 3])],
            vec![Instr::Set(9, 1, Arg::Var(3))],
        ] {
            assert!(!with([fresh(), more].concat(), 6).0.contains(&3));
        }
        assert_eq!(with(vec![], 3), (vec![], false));
        // a name, or a generator, of another prefix: these aren't known by their form
        let named = with(vec![call(4, NAMED, &[9, 3]), add(5, 3, 9)], 4);
        assert!(!named.0.contains(&3));
        let renamed = with(vec![makes(6, FRESH, &[9, 3])], 6);
        assert!(renamed.1 && !renamed.0.contains(&3));
        // the number of another generator, beside this one's prefix. (Nobody does anything with this one's.)
        let other = vec![reads(8, 1, 9), makes(6, FRESH, &[2, 8])];
        assert_eq!(with(other, 6), (vec![3], true));
        // a number of its own
        assert_eq!(with(vec![makes(6, FRESH, &[2, 9])], 6).1, true);
        // (the sum of two generators' numbers is no count from either)
        let two = vec![reads(8, 1, 9), add(5, 3, 8), makes(6, FRESH, &[2, 5])];
        let (on, anew) = with(two, 6);
        assert!(anew && !on.contains(&3) && !on.contains(&8));
        // the list of numbers above an auxiliary declaration's goes along
        let all = vec![
            reads(4, 2, 1),
            add(5, 3, 9),
            makes(6, AUXILIARY, &[2, 5, 4]),
        ];
        assert_eq!(with(all, 6), (vec![3, 4, 5], false));
        let seen = vec![
            reads(4, 2, 1),
            makes(6, AUXILIARY, &[2, 3, 4]),
            call(7, "Mine.f", &[4]),
        ];
        assert_eq!(with(seen, 6).0, [3]);
        // (another structure is none)
        assert_eq!(
            with(vec![add(5, 3, 9), makes(6, "Mine.mk", &[2, 5])], 6),
            (vec![], false)
        );
    }

    /// spec 043 FR38: a number that goes into a name has to be a generator's of fresh ones, whose names are known by their form; one that goes into a generator has to be of one of its kind; and the sum's are the number's. What
    /// isn't made as a generator can be one by its first two fields.
    #[test]
    fn each_kind_of_generator_has_its_own_numbers() {
        let kinds = |more: Vec<Instr>, x: VarId| {
            let instrs = [vec![reads(2, 0, 1), reads(3, 1, 1)], more].concat();
            let term = Terminal::Ret(Arg::Var(x));
            Counts::of(&FnBody { instrs, term }).on.get(&3).copied()
        };
        let sum = || call(5, "Nat.add", &[3, 9]);
        let name = || call(4, NAMED, &[2, 3]);
        let parents = || reads(7, 2, 1);
        assert_eq!(
            kinds(vec![sum(), makes(6, FRESH, &[2, 5])], 6),
            Some(OF_FRESH)
        );
        let auxiliary = || vec![parents(), sum(), makes(6, AUXILIARY, &[2, 5, 7])];
        assert_eq!(kinds(auxiliary(), 6), Some(OF_AUXILIARY));
        assert_eq!(kinds(vec![name()], 4), Some(OF_FRESH));
        // (a name by hand of an auxiliary one's: no kind is both)
        assert_eq!(kinds([vec![name()], auxiliary()].concat(), 6), None);
        let header = |of: u8| headers_of(of).collect::<Vec<u32>>();
        assert_eq!(header(OF_FRESH), [constructor_header_rest(0, 2, 24)]);
        assert_eq!(header(OF_AUXILIARY), [constructor_header_rest(0, 3, 32)]);
        let info = |name: &str, cidx, size, ssize| crate::types::CtorInfo {
            name: Name::from_dotted(name),
            cidx,
            size,
            usize: 0,
            ssize,
        };
        let ys = [Arg::Var(2), Arg::Var(3), Arg::Var(4)];
        let is = |c, n: usize| like_one(&c, &ys[..n]).is_some();
        assert!(is(info("Mine.mk", 0, 2, 0), 2) && is(info("Prod.mk", 0, 2, 0), 2));
        assert!(is(info("Mine.mk", 0, 3, 8), 3) && is(info("List.cons", 1, 2, 0), 2));
        assert!(!is(info(FRESH, 0, 2, 0), 2) && !is(info(AUXILIARY, 0, 3, 0), 3));
        assert!(!is(info("Some.mk", 1, 1, 0), 1));
    }

    /// The same where it's changed in its cell, if nobody else holds that, as Lean's compiler has it: `block_1 (x_7)` gets the cell or nothing, and puts the number into it or makes another one.
    #[test]
    fn a_number_is_counted_on_from_in_its_cell_too() {
        let param = |x| Param {
            x,
            borrow: false,
            ty: IrType::TObject,
        };
        let info = |cidx| crate::types::CtorInfo {
            name: Name::from_dotted("Bool"),
            cidx,
            size: 0,
            usize: 0,
            ssize: 0,
        };
        let case = |no: FnBody, yes: FnBody| Terminal::Case {
            tid: crate::types::CaseOf::from(Name::from_dotted("Bool")),
            x: 20,
            x_ty: IrType::UInt8,
            alts: vec![
                crate::types::Alt::Ctor(info(0), no),
                crate::types::Alt::Ctor(info(1), yes),
            ],
        };
        let jump = |ys: Vec<Arg>| FnBody {
            instrs: vec![],
            term: Terminal::Jmp(1, ys),
        };
        // (which field is set in the cell, which cell one of the jumps gives, and what number)
        let of = |at: u32, cell: VarId, number: VarId| {
            let in_its_cell = FnBody {
                instrs: vec![Instr::Set(7, at, Arg::Var(number))],
                term: Terminal::Ret(Arg::Var(7)),
            };
            let another = FnBody {
                instrs: vec![makes(8, FRESH, &[2, number])],
                term: Terminal::Ret(Arg::Var(8)),
            };
            let behind = FnBody {
                instrs: vec![call(5, "Nat.add", &[3, 9])],
                term: case(in_its_cell, another),
            };
            let body = FnBody {
                instrs: vec![
                    reads(2, 0, 1),
                    reads(3, 1, 1),
                    Instr::Jdecl(1, vec![param(7)], behind),
                ],
                term: case(jump(vec![Arg::Var(cell)]), jump(vec![Arg::Erased])),
            };
            let counts = Counts::of(&body);
            (counts.on.contains_key(&3), counts.anew)
        };
        assert_eq!(of(1, 1, 5), (true, false));
        // another object's cell, the prefix's place, and a number from elsewhere
        assert!(!of(1, 9, 5).0);
        assert!(!of(0, 1, 5).0);
        assert!(of(1, 1, 9).1);
    }

    /// spec 043 FR38: the constructors of a map's objects, by name and by header, with those fields that say something of where a key is.
    #[test]
    fn a_maps_objects_are_known_by_their_constructors() {
        for (name, is) in [
            ("Std.DHashMap.Raw.mk", true),
            ("Std.DTreeMap.Internal.Impl.inner", true),
            ("Lean.PersistentHashMap.Node.collision", true),
            ("List.cons", false),
            ("Std.DTreeMap.Internal.Impl.leaf", false),
        ] {
            assert_eq!(is_of_a_map(&Name::from_dotted(name)), is, "{name}");
        }
        let header = |tag, objs, others| field_reads::header(tag, objs, others);
        let of = |i| {
            let its = of_a_map(i).filter(|(_, of, _)| *of == Of::AMap);
            let an_array = |h: &abi::Held| h.first == abi::LeanArray && h.last == h.first;
            its.map(|(header, _, holds)| (header, holds.iter().any(an_array)))
                .collect::<Vec<_>>()
        };
        // (a tree's size, which is its first field, says nothing; the fields of an object with one or two count where they hold an array)
        let (pair, tree) = (header(0, 2, 0), header(0, 5, 0));
        assert!(!of(0).iter().any(|(h, _)| *h == tree || *h == pair));
        assert!(of(1).contains(&(pair, true)) && of(1).contains(&(tree, false)));
        assert!(
            of(0).contains(&(header(0, 1, 0), true)) && of(0).contains(&(header(1, 2, 0), true))
        );
        // (a red-black tree's color stands behind its four objects)
        assert_eq!(of(4), [(tree, false), (header(1, 4, 1), false)]);
        assert!(of(5).is_empty());
    }
}
