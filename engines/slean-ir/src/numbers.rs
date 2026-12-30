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
//!
//! **A function that only looks a key up shows nothing** ([`is_look`]), wherever the key is in the map: it finds it, puts it in or takes it out. These are Lean's
//! own functions, by their names ([`LOOKS`]), and the copies that Lean's compiler makes of them for a program, by the names that it gives them. A program's own
//! function counts as one that shows, whatever it does.

use crate::abi::{self, Obj};
use crate::code::FxSet;
use crate::field_reads;
use crate::jit::constructor_header_rest;
use crate::name::Name;
use crate::types::{Expr, FnBody, Instr, IrType, Param, VarId};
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
}

const FORMS: [Form; 7] = [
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
    })
}

/// What's asked of an object, and of the number that the command's fresh names begin with.
#[derive(Clone, Copy)]
pub struct Asks {
    /// Whether it has a name in it whose number is this one or a higher one.
    pub has_number: fn(Obj, u64) -> bool,
    /// Whether it's one of a map's in which such a name is a key.
    pub is_a_key: fn(Obj, u64) -> bool,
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
}

/// The same of field `i` of one that may have lost another part, so that nobody can look at anything but what the field holds. That's all there is to see but for a
/// tree's node, which counts as one that has such a key.
#[cold]
pub(crate) extern "C-unwind" fn looks_into_opened(o: Obj, i: u32) {
    // SAFETY: a live object, whose field `i` holds what's live.
    let (held, objs) = unsafe { (abi::lean_ctor_get(o, i), (*o).m_other) };
    match is_all_in_one_field(objs.into()) {
        true => sees(held),
        false => cannot_look(),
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

/// The headers of the objects whose field `i` says something of where a key is ([`FORMS`]), and whether that field has to hold an array: many objects have the header
/// of a pair, of a list's cell, or of what an action gives.
pub(crate) fn of_a_map(i: u32) -> impl Iterator<Item = (u32, bool)> {
    let its = FORMS.iter().filter(move |form| form.fields.contains(&i));
    its.map(|form| (form.header, is_all_in_one_field(form.header >> 16 & 0xff)))
}

/// Whether field `i` of `o` says something of where a key is, if it's one of a map's: for the interpreter, before it asks more ([`looks_into`]).
///
/// # Safety
/// `o` is a live constructor's object, and its field `i`, where it has it, holds what's live.
#[inline]
pub(crate) unsafe fn may_be_a_maps(o: Obj, i: u32) -> bool {
    // SAFETY: the caller's word.
    let header = unsafe { field_reads::header_at(o) };
    let is_an_array = || {
        // SAFETY: an object with that header has the field, and the caller's word.
        let held = unsafe { abi::lean_ctor_get(o, i) };
        // SAFETY: a live object.
        !abi::lean_is_scalar(held) && unsafe { (*held).m_tag } == abi::LeanArray
    };
    of_a_map(i).any(|(its, an_array)| header == its && (!an_array || is_an_array()))
}

/// Whether whoever has called the function at `f`, compiled code in the form that a closure has, asks by himself about what it says
/// ([`slean_base::numbers::asks_itself`]): 1 or 0.
pub(crate) extern "C-unwind" fn asked(f: usize) -> u32 {
    slean_base::numbers::is_asked(|called| called == f).into()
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
    use crate::types::{Arg, Terminal};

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
        let of = |i| of_a_map(i).collect::<Vec<_>>();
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
