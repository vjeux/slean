//! spec 014 FR112: what a module says of its constants beside them, which its importers believe, is what follows from them: what each rests on (`exportedAxiomsExt`, by which
//! `#print axioms` goes: it never looks at an imported proof), and what it was declared as (`privateConstKindsExt`, by which `#print` goes).
//!
//! What a constant rests on is worked out as Lean does when it writes the module ([`RestsOn`], proofs/AxiomsOnce.lean): it goes through the module's own constants, those that the module
//! lists, in their order in the file, and takes an imported one's axioms from the list of the module that it's of. With `--fresh` that list is checked as well; without, nothing of an import is.

use super::fast::{Code, Files, Held, Index, No, Reach, Sees, Shown};
use super::pack::Package;
use lean_types::lean::environment::OLeanLevel;
use lean_types::names::object;
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_base::names::{ANONYMOUS_HASH, Name, NameLit};
use slean_base::sync::OnceLock;
use slean_kernel_lean::rests_on::{Ask, RestsOn};
use slean_lean::env::import_needs::{Asks, Takes};
use slean_olean::decls::is_replayed;
use slean_olean::equiv::{DECLARED_KINDS, EXPORTED_AXIOMS};
use slean_olean::image::{Image, Ptr};
use slean_olean::module::ModuleData;
use slean_pack::adapter::PartInfo;
use slean_pack::format::{NONE, Ref, value_kind};
use slean_pack::raw::{Pack, Values};
use slean_pack::terms::TermTables;
use slean_term::decl::ConstantInfo;
use slean_term::{ExprId, Frozen, Local, NameId, Terms, TermsMut, used_constants};
use std::borrow::Cow;
use std::cmp::Ordering;

/// Whether Lean's list of what a `module`'s constants rest on has each one that the module shows. Up to v4.35 it lacks some: those that the old compiler made (`looksLikeOldCodegenName`), and what's in the
/// kernel's environment alone.
const SAYS_WHAT_IT_SHOWS: bool = slean_base::lean_release::MINOR >= 36;

/// Whoever has a module's parts: its files, or the rows of a pack. A place there is an object's address, or a row (of a value, or of a name).
enum Raw<'a> {
    Files(&'a Image),
    Rows(TermTables<'a>, Values<'a>),
}

/// An element, or a field: something else, or a number.
#[derive(Clone, Copy)]
enum Half {
    At(u64),
    Is(u64),
}

const SHAPE: &str =
    "a list of what its constants rest on, or were declared as, isn't one that Lean writes";
const IN_CODE: &str = "its code says what constants rest on, or were declared as";

fn text(e: impl std::fmt::Display) -> String {
    e.to_string()
}

fn row(at: u64) -> Result<u32, String> {
    u32::try_from(at).map_err(|_| SHAPE.into())
}

fn half(p: Ptr) -> Half {
    match p.unbox() {
        Some(n) => Half::Is(n),
        None => Half::At(p.0),
    }
}

/// Unless an object with this tag and so many fields is none: another one can begin with a name and a number as well, `Name.num five 0`, and in a pack that's no value.
fn is_pair(tag: u8, fields: usize) -> Result<(), String> {
    let is = (tag, fields) == (0, 2);
    is.then_some(()).ok_or_else(|| SHAPE.into())
}

impl<'a> Raw<'a> {
    fn rows(pack: &'a Pack) -> Result<Raw<'a>, String> {
        let names = TermTables::of(pack).map_err(text)?;
        Ok(Raw::Rows(names, pack.values().map_err(text)?))
    }

    /// How many elements the array `at` has.
    fn len(&self, at: u64) -> Result<usize, String> {
        match self {
            Raw::Files(img) => Ok(img.array(Ptr(at)).map_err(text)?.len()),
            Raw::Rows(_, values) => {
                let its = values.get(row(at)?).map_err(text)?;
                let is_array = its.kind == value_kind::ARRAY;
                is_array.then(|| its.len()).ok_or_else(|| SHAPE.into())
            }
        }
    }

    /// Element `i` of the array `at`; `is_name`: one that has to be a name.
    fn element(&self, at: u64, i: usize, is_name: bool) -> Result<Half, String> {
        self.part(at, i, is_name, value_kind::ARRAY)
    }

    /// Part `i` of the object there, which is of the kind `of` ([`value_kind`]): an array, or a pair.
    fn part(&self, at: u64, i: usize, is_name: bool, of: u8) -> Result<Half, String> {
        match self {
            // (whoever reads the name says whether it's one)
            Raw::Files(img) => {
                let field = match of {
                    value_kind::ARRAY => img.obj(Ptr(at)).and_then(|o| o.array_get(i)),
                    _ => {
                        let pair = img.ctor(Ptr(at), "a pair").map_err(text)?;
                        is_pair(pair.tag(), pair.num_objs())?;
                        pair.field(i)
                    }
                };
                Ok(half(field.map_err(text)?))
            }
            Raw::Rows(_, values) => {
                let its = values.get(row(at)?).map_err(text)?;
                if its.kind != of {
                    return Err(SHAPE.into());
                }
                if of == value_kind::CTOR {
                    is_pair(its.tag, its.len())?;
                }
                match its.field(i).map_err(text)? {
                    Ref::Scalar(n) => Ok(Half::Is(n)),
                    Ref::Name(row) if is_name => Ok(Half::At(row.into())),
                    Ref::Value(row) if !is_name => Ok(Half::At(row.into())),
                    _ => Err(SHAPE.into()),
                }
            }
        }
    }

    /// Entry `i` of the list `at`, a pair: its name, and the other half.
    fn entry(&self, at: u64, i: usize) -> Result<(Half, Half), String> {
        let Half::At(pair) = self.element(at, i, false)? else {
            return Err(SHAPE.into());
        };
        let half = |i, is_name| self.part(pair, i, is_name, value_kind::CTOR);
        Ok((half(0, true)?, half(1, false)?))
    }

    /// The hash that the name there has beside it, by which Lean looks for it.
    fn hash(&self, at: Half) -> Result<u64, String> {
        match (at, self) {
            (Half::Is(_), _) => Ok(ANONYMOUS_HASH),
            (Half::At(at), Raw::Files(img)) => {
                let o = img.ctor(Ptr(at), "a Name").map_err(text)?;
                o.scalar_u64(0).map_err(text)
            }
            (Half::At(at), Raw::Rows(names, _)) => Ok(names.name(row(at)?).map_err(text)?.hash()),
        }
    }

    /// The name there, whose hash is what it says.
    fn name(&self, at: Half) -> Result<Name, String> {
        let name = match (at, self) {
            (Half::Is(0), _) => Name::default(),
            (Half::Is(_), _) => return Err(SHAPE.into()),
            (Half::At(at), Raw::Files(img)) => img.name(Ptr(at)).map_err(text)?,
            (Half::At(at), Raw::Rows(names, _)) => names.kept_name(row(at)?).map_err(text)?,
        };
        match self.hash(at)? == name.lean_hash() {
            true => Ok(name),
            false => Err(format!("the name {name} has another one's hash")),
        }
    }

    /// The names in the array `at`.
    fn names(&self, at: u64) -> Result<Vec<Name>, String> {
        let name = |i| self.name(self.element(at, i, true)?);
        (0..self.len(at)?).map(name).collect()
    }

    /// The list of the extension `ext` among a part's `entries`; `None` where it has none.
    fn list(&self, entries: &[(u64, Half)], ext: NameLit) -> Result<Option<u64>, String> {
        let mut found = None;
        for &(name, list) in entries {
            let is_it = match self {
                Raw::Files(img) => img.name_is(Ptr(name), ext).map_err(text)?,
                Raw::Rows(names, _) => names.is_name(row(name)?, &ext.into()).map_err(text)?,
            };
            if !is_it {
                continue;
            }
            self.name(Half::At(name))?;
            let Half::At(list) = list else {
                return Err(SHAPE.into());
            };
            if found.replace(list).is_some() {
                return Err(format!(
                    "it has two lists of the extension {}",
                    Name::from(ext)
                ));
            }
        }
        Ok(found)
    }

    /// Unless a part that has the module's code and these `entries` has neither list: where an import takes the module's code alone, it goes by what this part says.
    fn is_code(&self, entries: &[(u64, Half)]) -> Result<(), String> {
        let lists = [EXPORTED_AXIOMS, DECLARED_KINDS].map(|ext| self.list(entries, ext));
        match lists {
            [Ok(None), Ok(None)] => Ok(()),
            [Err(e), _] | [_, Err(e)] => Err(e),
            _ => Err(IN_CODE.into()),
        }
    }

    /// The extensions of the part `p` of a pack, each with its list.
    fn entries(&self, p: &PartInfo) -> Result<Vec<(u64, Half)>, String> {
        if p.entries == NONE {
            return Ok(Vec::new());
        }
        let at = p.entries.into();
        let entry = |i| match self.entry(at, i)? {
            (Half::At(name), list) => Ok((name, list)),
            _ => Err(SHAPE.into()),
        };
        (0..self.len(at)?).map(entry).collect()
    }
}

/// The extensions of a part in files, each with its list.
fn entries_in(data: &ModuleData) -> Vec<(u64, Half)> {
    let all = data.entries.iter();
    all.map(|(n, list)| (n.0, half(*list))).collect()
}

/// Whether a module's code says nothing of constants, and has none.
pub(super) fn none_in(code: &Code) -> Result<(), String> {
    match code {
        Code::Files(files) => {
            slean_olean::agree::no_constants(files).map_err(text)?;
            files.parts().iter().try_for_each(|p| {
                let data = ModuleData::read(files, p.root()).map_err(text)?;
                Raw::Files(files).is_code(&entries_in(&data))
            })
        }
        Code::Pack(pack) => {
            let raw = Raw::rows(pack.pack())?;
            let mut parts = pack.parts(0);
            parts.try_for_each(|p| raw.is_code(&raw.entries(p)?))
        }
    }
}

fn not_there(name: &Name) -> String {
    format!("it says something of {name}, which it doesn't declare")
}

/// The order of two names, each with its hash, in a list of Lean's (`Name.quickCmp`).
fn in_order(a: (u64, &Name), b: (u64, &Name)) -> Ordering {
    let by_hash = a.0.cmp(&b.0);
    by_hash.then_with(|| slean_rt::containers::name::quick_cmp(&object(a.1), &object(b.1)))
}

/// What the lists are held against.
pub(super) struct Of<'a> {
    pub(super) from: &'a Files,
    pub(super) store: &'a Frozen,
    /// Per module that's checked all of its constants, in their order in the file.
    pub(super) infos: &'a [Vec<ConstantInfo>],
    pub(super) proof_refs: &'a [FxHashMap<u32, Vec<NameId>>],
    pub(super) index: &'a Index,
    pub(super) reach: &'a Reach,
    pub(super) sees: &'a Sees<'a>,
}

struct Lists<'a> {
    of: &'a Of<'a>,
    raw: Vec<Raw<'a>>,
    /// Each module's list of what its constants rest on, as an import of all of it has it.
    axioms: Vec<OnceLock<Result<Option<u64>, String>>>,
}

/// Constants of modules that aren't the only ones to declare them, by the module.
pub(super) type Copies = FxHashSet<(NameId, u32)>;

/// Modules' lists follow from their constants and from what their imports say, if these constants are right.
pub(super) struct Right {
    /// Theorems that several modules have, each with the one by whose proof a list goes; and all of those that a module which is checked has.
    pub(super) by_own_proof: Copies,
    /// Those of them that Lean's replay passes over: its yes says nothing of these.
    pub(super) passed_over: PassedOver,
}

/// Each of some constants with its module's name, and what's to be said of the module where nobody finds that constant right.
pub(super) type PassedOver = FxHashMap<(NameId, u32), (Name, String)>;

impl Right {
    /// The modules that have one of the proofs that Lean's replay passes over, those that a check found right taken out: each once, and what's to be said of it.
    pub(super) fn left(self) -> Vec<(Name, String)> {
        // order: the modules', and what's said of each, which begins alike for one module, and then has the constant's name
        let left = self.passed_over.into_iter();
        let mut left: Vec<_> = left.map(|((_, m), (name, why))| (m, why, name)).collect();
        left.sort_unstable();
        left.dedup_by_key(|(m, ..)| *m);
        left.into_iter().map(|(_, why, name)| (name, why)).collect()
    }
}

/// Holds the lists of each module that's `checked` against its constants.
pub(super) fn check(of: &Of<'_>, checked: &[bool], fresh: bool) -> Result<Right, No> {
    let n = checked.len();
    let raw = |m: usize| match of.from.held[m] {
        Held::Olean(k) => Ok(Raw::Files(&of.from.closure[k].image)),
        Held::Pack(p, _) => Raw::rows(of.from.packs[p].pack()),
    };
    let lists = Lists {
        of,
        raw: (0..n).map(raw).collect::<Result<_, String>>()?,
        axioms: (0..n).map(|_| OnceLock::new()).collect(),
    };
    let altered = |m: usize, e: String| No::Altered(lists.of_file(m, &e));
    let one = |local: &mut Local<'_>, m: usize| match checked[m] {
        true => lists.agree(local, m).map_err(|e| altered(m, e)),
        false => Ok(FxHashSet::default()),
    };
    let said = slean_base::desks::each_with(n, || of.store.local(), one);
    let mut by_own_proof = Copies::default();
    for its in said {
        // (without `--fresh` nobody checks an import)
        by_own_proof.extend(its?.into_iter().filter(|c| checked[c.1 as usize]));
    }
    // The replay passes over a theorem that an import has, and with `--fresh` over each copy but the last one (of which it checks the same proof, if that's this one's).
    let proof = |(m, i): (u32, u32)| of.infos[m as usize][i as usize].value();
    let is_passed_over = |&&(n, m): &&(NameId, u32)| match fresh {
        true => {
            let own = lists.declared(n).find(|c| c.0 == m).and_then(proof);
            // (one that was left out may be any)
            own.is_none_or(|own| own == ExprId::NONE)
                || own != lists.declared(n).last().and_then(proof)
        }
        false => lists
            .declared(n)
            .any(|(d, _)| d != m && of.reach.sees(m, d)),
    };
    let passed_over = by_own_proof.iter().filter(is_passed_over);
    let passed_over = passed_over.map(|&(n, m)| {
        let name = of.store.name_to_string(n);
        let why = format!("it has a proof of {name} of its own, which another module has, too, and that proof can't be checked");
        let of = of.from.name(m as usize).clone();
        ((n, m), (of, lists.of_file(m as usize, &why)))
    });
    let passed_over = passed_over.collect();
    Ok(Right {
        by_own_proof,
        passed_over,
    })
}

/// What a part of a module says: of which constants, by their numbers, that they rest on what.
type Said = Vec<(u32, Half)>;

impl Lists<'_> {
    /// `what` is so of module `m`.
    fn of_file(&self, m: usize, what: &str) -> String {
        format!("{}: {what}", self.of.from.path(m).display())
    }

    /// The modules that declare `n`, each with the place there, in the closure's order.
    fn declared(&self, n: NameId) -> impl Iterator<Item = (u32, u32)> {
        let index = self.of.index;
        let again = index.again.get(&n).into_iter().flatten();
        index.first.get(&n).into_iter().chain(again).copied()
    }

    /// The entries of each part of module `m`; a part with code that's in its pack has none of these lists.
    fn parts(&self, m: usize) -> Result<Vec<Vec<(u64, Half)>>, String> {
        let raw = &self.raw[m];
        match (self.of.from.held[m], raw) {
            (Held::Pack(p, of), _) => {
                let parts = self.of.from.packs[p].parts(of);
                let (data, code): (Vec<_>, Vec<_>) = parts.partition(|p| p.level < 3);
                code.iter()
                    .try_for_each(|p| raw.is_code(&raw.entries(p)?))?;
                data.iter().map(|p| raw.entries(p)).collect()
            }
            (Held::Olean(_), Raw::Files(img)) => {
                let read = |p: &slean_olean::image::Part| ModuleData::read(img, p.root());
                let parts = img.parts().iter().map(read);
                let entries = parts.map(|data| data.map(|data| entries_in(&data)));
                entries.collect::<Result<_, _>>().map_err(text)
            }
            _ => unreachable!("a module's parts lie where it does"),
        }
    }

    fn axioms(&self, m: usize) -> Result<Option<u64>, String> {
        let list = || {
            let raw = &self.raw[m];
            let its = match self.of.from.held[m] {
                Held::Olean(k) => entries_in(&self.of.from.closure[k].data),
                Held::Pack(p, of) => match self.of.from.packs[p].last_part(of) {
                    Some(part) => raw.entries(part)?,
                    None => Vec::new(),
                },
            };
            raw.list(&its, EXPORTED_AXIOMS)
        };
        self.axioms[m].get_or_init(list).clone()
    }

    /// What module `m` says that its constant `n` rests on, if it does (`ExportedAxiomsState.find?`).
    fn said_by(&self, m: usize, n: &Name) -> Result<Option<Half>, String> {
        let (raw, hash) = (&self.raw[m], n.lean_hash());
        let Some(list) = self.axioms(m)? else {
            return Ok(None);
        };
        let at = slean_lean::compiler_ir::bin_search_at(raw.len(list)?, |i| {
            let name = raw.entry(list, i)?.0;
            match raw.hash(name)?.cmp(&hash) {
                Ordering::Equal => Ok(in_order((hash, &raw.name(name)?), (hash, n))),
                order => Ok::<_, String>(order),
            }
        })?;
        at.map(|i| Ok(raw.entry(list, i)?.1)).transpose()
    }

    /// Holds the lists of module `m` against its constants: by which modules' proofs of theorems that several have they go.
    fn agree(&self, local: &mut Local<'_>, m: usize) -> Result<Copies, String> {
        let (raw, infos) = (&self.raw[m], &self.of.infos[m]);
        let mut walk = RestsOn::new(Walk::new(self, m, local));
        let parts = self.parts(m)?;
        let mut said: Vec<(Option<u64>, Said)> = Vec::new();
        for entries in &parts {
            let list = raw.list(entries, EXPORTED_AXIOMS)?;
            // (nearly always the parts have one list)
            if !said.iter().any(|(before, _)| *before == list) {
                let its = walk.asks.entries_of(list)?;
                if let Some((n, _)) = its.iter().find(|(n, _)| walk.asks.place(*n).is_none()) {
                    return Err(not_there(&walk.asks.name(*n)));
                }
                said.push((list, its));
            }
            for (n, half) in walk.asks.entries_of(raw.list(entries, DECLARED_KINDS)?)? {
                let name = walk.asks.name(n);
                let Some(i) = walk.asks.place(n) else {
                    // (Lean notes that a theorem is one before it elaborates its statement, and the note stays where that fails. No importer comes by it, unless the module's code has the name.)
                    if self.has_code_of(m, &name)? {
                        return Err(not_there(&name));
                    }
                    continue;
                };
                let c = &infos[i as usize];
                if !matches!(half, Half::Is(k) if k == c.kind_number()) {
                    let is = c.kind_str();
                    return Err(format!(
                        "it says that {name} was declared as another kind of constant than it is, `{is}`"
                    ));
                }
            }
        }
        // (that a constant is an axiom of its own, though it's none, only adds to what's said: slean tells so of one that nobody checked, spec 014 FR103)
        for &(n, axioms) in said.iter().flat_map(|(_, said)| said) {
            if walk.asks.axioms_at(m, axioms)?.contains(&n) {
                walk.asks.by_itself.insert(n);
            }
        }
        // In the order of the file, as Lean asks: of a type and its constructor, which name one another, the first one that's asked gets all, and the other one less.
        let listed = said.iter().flat_map(|(_, said)| said).map(|e| e.0);
        let listed: FxHashSet<u32> = listed.collect();
        for c in infos {
            let n = walk.asks.number(c.name());
            if listed.contains(&n) {
                walk.collect(n);
            }
        }
        // Whoever has all of a `module` goes on from what its list says nothing of, and has no more than the module has. So whatever that names has to be there for the module.
        let is_module = self.of.from.is_module(m);
        for c in infos.iter().filter(|_| is_module) {
            let n = walk.asks.number(c.name());
            walk.collect(n);
        }
        // (behind this the walk has all that's asked for)
        if let Some(why) = walk.asks.failed.take() {
            return Err(why);
        }
        // Whoever imports the module may go by any theorem of it, whatever its list says: where another module has that one, too, is imported first, and says nothing of it. So each has to be
        // right, though Lean's replay passes over one that an import has.
        let is_a_copy = |c: &&ConstantInfo| {
            matches!(c, ConstantInfo::Thm(_)) && self.of.index.again.contains_key(&c.name())
        };
        let copies = infos.iter().filter(is_a_copy);
        let copies = copies.map(|c| (c.name(), m as u32));
        walk.asks.by_own_proof.extend(copies);
        // And whoever has its first part alone can have less than the module has, and Lean's walk passes over what isn't there. So its list has to say what each constant rests on that it shows.
        if is_module && SAYS_WHAT_IT_SHOWS {
            let of = |(_, its): &(_, Said)| its.iter().map(|e| e.0).collect::<FxHashSet<u32>>();
            let there: Vec<FxHashSet<u32>> = said.iter().map(of).collect();
            let its = self.of.index.names[m].iter();
            for c in its.filter(|c| c.shown != Shown::No) {
                let n = walk.asks.number(c.name);
                if !there.iter().all(|its| its.contains(&n)) {
                    let name = walk.asks.name(n);
                    return Err(format!(
                        "it shows {name}, and doesn't say what that rests on"
                    ));
                }
            }
        }
        let mut wrong = None;
        for (_, said) in &said {
            for &(n, axioms) in said {
                let mut says = walk.asks.axioms_at(m, axioms)?;
                says.sort_unstable();
                says.dedup();
                let is = walk.collect(n);
                if walk.names(is) != says && wrong.is_none() {
                    let of = |all: &[u32]| {
                        let all = all.iter().map(|n| walk.asks.name(*n).to_string());
                        let mut all: Vec<String> = all.collect();
                        all.sort();
                        format!("[{}]", all.join(", "))
                    };
                    let (n, says, is) = (walk.asks.name(n), of(&says), of(walk.names(is)));
                    wrong = Some(format!(
                        "it says that {n} rests on the axioms {says}, and by its constants and what its imports say it rests on {is}"
                    ));
                }
            }
        }
        // What a list says of a constant that names one which isn't there isn't so once somebody has one of that name.
        if let Some((c, n)) = walk.asks.names_a_missing_one() {
            let [c, n] = [c, n].map(|n| walk.asks.name(n));
            let what = "what it says of its constants goes by";
            wrong.get_or_insert_with(|| {
                format!("{what} {c}, which rests on {n}, and it doesn't see that")
            });
        }
        // Each constant that the walk went to can be right by itself, and what it says of them wrong: where one module's copy of a theorem rests on another one's, and that on the first.
        if let Some(n) = walk.asks.without_order() {
            let n = walk.asks.name(n);
            let what = "what it says of its constants goes by some that rest on one another";
            wrong.get_or_insert_with(|| format!("{what}, and {n} rests on these"));
        }
        wrong.map_or(Ok(walk.asks.by_own_proof), Err)
    }

    /// Whether module `m` says that it has code called `n` (`extraConstNames`, in any of its parts). Then an importer finds the module by that name (`Environment.getModuleIdxFor?`), though the
    /// constant may be another module's.
    fn has_code_of(&self, m: usize, n: &Name) -> Result<bool, String> {
        let is_it = |raw: &Raw<'_>, at: &Half| Ok::<_, String>(raw.name(*at)? == *n);
        let has = |raw: &Raw<'_>, names: Vec<Half>| {
            let mut names = names.iter();
            names.try_fold(false, |has, at| Ok::<_, String>(has || is_it(raw, at)?))
        };
        let in_files = |files: &Image| {
            let mut parts = files.parts().iter();
            parts.try_fold(false, |found, p| {
                let data = ModuleData::read(files, p.root()).map_err(text)?;
                let names = data.extra_const_names.iter().map(|n| half(*n)).collect();
                Ok::<_, String>(found || has(&Raw::Files(files), names)?)
            })
        };
        let in_pack = |package: &Package, row: u32| {
            let raw = Raw::rows(package.pack())?;
            let lists = package.pack().lists().map_err(text)?;
            let mut parts = package.parts(row);
            parts.try_fold(false, |found, p| {
                let names = lists.get(p.extra).map_err(text)?;
                let names = names.map(|n| Half::At(n.into())).collect();
                Ok::<_, String>(found || has(&raw, names)?)
            })
        };
        let (has_it, beside) = match self.of.from.held[m] {
            Held::Pack(p, row) => {
                let package = &self.of.from.packs[p];
                let own = package.is_a_modules_own().then_some(&package.path);
                (in_pack(package, row)?, own)
            }
            Held::Olean(k) => {
                let module = &self.of.from.closure[k];
                (in_files(&module.image)?, Some(&module.path))
            }
        };
        if has_it {
            return Ok(true);
        }
        let code = beside.map(|path| Code::beside(path)).transpose()?;
        match code.flatten() {
            None => Ok(false),
            Some(Code::Files(code)) => in_files(&code),
            Some(Code::Pack(code)) => in_pack(&code, 0),
        }
    }

    /// The modules of which the environment has something that module `m` was written from, by their places, in the order in which `importModulesCore` comes to the end of each. (Two theorems of
    /// one name are rare, and here they rest on different axioms: nobody asks for this twice.)
    fn order_of(&self, m: usize) -> Vec<usize> {
        let from = self.of.from;
        let is_module = from.is_module(m);
        let level = match is_module {
            true => OLeanLevel::Exported,
            false => OLeanLevel::Private,
        };
        let asks = Asks {
            level,
            signatures: false,
        };
        let mut met: FxHashMap<u32, Takes> = FxHashMap::default();
        let mut order = Vec::new();
        // Each one whose imports are gone through: what's left of them, what's taken of itself, and its place where it's new.
        let mut open = vec![(from.imports[m].iter(), Takes::at_first(is_module), None)];
        while let Some((imports, above, new)) = open.last_mut() {
            let Some(&(d, how)) = imports.next() else {
                order.extend(*new);
                open.pop();
                continue;
            };
            let Some(takes) = above.below(how, asks) else {
                continue;
            };
            let before = met.get(&d).copied();
            let now = before.map_or(takes, |before| before.and(takes));
            if before != Some(now) {
                met.insert(d, now);
                let its = from.imports[d as usize].iter();
                open.push((its, takes, before.is_none().then_some(d as usize)));
            }
        }
        order
    }
}

/// A constant that the walk went to, and where Lean goes from there.
struct Place<'a> {
    module: usize,
    is: Cow<'a, ConstantInfo>,
    /// What its proof names, where that was left out.
    named: Option<&'a Vec<NameId>>,
}

/// What the walk notes of such a one, but for what's unsafe or partial: that may name itself, and nothing else can rest on it.
struct Went {
    /// Of whose declaration it's a part: a constructor of its type's, a type of the first one's of the block.
    of: Option<u32>,
    to: Vec<u32>,
}

/// `CollectAxioms.collect` in the environment that module `m` was written from.
struct Walk<'l, 'a, 's, 'b> {
    lists: &'l Lists<'a>,
    m: usize,
    local: &'b mut Local<'s>,
    numbers: FxHashMap<NameId, u32>,
    /// Each number's name.
    all: Vec<NameId>,
    /// The module's own constants, by their places.
    own: FxHashMap<NameId, u32>,
    by_own_proof: Copies,
    /// By the constants' numbers.
    went: FxHashMap<u32, Went>,
    /// Those that the module says are axioms of their own.
    by_itself: FxHashSet<u32>,
    /// The axioms at a place of a module.
    arrays: FxHashMap<(usize, u64), Vec<u32>>,
    /// The order of the module's imports, once somebody asks ([`Lists::order_of`]).
    order: OnceLock<Vec<usize>>,
    /// The constants that the walk came by and that aren't there.
    missing: FxHashSet<u32>,
    /// The first thing that couldn't be read.
    failed: Option<String>,
}

impl<'l, 'a, 's, 'b> Walk<'l, 'a, 's, 'b> {
    fn new(lists: &'l Lists<'a>, m: usize, local: &'b mut Local<'s>) -> Self {
        let own = lists.of.infos[m].iter().map(ConstantInfo::name);
        Walk {
            lists,
            m,
            local,
            numbers: FxHashMap::default(),
            all: Vec::new(),
            own: own.zip(0..).collect(),
            by_own_proof: Copies::default(),
            went: FxHashMap::default(),
            by_itself: FxHashSet::default(),
            arrays: FxHashMap::default(),
            order: OnceLock::new(),
            missing: FxHashSet::default(),
            failed: None,
        }
    }

    fn number(&mut self, n: NameId) -> u32 {
        let all = &mut self.all;
        *self.numbers.entry(n).or_insert_with(|| {
            all.push(n);
            u32::try_from(all.len() - 1).expect("a store numbers its names with 32 bits")
        })
    }

    fn kept(&mut self, n: &Name) -> u32 {
        let n = self.local.mk_kept_name(n);
        self.number(n)
    }

    /// The place of the module's own constant with the number `n`, if it has one.
    fn place(&self, n: u32) -> Option<u32> {
        self.own.get(&self.all[n as usize]).copied()
    }

    fn name(&self, n: u32) -> Name {
        self.local.kept_name(self.all[n as usize])
    }

    /// The entries of the module's list there, each where a search finds it.
    fn entries_of(&mut self, list: Option<u64>) -> Result<Said, String> {
        let raw = &self.lists.raw[self.m];
        let Some(list) = list else {
            return Ok(Vec::new());
        };
        let mut last: Option<(u64, Name)> = None;
        let mut entry = |i| {
            let (at, half) = raw.entry(list, i)?;
            let next = (raw.hash(at)?, raw.name(at)?);
            let is_before =
                |last: &(u64, Name)| in_order((last.0, &last.1), (next.0, &next.1)).is_lt();
            if !last.as_ref().is_none_or(is_before) {
                return Err(format!(
                    "what it says of {} is there twice, or not where a search finds it",
                    next.1
                ));
            }
            let n = self.kept(&next.1);
            last = Some(next);
            Ok((n, half))
        };
        (0..raw.len(list)?).map(&mut entry).collect()
    }

    /// The names in the array `at` of module `m`, by their numbers.
    fn axioms_at(&mut self, m: usize, at: Half) -> Result<Vec<u32>, String> {
        let Half::At(place) = at else {
            return Err(SHAPE.into());
        };
        if let Some(its) = self.arrays.get(&(m, place)) {
            return Ok(its.clone());
        }
        let its = self.lists.raw[m].names(place)?;
        let its: Vec<u32> = its.iter().map(|n| self.kept(n)).collect();
        self.arrays.insert((m, place), its.clone());
        Ok(its)
    }

    /// The others' constants of the name `n` that the module has, by their modules and their places there, in the closure's order; and whether it has each as it is.
    fn imported(&self, n: NameId) -> Vec<((usize, usize), bool)> {
        let (of, m) = (self.lists.of, self.m);
        let its = self
            .lists
            .declared(n)
            .map(|(d, i)| (d as usize, i as usize));
        let has = |(d, i): (usize, usize)| of.sees.has(m, d, &of.index.names[d][i]);
        let its = its.filter(|c| c.0 != m);
        its.filter_map(|c| has(c).map(|as_it_is| (c, as_it_is)))
            .collect()
    }

    /// The places in `its`, constants of other modules, in the order of the module's imports.
    fn by_order<T>(&self, its: &[((usize, usize), T)]) -> Vec<usize> {
        let order = self.order.get_or_init(|| self.lists.order_of(self.m));
        let place = |of: &usize| its.iter().position(|((d, _), _)| d == of);
        order.iter().filter_map(place).collect()
    }

    /// The axioms that the module of the imported constant `n` says it rests on: of several that have it the first one that's imported (`Environment.getModuleIdxFor?`).
    fn said_of(&mut self, n: NameId) -> Result<Option<Vec<u32>>, String> {
        let all = self.imported(n);
        if all.is_empty() {
            return Ok(None);
        }
        let name = self.local.kept_name(n);
        let mut says = Vec::with_capacity(all.len());
        for ((d, _), _) in &all {
            let its = self.lists.said_by(*d, &name);
            let its = its.and_then(|its| its.map(|at| self.axioms_at(*d, at)).transpose());
            let mut its = its.map_err(|e| self.lists.of_file(*d, &e))?;
            its.iter_mut().for_each(|its| its.sort_unstable());
            says.push(its);
        }
        // (nearly always they say the same, and then it doesn't matter)
        if says.iter().all(|its| *its == says[0]) {
            return Ok(says.swap_remove(0));
        }
        let first = self.by_order(&all).first().copied();
        Ok(first.and_then(|i| says.swap_remove(i)))
    }

    /// The module of whose constant `n` the environment has all, and the place there: of several that have it the last one that's imported, but none with an axiom where another
    /// one has a theorem.
    fn whose(&self, n: NameId) -> Option<(usize, usize)> {
        let all = self.imported(n);
        if all.len() < 2 {
            return all.first().map(|c| c.0);
        }
        let names = &self.lists.of.index.names;
        let is_theorem = |((d, i), as_it_is): &((usize, usize), bool)| {
            *as_it_is && names[*d][*i].proof.is_some()
        };
        let its: Vec<_> = self.by_order(&all).into_iter().map(|i| all[i]).collect();
        let theorems = its.iter().rev().find(|c| is_theorem(c));
        theorems.or(its.last()).map(|c| c.0)
    }

    /// The constant `n` that the environment has. `None`: there's none.
    fn goes_to(&mut self, n: NameId) -> Result<Option<Place<'a>>, String> {
        let of = self.lists.of;
        if let Some((module, i)) = self.whose(n) {
            let its = &of.index.names[module][i];
            let c = of.from.constant_for(self.local, its.at).and_then(|mut c| {
                if let (ConstantInfo::Thm(t), Some(at)) = (&mut c, its.proof) {
                    t.value = of.from.proof_for(self.local, at)?;
                }
                Ok(c)
            });
            let is = c.map_err(|e| self.lists.of_file(module, &e))?;
            return Ok(Some(Place {
                module,
                is: Cow::Owned(is),
                named: None,
            }));
        }
        let own = self.own.get(&n).map(|i| Place {
            module: self.m,
            is: Cow::Borrowed(&of.infos[self.m][*i as usize]),
            named: of.proof_refs[self.m].get(i),
        });
        Ok(own)
    }

    /// One of the constants that the walk went to, and one that it names and that isn't there.
    fn names_a_missing_one(&self) -> Option<(u32, u32)> {
        let named = self.went.iter().filter_map(|(c, went)| {
            let n = went.to.iter().find(|n| self.missing.contains(n));
            n.map(|n| (*c, *n))
        });
        named.min()
    }

    /// One of the constants that the walk went to, if there's no order of these in which each comes behind all that it rests on.
    fn without_order(&self) -> Option<u32> {
        // (a constructor's type may be another one than the block's first)
        let up = |n: u32| self.went.get(&n).and_then(|w| w.of).unwrap_or(n);
        let block = |n: u32| up(up(n));
        // How many of what each block names aren't there yet, and by which blocks each is named.
        let mut left: FxHashMap<u32, usize> = FxHashMap::default();
        let mut by: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
        for (&n, went) in &self.went {
            let own = block(n);
            let left = left.entry(own).or_default();
            let to = went.to.iter().filter(|to| self.went.contains_key(to));
            // (a block's constants are declared at once, but none names itself)
            for &to in to.filter(|&&to| to == n || block(to) != own) {
                *left += 1;
                by.entry(block(to)).or_default().push(own);
            }
        }
        // order: any will do
        let ready = left.iter().filter(|(_, left)| **left == 0);
        let mut ready: Vec<u32> = ready.map(|(n, _)| *n).collect();
        while let Some(n) = ready.pop() {
            left.remove(&n);
            for by in by.remove(&n).into_iter().flatten() {
                let left = left.get_mut(&by).expect("it waits for this one");
                *left -= 1;
                if *left == 0 {
                    ready.push(by);
                }
            }
        }
        left.into_keys().min()
    }

    fn or_fails<T: Default>(&mut self, said: Result<T, String>) -> T {
        said.unwrap_or_else(|why| {
            self.failed.get_or_insert(why);
            T::default()
        })
    }
}

/// The `match` of `CollectAxioms.collect`: whether `c` is an axiom, the constants of its type and of its value, and the constructors after those. `named`: what its proof names,
/// where that was left out. An error where nobody says what it names.
fn leads_to(
    t: &impl Terms,
    c: &ConstantInfo,
    named: Option<&Vec<NameId>>,
) -> Result<(bool, Vec<NameId>), String> {
    let mut to = Vec::new();
    if matches!(c, ConstantInfo::Quot(_)) {
        return Ok((false, to));
    }
    used_constants(t, c.cval().ty, &mut to);
    match (named, c.value()) {
        (Some(named), _) => to.extend(named),
        (None, Some(ExprId::NONE)) => {
            let what = "has a proof of which nobody says what it names";
            return Err(format!("{} {what}", t.name_to_string(c.name())));
        }
        (None, Some(value)) => used_constants(t, value, &mut to),
        (None, None) => {}
    }
    if let ConstantInfo::Induct(v) = c {
        to.extend(&v.ctors);
    }
    Ok((matches!(c, ConstantInfo::Axiom(_)), to))
}

impl Ask for Walk<'_, '_, '_, '_> {
    fn said(&mut self, c: u32) -> Option<Vec<u32>> {
        let said = self.said_of(self.all[c as usize]);
        self.or_fails(said)
    }

    fn leads_to(&mut self, c: u32) -> (bool, Vec<u32>) {
        let n = self.all[c as usize];
        let its = self.goes_to(n);
        let Some(its) = self.or_fails(its) else {
            // (Lean's walk passes over one that isn't there)
            self.missing.insert(c);
            return (false, Vec::new());
        };
        let there = leads_to(&*self.local, &its.is, its.named);
        let (is_an_axiom, to) = self.or_fails(there);
        let to: Vec<u32> = to.into_iter().map(|n| self.number(n)).collect();
        if self.lists.of.index.again.contains_key(&n) {
            self.by_own_proof.insert((n, its.module as u32));
        }
        if is_replayed(&its.is) {
            let of = match &*its.is {
                ConstantInfo::Ctor(v) => Some(v.induct),
                ConstantInfo::Induct(v) => v.all.first().copied(),
                _ => None,
            };
            let of = of.map(|n| self.number(n));
            let to = to.clone();
            self.went.insert(c, Went { of, to });
        }
        (is_an_axiom || self.by_itself.contains(&c), to)
    }
}
