//! The constants of a module that is about to be written, as its files' bytes have them (spec 014 FR99).
//!
//! The files are made of Lean's objects, which can say another thing a moment later: another thread writes over one, or the file's
//! own code does, which saving a module runs. So the bytes are held against what the kernel read ([`slean_kernel::said`]), and where that
//! isn't a yes, the constant's objects are made again of them, for nobody else: what these say is what an importer reads.

use crate::codec;
use crate::environment::AxiomsSaid;
use crate::in_memory::{As, Somebodys};
use crate::unfit::made_of;
use lean_obj::{LArray, LString, Nat, Obj, Value as _};
use lean_types::lean::declaration::ConstantInfo;
use lean_types::names::object;
use slean_base::hash::Digest;
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_base::names::{Name, NameLit};
use slean_kernel::said::{ExprIn, Heap, NameIn, Number, Said};
use slean_olean::agree::{Nodes, names_have_their_hashes};
use slean_olean::decode::constant_at;
use slean_olean::equiv::{DECLARED_KINDS, EXPORTED_AXIOMS};
use slean_olean::image::{Image, Ptr, check_child};
use slean_olean::image::{TAG_ARRAY, TAG_MAX_CTOR, TAG_MPZ, TAG_STRING};
use slean_olean::module::ModuleData;
use slean_olean::{Error, Result};
use slean_rt::containers::name::quick_cmp;
use slean_term::decl::Parts;
use slean_term::form::{LevelView, NameView, View};
use smallvec::SmallVec;

/// Where the constants of the module in `img` are: those of its last part, which has all of them, and those that the parts before it show
/// otherwise. (Most are shown as they are: the same object.)
pub(crate) fn constants(img: &Image) -> Result<(Vec<Ptr>, Vec<Ptr>)> {
    let mut parts = Vec::new();
    for part in img.parts() {
        let data = ModuleData::read(img, part.root())?;
        slean_olean::agree::listed(img, &data)?;
        parts.push(data.constants);
    }
    let whole = parts.pop().unwrap_or_default();
    let mut seen: FxHashSet<Ptr> = whole.iter().copied().collect();
    let shown = parts.into_iter().flatten().filter(|&c| seen.insert(c));
    let shown: Vec<Ptr> = shown.collect();
    Ok((whole, shown))
}

/// The constants of a module, where they are in its bytes.
pub(crate) struct InFiles<'a>(pub(crate) &'a Image);

impl Somebodys for InFiles<'_> {
    type At = Ptr;
    fn name(&self, c: Ptr) -> Option<Digest> {
        let name = constant_at(self.0, c).ok()?.name();
        let name = self.0.name_parts(name, slean_kernel::fingerprint::name_of);
        name.ok()
    }
    /// (And whether it says of itself what it is, in the numbers that Lean keeps beside its names, levels and terms: [`Nodes`].)
    fn is(&self, c: Ptr, said: &Said, how: As) -> bool {
        let c = constant_at(self.0, c).ok();
        let c = c.and_then(|c| c.map(&mut Places(self.0)).ok());
        c.is_some_and(|c| how.is(said, &InBytes(Nodes(self.0)), c))
    }
}

/// The names and terms of a constant where they are, and its counts, if they fit.
struct Places<'a>(&'a Image);

impl Parts<Ptr, Ptr, Ptr> for Places<'_> {
    type Name = Ptr;
    type Expr = Ptr;
    type Count = u32;
    type Error = ();
    fn name(&mut self, n: Ptr) -> std::result::Result<Ptr, ()> {
        Ok(n)
    }
    fn expr(&mut self, e: Ptr) -> std::result::Result<Ptr, ()> {
        Ok(e)
    }
    fn count(&mut self, c: Ptr, _: &'static str) -> std::result::Result<u32, ()> {
        let c = self.0.small_nat(c).map_err(drop)?;
        u32::try_from(c).map_err(drop)
    }
}

/// The objects in a module's bytes. One whose own number isn't what its parts make it says nothing.
struct InBytes<'a>(Nodes<'a>);

impl<'a> Heap<'a> for InBytes<'a> {
    type Name = Ptr;
    type Level = Ptr;
    type Expr = Ptr;

    fn name(&self, p: Ptr) -> Option<NameIn<'a, Ptr>> {
        let (says, hash) = self.0.name(p).ok()?;
        let says = match says {
            NameView::Anonymous => NameView::Anonymous,
            NameView::Str(p, s) => NameView::Str(p, s.as_bytes()),
            NameView::Num(p, i) => NameView::Num(p, Number::from(&i)),
        };
        Some((says, hash))
    }

    fn level(&self, p: Ptr) -> Option<LevelView<Ptr, Ptr>> {
        self.0.level(p).ok()
    }

    fn expr(&self, p: Ptr) -> Option<ExprIn<'a, Ptr, Ptr, SmallVec<[Ptr; 4]>, Ptr>> {
        Some(match self.0.expr(p).ok()? {
            View::App(f, a) => View::App(f, a),
            View::BVar(i) => View::BVar(i.to_u32()?),
            View::Const(n, ls) => View::Const(n, ls.into()),
            View::Lam(n, t, b, i) => View::Lam(n, t, b, i),
            View::Pi(n, t, b, i) => View::Pi(n, t, b, i),
            View::Let(n, t, v, b, i) => View::Let(n, t, v, b, i),
            View::Sort(l) => View::Sort(l),
            View::Nat(n) => View::Nat(Number::from(&n)),
            View::Str(s) => View::Str(s.as_bytes()),
            View::MData(_, e) => View::MData((), e),
            // (what a store has for a field from 2^31 on isn't that number: such a one is in no text)
            View::Proj(s, i, e) => View::Proj(s, codec::small_field(i.to_u32()?)?, e),
            View::MVar(n) => View::MVar(n),
            View::FVar(_) => return None,
        })
    }
}

/// The lists of the extension `ext` in the part `data` of a module.
fn lists(img: &Image, data: &ModuleData, ext: NameLit) -> Result<Vec<Ptr>> {
    let mut lists = Vec::new();
    for &(name, list) in &data.entries {
        if img.name_is(name, ext)? {
            lists.push(list);
        }
    }
    Ok(lists)
}

/// Whether the list of axioms of each of the `parts` of the module in `img` is there once and says what `axioms` does, or isn't there where that says
/// nothing.
pub(crate) fn says_axioms(img: &Image, parts: &[ModuleData], axioms: &AxiomsSaid) -> Result<bool> {
    let mut objects = Objects::new(img);
    for data in parts {
        let lists = lists(img, data, EXPORTED_AXIOMS)?.into_iter();
        let said = lists.map(|list| Ok(made_of(&objects.at(list)?)));
        if said.collect::<Result<Vec<_>>>()? != Vec::from_iter(axioms.0) {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Whether what each of the `parts` of the module in `img` says that constants were declared as is so, of the module's own, `whole`, and of no other, and said once of each, where a search
/// finds it: by the hash that the name has with it (spec 014 FR112).
pub(crate) fn says_kinds(img: &Image, parts: &[ModuleData], whole: &[Ptr]) -> Result<bool> {
    let mut all = Vec::new();
    for data in parts {
        let lists = lists(img, data, DECLARED_KINDS)?;
        if lists.len() > 1 {
            return Ok(false);
        }
        all.extend(lists);
    }
    // (two parts nearly always have the same one)
    all.dedup();
    if all.is_empty() {
        return Ok(true);
    }
    let mut kinds: FxHashMap<Name, u64> = FxHashMap::default();
    for &c in whole {
        let c = constant_at(img, c)?;
        kinds.insert(img.name(c.name())?, c.kind_number());
    }
    for list in all {
        let entries = img.array(list)?.map(|entry| {
            let entry = img.ctor(entry, "what a constant was declared as")?;
            // (a pair, and nothing else that has a name and a number: a term is another thing to whoever reads a pack)
            if (entry.tag(), entry.num_objs()) != (0, 2) {
                return Err(Error::Corrupt(
                    "what a constant was declared as is no pair".into(),
                ));
            }
            Ok((entry.field(0)?, entry.field(1)?.unbox()))
        });
        let entries = entries.collect::<Result<Vec<_>>>()?;
        names_have_their_hashes(img, entries.iter().map(|(name, _)| *name))?;
        let said = entries
            .into_iter()
            .map(|(name, kind)| Ok((img.name(name)?, kind)));
        if !are_so(&said.collect::<Result<Vec<_>>>()?, &kinds) {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Whether what a list says that constants were declared as, `said`, is so of the module's own, whose `kinds` these are, and of no other, and is said once of each, where a search by
/// halves finds it (spec 014 FR112).
pub(crate) fn are_so(said: &[(Name, Option<u64>)], kinds: &FxHashMap<Name, u64>) -> bool {
    let is_so =
        |(name, kind): &(Name, Option<u64>)| kind.is_some() && kinds.get(name).copied() == *kind;
    let names = said.iter().map(|(name, _)| object(name));
    said.iter().all(is_so) && names.is_sorted_by(|a, b| quick_cmp(a, b).is_lt())
}

/// The objects made of an image's bytes, each once.
pub(crate) struct Objects<'a> {
    img: &'a Image,
    made: FxHashMap<Ptr, Obj>,
}

impl<'a> Objects<'a> {
    pub(crate) fn new(img: &'a Image) -> Objects<'a> {
        Objects {
            img,
            made: FxHashMap::default(),
        }
    }

    /// The constant at `c`.
    pub(crate) fn constant(&mut self, c: Ptr) -> Result<ConstantInfo> {
        Ok(ConstantInfo::from_obj(self.at(c)?))
    }
    /// The object at `p`, made if it isn't yet.
    fn known(&self, p: Ptr) -> Option<Obj> {
        match p.unbox() {
            Some(n) => Some(Obj::boxed(n as usize)),
            None => self.made.get(&p).cloned(),
        }
    }

    /// The object at `p`, its parts made before it: without recursion, for a term can be nested deep.
    fn at(&mut self, p: Ptr) -> Result<Obj> {
        let mut todo = vec![p];
        while let Some(&at) = todo.last() {
            if self.known(at).is_some() {
                todo.pop();
                continue;
            }
            let o = self.img.obj(at)?;
            let below = match o.tag() {
                0..=TAG_MAX_CTOR | TAG_ARRAY => o.children(),
                _ => Vec::new(),
            };
            let mut parts = Vec::with_capacity(below.len());
            for &c in &below {
                check_child(at, c)?;
                match self.known(c) {
                    Some(part) => parts.push(part),
                    None => todo.push(c),
                }
            }
            if parts.len() < below.len() {
                continue;
            }
            let made = match o.tag() {
                tag @ 0..=TAG_MAX_CTOR => Obj::new_ctor_from(tag, parts, o.scalars()),
                TAG_ARRAY => LArray::from_vec(parts).into_obj(),
                TAG_STRING => LString::from_bytes(o.str_bytes()?).into_obj(),
                TAG_MPZ => {
                    let (below_zero, limbs) = o.mpz_limbs()?;
                    Nat::object_with(below_zero, &limbs).into_obj()
                }
                tag => {
                    let what = format!("a constant has the object with tag {tag} at {at:?}");
                    return Err(Error::Corrupt(what));
                }
            };
            self.made.insert(at, made);
            todo.pop();
        }
        Ok(self.known(p).expect("made above"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_obj::Shared;
    use slean_base::random::Random;
    use slean_kernel::fingerprint::{Fingerprint, Fingerprints};
    use slean_olean::decode::Decoder;
    use slean_olean::image::Part;
    use slean_olean::term::TermsSink;
    use slean_term::Store;

    /// What a store has of each of these constants, as a fingerprint and as a text, or why it has nothing of it.
    fn read(img: &Image, of: &[Ptr]) -> Vec<Result<(Fingerprint, Option<Said>)>> {
        let store = Store::new();
        let mut terms = store.builder();
        let one = |&p: &Ptr| {
            let c = Decoder::new(img, &mut TermsSink(&mut terms)).constant(p)?;
            struct Fits;
            impl<N, E> Parts<N, E, u64> for Fits {
                type Name = N;
                type Expr = E;
                type Count = u32;
                type Error = Error;
                fn name(&mut self, n: N) -> Result<N> {
                    Ok(n)
                }
                fn expr(&mut self, e: E) -> Result<E> {
                    Ok(e)
                }
                fn count(&mut self, c: u64, _: &'static str) -> Result<u32> {
                    u32::try_from(c).map_err(|_| Error::Corrupt("a count past 32 bits".into()))
                }
            }
            let c = c.map(&mut Fits)?;
            Ok(Fingerprints::default().keeping(&terms, &|_| None, &c))
        };
        of.iter().map(one).collect()
    }

    /// spec 014 FR98, FR99: a module's constants are what the kernel read of them, both in its bytes and as objects made of these, as seen by
    /// holding them against the texts alone (a second reading costs as much as a check). In a file with one bit changed, whatever is still
    /// found to be what was read has the fingerprints that it had, by a reading of its own. Or nobody reads it: what was read has nothing of a term's metadata, and a name in that whose
    /// hash isn't its own is refused (FR119).
    #[test]
    fn a_module_s_constants_are_what_was_read_of_them() {
        let lean = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
        let file = lean.join("lib/lean/Init/Data/Option/Basic.olean");
        let img = Image::open_module(&file).expect("a module");
        let (whole, shown) = constants(&img).expect("its constants");
        assert!(whole.len() > 100 && !shown.is_empty(), "{}", whole.len());
        let was = read(&img, &whole).into_iter().collect::<Result<Vec<_>>>();
        let was = was.expect("each one");
        let text = |i: usize| was[i].1.as_ref().expect("a text");
        let mut objects = Objects::new(&img);
        let made = whole.iter().map(|&p| objects.constant(p).map(Shared::new));
        let made: Vec<_> = made.collect::<Result<_>>().expect("objects");
        let of_its_name = |all: &InFiles<'_>, c| {
            let name = all.name(c).expect("a name");
            was.iter().position(|w| w.0.name == name)
        };
        for (i, &p) in whole.iter().enumerate() {
            let all = InFiles(&img);
            assert_eq!(of_its_name(&all, p), Some(i));
            assert_eq!(made[..].name(i), Some(was[i].0.name));
            assert!(
                all.is(p, text(i), As::Itself) && made[..].is(i, text(i), As::Itself),
                "{i}"
            );
            let next = (i + 1) % whole.len();
            assert!(!all.is(p, text(next), As::Itself) && !made[..].is(i, text(next), As::Itself));
        }
        // (what importers are shown is the constant itself or the axiom that stands for it)
        for &p in &shown {
            let i = of_its_name(&InFiles(&img), p).expect("one of them");
            let is = |how| InFiles(&img).is(p, text(i), how);
            assert!(is(As::Shown) || is(As::Itself), "{i}");
        }
        let parts: Vec<Vec<u8>> = img.parts().iter().map(|p| p.bytes().to_vec()).collect();
        let last = img.parts().last().expect("a part").object_range();
        let base = img.parts().last().expect("a part").base();
        let (mut still, mut not, mut refused) = (0, 0, 0);
        for case in 0..240 {
            let r = &mut Random::of_case(99, case);
            let at = last.start + r.below(last.end - last.start);
            let mut parts = parts.clone();
            let bytes = parts.last_mut().expect("a part");
            bytes[usize::try_from(at - base).expect("an offset")] ^= 1 << r.below(8u8);
            let part = |b| Part::from_vec("Basic.olean".into(), b).expect("a header");
            let img = Image::from_parts(parts.into_iter().map(part).collect()).expect("parts");
            let is = |i: &usize| InFiles(&img).is(whole[*i], text(*i), As::Itself);
            let (same, others): (Vec<_>, Vec<_>) = (0..whole.len()).partition(is);
            let places: Vec<Ptr> = same.iter().map(|&i| whole[i]).collect();
            for (&i, now) in same.iter().zip(read(&img, &places)) {
                match now {
                    Ok(now) => assert!(was[i].0 == now.0, "case {case}"),
                    Err(_) => refused += 1,
                }
            }
            still += same.len();
            not += others.len();
        }
        assert!(still > 20_000 && not > 60, "{still} still, {not} not");
        assert!(refused < still / 50, "{refused} refused");
    }
}
