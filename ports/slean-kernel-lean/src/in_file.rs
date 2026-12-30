//! The constants of a module that is about to be written, as its own file has them (spec 014 FR99, spec 017 DEC-15): the finished file, read as an importer
//! reads it. A name's, a level's or a term's own number isn't in such a file: whoever reads it works that out, so there's none that could be another.

use crate::codec;
use crate::environment::AxiomsSaid;
use crate::in_memory::{As, Somebodys};
use crate::unfit::Object;
use slean_base::hash::Digest;
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_base::names::{Name, NameLit};
use slean_kernel::said::{ExprIn, Heap, NameIn, Number, Said};
use slean_olean::equiv::{DECLARED_KINDS, EXPORTED_AXIOMS};
use slean_pack::adapter::{PartInfo, const_info};
use slean_pack::format::{ConstRow, Ref, value_kind};
use slean_pack::raw::{Consts, Error, Lists, Pack, Values};
use slean_pack::terms::TermTables;
use slean_term::decl::Parts;
use slean_term::form::{LevelView, NameView, View};
use slean_term::{ExprId, LevelId, NameId, NameNumber, NatValue};
use smallvec::SmallVec;

/// A module's file.
pub(crate) struct InFile<'a> {
    terms: TermTables<'a>,
    values: Values<'a>,
    lists: Lists<'a>,
    consts: Consts<'a>,
    pub(crate) parts: Vec<PartInfo>,
}

impl<'a> InFile<'a> {
    pub(crate) fn of(pack: &'a Pack) -> Result<InFile<'a>, slean_pack::adapter::Error> {
        Ok(InFile {
            terms: TermTables::of(pack)?,
            values: pack.values()?,
            lists: pack.lists()?,
            consts: pack.consts()?,
            parts: slean_pack::adapter::part_infos(pack)?,
        })
    }

    /// Its constants: those of its last official file with any, which has all of them, and those that the ones before it show otherwise. (Most are shown as they
    /// are: such a one says the same in each row, its parts being there once.)
    pub(crate) fn constants(&self) -> Result<(Vec<u32>, Vec<u32>), Error> {
        let data = self
            .parts
            .iter()
            .filter(|p| p.level < slean_pack::format::Level::Ir as u8);
        let mut levels: Vec<Vec<u32>> = data.map(|p| (p.consts.0..p.consts.1).collect()).collect();
        let whole = levels.pop().unwrap_or_default();
        // (all that a row says but for its official file)
        let says = |c: &u32| self.consts.get(*c).map(|c| ConstRow { level: 0, ..c });
        let itself: FxHashSet<ConstRow> = whole.iter().map(says).collect::<Result<_, _>>()?;
        let mut shown = Vec::new();
        for c in levels.concat() {
            if !itself.contains(&says(&c)?) {
                shown.push(c);
            }
        }
        Ok((whole, shown))
    }
}

impl InFile<'_> {
    /// Whether no official file has two constants of one name.
    pub(crate) fn has_each_once(&self) -> bool {
        self.parts.iter().all(|p| {
            let names: Option<Vec<Digest>> =
                (p.consts.0..p.consts.1).map(|c| self.name(c)).collect();
            names.is_some_and(|names| {
                let once: FxHashSet<Digest> = names.iter().copied().collect();
                once.len() == names.len()
            })
        })
    }

    /// The lists of the extension `ext` in each official file with data.
    fn lists(&self, ext: NameLit) -> Option<Vec<Vec<Ref>>> {
        let ext: Name = ext.into();
        let data = self
            .parts
            .iter()
            .filter(|p| p.level < slean_pack::format::Level::Ir as u8);
        let of = |p: &PartInfo| {
            let mut lists = Vec::new();
            for pair in self.values.get(p.entries).ok()?.fields() {
                let Ref::Value(pair) = pair.ok()? else {
                    return None;
                };
                let pair = self.values.get(pair).ok()?;
                if self.terms.is_name(pair.field(0).ok()?.name()?, &ext).ok()? {
                    lists.push(pair.field(1).ok()?);
                }
            }
            Some(lists)
        };
        data.map(of).collect()
    }

    /// Whether the list of axioms of each official file with data is there once and says what `axioms` does, or isn't there where that says nothing.
    pub(crate) fn says_axioms(&self, axioms: &AxiomsSaid) -> bool {
        let mut names = FxHashMap::default();
        let mut says = |lists: Vec<Ref>| {
            let said = lists
                .into_iter()
                .map(|list| self.made_of(list, 0, &mut names));
            said.collect::<Option<Vec<_>>>() == Some(Vec::from_iter(axioms.0))
        };
        self.lists(EXPORTED_AXIOMS)
            .is_some_and(|all| all.into_iter().all(&mut says))
    }

    /// Whether what each official file with data says that constants were declared as is so, of the module's own, `whole`, and of no other ([`crate::saved::are_so`]). (A name's hash isn't in
    /// such a file.)
    pub(crate) fn says_kinds(&self, whole: &[u32]) -> bool {
        self.are_kinds_so(whole).unwrap_or(false)
    }

    fn are_kinds_so(&self, whole: &[u32]) -> Option<bool> {
        let all = self.lists(DECLARED_KINDS)?;
        if all.iter().any(|lists| lists.len() > 1) {
            return Some(false);
        }
        let mut all = all.concat();
        // (two of them nearly always have the same one)
        all.dedup();
        if all.is_empty() {
            return Some(true);
        }
        let kind = |&c: &u32| {
            let c = self.consts.get(c).ok()?;
            let info = const_info(&c, &self.lists, &self.values).ok()?;
            Some((self.terms.kept_name(c.name).ok()?, info.kind_number()))
        };
        let kinds = whole
            .iter()
            .map(kind)
            .collect::<Option<FxHashMap<Name, u64>>>()?;
        let entry = |entry: Result<Ref, Error>| {
            let Ref::Value(entry) = entry.ok()? else {
                return None;
            };
            let entry = self.values.get(entry).ok()?;
            let is_pair = (entry.kind, entry.tag, entry.len()) == (value_kind::CTOR, 0, 2);
            let Ref::Scalar(kind) = entry.field(1).ok()? else {
                return None;
            };
            let name = self.terms.kept_name(entry.field(0).ok()?.name()?).ok()?;
            is_pair.then_some((name, Some(kind)))
        };
        for list in all {
            let Ref::Value(list) = list else { return None };
            let list = self.values.get(list).ok()?;
            let said = list.fields().map(entry).collect::<Option<Vec<_>>>()?;
            if list.kind != value_kind::ARRAY || !crate::saved::are_so(&said, &kinds) {
                return Some(false);
            }
        }
        Some(true)
    }

    /// What `r` is made of ([`crate::unfit::made_of`]); `None` for what no list of axioms has.
    fn made_of(&self, r: Ref, deep: u32, names: &mut FxHashMap<u32, Digest>) -> Option<Digest> {
        match r {
            Ref::Scalar(n) => Some(Object::Scalar(n).made_of()),
            Ref::Str(s) => Some(Object::Text(self.terms.str(s).ok()?).made_of()),
            Ref::Name(n) => self.name_made_of(n, names),
            Ref::Value(v) if deep < 8 => {
                let v = self.values.get(v).ok()?;
                let its = v.fields().map(|r| self.made_of(r.ok()?, deep + 1, names));
                let its = its.collect::<Option<Vec<_>>>()?;
                match v.kind {
                    value_kind::CTOR => Some(Object::Ctor(v.tag, v.scalars, &its).made_of()),
                    value_kind::ARRAY => Some(Object::Array(&its).made_of()),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// (Its parts one after the other, and not by recursion: a name has any number of them.)
    fn name_made_of(&self, mut n: u32, names: &mut FxHashMap<u32, Digest>) -> Option<Digest> {
        let mut rest = Vec::new();
        let mut above = loop {
            if let Some(known) = names.get(&n) {
                break *known;
            }
            let (prefix, last, tag) = match self.terms.name(n).ok()? {
                NameView::Anonymous => break Object::Scalar(0).made_of(),
                NameView::Str(p, s) => (p, Object::Text(self.terms.str(s.0).ok()?), 1),
                NameView::Num(p, NameNumber::Small(i)) if i < 1 << 63 => (p, Object::Scalar(i), 2),
                NameView::Num(..) => return None,
            };
            rest.push((n, last.made_of(), tag));
            n = prefix.0;
        };
        for (n, last, tag) in rest.into_iter().rev() {
            let hash = self.terms.name_hash(n).ok()?.to_le_bytes();
            above = Object::Ctor(tag, &hash, &[above, last]).made_of();
            names.insert(n, above);
        }
        Some(above)
    }
}

impl Somebodys for InFile<'_> {
    type At = u32;
    fn name(&self, c: u32) -> Option<Digest> {
        let name = self.consts.get(c).ok()?.name;
        self.terms
            .name_parts(name, slean_kernel::fingerprint::name_of)
            .ok()
    }
    fn is(&self, c: u32, said: &Said, how: As) -> bool {
        let info = self.consts.get(c).ok();
        let info = info.and_then(|row| const_info(&row, &self.lists, &self.values).ok());
        let info = info.and_then(|info| info.map(&mut Small).ok());
        info.is_some_and(|info| how.is(said, &Rows(&self.terms), info))
    }
}

/// A constant's names and terms as they are, and its counts, if they fit.
struct Small;

impl Parts<NameId, ExprId, u64> for Small {
    type Name = u32;
    type Expr = u32;
    type Count = u32;
    type Error = ();
    fn name(&mut self, n: NameId) -> Result<u32, ()> {
        Ok(n.0)
    }
    fn expr(&mut self, e: ExprId) -> Result<u32, ()> {
        Ok(e.0)
    }
    fn count(&mut self, c: u64, _: &'static str) -> Result<u32, ()> {
        u32::try_from(c).map_err(drop)
    }
}

/// A file's names, levels and terms, by their rows.
struct Rows<'t, 'a>(&'t TermTables<'a>);

impl<'t, 'a> Rows<'t, 'a> {
    fn number(&self, n: NatValue) -> Result<Number<'t>, Error> {
        Ok(match n {
            NatValue::Small(n) => Number::Small(n),
            NatValue::Big(n) => Number::from(&self.0.nat(n.0)?),
        })
    }
}

impl<'t, 'a: 't> Heap<'t> for Rows<'t, 'a> {
    type Name = u32;
    type Level = u32;
    type Expr = u32;

    fn name(&self, n: u32) -> Option<NameIn<'t, u32>> {
        let says = match self.0.name(n).ok()? {
            NameView::Anonymous => NameView::Anonymous,
            NameView::Str(p, s) => NameView::Str(p.0, self.0.str(s.0).ok()?.as_bytes()),
            NameView::Num(p, NameNumber::Small(i)) => NameView::Num(p.0, Number::Small(i)),
            NameView::Num(p, i) => {
                let limbs = self.0.name_number_limbs(i).ok()?;
                NameView::Num(p.0, Number::Big(limbs.into()))
            }
        };
        Some((says, self.0.name_hash(n).ok()?))
    }

    fn level(&self, l: u32) -> Option<LevelView<u32, u32>> {
        let part = |l: LevelId| l.0;
        Some(match self.0.level(l).ok()? {
            LevelView::Zero => LevelView::Zero,
            LevelView::Succ(a) => LevelView::Succ(part(a)),
            LevelView::Max(a, b) => LevelView::Max(part(a), part(b)),
            LevelView::IMax(a, b) => LevelView::IMax(part(a), part(b)),
            LevelView::Param(n) => LevelView::Param(n.0),
            LevelView::MVar(n) => LevelView::MVar(n.0),
        })
    }

    fn expr(&self, e: u32) -> Option<ExprIn<'t, u32, u32, SmallVec<[u32; 4]>, u32>> {
        Some(match self.0.expr(e).ok()? {
            View::App(f, a) => View::App(f.0, a.0),
            View::BVar(i) => View::BVar(i),
            View::Const(n, ls) => {
                let ls = self.0.levels(ls.0).ok()?;
                View::Const(n.0, ls.into_iter().map(|l| l.0).collect())
            }
            View::Lam(n, t, b, i) => View::Lam(n.0, t.0, b.0, i),
            View::Pi(n, t, b, i) => View::Pi(n.0, t.0, b.0, i),
            View::Let(n, t, v, b, i) => View::Let(n.0, t.0, v.0, b.0, i),
            View::Sort(l) => View::Sort(l.0),
            View::Nat(n) => View::Nat(self.number(n).ok()?),
            View::Str(s) => View::Str(self.0.str(s.0).ok()?.as_bytes()),
            View::MData(_, e) => View::MData((), e.0),
            // (what a store has for a field from 2^31 on isn't that number: such a one is in no text)
            View::Proj(s, i, e) => View::Proj(s.0, codec::small_field(i)?, e.0),
            View::MVar(n) => View::MVar(n.0),
            View::FVar(_) => return None,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::saved::{InFiles, constants};
    use slean_kernel::fingerprint::Fingerprints;
    use slean_olean::decode::Decoder;
    use slean_olean::image::Image;
    use slean_olean::term::TermsSink;
    use slean_term::Store;

    /// spec 014 FR98, FR99: a module's own file has the constants that the kernel read of its official files, each of them and no other, by its name; and a list of
    /// axioms is what the same objects make of it. And what it says that its constants were declared as is so of these, and not of others (FR112): a no would have the official files made of it.
    #[test]
    fn a_module_s_own_file_says_what_was_read_of_its_official_ones() {
        let lean = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
        for module in ["Init/Data/Option/Basic", "Init/Prelude", "Lean/Expr"] {
            let img = Image::open_module(&lean.join(format!("lib/lean/{module}.olean")))
                .expect("a module");
            let (whole, _) = constants(&img).expect("its constants");
            let store = Store::new();
            let mut terms = store.builder();
            let said: Vec<Option<Said>> = whole
                .iter()
                .map(|&p| {
                    let c = Decoder::new(&img, &mut TermsSink(&mut terms))
                        .constant(p)
                        .expect("a constant");
                    let c = c.map(&mut Fits).expect("its counts");
                    Fingerprints::default().keeping(&terms, &|_| None, &c).1
                })
                .collect();
            let name = slean_base::names::printed(&module.replace('/', ".")).collect();
            let bytes = slean_pack::adapter::module_pack(&name, &img, None, Vec::new())
                .expect("its own file");
            let pack = Pack::of_bytes(bytes).expect("a file");
            let file = InFile::of(&pack).expect("its rows");
            let (own, shown) = file.constants().expect("its constants");
            assert_eq!(own.len(), whole.len(), "{module}");
            assert!(own.len() > 100 && file.has_each_once(), "{module}");
            let kinds = file.lists(DECLARED_KINDS).expect("its lists").concat();
            assert!(!kinds.is_empty() && file.says_kinds(&own), "{module}");
            assert!(!file.says_kinds(&[]), "{module}");
            for (i, (&c, &p)) in own.iter().zip(&whole).enumerate() {
                assert_eq!(file.name(c), InFiles(&img).name(p), "{module}: {i}");
                let said = said[i].as_ref().expect("a text");
                assert!(file.is(c, said, As::Itself), "{module}: {i}");
                // (and no other one is it)
                let next = own[(i + 1) % own.len()];
                assert!(!file.is(next, said, As::Itself), "{module}: {i}");
            }
            let of_its_name = |c: u32| own.iter().position(|&o| file.name(o) == file.name(c));
            let is_for_programs = |c: u32| {
                let name = file.consts.get(c).expect("its row").name;
                let NameView::Str(_, last) = file.terms.name(name).expect("its name") else {
                    return false;
                };
                file.terms.str(last.0).expect("its text") == "_unsafe_rec"
            };
            for c in shown {
                let said = said[of_its_name(c).expect("one of them")]
                    .as_ref()
                    .expect("a text");
                // (The library of 4.33.1 was compiled by a Lean that calls the axiom which stands for a `partial` definition a safe one, as here for what `decreasing_by` leaves for programs. That
                // isn't what the kernel read, so the answer is a no, and whoever asks looks into the official files.)
                let is_no_other = !file.is(c, said, As::Shown) && !file.is(c, said, As::Itself);
                assert_eq!(is_no_other, is_for_programs(c), "{module}");
            }
        }
    }

    struct Fits;
    impl<N, E> Parts<N, E, u64> for Fits {
        type Name = N;
        type Expr = E;
        type Count = u32;
        type Error = std::num::TryFromIntError;
        fn name(&mut self, n: N) -> Result<N, Self::Error> {
            Ok(n)
        }
        fn expr(&mut self, e: E) -> Result<E, Self::Error> {
            Ok(e)
        }
        fn count(&mut self, c: u64, _: &'static str) -> Result<u32, Self::Error> {
            u32::try_from(c)
        }
    }
}
