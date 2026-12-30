//! spec 012 FR8: the parsers that `syntax` declarations describe, each made once for all files of a build.
//!
//! An import evaluates the description of each parser of its modules, a constant, and makes a parser of it. Nearly all of them are the same for every file.
//! One is kept here where these say all that it's made of (`proofs/ParsersOnce.lean`):
//! 1. its constant, by where it's kept: with the code of the constant's module, for the files that have the same of that ([`Place`]). Only a file comes there in which evaluating the
//!    constant gives what it gives in the others: the module's own code computes it, and functions of Lean's, each of which such a file has (`slean_ir::fixed::others_named`). And the
//!    native code that the process had then;
//! 2. the aliases that it names, each of them the very object that Lean registers itself;
//! 3. that the categories that it names are there. (Which parsers these have is asked where it parses.)
//!
//! It names no other parser's constant: such a one is made for each file.
//!
//! Nobody says how long one stays, or how many: it's there as long as its module's code is, and nobody counts who has it. It leads to strings of its module's file, which each file that
//! takes it imports itself. Once a program has freed a region, none is given or kept any more (spec 003 FR17).

use lean_obj::{Obj, Persistent, Shared, Value as _};
use lean_types::init::prelude::{Name, ParserDescr, ParserDescrView as V};
use lean_types::lean::data::options::Options;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use slean_base::mem::for_the_process;
use slean_base::sync::{Arc, OnceLock, RwLock};
use slean_base::{natives::initializers_generation, regions, step};
use slean_rt::alloc::{get_num_heartbeats, set_heartbeats};
use slean_rt::containers::{TreeMapExt as _, name::quick_cmp};
use slean_rt::panics;

type Aliases = TreeMap<Name, Obj>;

/// What `parserAliasesRef` held as the process had started and before any session began: the aliases that Lean registers itself.
static LEANS_ALIASES: OnceLock<Shared<Obj>> = OnceLock::new();

/// `aliases` are Lean's own. (Said once.)
pub fn leans_aliases_are(aliases: Obj) {
    let _ = LEANS_ALIASES.set(Shared::new(aliases));
}

/// Which place the parser of a constant has in an environment ([`place`]): slean-ir-capi's, which has the modules' code. It's above this crate.
static PLACE_OF: OnceLock<PlaceOf> = OnceLock::new();

type PlaceOf = fn(&LeanEnvironment, &Options, &Name) -> Option<Arc<Place>>;

/// `place_of` says from now on where parsers are kept. (Said once.)
pub fn are_kept_by(place_of: PlaceOf) {
    let _ = PLACE_OF.set(place_of);
}

/// Where the parser that the constant `c` describes is kept for `env`, and for the other files in which evaluating it gives the same. Nothing else has the place. `None` where nobody can say
/// that.
pub fn place(env: &LeanEnvironment, opts: &Options, c: &Name) -> Option<Arc<Place>> {
    PLACE_OF.get().and_then(|of| of(env, opts, c))
}

/// An import that comes to a parser's constant.
pub struct Import<'a> {
    pub name: &'a Name,
    /// Where the parser is kept for it, and for every file that has the same of the constant's module, if anywhere ([`place`]).
    pub place: &'a dyn Fn() -> Option<Arc<Place>>,
    /// What its `parserAliasesRef` holds.
    pub aliases: Obj,
    pub has_category: &'a dyn Fn(&Name) -> bool,
    /// Called where it's given a parser: what it makes goes by the constant all the same (spec 044 FR18).
    pub evaluates: &'a dyn Fn(&Name),
}

impl Import<'_> {
    /// Whether it has under each of these names what `own` has.
    fn has<'a>(&self, own: &Obj, mut names: impl Iterator<Item = &'a Name>) -> bool {
        let at = |map: &Obj, n: &Name| Aliases::cast_ref(map).get(quick_cmp, n).cloned();
        let is_own = |n: &Name| {
            let both = at(&self.aliases, n).zip(at(own, n));
            both.is_some_and(|(its, own)| its.ptr_eq(&own))
        };
        self.aliases.ptr_eq(own) || names.all(is_own)
    }
}

/// The parser that the constant which `import` comes to describes: one that was made before, or what `make` makes, which gives the description as well.
pub fn once<E>(
    import: &Import<'_>,
    make: impl Fn() -> Result<(Obj, ParserDescr), E>,
) -> Result<Obj, E> {
    let natives = initializers_generation();
    let own = LEANS_ALIASES.get();
    let own = own.filter(|_| lean_obj::session::has_company());
    let Some((own, place)) = own.and_then(|own| Some((own.get(), (import.place)()?))) else {
        return Ok(make()?.0);
    };
    let begun = get_num_heartbeats();
    if let Some((parser, beats)) = place.take(import, own) {
        (import.evaluates)(import.name);
        if slean_base::rechecking() {
            let mut walk = lean_obj::graph::Walk::new(usize::MAX).runs().thunks();
            let differ = walk.differ(&parser, &make()?.0);
            assert_eq!(
                differ, None,
                "slean recheck (spec 012 FR8): {}",
                import.name
            );
        }
        set_heartbeats(begun.wrapping_add(beats));
        return Ok(parser);
    }
    // (who says a panic's message as it's evaluated says it in each file, and an evaluation is no part of the step)
    let now = || Some((step::spoiled()?, panics::said()));
    let before = now();
    // (once it's kept it stays as long as the process)
    for_the_process(|| {
        let (parser, d) = make()?;
        let beats = get_num_heartbeats().wrapping_sub(begun);
        if before.is_some() && now() == before {
            place.keep(natives, &d, (&parser, beats), import, own);
        }
        Ok(parser)
    })
}

struct Kept {
    parser: Persistent<Obj>,
    /// Heartbeats that it took to make it.
    beats: u64,
    aliases: Vec<Persistent<Name>>,
    categories: Vec<Persistent<Name>>,
    /// Which native code the process had ([`initializers_generation`]).
    natives: u64,
}

/// Where the parser of one constant is kept, for all files that have the same of its module.
#[derive(Default)]
pub struct Place(RwLock<Option<Kept>>);

impl Place {
    /// The parser, if it's kept and `import` has what it was made of; and the heartbeats that it took.
    fn take(&self, import: &Import<'_>, own: &Obj) -> Option<(Obj, u64)> {
        let natives = initializers_generation();
        reading(|| {
            let kept = self.0.read().unwrap_or_else(|e| e.into_inner());
            let kept = kept.as_ref().filter(|kept| kept.natives == natives)?;
            let mut categories = kept.categories.iter();
            let all = import.has(own, kept.aliases.iter().map(Persistent::get))
                && categories.all(|n| (import.has_category)(n.get()));
            all.then(|| (kept.parser.to_owned(), kept.beats))
        })?
    }

    /// Keeps `parser`, which `import` made of the description `d` alone, the constant's value, with that many heartbeats, and by nothing else. `natives`: which native code there was
    /// before that.
    fn keep(
        &self,
        natives: u64,
        d: &ParserDescr,
        (parser, beats): (&Obj, u64),
        import: &Import<'_>,
        own: &Obj,
    ) {
        let Some([aliases, categories]) = names_in(d) else {
            return;
        };
        if !import.has(own, aliases.iter()) {
            return;
        }
        let all = |its: Vec<Name>| -> Option<Vec<_>> { its.iter().map(crate::kept).collect() };
        reading(|| {
            let mut its = self.0.write().unwrap_or_else(|e| e.into_inner());
            // (another file has made it meanwhile: this one's goes with the file)
            let is_there = its.as_ref().is_some_and(|its| its.natives == natives);
            if is_there || initializers_generation() != natives {
                return;
            }
            // (marked before anybody else sees it)
            let kept = || {
                Some(Kept {
                    parser: crate::kept(parser)?,
                    beats,
                    aliases: all(aliases)?,
                    categories: all(categories)?,
                    natives,
                })
            };
            *its = kept();
        });
    }
}

/// `f`, which goes by what lies in modules' files, while no program can free one; nothing once one has.
fn reading<R>(f: impl FnOnce() -> R) -> Option<R> {
    regions::reading(|| (regions::generation() == 0).then(f))
}

/// The aliases and the categories that `d` names; `None` where it names another parser's constant.
fn names_in(d: &ParserDescr) -> Option<[Vec<Name>; 2]> {
    let mut names = [Vec::new(), Vec::new()];
    let mut todo = vec![d.clone()];
    while let Some(d) = todo.pop() {
        match d.view() {
            V::Const { name } => names[0].push(name.clone()),
            V::Unary { name, p } => {
                names[0].push(name.clone());
                todo.push(p.clone());
            }
            V::Binary { name, p1, p2 } => {
                names[0].push(name.clone());
                todo.extend([p1.clone(), p2.clone()]);
            }
            V::Node { p, .. } | V::NodeWithAntiquot { p, .. } | V::TrailingNode { p, .. } => {
                todo.push(p.clone())
            }
            V::SepBy { p, psep, .. } | V::SepBy1 { p, psep, .. } => {
                todo.extend([p.clone(), psep.clone()])
            }
            V::Symbol { .. } | V::NonReservedSymbol { .. } | V::UnicodeSymbol { .. } => {}
            V::Cat { cat_name, .. } => names[1].push(cat_name.clone()),
            V::Parser { .. } => return None,
        }
    }
    for its in &mut names {
        // order: a name's place, for what's asked of each once
        its.sort_by(quick_cmp);
        its.dedup();
    }
    Some(names)
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_obj::{LString, Nat};
    use lean_types::init::prelude::{NameApi as _, ParserDescrApi as _};

    fn name(s: &str) -> Name {
        Name::str(Name::anonymous(), LString::new(s))
    }

    /// spec 012 FR8: a kept parser is given to an import that has the aliases and the categories that it names, and to no other; one that names another parser's constant isn't kept, nor
    /// one that was made with an alias that isn't Lean's own.
    #[test]
    fn a_parser_is_given_to_who_has_what_it_names() {
        let places: [Place; 6] = Default::default();
        let with = |names: &[&str], what: &Obj| {
            let add = |map: Aliases, n: &&str| map.insert(quick_cmp, name(n), what.clone());
            names.iter().fold(Aliases::empty(), add).into_obj()
        };
        let own = with(
            &["andthen", "ident", "num"],
            &LString::new("own").into_obj(),
        );
        let anothers = LString::new("another's").into_obj();
        let swapped = |n: &str| {
            let map = Aliases::cast_ref(&own).clone();
            map.insert(quick_cmp, name(n), anothers.clone()).into_obj()
        };
        // An import with these aliases, where the category `without` isn't there.
        let import = |aliases: &Obj, without: &'static str, f: &dyn Fn(&Import<'_>)| {
            f(&Import {
                name: &name("p"),
                place: &|| None,
                aliases: aliases.clone(),
                has_category: &|n| *n != name(without),
                evaluates: &|_| (),
            })
        };
        let natives = initializers_generation();
        let parser = LString::new("a parser").into_obj();
        let of = |place: usize, d: ParserDescr, aliases: &Obj| {
            import(aliases, "", &|its| {
                places[place].keep(natives, &d, (&parser, 7), its, &own)
            })
        };
        let is_given = |place: usize, aliases: &Obj, without: &'static str| {
            let given = std::cell::Cell::new(None);
            import(aliases, without, &|its| {
                given.set(places[place].take(its, &own).map(|(_, beats)| beats))
            });
            given.get()
        };
        let d = || {
            ParserDescr::binary(
                name("andthen"),
                ParserDescr::r#const(name("ident")),
                ParserDescr::cat(name("term"), Nat::small(0)),
            )
        };
        of(1, d(), &own);
        assert_eq!(is_given(1, &own, "tactic"), Some(7));
        assert_eq!(is_given(1, &swapped("num"), "tactic"), Some(7));
        assert_eq!(is_given(1, &swapped("more"), "tactic"), Some(7));
        assert_eq!(is_given(1, &swapped("ident"), "tactic"), None);
        assert_eq!(is_given(1, &swapped("andthen"), "tactic"), None);
        assert_eq!(is_given(1, &own, "term"), None);
        assert_eq!(is_given(2, &own, ""), None);
        of(3, ParserDescr::parser(name("p")), &own);
        assert_eq!(is_given(3, &own, ""), None);
        of(4, d(), &swapped("ident"));
        assert_eq!(is_given(4, &own, ""), None);
        of(5, d(), &swapped("num"));
        assert_eq!(is_given(5, &own, ""), Some(7));
        slean_base::natives::note_initializers_changed();
        assert_eq!(is_given(1, &own, "tactic"), None);
        // (one that's made with the native code that there is now takes its place)
        let natives = initializers_generation();
        import(&own, "", &|its| {
            places[1].keep(natives, &d(), (&parser, 9), its, &own)
        });
        assert_eq!(is_given(1, &own, "tactic"), Some(9));
    }
}
