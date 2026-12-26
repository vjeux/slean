//! spec 015 FR78: which function a name in a module's code means.
//!
//! A module's code has the names of the functions that it calls and says nothing of whose they are. Nothing keeps two modules
//! from declaring one name: Lean's compiler makes names that a program may declare too (`g._redArg` of a function `g`),
//! and a module can hide what it imports. What a name can mean is a function of the module's own, or of a module whose
//! declarations it has ([`had`]), or one whose name the compiler put there from another module's code ([`can_mean`]);
//! whatever the file that runs it, another library or another module declares under the name. [`meant`] says which, and
//! nobody else works it out: whoever has modules answers what it asks of them ([`Modules`]).

use crate::code::{FxMap, FxSet};
use crate::name::Name;
use slean_base::name;
use slean_base::sync::Arc;

/// The modules of an environment, as [`meant`] asks for them.
pub trait Modules {
    /// A module.
    type Module: Copy + PartialEq;

    /// The modules that have a function `f`, each once, in the environment's order.
    fn having(&self, f: &Name) -> Vec<Self::Module>;

    /// Whether Lean's compiler makes a boxed version of the function `f` that the module `m` has
    /// ([`crate::types::has_boxed_version`]).
    fn has_boxed(&self, m: Self::Module, f: &Name) -> Result<bool, String>;

    /// The name of the module `m`, which has a function `f`; `None` where that is not known.
    fn name_of(&self, m: Self::Module, f: &Name) -> Result<Option<Name>, String>;

    /// What the module `m` has of others, as it imports them ([`had`]).
    fn had_by(&self, m: &Name) -> Result<Arc<Had>, String>;

    /// The functions that the module `m` names where the compiler takes names from it into other modules' code.
    fn named_by(&self, m: &Name) -> Result<Arc<Named>, String>;

    /// Whether the module `m` is one of Lean's own library, which imports no other.
    fn is_leans_own(&self, m: &Name) -> bool;
}

/// What a module has of others.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Had {
    /// The modules that it has something of, by their names.
    pub of: FxMap<Name, Part>,
    /// It is outside the module system, and has the declarations of all that it reaches: so no import knows more.
    pub all: bool,
    /// The imports of one on the way aren't known, so it may have any module.
    pub more: bool,
}

/// What a module has of another one.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Part {
    /// Its declarations.
    pub data: bool,
    /// Its IR, by a `meta` import or all of it.
    pub ir: bool,
    /// Its code can run in a program (its `irPhases` aren't `comptime`): by imports without `meta`, or all of it. A `meta import`, and all
    /// that's behind it, is for elaboration alone.
    pub at_run_time: bool,
}

impl Had {
    /// Whether it can have the declarations of the module `m`.
    fn has(&self, m: &Name) -> bool {
        self.more || self.is_known_to_have(m)
    }

    /// Whether it has the declarations of the module `m`, for all that is known of it.
    pub fn is_known_to_have(&self, m: &Name) -> bool {
        self.of.get(m).is_some_and(|part| part.data)
    }
}

/// The functions that a module names where Lean's compiler takes names from it into other modules' code: in the compiled
/// bodies that it holds for them to inline and specialize, and as what runs for another function (`implemented_by`).
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Named {
    /// What whoever has its declarations finds.
    pub data: FxSet<Name>,
    /// What whoever has its IR finds beside: nothing, but of a module whose code is compiled after it
    /// (`compiler.postponeCompile`), whose `.ir` has all its bodies.
    pub ir: FxSet<Name>,
    /// Its files can't be asked, so it may name any function.
    pub any: bool,
}

impl Named {
    /// Whether one who has `part` of the module finds the function `f` named there, or one that `f` was made of by its name:
    /// the compiler writes `h._redArg` as well as `h`.
    fn has(&self, f: &Name, part: Part) -> bool {
        self.any || part.data && is_of(&self.data, f) || part.ir && is_of(&self.ir, f)
    }
}

/// What a name means ([`meant`]).
pub enum Meant<M> {
    /// The function of this module.
    One(M),
    /// Nothing says which: a function of each of these modules, with its name. None of them where several modules have one
    /// and none of those can be meant.
    Several(Vec<(Name, Name)>),
    /// No module has a function of the name.
    Nobody,
}

/// The function that the code of the module `by` calls by the name `f`, or partially applies (`closed_over`): that of the
/// one module that has it, or, where several have one, of the one whose can be meant: its own, one of a module that it has
/// the declarations of, or one whose name the compiler put there ([`can_mean`]).
///
/// Where several can, no type and no term tells: Lean's compiler takes the function that Lean finds first under a name,
/// whichever is meant.
pub fn meant<E: Modules + ?Sized>(
    env: &E,
    by: E::Module,
    f: &Name,
    closed_over: bool,
) -> Result<Meant<E::Module>, String> {
    let having = |f: &Name| {
        let all = env.having(f).into_iter();
        all.map(|m| (m, f.clone())).collect()
    };
    let mut all: Vec<(E::Module, Name)> = having(f);
    let unboxed = (closed_over && f.last_str() == Some("_boxed")).then(|| f.prefix());
    let of: Vec<(E::Module, Name)> = unboxed.as_ref().map(having).unwrap_or_default();
    all.extend(of.iter().cloned());
    if let Some(g) = unboxed.filter(|_| !is_one(&all)) {
        all = closed_over_by(env, f, &g, of)?;
    }
    one_of(env, by, f, all, true)
}

/// The function that the source of the module `by` names as `f`, in an attribute (`[init f]`): the compiler puts no name
/// there, so it's one that the module has.
pub fn written<E: Modules + ?Sized>(
    env: &E,
    by: E::Module,
    f: &Name,
) -> Result<Meant<E::Module>, String> {
    let all = env.having(f).into_iter();
    let all = all.map(|m| (m, f.clone())).collect();
    one_of(env, by, f, all, false)
}

/// Whether `all` are functions of one module.
fn is_one<M: PartialEq>(all: &[(M, Name)]) -> bool {
    all.iter().all(|(m, _)| *m == all[0].0)
}

/// The one function of `all`, each with its module, that the module `by` can mean by `f`; `brought`: also where the compiler
/// put the name there ([`can_mean`]).
fn one_of<E: Modules + ?Sized>(
    env: &E,
    by: E::Module,
    f: &Name,
    mut all: Vec<(E::Module, Name)>,
    brought: bool,
) -> Result<Meant<E::Module>, String> {
    if all.is_empty() {
        return Ok(Meant::Nobody);
    }
    if !is_one(&all) {
        let module = env.name_of(by, f)?;
        let module = module.ok_or_else(|| format!("the module that uses `{f}` has no name"))?;
        let mut left = Vec::new();
        for (m, f) in all {
            let name = env.name_of(m, &f)?;
            let can = |name: &Name| match brought {
                true => can_mean(env, &module, name, &f),
                false => Ok(env.had_by(&module)?.has(name)),
            };
            // (one that is not known is taken for one that can be meant)
            if m == by || name.as_ref().map_or(Ok(true), can)? {
                left.push((m, f));
            }
        }
        all = left;
        if all.is_empty() || !is_one(&all) {
            let named = |(m, f)| {
                let name = env.name_of(m, &f)?;
                Ok((name.unwrap_or_else(|| Name::from(name!("Lean"))), f))
            };
            let all = all.into_iter().map(named);
            return all.collect::<Result<_, String>>().map(Meant::Several);
        }
    }
    Ok(Meant::One(all[0].0))
}

/// Whether the code of the module `by` can mean the function `f` of the module `m` by its name. It can where it has that
/// one's declarations, or where the compiler put the name there. It writes names alone,
///
/// - for a call of `@[implemented_by h] g`, where a module says that of `h` which `by` has the declarations of;
/// - with what it inlines or specializes, where a module that `by` has holds a body for that which names `h`. Another
///   attribute can have brought it there (`@[csimp]`), or a body that was inlined in turn.
///
/// What was taken from such a module means what it does there: so that one is asked in the same way.
pub fn can_mean<E: Modules + ?Sized>(
    env: &E,
    by: &Name,
    m: &Name,
    f: &Name,
) -> Result<bool, String> {
    let of_leans = env.is_leans_own(m);
    let mut met = FxSet::default();
    let mut todo = vec![by.clone()];
    while let Some(by) = todo.pop() {
        let had = env.had_by(&by)?;
        if by == *m || had.has(m) {
            return Ok(true);
        }
        if had.all {
            continue;
        }
        for (from, part) in &had.of {
            // (Lean's own library names no other module's function)
            if met.contains(from) || !of_leans && env.is_leans_own(from) {
                continue;
            }
            if env.named_by(from)?.has(f, *part) {
                met.insert(from.clone());
                todo.push(from.clone());
            }
        }
    }
    Ok(false)
}

/// Why it can't be told which function the module `m` uses as `f`: those of `several` can be meant ([`Meant::Several`]).
/// `module` says what `m` is.
pub fn why_unclear(module: &str, m: &Name, f: &Name, several: &[(Name, Name)]) -> String {
    let which: Vec<String> = several
        .iter()
        .map(|(m, f)| format!("`{f}` of `{m}`"))
        .collect();
    let which = match which.is_empty() {
        // (its code was made with other imports than it has now)
        true => "several modules that it does not import have one".to_string(),
        false => which.join(" or "),
    };
    format!("cannot tell which function the {module} `{m}` uses as `{f}`: {which}. {RENAME}")
}

/// What can be done about it.
pub const RENAME: &str = "Lean's compiler makes such names too: rename the function that has one";

/// The functions that a closure over `f`, which is `g._boxed`, may be over, each with its module, where `of` are those of
/// the name `g`: one that its module declares as `f`; and where Lean's compiler makes a boxed version of a function `g`,
/// any `g`: it takes the `g` that Lean finds first, so `f` is as unclear as `g` is. (Of a declared `f` that takes a number
/// it writes `f._boxed`, unless it finds `g`'s boxed version first and takes `f` for that: so that tells nothing.)
fn closed_over_by<E: Modules + ?Sized>(
    env: &E,
    f: &Name,
    g: &Name,
    of: Vec<(E::Module, Name)>,
) -> Result<Vec<(E::Module, Name)>, String> {
    let mut boxed = Vec::new();
    for (m, _) in &of {
        if env.has_boxed(*m, g)? {
            boxed.push(*m);
        }
    }
    let declared = env.having(f).into_iter();
    let declared = declared.filter(|m| !boxed.contains(m));
    let mut all: Vec<(E::Module, Name)> = declared.map(|m| (m, f.clone())).collect();
    if !boxed.is_empty() {
        all.extend(of);
    }
    Ok(all)
}

/// `f`, and `g` where `f` is `g._boxed`.
pub(crate) fn with_unboxed(f: &Name) -> Vec<Name> {
    let unboxed = (f.last_str() == Some("_boxed")).then(|| f.prefix());
    std::iter::once(f.clone()).chain(unboxed).collect()
}

/// Whether one of the functions `names` is `f`, or one that `f` was made of by its name.
fn is_of(names: &FxSet<Name>, f: &Name) -> bool {
    let mut h = f.clone();
    while !h.is_anonymous() && !names.contains(&h) {
        h = h.prefix();
    }
    !h.is_anonymous()
}

/// What the module `m` has of others, as it imports them (`importModulesCore`'s walk): of each import its declarations; of
/// what those import publicly too, or, where one is `import all`, of all that it imports; and the IR of a `meta` import with
/// that of all it reaches. Outside the module system (`every`) all of everything that it reaches. `imports_of` gives a
/// module's imports, each with its flags `importAll`, `isExported` and `isMeta`; `None` where they aren't known.
pub fn had(
    m: &Name,
    every: bool,
    imports_of: &mut dyn FnMut(&Name) -> Result<Option<Vec<(Name, [bool; 3])>>, String>,
) -> Result<Had, String> {
    /// How much is imported of a module: all of it, its declarations, its IR with that of all it imports, its declarations by imports
    /// without `meta`.
    type Flags = [bool; 4];
    let mut met: FxMap<Name, Flags> = FxMap::default();
    let mut todo: Vec<(Name, Flags)> = vec![(m.clone(), [true, true, false, true])];
    let mut more = false;
    while let Some((m, [whole, data, ir, plain])) = todo.pop() {
        let Some(imports) = imports_of(&m)? else {
            more = true;
            continue;
        };
        for (import, [all, exported, meta]) in imports {
            let data = every || data && (exported || whole);
            let plain = plain && data && !meta;
            let whole = every || data && whole && all;
            let ir = ir || data && meta;
            if !data && !ir {
                continue;
            }
            let known = met.entry(import.clone()).or_default();
            let now = [whole, data, ir, plain];
            let now = std::array::from_fn(|i| now[i] || known[i]);
            if *known != now {
                *known = now;
                todo.push((import, now));
            }
        }
    }
    let part = |(m, [whole, data, ir, plain]): (Name, Flags)| {
        let part = Part {
            data,
            ir: ir || whole,
            at_run_time: plain || whole,
        };
        (m, part)
    };
    let of = met.into_iter().map(part).collect();
    let all = every;
    Ok(Had { of, all, more })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A module: its name, its functions, those of them that have a boxed version, its imports, the functions named by
    /// what others take from it, and by its `.ir`.
    #[derive(Clone, Copy)]
    struct Of {
        name: &'static str,
        functions: &'static [&'static str],
        boxed: &'static [&'static str],
        imports: &'static [(&'static str, [bool; 3])],
        gives: &'static [&'static str],
        in_ir: &'static [&'static str],
    }

    const NOTHING: Of = Of {
        name: "",
        functions: &[],
        boxed: &[],
        imports: &[],
        gives: &[],
        in_ir: &[],
    };

    /// Modules, in the module system or all outside it (`every`).
    struct Listed {
        of: Vec<Of>,
        every: bool,
    }

    impl Listed {
        fn of(modules: &[Of], every: bool) -> Listed {
            let of = modules.to_vec();
            Listed { of, every }
        }

        fn named(&self, m: &Name) -> Option<&Of> {
            self.of.iter().find(|of| Name::from_dotted(of.name) == *m)
        }

        /// What `f` means in the module `by`: a module, or several.
        fn says(&self, by: usize, f: &str, closed_over: bool) -> String {
            self.said(meant(self, by, &Name::from_dotted(f), closed_over))
        }

        fn said(&self, meant: Result<Meant<usize>, String>) -> String {
            match meant.unwrap() {
                Meant::One(m) => self.of[m].name.to_string(),
                Meant::Nobody => "nobody".to_string(),
                Meant::Several(of) => {
                    let of: Vec<String> = of.iter().map(|(m, f)| format!("{m} {f}")).collect();
                    format!("[{}]", of.join(", "))
                }
            }
        }
    }

    fn holds(all: &[&str], f: &Name) -> bool {
        all.iter().any(|g| Name::from_dotted(g) == *f)
    }

    impl Modules for Listed {
        type Module = usize;
        fn having(&self, f: &Name) -> Vec<usize> {
            let has = |m: &usize| holds(self.of[*m].functions, f);
            (0..self.of.len()).filter(has).collect()
        }
        fn has_boxed(&self, m: usize, f: &Name) -> Result<bool, String> {
            Ok(holds(self.of[m].boxed, f))
        }
        fn name_of(&self, m: usize, _: &Name) -> Result<Option<Name>, String> {
            Ok(Some(Name::from_dotted(self.of[m].name)))
        }
        fn had_by(&self, m: &Name) -> Result<Arc<Had>, String> {
            // (a module that isn't listed isn't here)
            let imports = |m: &Name| {
                let of = self.named(m).map(|of| of.imports.iter());
                Ok(of.map(|of| {
                    of.map(|(i, flags)| (Name::from_dotted(i), *flags))
                        .collect()
                }))
            };
            had(m, self.every, &mut { imports }).map(Arc::new)
        }
        fn named_by(&self, m: &Name) -> Result<Arc<Named>, String> {
            let names = |of: &[&str]| of.iter().map(|f| Name::from_dotted(f)).collect();
            let of = self.named(m);
            Ok(Arc::new(Named {
                data: of.map(|of| names(of.gives)).unwrap_or_default(),
                ir: of.map(|of| names(of.in_ir)).unwrap_or_default(),
                any: of.is_none(),
            }))
        }
        fn is_leans_own(&self, m: &Name) -> bool {
            m.to_string().starts_with("Lean")
        }
    }

    const PRIVATE: [bool; 3] = [false, false, false];
    const PUBLIC: [bool; 3] = [false, true, false];
    const ALL: [bool; 3] = [true, false, false];
    const META: [bool; 3] = [false, false, true];

    fn module(
        name: &'static str,
        functions: &'static [&'static str],
        imports: &'static [(&'static str, [bool; 3])],
    ) -> Of {
        Of {
            name,
            functions,
            imports,
            ..NOTHING
        }
    }

    /// spec 015 FR78: of several functions of a name the one that the module has is meant, its own or an import's,
    /// wherever it stands among the modules, and nothing says which where it has two.
    #[test]
    fn a_name_means_the_function_that_its_module_has() {
        let modules = Listed::of(
            &[
                module("Other", &["h", "k", "own"], &[]),
                module("A", &["h"], &[]),
                module("B", &["h", "g"], &[]),
                module("UsesA", &["own"], &[("A", PUBLIC)]),
                module("UsesB", &[], &[("B", PUBLIC)]),
                module("Both", &[], &[("UsesA", PUBLIC), ("UsesB", PUBLIC)]),
            ],
            true,
        );
        assert_eq!(modules.says(3, "h", false), "A");
        assert_eq!(modules.says(4, "h", false), "B");
        assert_eq!(modules.says(3, "own", false), "UsesA");
        assert_eq!(modules.says(5, "h", false), "[A h, B h]");
        // (one alone is meant, had or not: a module's code was made where it was)
        assert_eq!(modules.says(3, "k", false), "Other");
        assert_eq!(modules.says(3, "never", false), "nobody");
        // Two that it does not have.
        assert_eq!(modules.says(1, "own", false), "[]");
    }

    /// spec 035 FR49: a module's code can use, as a program runs, what its imports without `meta` bring, those of a module of the module
    /// system where they are public or it has all of that one, and what a `meta import all` brings; and, outside the module system, all.
    #[test]
    fn what_can_run_in_a_program_comes_by_plain_imports() {
        const META_PUBLIC: [bool; 3] = [false, true, true];
        const META_ALL: [bool; 3] = [true, false, true];
        let modules = [
            module("Lean", &[], &[]),
            module("Plain", &[], &[("Lean", PRIVATE)]),
            module("Public", &[], &[("Lean", PUBLIC)]),
            module("Meta", &[], &[("Lean", META)]),
            module("MetaPublic", &[], &[("Lean", META_PUBLIC)]),
        ];
        let runs = |import: (&'static str, [bool; 3]), every: bool| {
            let imports: &'static [_] = Box::leak(Box::new([import]));
            let mut of = modules.to_vec();
            of.push(module("Main", &[], imports));
            let listed = Listed::of(&of, every);
            let had = listed.had_by(&Name::from_dotted("Main")).unwrap();
            let lean = had.of.get(&Name::from_dotted("Lean"));
            lean.is_some_and(|part| part.at_run_time)
        };
        for (import, runs_then) in [
            (("Lean", PRIVATE), true),
            (("Lean", META), false),
            (("Lean", META_PUBLIC), false),
            (("Lean", META_ALL), true),
            (("Plain", PRIVATE), false),
            (("Plain", ALL), true),
            (("Plain", META), false),
            (("Public", PRIVATE), true),
            (("Public", META), false),
            (("Meta", PRIVATE), false),
            (("Meta", ALL), false),
            (("MetaPublic", PUBLIC), false),
        ] {
            assert_eq!(runs(import, false), runs_then, "{import:?}");
            assert!(runs(import, true), "{import:?}");
        }
    }

    /// spec 015 FR73, FR78: a closure over `g._boxed` is over the boxed version of a `g`, whichever is meant, or over a
    /// function that is declared by that name, also where that one has a boxed version of its own.
    #[test]
    fn a_closure_over_a_boxed_version_is_as_unclear_as_its_function() {
        const G: &[&str] = &["g", "g._boxed"];
        let boxed = |m: Of, boxed| Of { boxed, ..m };
        let both = module("Both", &[], &[("A", PUBLIC), ("B", PUBLIC)]);
        let one = module("One", &[], &[("A", PUBLIC)]);
        let of = |a, b| Listed::of(&[a, b, both, one], true);
        // Lean's compiler makes A's `g._boxed`, and B declares a function of that name.
        let a = boxed(module("A", G, &[]), &["g"]);
        let b = module("B", &["g._boxed"], &[]);
        let modules = of(a, b);
        assert_eq!(modules.says(2, "g", true), "A");
        assert_eq!(modules.says(2, "g._boxed", true), "[B g._boxed, A g]");
        assert_eq!(
            modules.says(2, "g._boxed", false),
            "[A g._boxed, B g._boxed]"
        );
        assert_eq!(modules.says(3, "g._boxed", true), "A");
        // (`g._boxed._boxed`)
        let modules = of(a, boxed(b, &["g._boxed"]));
        assert_eq!(modules.says(2, "g._boxed", true), "[B g._boxed, A g]");
        // It makes none of A's `g`, which closures are over by its own name.
        assert_eq!(
            of(module("A", &["g"], &[]), b).says(2, "g._boxed", true),
            "B"
        );
        // Another `g`, that has none, may be the one that is meant.
        let modules = of(a, module("B", &["g"], &[]));
        assert_eq!(modules.says(2, "g._boxed", true), "[A g, B g]");
    }

    /// spec 015 FR78: what an import hides counts only where the compiler can have taken its name from there, and then for
    /// what it means there, however many modules it came through.
    #[test]
    fn what_an_import_hides_is_meant_where_the_compiler_took_its_name() {
        let gives = |m: Of, gives| Of { gives, ..m };
        let all = [
            module("Hid", &["h", "k", "fast._redArg"], &[]),
            gives(module("Lib", &["g"], &[("Hid", PRIVATE)]), &["k", "fast"]),
            module("Own", &["h", "k", "fast._redArg"], &[]),
            module("User", &[], &[("Lib", PUBLIC), ("Own", PRIVATE)]),
            gives(module("Between", &[], &[("Lib", PRIVATE)]), &["k"]),
            module("Far", &[], &[("Between", PRIVATE), ("Own", PRIVATE)]),
        ];
        let modules = Listed::of(&all, false);
        // Nothing of `Lib`'s that others take names its `h`.
        assert_eq!(modules.says(3, "h", false), "Own");
        assert_eq!(modules.says(1, "h", false), "Hid");
        assert_eq!(modules.says(3, "k", false), "[Hid k, Own k]");
        let two = "[Hid fast._redArg, Own fast._redArg]";
        assert_eq!(modules.says(3, "fast._redArg", false), two);
        assert_eq!(modules.says(5, "k", false), "[Hid k, Own k]");
        assert_eq!(modules.says(5, "fast._redArg", false), "Own");
        // A name in an attribute is the source's.
        let k = Name::from_dotted("k");
        assert_eq!(modules.said(written(&modules, 3, &k)), "Own");
        // Outside the module system it has all that it reaches.
        assert_eq!(Listed::of(&all, true).says(3, "h", false), "[Hid h, Own h]");
        // Where a module on the way isn't here, nothing says what it has.
        let some = Listed::of(&[all[0], all[2], all[3]], false);
        assert_eq!(some.says(2, "h", false), "[Hid h, Own h]");
    }

    /// spec 015 FR78: a `meta` import runs what it brings, whose names the module doesn't get; but for the bodies that the
    /// `.ir` of a module has whose code was compiled after it.
    #[test]
    fn what_a_meta_import_runs_is_not_meant() {
        let own = module("Own", &["h"], &[]);
        let hid = module("Hid", &["h"], &[]);
        let base = module("Base", &[], &[("Hid", PRIVATE)]);
        let user = module("User", &[], &[("Own", PRIVATE), ("Base", META)]);
        let modules = Listed::of(&[hid, base, own, user], false);
        assert_eq!(modules.says(3, "h", false), "Own");
        let base = Of {
            in_ir: &["h"],
            ..base
        };
        let modules = Listed::of(&[hid, base, own, user], false);
        assert_eq!(modules.says(3, "h", false), "[Hid h, Own h]");
        // (one that has all of `Base` has what that has)
        let user = module("User", &[], &[("Own", PRIVATE), ("Base", ALL)]);
        let modules = Listed::of(&[hid, base, own, user], false);
        assert_eq!(modules.says(3, "h", false), "[Hid h, Own h]");
    }

    /// spec 015 FR78: Lean's own library has no other module's function in its code, so nothing is read of it to look for one.
    #[test]
    fn leans_library_brings_no_other_modules_name() {
        let gives = Of {
            gives: &["h"],
            ..module("Lean.Lib", &[], &[("Lean.Hid", PRIVATE)])
        };
        let all = [
            module("Lean.Hid", &["h"], &[]),
            gives,
            module("Own", &["h"], &[]),
            module("Third", &["h"], &[]),
            module("User", &[], &[("Lean.Lib", PUBLIC), ("Own", PRIVATE)]),
        ];
        let modules = Listed::of(&all, false);
        assert_eq!(modules.says(4, "h", false), "[Lean.Hid h, Own h]");
    }
}
