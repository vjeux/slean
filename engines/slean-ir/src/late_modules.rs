//! spec 023 FR120: which modules a program has to initialize beside those that it imports without `meta`.
//!
//! Code that runs in a program can use a module that's there by `meta import all` alone: Lean's compiler takes that for an import that gives
//! the module's code to both, the program and what runs while others compile. But a module's run-time initializer calls the initializers of
//! its plain imports only. So nothing sets the constants of such a module, and each reads as zero in the program.
//!
//! The run-time initializer has to call that module's, too, but only where code that runs reads a constant that has no value before that: an
//! initializer can do anything, and a program that's right without it is to do the same as before. Lean's compiler makes many uses that are
//! right as they are: of a function that reads no such constant (`IO.println._at_….spec_0`, a copy that another module has made), of a
//! constant that's data in C ([`crate::ground`]), and of a closed term, which is computed where it's first read.
//!
//! What only `meta` code comes to doesn't run in a program, whatever it reads ([`Own::used_as_it_runs`]): a link may leave out the modules
//! that such code needs. So a module doesn't ask for these, and one whose code takes such a function from it does, where the function can
//! run. And no link has to have a module for this: the initializer calls that of a late module by a weak name, and does
//! without where the program hasn't got it. A constant of the module is in the same object, and code that's in the program asks for it by a
//! name that isn't weak: where the module isn't there the link fails, as with official Lean's object, and no constant is read as zero.

use crate::code::{FxMap, FxSet};
use crate::ground::{self, Grounds};
use crate::name::Name;
use crate::types::*;
use std::sync::Arc;

/// The modules that a module is compiled with, as [`read_unset`] asks for them.
pub trait Imports {
    /// What the module `m` imports, each with whether that's a `meta` import; nothing where that isn't known. A module that's compiled
    /// doesn't have all that its imports have: with `look`, the files say it.
    fn of(&self, m: &Name, look: bool) -> Option<Vec<(Name, bool)>>;
    /// The import that declares `f`.
    fn module_of(&self, f: &Name) -> Option<Name>;
    /// The code of `f`, an import's or the module's own.
    fn decl(&self, f: &Name) -> Option<Arc<Decl>>;
    /// Whether an initializer gives the constant `c` its value (`[init]`).
    fn is_set(&self, c: &Name) -> bool;
    /// Whether `f` is a closed term, which Lean's compiler took out of a function ([`crate::jit::JitEnv::is_closed_term`]).
    fn is_closed_term(&self, f: &Name) -> bool;
    /// Whether the function `f` is the one that Lean's library has by that name.
    fn is_leans(&self, f: &Name) -> bool;
    /// Whether the declaration `f` of an import is marked `meta`.
    fn is_meta(&self, f: &Name) -> bool;
    /// Whether an import declares `f`, which has a name such as the compiler gives to what it makes.
    fn is_declared(&self, f: &Name) -> bool;
}

/// The module that's compiled, as [`read_unset`] asks for it.
pub struct Own<'a> {
    /// Its functions and constants, those too that the compiler made, each with what its code calls and closes over.
    pub uses: Vec<(Name, Vec<Name>)>,
    /// Whether a declaration of its is marked `meta`.
    pub is_meta: &'a dyn Fn(&Name) -> bool,
    /// Whether a function with a name such as the compiler gives is one of its declarations all the same.
    pub is_declared: &'a dyn Fn(&Name) -> bool,
}

/// Whether `f` is a constant that's computed as its module begins, by the initializer for what runs unless it's marked `meta`. (A closed
/// term is computed where it's first read.)
fn is_computed(imports: &(impl Imports + ?Sized), f: &Name) -> bool {
    let has_no_parameter = |d: &Decl| matches!(d, Decl::Fdecl { params, .. } if params.is_empty());
    imports.decl(f).as_deref().is_some_and(has_no_parameter) && !imports.is_closed_term(f)
}

/// Whether `f` is there for `meta` code alone, by itself: it's marked so, or the compiler made it for a function that is, and never marks
/// what it makes. (Other code can still come to it.)
fn is_for_meta(
    f: &Name,
    is_meta: &dyn Fn(&Name) -> bool,
    is_declared: &dyn Fn(&Name) -> bool,
) -> bool {
    is_meta(f) || f.made_for().is_some_and(|of| is_meta(&of)) && !is_declared(f)
}

/// What a module's code uses of others.
struct Used {
    /// What code uses that a program can come to.
    as_it_runs: Vec<Name>,
    /// What constants are computed of, as the module begins, that no such code comes to.
    as_it_begins: Vec<Name>,
}

/// What of others the code uses that's come to from `begin`, by the functions and constants of `own`, each with what its code uses.
fn used_from<'a>(
    own: &FxMap<&'a Name, &'a [Name]>,
    begin: impl Iterator<Item = &'a Name>,
) -> Vec<Name> {
    let mut todo: Vec<&'a Name> = begin.collect();
    let mut met: FxSet<&'a Name> = FxSet::default();
    let mut used = Vec::new();
    while let Some(f) = todo.pop() {
        if met.insert(f) {
            match own.get(f) {
                Some(uses) => todo.extend(*uses),
                None => used.push(f.clone()),
            }
        }
    }
    used
}

impl Own<'_> {
    /// A program can come to what isn't there for `meta` code alone ([`is_for_meta`]), and to what that uses here. (The compiler makes one
    /// copy of a generic function for all that use it in the same way, and names it after the first.)
    fn used(&self, imports: &(impl Imports + ?Sized)) -> Used {
        let own: FxMap<&Name, &[Name]> = self.uses.iter().map(|(f, u)| (f, &u[..])).collect();
        let all = || self.uses.iter().map(|(f, _)| f);
        let for_meta = |f: &&Name| is_for_meta(f, self.is_meta, self.is_declared);
        let begun_with = |f: &&Name| !(self.is_meta)(f) && for_meta(f) && is_computed(imports, f);
        Used {
            as_it_runs: used_from(&own, all().filter(|f| !for_meta(f))),
            as_it_begins: used_from(&own, all().filter(begun_with)),
        }
    }
}

/// A module's constants, as [`Grounds`] asks for them.
struct Constants<'a, I: ?Sized>(&'a I, &'a Name);

impl<I: Imports + ?Sized> ground::Code for Constants<'_, I> {
    fn constant(&mut self, c: &Name) -> Option<Arc<Decl>> {
        let is_its = self.0.module_of(c).as_ref() == Some(self.1);
        (is_its && !self.0.is_set(c)).then(|| self.0.decl(c))?
    }
    fn closes(&mut self, _: &Name) -> bool {
        // (C has a closure of any function as data)
        true
    }
    fn is_leans(&mut self, f: &Name) -> bool {
        self.0.is_leans(f)
    }
}

/// The modules that nothing initializes as a program begins, and of which code that runs reads a constant that has no value before that.
/// They are those of the module `own`, whose plain imports are `plain`. In the order of their names, which is no order that anything
/// depends on: each initializes what it needs itself.
pub fn read_unset(
    imports: &(impl Imports + ?Sized),
    plain: impl Iterator<Item = Name>,
    own: &Own<'_>,
) -> Vec<Name> {
    let used = own.used(imports);
    // (what's behind the modules that this one doesn't know is looked for on disk, and only where something is left without it)
    let mut begin: FxSet<Name> = FxSet::default();
    let mut todo: Vec<Name> = plain.collect();
    let mut late = Vec::new();
    for look in [false, true] {
        let mut unknown = Vec::new();
        while let Some(m) = todo.pop() {
            match imports.of(&m, look) {
                Some(of) if begin.insert(m.clone()) => {
                    todo.extend(of.into_iter().filter(|(_, meta)| !meta).map(|(m, _)| m));
                }
                Some(_) => {}
                None => unknown.push(m),
            }
        }
        todo = unknown;
        late = unset(imports, &begin, &used);
        if late.is_empty() {
            break;
        }
    }
    late
}

/// [`read_unset`] where the modules `begin` are those that are initialized by themselves.
fn unset(imports: &(impl Imports + ?Sized), begin: &FxSet<Name>, used: &Used) -> Vec<Name> {
    let mut late: FxSet<Name> = FxSet::default();
    let mut grounds: FxMap<Name, Grounds> = FxMap::default();
    walk(
        imports,
        begin,
        &used.as_it_runs,
        |_| true,
        (&mut grounds, &mut late),
    );
    // (nobody looks at a constant that's there for `meta` code as a program runs, whatever it is. But one that's computed of an object that
    // isn't there ends the program.)
    let is_object = |d: &Decl| !d.result_type().is_scalar();
    walk(
        imports,
        begin,
        &used.as_it_begins,
        is_object,
        (&mut grounds, &mut late),
    );
    let mut late: Vec<Name> = late.into_iter().collect();
    late.sort_by_cached_key(Name::to_string);
    late
}

/// Adds to `late` the modules of which code that uses `used` reads a constant that nothing sets and that `counts`. The modules `begin` have
/// what their functions read, but for those that are there for `meta` code alone: these a module leaves to whoever takes one.
fn walk(
    imports: &(impl Imports + ?Sized),
    begin: &FxSet<Name>,
    used: &[Name],
    counts: impl Fn(&Decl) -> bool,
    (grounds, late): (&mut FxMap<Name, Grounds>, &mut FxSet<Name>),
) {
    let mut met: FxSet<Name> = FxSet::default();
    let mut todo = used.to_vec();
    while let Some(f) = todo.pop() {
        if !met.insert(f.clone()) {
            continue;
        }
        let Some(m) = imports.module_of(&f) else {
            continue;
        };
        let begins = begin.contains(&m);
        let left_to_us = || {
            is_for_meta(&f, &|f| imports.is_meta(f), &|f| imports.is_declared(f))
                && !is_computed(imports, &f)
        };
        if begins && !left_to_us() {
            continue;
        }
        let d = imports.decl(&f);
        let is_unset = match d.as_deref() {
            _ if imports.is_set(&f) => true,
            Some(d @ Decl::Fdecl { params, .. })
                if params.is_empty() && !imports.is_closed_term(&f) =>
            {
                !is_zero(d) && {
                    let grounds = grounds.entry(m.clone()).or_default();
                    let is = grounds.of(&f, &mut Constants(imports, &m));
                    !is.is_some_and(|g| g.in_c)
                }
            }
            _ => false,
        };
        if is_unset {
            // (a module that begins is initialized already, whatever that leaves unset)
            if !begins && d.as_deref().is_none_or(&counts) {
                late.insert(m);
            }
        } else if let Some(Decl::Fdecl { body, .. }) = d.as_deref() {
            body.callees(&mut todo);
        }
    }
}

/// Whether the constant `d` is the number 0 by itself, or `false`: a variable that nothing has set is that already.
fn is_zero(d: &Decl) -> bool {
    let Decl::Fdecl { ty, body, .. } = d else {
        return false;
    };
    let (instrs, Terminal::Ret(Arg::Var(r))) = (&body.instrs[..], &body.term) else {
        return false;
    };
    let zero = |i: &Instr| matches!(i, Instr::Vdecl(x, _, Expr::Lit(LitVal::Num(Nat::Small(0)), _)) if x == r);
    ty.is_scalar() && matches!(instrs, [i] if zero(i))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A module: its name, its imports, each with whether that's a `meta` import, and its declarations.
    type Of = (&'static str, &'static [(&'static str, bool)], Vec<Decl>);

    /// Modules; of the last `hidden` of them only the files say what they import.
    struct All {
        of: Vec<Of>,
        hidden: usize,
        looked: std::cell::Cell<usize>,
    }

    fn name(n: &str) -> Name {
        Name::from_dotted(n)
    }

    impl Imports for All {
        fn of(&self, m: &Name, look: bool) -> Option<Vec<(Name, bool)>> {
            let at = self.of.iter().position(|of| name(of.0) == *m)?;
            if at >= self.of.len() - self.hidden {
                self.looked.set(self.looked.get() + usize::from(look));
                look.then_some(())?;
            }
            let of = self.of[at].1.iter();
            Some(of.map(|(m, meta)| (name(m), *meta)).collect())
        }
        fn module_of(&self, f: &Name) -> Option<Name> {
            let mut of = self.of.iter();
            let of = of.find(|of| of.2.iter().any(|d| d.name() == f));
            of.map(|of| name(of.0))
        }
        fn decl(&self, f: &Name) -> Option<Arc<Decl>> {
            let mut of = self.of.iter().flat_map(|of| &of.2);
            of.find(|d| d.name() == f).map(|d| Arc::new(d.clone()))
        }
        fn is_set(&self, c: &Name) -> bool {
            c.last_str() == Some("ref")
        }
        fn is_closed_term(&self, f: &Name) -> bool {
            crate::jit::aot::named_as_closed_term(f)
        }
        fn is_leans(&self, _: &Name) -> bool {
            false
        }
        fn is_meta(&self, f: &Name) -> bool {
            f.parts().next() == Some(slean_base::names::Part::Str("meta"))
        }
        fn is_declared(&self, f: &Name) -> bool {
            f.last_str() == Some("spec_9")
        }
    }

    /// `f`, a function or, without parameters, a constant, which gives `e`.
    fn decl(f: &str, params: usize, ty: IrType, e: Expr) -> Decl {
        let param = |x| Param {
            x: x as u32 + 10,
            borrow: false,
            ty: IrType::Object,
        };
        Decl::Fdecl {
            name: name(f),
            params: (0..params).map(param).collect(),
            ty: ty.clone(),
            body: FnBody {
                instrs: vec![Instr::Vdecl(1, ty, e)],
                term: Terminal::Ret(Arg::Var(1)),
            },
            info: DeclInfo::default(),
        }
    }

    fn number(n: u64) -> Expr {
        Expr::Lit(LitVal::Num(Nat::Small(n)), LitObj(0))
    }

    fn read(c: &str) -> Expr {
        Expr::Fap(name(c), Vec::new())
    }

    fn call(f: &str) -> Expr {
        Expr::Fap(name(f), vec![Arg::Erased])
    }

    /// spec 023 FR120: a module that nothing begins has to, where a constant of its is read that has no value: by the code itself, by a
    /// function that it calls or hands on, of that module or of one between, or by a closed term. Not where all that's read is data in C, or
    /// zero by itself, or a closed term, or what begins anyway; nor where nothing is read.
    #[test]
    fn a_module_begins_where_a_constant_without_a_value_is_read() {
        let text = || Expr::Lit(LitVal::Str("a".into()), LitObj(0));
        let limits = vec![
            decl("size", 0, IrType::UInt32, number(4096)),
            decl("zero", 0, IrType::UInt32, number(0)),
            decl("text", 0, IrType::Object, text()),
            decl("small", 0, IrType::Tagged, number(3)),
            decl("table", 0, IrType::Object, call("made")),
            decl("the.ref", 0, IrType::Object, number(0)),
            decl("made", 1, IrType::Object, number(0)),
            decl("larger", 1, IrType::UInt32, read("size")),
            decl("named", 1, IrType::Object, read("text")),
            decl("grown", 1, IrType::Object, read("grown._closed_0")),
            decl("grown._closed_0", 0, IrType::Object, call("made")),
            decl("sized", 1, IrType::UInt32, read("sized._closed_0")),
            decl("sized._closed_0", 0, IrType::UInt32, call("larger")),
        ];
        let between = vec![
            decl("deeper", 1, IrType::UInt32, call("larger")),
            decl(
                "hands",
                1,
                IrType::Object,
                Expr::Pap(name("larger"), Vec::new()),
            ),
        ];
        let plain = vec![
            decl("plain", 1, IrType::UInt32, read("own")),
            decl("own", 0, IrType::UInt32, number(1)),
        ];
        let all = |hidden| All {
            of: vec![
                (
                    "Plain",
                    &[("Below", false), ("Limits", true)],
                    plain.clone(),
                ),
                ("Between", &[("Limits", true)], between.clone()),
                ("Limits", &[], limits.clone()),
                (
                    "Below",
                    &[],
                    vec![decl("below", 0, IrType::UInt32, number(5))],
                ),
            ],
            hidden,
            looked: Default::default(),
        };
        let late = |used: &str, hidden| {
            let all = all(hidden);
            let own = Own {
                uses: vec![(name("main"), vec![name(used)])],
                is_meta: &|_| false,
                is_declared: &|_| true,
            };
            let of = read_unset(&all, [name("Plain")].into_iter(), &own);
            (
                of.iter().map(Name::to_string).collect::<Vec<_>>().join(" "),
                all.looked.get(),
            )
        };
        for used in [
            "size", "small", "table", "the.ref", "larger", "deeper", "hands", "sized",
        ] {
            assert_eq!(late(used, 0), ("Limits".to_string(), 0), "{used}");
        }
        for used in [
            "zero", "text", "named", "made", "grown", "plain", "below", "nobodys",
        ] {
            assert_eq!(late(used, 0), (String::new(), 0), "{used}");
        }
        // (the files are read only where a module is left without them)
        assert_eq!(late("text", 1), (String::new(), 0));
        assert_eq!(late("below", 1), (String::new(), 1));
        assert_eq!(late("size", 1), ("Limits".to_string(), 1));
    }

    /// spec 023 FR120: what only `meta` code comes to asks for no module: neither a copy that the compiler made for it, nor what it made for
    /// that one. A copy that code of a program uses too does, whomever it was made for first, and so does a declaration with such a name.
    #[test]
    fn what_was_made_for_meta_code_asks_for_no_module() {
        let size = decl("size", 0, IrType::UInt32, number(4096));
        let table = decl("table", 0, IrType::Object, call("made"));
        let filled = |f| decl(f, 0, IrType::Object, read("table"));
        let its = vec![
            filled("fill._at_.total.spec_2"),
            filled("fill._at_.total.spec_2._closed_0"),
        ];
        let imports = All {
            of: vec![("Limits", &[], vec![size, table]), ("Itself", &[], its)],
            hidden: 0,
            looked: Default::default(),
        };
        let copy = "walk._at_.total.spec_0";
        let late = |extra: &[(&str, &str)], declared: &str| {
            let uses = [
                ("total", copy),
                ("walk._at_.total.spec_0._lam_1", "size"),
                (copy, "walk._at_.total.spec_0._lam_1"),
                ("total._boxed", "size"),
                ("main", "nobodys"),
            ];
            let uses = uses.iter().chain(extra);
            let own = Own {
                uses: uses.map(|(f, g)| (name(f), vec![name(g)])).collect(),
                is_meta: &|f| *f == name("total"),
                is_declared: &|f| *f == name(declared),
            };
            !read_unset(&imports, std::iter::empty(), &own).is_empty()
        };
        assert!(!late(&[], "main"));
        assert!(late(&[("other", copy)], "main"));
        assert!(late(&[("walk._at_.other.spec_1", "size")], "main"));
        assert!(late(&[("other", "size")], "main"));
        // (`compiler.relaxedMetaCheck`)
        assert!(late(&[("other", "total")], "main"));
        assert!(late(&[], copy));
        // (one without a parameter is computed as the module begins: of an object that isn't there the program would end, a number does it
        // no harm)
        assert!(late(&[("fill._at_.total.spec_2", "table")], "main"));
        assert!(!late(&[("fill._at_.total.spec_2", "size")], "main"));
        let closed = "fill._at_.total.spec_2._closed_0";
        assert!(!late(&[(closed, "table")], "main"));
    }

    /// spec 023 FR120: a module that takes what another one has for `meta` code alone asks for what that reads, though the other begins by
    /// itself: that one doesn't ask. What isn't there for such code is that module's own to see to.
    #[test]
    fn who_takes_a_function_of_meta_code_asks_for_what_it_reads() {
        let walk = "walk._at_.meta.total.spec_0";
        let tactics = vec![
            decl("meta.total", 1, IrType::UInt32, call(walk)),
            decl(walk, 1, IrType::UInt32, read("size")),
            decl("meta.hands._redArg", 1, IrType::UInt32, call("meta.total")),
            decl(
                "walk._at_.meta.total.spec_9",
                1,
                IrType::UInt32,
                read("size"),
            ),
            decl("plain", 1, IrType::UInt32, read("size")),
            decl(
                "fill._at_.meta.total.spec_1",
                0,
                IrType::UInt32,
                read("size"),
            ),
        ];
        let limits = vec![decl("size", 0, IrType::UInt32, number(4096))];
        let imports = All {
            of: vec![
                ("Tactics", &[("Limits", true)], tactics),
                ("Limits", &[], limits),
            ],
            hidden: 0,
            looked: Default::default(),
        };
        let late = |used: &str| {
            let own = Own {
                uses: vec![(name("main"), vec![name(used)])],
                is_meta: &|_| false,
                is_declared: &|_| true,
            };
            let late = read_unset(&imports, [name("Tactics")].into_iter(), &own);
            late.iter().map(Name::to_string).collect::<Vec<_>>()
        };
        for used in [walk, "meta.total", "meta.hands._redArg"] {
            assert_eq!(late(used), ["Limits"], "{used}");
        }
        // (the last is computed as that module begins, which asks for it then)
        for used in [
            "plain",
            "walk._at_.meta.total.spec_9",
            "nobodys",
            "fill._at_.meta.total.spec_1",
        ] {
            assert_eq!(late(used), [""; 0], "{used}");
        }
    }
}
