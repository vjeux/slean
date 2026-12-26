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
    fn decl(&self, f: &Name) -> Option<Arc<Decl>>;
    /// Whether an initializer gives the constant `c` its value (`[init]`).
    fn is_set(&self, c: &Name) -> bool;
    /// Whether `f` is a closed term, which Lean's compiler took out of a function ([`crate::jit::JitEnv::is_closed_term`]).
    fn is_closed_term(&self, f: &Name) -> bool;
    /// Whether the function `f` is the one that Lean's library has by that name.
    fn is_leans(&self, f: &Name) -> bool;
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
/// They are a module's whose plain imports are `plain` and whose code that can run calls and closes over `used` (its `meta` declarations
/// can't run). In the order of their names, which is no order that anything depends on: each initializes what it needs itself.
pub fn read_unset(
    imports: &(impl Imports + ?Sized),
    plain: impl Iterator<Item = Name>,
    used: Vec<Name>,
) -> Vec<Name> {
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

/// [`read_unset`] where the modules `begin` are those that are initialized by themselves. They have what their functions read.
fn unset(imports: &(impl Imports + ?Sized), begin: &FxSet<Name>, used: &[Name]) -> Vec<Name> {
    let mut late: FxSet<Name> = FxSet::default();
    let mut grounds: FxMap<Name, Grounds> = FxMap::default();
    let mut met: FxSet<Name> = FxSet::default();
    let mut todo = used.to_vec();
    while let Some(f) = todo.pop() {
        if !met.insert(f.clone()) {
            continue;
        }
        let Some(m) = imports.module_of(&f).filter(|m| !begin.contains(m)) else {
            continue;
        };
        let (is_set, d) = (imports.is_set(&f), imports.decl(&f));
        let is_unset = match d.as_deref() {
            _ if is_set => true,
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
            late.insert(m);
        } else if let Some(Decl::Fdecl { body, .. }) = d.as_deref() {
            body.callees(&mut todo);
        }
    }
    let mut late: Vec<Name> = late.into_iter().collect();
    late.sort_by_cached_key(Name::to_string);
    late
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
            let of = read_unset(&all, [name("Plain")].into_iter(), vec![name(used)]);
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
}
