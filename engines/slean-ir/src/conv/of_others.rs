//! spec 046 FR7: other modules' functions whose code an object has. What such a function calls by a name in C is what the linker found for its own module. The linker of this object can find something else by
//! that name: C code of the user's may have a function of it, which the one who wrote this module never called. So another module's code calls nothing of another module by its symbol here. What it calls comes
//! along, as a function of the object's own that has a name of its own ([`name_here`]), and so does what that one calls. What can't come, no code is taken that calls it.

use std::cell::RefCell;
use std::rc::Rc;
use std::sync::Arc;

use super::closure_spec::{MAX_COPIES, MAX_INSTRS, count};
use super::scalar_const;
use crate::abi;
use crate::code::{FxMap, FxSet};
use crate::jit::{JitEnv, runtime_computes};
use crate::name::Name;
use crate::native::At;
use crate::opt::judged::Judged;
use crate::opt::own;
use crate::types::*;

/// What a function of another module's that an object has is called there. It ends in `_boxed` exactly when `f` does, as a copy's name does ([`super::closure_spec`]).
pub fn name_here(f: &Name) -> Name {
    match f.last_str() {
        Some("_boxed") => f.prefix().str(HERE).str("_boxed"),
        _ => f.str(HERE),
    }
}

/// The function that has the name `f` here, if it's one of these; `f` itself if it's any other. `declared`: whether a module declares a function of that name, which is then no such one (a program may have any name).
pub fn is_here_of(f: &Name, declared: &dyn Fn(&Name) -> bool) -> Name {
    match f.last_str() {
        _ if declared(f) => f.clone(),
        Some(HERE) => f.prefix(),
        Some("_boxed") if f.prefix().last_str() == Some(HERE) => f.prefix().prefix().str("_boxed"),
        _ => f.clone(),
    }
}

const HERE: &str = "_slean_here";

/// The function `f` of another module's as the object of that one has it, before others' code comes in there: with fields taken out of its objects and slots of its arrays emptied (spec 015 FR124, FR126, FR127). So a
/// copy of it copies nothing that it wouldn't.
pub fn as_its_own(env: &dyn JitEnv, f: &Name) -> Option<Judged> {
    let given = Judged::given(env, f)?;
    // spec 015 FR97
    given.decl().binds_once().ok()?;
    let taken = given.taken_out(&sigs(env), true).and_then(|(new, _)| new);
    Some(taken.map_or(given, |(new, _)| new))
}

/// What the first check knows of what other modules declare.
fn sigs(env: &dyn JitEnv) -> impl Fn(&Name) -> Option<Rc<own::Sig>> {
    |f| Some(Rc::new(own::sig(&env.signature(f)?)))
}

/// The functions of other modules that an object can have.
pub struct OfOthers<'a> {
    env: &'a dyn JitEnv,
    /// The functions that were asked for, and what each needs, by the names that they have here. Each is [`as_its_own`] object has it.
    here: RefCell<FxMap<Name, Judged>>,
    /// Whether one can be here, of those asked for.
    known: RefCell<FxMap<Name, bool>>,
}

impl<'a> OfOthers<'a> {
    pub fn new(env: &'a dyn JitEnv) -> Self {
        OfOthers {
            env,
            here: Default::default(),
            known: Default::default(),
        }
    }

    /// The function `f` of another module's, as it can be here: by its name here, as what it calls is. `None` if it can't be.
    pub fn function(&self, f: &Name) -> Option<Judged> {
        if let Some(d) = self.here.borrow().get(f) {
            return Some(d.clone());
        }
        let known = self.known.borrow().get(f).copied();
        let comes = known.unwrap_or_else(|| {
            let all = self.with_what_it_needs(f).unwrap_or_default();
            let made = all.iter().try_for_each(|d| self.make(d));
            if let Err(why) = &made {
                slean_base::logln!("jit", "{f} isn't here: {why}");
            }
            let comes = !all.is_empty() && made.is_ok();
            self.known.borrow_mut().insert(f.clone(), comes);
            comes
        });
        comes.then(|| self.here.borrow()[&name_here(f)].clone())
    }

    /// Puts the function `d` of another module's into `here`, unless it's there.
    fn make(&self, d: &Decl) -> Result<(), String> {
        let name = name_here(d.name());
        if self.here.borrow().contains_key(&name) {
            return Ok(());
        }
        let its_own = as_its_own(self.env, d.name()).ok_or("no code")?;
        let its_own = self.with_numbers(its_own)?;
        let new = self.as_here(its_own.decl()).named(&name);
        let new = its_own.copied(Arc::new(new), &|f| self.of(f))?;
        self.here.borrow_mut().insert(name, new);
        Ok(())
    }

    /// `d` with the numbers of the constants that it reads in the place of these reads (spec 046 FR11), where they have to be: no object but its own module's has a
    /// closed term of its. An error where the check refuses it so.
    fn with_numbers(&self, d: Judged) -> Result<Judged, String> {
        let constant = |c: &Name| self.env.constant(c);
        let new = scalar_const::fold(d.decl(), &constant, &|f| self.env.signature(f));
        match new {
            Some(new) => d.changed(Arc::new(new), Default::default(), &sigs(self.env)),
            None => Ok(d),
        }
    }

    /// [`is_here_of`].
    pub fn of(&self, f: &Name) -> Name {
        is_here_of(f, &|f| self.env.signature(f).is_some())
    }

    /// spec 015 FR23: those of `wanted`, other modules' functions, that can be here, and then what else these need; and how many are of the first kind.
    pub fn with_needed(&self, wanted: impl Iterator<Item = Name>) -> (Vec<Judged>, usize) {
        let mut found: Vec<Judged> = wanted.filter_map(|f| self.function(&f)).collect();
        let wanted: FxSet<Name> = found.iter().map(|d| d.decl().name().clone()).collect();
        let needed = self.used_by(found.iter().map(Judged::decl)).into_iter();
        found.extend(needed.filter(|d| !wanted.contains(d.decl().name())));
        (found, wanted.len())
    }

    /// The constant `d` of another module's, with the names that its functions have here.
    pub fn constant(&self, d: &Decl) -> Option<Arc<Decl>> {
        let used = calls(d);
        let comes = |f: &Name| self.calls_no_symbol(f) || self.function(f).is_some();
        used.iter().all(comes).then(|| Arc::new(self.as_here(d)))
    }

    /// Those of `here` that the functions `all` come to by their calls.
    pub fn used_by<'d>(&self, all: impl Iterator<Item = &'d Arc<Decl>>) -> Vec<Judged> {
        let here = self.here.borrow();
        let mut todo: Vec<Name> = all.flat_map(|d| calls(d)).collect();
        let mut seen: FxSet<Name> = FxSet::default();
        let mut used = Vec::new();
        while let Some(f) = todo.pop() {
            if let Some(d) = here.get(&f)
                && seen.insert(f)
            {
                todo.extend(calls(d.decl()));
                used.push(d.clone());
            }
        }
        used
    }

    /// `d` calling other modules' functions by their names here.
    fn as_here(&self, d: &Decl) -> Decl {
        let mut d = d.clone();
        d.map_callees(&|f, _| match self.calls_no_symbol(f) {
            true => f.clone(),
            false => name_here(f),
        });
        d
    }

    /// `f` and all that it calls, if every one of them can be here.
    fn with_what_it_needs(&self, f: &Name) -> Option<Vec<Arc<Decl>>> {
        let (mut all, mut todo) = (Vec::new(), vec![f.clone()]);
        let mut seen: FxSet<Name> = todo.iter().cloned().collect();
        while let Some(f) = todo.pop() {
            let d = self.code(&f).filter(|_| all.len() < MAX_COPIES)?;
            for g in calls(&d) {
                if !self.calls_no_symbol(&g) && seen.insert(g.clone()) {
                    todo.push(g);
                }
            }
            all.push(d);
        }
        Some(all)
    }

    /// Whether code that calls `f`, or reads it, calls nothing by a name that a user's C code can have: it has the instructions of that function of `lean.h`, which call nothing but the runtime's, or an object asks
    /// for it by slean's own name, or it's a constant that the code has the number of (spec 046 FR11).
    pub fn calls_no_symbol(&self, f: &Name) -> bool {
        let constant = |c: &Name| self.env.constant(c);
        scalar_const::is_a_number(f, &constant, &|f| self.env.signature(f))
            || self.env.signature(f).is_some_and(|d| {
                let is_the_runtimes = |(c, at): (&str, At)| match at {
                    // (not `Float.sqrt`: the C library's function does a part of it)
                    At::Inline(_) => crate::c_types::in_header(c).is_some(),
                    At::Here(_) => abi::is_asked_for_apart(c),
                };
                d.in_lean().is_some()
                    || crate::native::c_function(&d, None).is_some_and(is_the_runtimes)
            })
    }

    /// The code of `f`, if it can be here as far as its own goes. Of Lean's library that's `Init`'s and `Std`'s alone: in the place of `Lean`'s and `Lake`'s functions slean runs Rust. So it does for some of
    /// `Init`'s, which the library's own code asks the runtime for. A constant is its module's: there's one of it.
    fn code(&self, f: &Name) -> Option<Arc<Decl>> {
        let d = self.env.signature(f)?;
        let has_code = d.ext().is_none() && !d.params().is_empty();
        let by = ["Init", "Std"].map(Name::from_dotted);
        let is_compiled = |m: Name| by.iter().any(|by| by.is_prefix_of(&m));
        let is_compiled =
            || !self.env.stock_links(f) || self.env.declared_in(f).is_some_and(is_compiled);
        // (nothing else has a name of these: not one that the environment declares, nor the copy of another function)
        let is_free = || {
            let is_ours =
                |p| matches!(p, slean_base::names::Part::Str(s) if s.starts_with("_slean_"));
            !f.parts().any(is_ours) && self.env.signature(&name_here(f)).is_none()
        };
        if !has_code
            || !is_compiled()
            || !is_free()
            || runtime_computes::of_the_runtime(f).is_some()
        {
            return None;
        }
        let d = self.env.body(f)?;
        // spec 015 FR97
        d.binds_once().ok()?;
        let Decl::Fdecl { body, .. } = &*d else {
            return None;
        };
        (count(body) <= MAX_INSTRS).then_some(d)
    }
}

/// What `d` calls or closes over, and the constants that it reads.
fn calls(d: &Decl) -> Vec<Name> {
    let mut all = Vec::new();
    if let Decl::Fdecl { body, .. } = d {
        body.callees(&mut all);
    }
    all
}
