//! spec 046 FR7: other modules' functions whose code an object has. What such a function calls by a name in C is what the linker found for its own module. The linker of this object can find something else by
//! that name: C code of the user's may have a function of it, which the one who wrote this module never called. So another module's code calls nothing of another module by its symbol here. What it calls comes
//! along, as a function of the object's own that has a name of its own ([`name_here`]), and so does what that one calls. What can't come, no code is taken that calls it.

use std::cell::RefCell;
use std::rc::Rc;
use std::sync::Arc;

use super::closure_spec::{MAX_COPIES, MAX_INSTRS, count};
use crate::abi;
use crate::code::{FxMap, FxSet};
use crate::jit::{JitEnv, runtime_computes};
use crate::name::Name;
use crate::native::At;
use crate::opt::judged::Judged;
use crate::opt::own;
use crate::types::*;

/// What a function of another module's that an object has is called there. It ends in `_boxed` exactly when `f` does, as a copy's name does ([`super::closure_spec`]).
fn name_here(f: &Name) -> Name {
    match f.last_str() {
        Some("_boxed") => f.prefix().str(HERE).str("_boxed"),
        _ => f.str(HERE),
    }
}

const HERE: &str = "_slean_here";

/// The function `f` of another module's as the object of that one has it, before others' code comes in there: with fields taken out of its objects and slots of its arrays emptied (spec 015 FR124, FR126, FR127). So a
/// copy of it copies nothing that it wouldn't.
pub fn as_its_own(env: &dyn JitEnv, f: &Name) -> Option<Arc<Decl>> {
    let given = Judged::given(env, f)?;
    // spec 015 FR97
    given.decl().binds_once().ok()?;
    let sigs = |f: &Name| Some(Rc::new(own::sig(&env.signature(f)?)));
    let taken = given.taken_out(&sigs, true).and_then(|(new, _)| new);
    Some(taken.map_or(given, |(new, _)| new).decl().clone())
}

/// The functions of other modules that an object can have.
pub struct OfOthers<'a> {
    env: &'a dyn JitEnv,
    /// Those asked for, with what each needs, by the names that they have here.
    here: RefCell<FxMap<Name, Arc<Decl>>>,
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
    pub fn function(&self, f: &Name) -> Option<Arc<Decl>> {
        if let Some(d) = self.here.borrow().get(f) {
            return Some(d.clone());
        }
        let known = self.known.borrow().get(f).copied();
        let comes = known.unwrap_or_else(|| {
            let all = self.with_what_it_needs(f);
            let comes = all.is_some();
            for d in all.into_iter().flatten() {
                let d = as_its_own(self.env, d.name()).unwrap_or(d);
                let mut new = self.as_here(&d);
                new.rename(name_here(d.name()));
                let name = new.name().clone();
                self.here.borrow_mut().insert(name, Arc::new(new));
            }
            self.known.borrow_mut().insert(f.clone(), comes);
            comes
        });
        comes.then(|| self.here.borrow()[&name_here(f)].clone())
    }

    /// The constant `d` of another module's, with the names that its functions have here.
    pub fn constant(&self, d: &Decl) -> Option<Arc<Decl>> {
        let used = calls(d);
        let comes = |f: &Name| self.calls_no_symbol(f) || self.function(f).is_some();
        used.iter().all(comes).then(|| Arc::new(self.as_here(d)))
    }

    /// Those of `here` that the functions `all` come to by their calls.
    pub fn used_by(&self, all: &[Arc<Decl>]) -> Vec<Arc<Decl>> {
        let here = self.here.borrow();
        let mut todo: Vec<Name> = all.iter().flat_map(|d| calls(d)).collect();
        let mut seen: FxSet<Name> = FxSet::default();
        let mut used = Vec::new();
        while let Some(f) = todo.pop() {
            if let Some(d) = here.get(&f)
                && seen.insert(f)
            {
                todo.extend(calls(d));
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

    /// Whether code that calls `f` calls nothing by a name that a user's C code can have: it has the instructions of that function of `lean.h`, which call nothing but the runtime's, or an object asks for it by
    /// slean's own name.
    fn calls_no_symbol(&self, f: &Name) -> bool {
        self.env.signature(f).is_some_and(|d| {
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
