//! Which object each constraint of a solver's is that Lean's code has met, and which constraint each such object is (spec 027 FR81). A proof is
//! made once for each constraint, and Lean tells them by their addresses, so one is never two on the other side: an object is made for a
//! constraint once, and a constraint for an object once, each after those that it names.

use lean_obj::Obj;
use slean_meta_arena::grind::named::Names;
use slean_meta_arena::grind::shared::Table;

/// A solver, by the two forms that its constraints have.
pub(crate) trait Forms: Sized + 'static {
    /// A constraint of any kind.
    type Cnstr: Names;
    /// The same as Lean has it.
    type Lean: Clone;

    /// The object that `of` is.
    fn obj(of: &Self::Lean) -> &Obj;
    /// The constraints that its proof names.
    fn named(of: &Self::Lean) -> Vec<Self::Lean>;
    /// The constraint that `of` is, those that it names being known.
    fn made_of(known: &Known<Self>, of: &Self::Lean) -> Self::Cnstr;
    /// The object that `of` is, those that it names being known.
    fn object_of(known: &Known<Self>, of: &Self::Cnstr) -> Obj;
}

/// Which object each constraint is that Lean's code has met.
pub(crate) struct Known<S: Forms> {
    /// By the constraint's address.
    objs: Table<usize, (S::Cnstr, Obj)>,
    /// By the object's address.
    at: Table<usize, S::Cnstr>,
}

impl<S: Forms> Clone for Known<S> {
    fn clone(&self) -> Self {
        let (objs, at) = (self.objs.clone(), self.at.clone());
        Known { objs, at }
    }
}

impl<S: Forms> Default for Known<S> {
    fn default() -> Self {
        let (objs, at) = (Table::default(), Table::default());
        Known { objs, at }
    }
}

const BEFORE: &str = "a constraint is made after those that it names";

impl<S: Forms> Known<S> {
    /// Each object.
    pub(crate) fn objs(&self) -> impl Iterator<Item = &Obj> {
        self.objs.values().map(|(_, o)| o)
    }

    /// Each constraint that one of them is.
    pub(crate) fn cnstrs(&self) -> impl Iterator<Item = &S::Cnstr> {
        self.at.values()
    }

    /// The constraint that the object `o` is, which was made.
    pub(crate) fn cnstr_at(&self, o: &Obj) -> &S::Cnstr {
        self.cnstr_by_address(o.addr()).expect(BEFORE)
    }

    /// The constraint that the object at this address is, if it's one that was made.
    pub(crate) fn cnstr_by_address(&self, at: usize) -> Option<&S::Cnstr> {
        self.at.get(&at)
    }

    /// The object that the constraint at this address is, which Lean's code has met.
    pub(crate) fn object_at(&self, at: usize) -> &Obj {
        &self.objs.get(&at).expect(BEFORE).1
    }

    pub(crate) fn note(&mut self, c: S::Cnstr, o: Obj) {
        self.at.insert(o.addr(), c.clone());
        self.objs.insert(c.at(), (c, o));
    }

    /// The constraint that the object `of` is: made, with all that it names first, where it's a new one.
    pub(crate) fn cnstr(&mut self, of: S::Lean) -> &S::Cnstr {
        let mut todo = vec![of.clone()];
        while let Some(o) = todo.last().cloned() {
            if !self.at.contains_key(&S::obj(&o).addr()) {
                let named = S::named(&o).into_iter();
                let is_new = |c: &S::Lean| !self.at.contains_key(&S::obj(c).addr());
                let new: Vec<S::Lean> = named.filter(is_new).collect();
                if !new.is_empty() {
                    todo.extend(new);
                    continue;
                }
                self.note(S::made_of(self, &o), S::obj(&o).clone());
            }
            todo.pop();
        }
        self.cnstr_at(S::obj(&of))
    }

    /// The object that the constraint `of` is: made, with those of all that it names first, where Lean's code hasn't met it.
    pub(crate) fn object(&mut self, of: S::Cnstr) -> &Obj {
        let mut todo = vec![of.clone()];
        while let Some(c) = todo.last().cloned() {
            if !self.objs.contains_key(&c.at()) {
                let named = c.named().into_iter();
                let is_new = |c: &S::Cnstr| !self.objs.contains_key(&c.at());
                let new: Vec<S::Cnstr> = named.filter(is_new).collect();
                if !new.is_empty() {
                    todo.extend(new);
                    continue;
                }
                let o = S::object_of(self, &c);
                self.note(c, o);
            }
            todo.pop();
        }
        self.object_at(of.at())
    }
}

/// For each kind of a solver's the constraint that an object is, and the object that a constraint is: made before; or, by the second two names, now.
macro_rules! kinds {
    ($($kind:ident: $lean:ty, $cnstr:ty, $at:ident $obj:ident $(, $of:ident $lean_of:ident)?;)*) => {
        impl Known { $(
            fn $at(&self, o: &$lean) -> $cnstr {
                match self.cnstr_at(o.obj()) {
                    Cnstr::$kind(c) => Arc::clone(c),
                    _ => unreachable!("an object of another type"),
                }
            }

            fn $obj(&self, c: &$cnstr) -> $lean {
                <$lean>::cast_ref(self.object_at(Arc::as_ptr(c).addr())).clone()
            }

            $(
                #[doc = concat!("The constraint that the object `o` is, a `", stringify!($kind), "`.")]
                pub(crate) fn $of(&mut self, o: &$lean) -> $cnstr {
                    self.cnstr(Lean::$kind(o.clone()));
                    self.$at(o)
                }

                #[doc = concat!("The object that the constraint `c` is, a `", stringify!($kind), "`.")]
                pub(crate) fn $lean_of(&mut self, c: &$cnstr) -> $lean {
                    <$lean>::cast_ref(self.object(Cnstr::$kind(Arc::clone(c)))).clone()
                }
            )?
        )* }
    };
}
pub(crate) use kinds;
