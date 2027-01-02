//! spec 043 FR39: a reference cell that an initializer made (`initialize cache : IO.Ref …`) is known by the name of its constant, in whatever process: its address
//! is another one in each. A linter may keep something there for the linters of later commands, a table of what it has found out by then. So what a command's linters put into
//! one is kept as well, as what they say is, and a build that doesn't run them again puts it there.

use lean_obj::monad::LeanRef;
use lean_obj::{Obj, Shared};
use slean_base::names::Name;
use slean_base::sync::OnceLock;
use slean_record::Fp;
use std::collections::HashMap;

/// The values that initializers gave to constants, for the bound session, each with the constant's name: slean-ir-capi's, whose initializers ran (this crate is below it).
static VALUES: OnceLock<fn() -> Vec<(Obj, Name)>> = OnceLock::new();

/// Sets [`VALUES`], once a process.
pub fn ask_the_initializers_by(ask: fn() -> Vec<(Obj, Name)>) {
    let _ = VALUES.set(ask);
}

/// The cells that initializers made, and their locks, by the names of their constants: a constant's value, or a field of that (a `Std.Mutex` has one of each).
pub(crate) struct Cells {
    all: HashMap<Fp, Shared<Obj>>,
    names: HashMap<u64, Fp>,
}

/// What any cell is known as that's no constant's: a registry of Lean's own, and any other. Whoever has read one asks whether any such is written.
const LEANS: Fp = 1;
const ANOTHER: Fp = 0;

/// Whether nobody can tell the cell from others.
pub(crate) fn has_no_name(cell: Fp) -> bool {
    [LEANS, ANOTHER].contains(&cell)
}

fn without_a_name(at: u64) -> Fp {
    match slean_record::cells::is_builtin(at) {
        true => LEANS,
        false => ANOTHER,
    }
}

fn is_a_reference(o: &Obj) -> bool {
    LeanRef::<Obj>::new(o.clone()).is_some()
}

impl Cells {
    pub(crate) fn none() -> Cells {
        Cells {
            all: HashMap::new(),
            names: HashMap::new(),
        }
    }

    /// Those that there are now.
    pub(crate) fn now() -> Cells {
        let (mut all, mut names) = (HashMap::new(), HashMap::new());
        for (value, name) in VALUES.get().map_or_else(Vec::new, |ask| ask()) {
            // (a lock is an object of the runtime's own kind, as a condition variable and a solver are)
            let is_a_cell =
                |o: &Obj| is_a_reference(o) || o.tag() == Some(slean_rt::lean::LeanExternal as u8);
            let mut its = vec![(0, value.clone())];
            its.extend(
                value
                    .ctor()
                    .into_iter()
                    .flat_map(|c| (1..).zip(c.fields().iter().cloned())),
            );
            its.retain(|(_, o)| is_a_cell(o));
            if its.is_empty() {
                continue;
            }
            let name = slean_record::keyed::name_fp(&lean_types::names::object(&name));
            for (field, cell) in its {
                let field: u64 = field;
                let name = [&name.to_le_bytes()[..], &field.to_le_bytes()].concat();
                let name = slean_record::fp_bytes(&name);
                names.insert(cell.addr() as u64, name);
                all.insert(name, Shared::new(cell));
            }
        }
        Cells { all, names }
    }

    /// What the cell at the address `at` is known as.
    pub(crate) fn name(&self, at: u64) -> Fp {
        let its = self.names.get(&at).copied();
        its.unwrap_or_else(|| without_a_name(at))
    }

    /// Whether a command of this run has written it by now, or does so right now, or nobody knows it.
    pub(crate) fn is_written(&self, cell: Fp) -> bool {
        use slean_record::cells::{any_written_since, writes_of, written_since};
        if has_no_name(cell) {
            return any_written_since(|at| self.name(at) == cell);
        }
        let at = self.all.get(&cell);
        at.is_none_or(|at| {
            let at = at.get().addr() as u64;
            let [begun, ended] = writes_of(at);
            begun != ended || written_since(at) != 0
        })
    }

    /// What the cell holds.
    pub(crate) fn content(&self, cell: Fp) -> Option<Obj> {
        let cell = self.all.get(&cell)?.get().clone();
        Some(LeanRef::<Obj>::new(cell)?.get())
    }

    /// Whether the cell is known, and holds something: a lock doesn't.
    pub(crate) fn is_told(&self, cell: Fp) -> bool {
        self.all
            .get(&cell)
            .is_some_and(|its| is_a_reference(its.get()))
    }

    /// The cell itself.
    pub(crate) fn object(&self, cell: Fp) -> Option<Obj> {
        self.all.get(&cell).map(|cell| cell.get().clone())
    }

    /// Whether each of the cells `holds` what it should, and `too` says yes, all of it in one moment in which nobody else can read or write any of them; if so, each has what's said beside it from there on. (No where
    /// somebody else is at one of them right then, and another one is taken already: a program that waits for that one may have this one.)
    pub(crate) fn exchange(
        all: &[(Obj, Option<Obj>)],
        holds: &mut dyn FnMut(usize, &Obj) -> bool,
        too: &dyn Fn() -> bool,
    ) -> bool {
        fn from(
            at: usize,
            all: &[(Obj, Option<Obj>)],
            holds: &mut dyn FnMut(usize, &Obj) -> bool,
            too: &dyn Fn() -> bool,
        ) -> bool {
            let Some((cell, now)) = all.get(at) else {
                return too();
            };
            let mut is_so = false;
            if let Some(cell) = LeanRef::<Obj>::new(cell.clone()) {
                cell.exchange(at > 0, |was| {
                    is_so = holds(at, was) && from(at + 1, all, holds, too);
                    now.clone().filter(|_| is_so)
                });
            }
            is_so
        }
        from(0, all, holds, too)
    }
}
