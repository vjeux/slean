//! Constants loaded on demand (spec 014 FR15): a worker whose environment does not hold a
//! constant a check names asks its [`EnvLoader`] for it, the first time in a session, and
//! keeps the answer to the end of the session. The kernel on `addDecl` decodes from Lean's
//! environment only the constants a check touches, into the worker's overlay.

use std::cell::{Cell, OnceCell};

use slean_term::decl::ConstantInfo;
use slean_term::{ExprId, Local, NameId};

/// Where the constants an environment does not hold come from.
pub trait EnvLoader {
    /// Whether the loader can serve anything: false only for [`NoLoader`], whose workers
    /// compile every loading path out.
    const LOADS: bool = true;

    /// The constant named `name`, its terms interned into `local` (the worker's overlay,
    /// cleared with its session): `Ok(None)` when there is no such constant, `Err` when it
    /// cannot be loaded (the check then declines).
    fn load(&self, name: NameId, local: &mut Local<'_>) -> Result<Option<ConstantInfo>, String>;

    /// The value of the definition, theorem or opaque constant `name` that [`EnvLoader::load`]
    /// returned without one (`ExprId::NONE`), interned into `local`: asked the first time a
    /// check in a session unfolds it (a check that only needs a constant's type never asks).
    /// `Err` when it cannot be loaded: the check then declines.
    fn value(&self, name: NameId, local: &mut Local<'_>) -> Result<ExprId, String> {
        let _ = (name, local);
        Err("the loader keeps no values apart".into())
    }

    /// A token for constant `name`, one [`EnvLoader::load`] returned this session, that stays
    /// the same while it is the same constant: equal tokens mean the same constant, elaborated
    /// once in an environment that holds everything it depends on, so what a computation found
    /// from it in an earlier check still holds (spec 014 FR23). `None` (the default): the loader
    /// cannot vouch for it, and nothing found from it is carried to a later check.
    fn serial(&self, name: NameId) -> Option<u64> {
        let _ = name;
        None
    }
    /// spec 014 FR43: the value the compiled code of the constant `name` computes, for Lean
    /// v4.34.1's in-kernel native reduction (`reduce_native`, src/kernel/type_checker.cpp): a `Bool`
    /// for `Lean.reduceBool name`, a `Nat` for `Lean.reduceNat name` (`nat`). The names in `local`
    /// are the worker's. The default: no compiled code to run (an export's check, the arena): no
    /// verdict.
    fn eval_native(
        &self,
        name: NameId,
        nat: bool,
        local: &Local<'_>,
    ) -> Result<NativeValue, NativeError> {
        let _ = (name, nat, local);
        Err(NativeError::Unavailable(
            "no compiled code to run for `Lean.reduceBool` or `Lean.reduceNat`".into(),
        ))
    }

    /// The constants of the file the current check loaded (its imports' excepted, which
    /// [`EnvLoader::serial`] fixes for the process), each with its [`EnvLoader::serial`]: what a
    /// value the check keeps for later ones may have been computed from, besides the constant
    /// itself (spec 014 FR23, FR77). A later check uses the value only while every one of them is
    /// still the constant it was. `None` (the default) when the loader cannot vouch for one of
    /// them: nothing the check found is carried to a later check.
    fn loaded_locals(&self) -> Option<Vec<(NameId, u64)>> {
        None
    }

    /// Whether constant `name` of the current check's environment is still the one
    /// [`EnvLoader::loaded_locals`] gave `serial` for in an earlier check, asked without loading
    /// it (spec 014 FR77): a kept value's dependency the current check has not needed yet. Names
    /// are read in `local` (the worker's overlay). The default: never.
    fn holds(&self, name: NameId, serial: u64, local: &Local<'_>) -> bool {
        let _ = (name, serial, local);
        false
    }
}

/// What a constant's compiled code computed ([`EnvLoader::eval_native`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NativeValue {
    /// The value of `Lean.reduceBool c`.
    Bool(bool),
    /// The value of `Lean.reduceNat c`.
    Nat(num_bigint::BigUint),
}

/// Why a native evaluation gave no value ([`EnvLoader::eval_native`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NativeError {
    /// Lean's kernel refuses the declaration with this message (`Kernel.Exception.other`): the
    /// interpreter's error, or "type checker failure, unexpected result value for 'Lean.reduceBool'".
    Refused(String),
    /// No compiled code to run here: the check declines.
    Unavailable(String),
}

/// Loads nothing: the environment holds every constant (`slean check`, the arena,
/// `leanchecker`).
#[derive(Clone, Copy, Debug, Default)]
pub struct NoLoader;

impl EnvLoader for NoLoader {
    const LOADS: bool = false;

    fn load(&self, _: NameId, _: &mut Local<'_>) -> Result<Option<ConstantInfo>, String> {
        Ok(None)
    }
}

/// A loader and the constants it loaded, kept for as long as the workers that borrow it
/// ([`crate::nbe::Worker::with_loader`]) hand out references to them. A constant loaded
/// again in a later session is stored again: its terms are that session's overlay terms.
pub struct Loading<L> {
    loader: L,
    arena: ConstArena,
}

impl<L: EnvLoader> Loading<L> {
    /// `loader`, with room for what it loads.
    pub fn new(loader: L) -> Loading<L> {
        Loading {
            loader,
            arena: ConstArena::new(),
        }
    }

    /// The loader.
    pub fn loader(&self) -> &L {
        &self.loader
    }

    /// The number of constants loaded so far.
    pub fn loaded(&self) -> usize {
        self.arena.len()
    }

    /// Stores `c` (a declaration a worker checks, decoded into its overlay).
    pub(crate) fn hold(&self, c: ConstantInfo) -> &ConstantInfo {
        self.arena.alloc(c)
    }

    /// Loads `name` into `local` and stores it.
    pub(crate) fn load(
        &self,
        name: NameId,
        local: &mut Local<'_>,
    ) -> Result<Option<&ConstantInfo>, String> {
        Ok(self.loader.load(name, local)?.map(|c| self.arena.alloc(c)))
    }
}

/// The constants a record names that lookups reach from it: an inductive's constructors and
/// block, a constructor's inductive, a recursor's block and its rules' constructors. A worker
/// with a loader makes sure of them with the record, whether it loaded it or its environment
/// holds it (a loader may have stored the record alone).
/// The constants of a declaration, as the environment holds them.
pub(crate) fn constants_of(d: &slean_term::decl::ExportDecl) -> Vec<ConstantInfo> {
    match d {
        slean_term::decl::ExportDecl::Constant(c) => vec![c.clone()],
        slean_term::decl::ExportDecl::Inductive { types, ctors, recs } => types
            .iter()
            .cloned()
            .map(ConstantInfo::Induct)
            .chain(ctors.iter().cloned().map(ConstantInfo::Ctor))
            .chain(recs.iter().cloned().map(ConstantInfo::Rec))
            .collect(),
    }
}

pub fn related(c: &ConstantInfo) -> Vec<NameId> {
    match c {
        ConstantInfo::Induct(v) => v.ctors.iter().chain(&v.all).copied().collect(),
        ConstantInfo::Ctor(v) => vec![v.induct],
        ConstantInfo::Rec(v) => v
            .all
            .iter()
            .copied()
            .chain(v.rules.iter().map(|x| x.ctor))
            .collect(),
        _ => Vec::new(),
    }
}

/// A [`Loading`] as slean-meta-arena's `Checker` keeps it (whatever the loader's type).
pub trait DynLoading {
    /// [`EnvLoader::load`].
    fn load_info(
        &self,
        name: NameId,
        local: &mut Local<'_>,
    ) -> Result<Option<ConstantInfo>, String>;
    /// [`EnvLoader::value`].
    fn load_value(&self, name: NameId, local: &mut Local<'_>) -> Result<ExprId, String>;
}

impl<L: EnvLoader> DynLoading for Loading<L> {
    fn load_info(
        &self,
        name: NameId,
        local: &mut Local<'_>,
    ) -> Result<Option<ConstantInfo>, String> {
        self.loader.load(name, local)
    }

    fn load_value(&self, name: NameId, local: &mut Local<'_>) -> Result<ExprId, String> {
        self.loader.value(name, local)
    }
}

/// Append-only storage: an entry is never moved or dropped before the arena, so references
/// to it last as long as the arena's borrow.
struct ConstArena {
    head: Block,
}

/// A block of slots, and the next, twice as large, once it is full.
struct Block {
    slots: Box<[OnceCell<ConstantInfo>]>,
    used: Cell<usize>,
    next: OnceCell<Box<Block>>,
}

impl Block {
    fn new(n: usize) -> Block {
        Block {
            slots: (0..n).map(|_| OnceCell::new()).collect(),
            used: Cell::new(0),
            next: OnceCell::new(),
        }
    }
}

impl ConstArena {
    fn new() -> ConstArena {
        ConstArena {
            head: Block::new(64),
        }
    }

    fn alloc(&self, c: ConstantInfo) -> &ConstantInfo {
        let mut b = &self.head;
        loop {
            let i = b.used.get();
            if i < b.slots.len() {
                b.used.set(i + 1);
                let slot = &b.slots[i];
                // A slot is filled once: `used` moved past it.
                return match slot.set(c) {
                    Ok(()) => slot.get().expect("the slot just filled"),
                    Err(_) => unreachable!("a used slot"),
                };
            }
            let n = b.slots.len() * 2;
            b = b.next.get_or_init(|| Box::new(Block::new(n)));
        }
    }

    fn len(&self) -> usize {
        let mut n = 0;
        let mut b = Some(&self.head);
        while let Some(x) = b {
            n += x.used.get();
            b = x.next.get().map(|x| &**x);
        }
        n
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use slean_term::ExprId;
    use slean_term::decl::{AxiomVal, ConstantVal};

    fn axiom(n: u32) -> ConstantInfo {
        ConstantInfo::Axiom(AxiomVal {
            cval: ConstantVal {
                name: NameId(n),
                level_params: Vec::new(),
                ty: ExprId(n),
            },
            is_unsafe: false,
        })
    }

    /// spec 014 FR15: what a loader loaded stays where it was stored however many
    /// constants follow (references to it stay valid as long as the arena).
    #[test]
    fn loaded_constants_stay_where_they_were_stored() {
        let arena = ConstArena::new();
        let refs: Vec<&ConstantInfo> = (0..1000).map(|i| arena.alloc(axiom(i))).collect();
        assert_eq!(arena.len(), 1000);
        for (i, c) in refs.iter().enumerate() {
            assert_eq!(c.name(), NameId(i as u32));
            assert_eq!(c.cval().ty, ExprId(i as u32));
        }
    }
}
