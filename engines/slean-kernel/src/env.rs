//! The environment: constants by name, with the order in which they were declared.

use slean_base::hash::table::FxHashMap;
use slean_base::sync::OnceLock;
use slean_term::decl::*;
use slean_term::*;

/// A constant of the environment, as [`Env::get`] finds it.
#[derive(Clone, Copy, Debug)]
pub struct Entry<'e> {
    /// The constant.
    pub info: &'e ConstantInfo,
    /// Its position in declaration order: a declaration checked at position `k` sees
    /// only constants of order `< k`.
    pub order: u32,
}

/// Where an entry's constant is: the export declaration of that index (an
/// [`ExportDecl::Constant`]), or the environment's own copy ([`OWNED`] set).
#[derive(Clone, Copy, Debug)]
struct Slot {
    at: u32,
    order: u32,
}

/// [`Slot::at`]: the constant is `owned[at & !OWNED]`. So an environment has fewer declarations and
/// constants than this ([`crate::build_env`] refuses more; spec 014 FR82).
pub(crate) const OWNED: u32 = 1 << 31;

/// The place `at` of a declaration or a constant, below [`OWNED`]. (The names of a store are fewer,
/// and a name is taken once.)
fn place(at: usize) -> u32 {
    slean_term::number(at, OWNED).expect("fewer than 2^31 declarations and constants")
}

/// The constants known to the kernel. The constants an export declares one by one are read in
/// place, from the declarations the environment was built from ([`Env::of_decls`]): copying them
/// held Mathlib's 739 K constants twice (78 MB of entries and 41 MB of their lists). Every other
/// constant (an inductive block's, one added later) is the environment's own.
#[derive(Default)]
pub struct Env<'d> {
    decls: &'d [ExportDecl],
    owned: Vec<ConstantInfo>,
    entries: Vec<Slot>,
    /// The entry of each name the dense index does not cover (ids from [`DENSE_NAMES`]).
    map: FxHashMap<NameId, u32>,
    /// The entry of each name below `dense.len()` (`u32::MAX`: none), indexed by name id:
    /// a store's name ids are dense, so most lookups need no hashing.
    dense: Vec<u32>,
    /// What [`Env::own`] found.
    own: OnceLock<Vec<NameId>>,
}

/// The largest name id the dense index covers (larger and local ids use the map).
const DENSE_NAMES: u32 = 1 << 26;

impl<'d> Env<'d> {
    /// An empty environment.
    pub fn new() -> Env<'d> {
        Env::default()
    }

    /// An empty environment whose constants [`Env::add_decl`] reads from `decls`.
    pub fn of_decls(decls: &'d [ExportDecl]) -> Env<'d> {
        Env {
            decls,
            ..Env::default()
        }
    }

    /// The number of constants.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Whether there is no constant.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// The constant of slot `s`.
    #[inline]
    fn info(&self, s: Slot) -> &ConstantInfo {
        if s.at & OWNED != 0 {
            &self.owned[(s.at & !OWNED) as usize]
        } else {
            match &self.decls[s.at as usize] {
                ExportDecl::Constant(c) => c,
                ExportDecl::Inductive { .. } => unreachable!("a block's constants are owned"),
            }
        }
    }

    /// The entry of slot `i`.
    #[inline]
    fn entry(&self, i: u32) -> Entry<'_> {
        let s = self.entries[i as usize];
        Entry {
            info: self.info(s),
            order: s.order,
        }
    }

    /// Whether names `n` go to the dense index.
    #[inline]
    fn is_dense(n: NameId) -> bool {
        n.0 < DENSE_NAMES
    }

    /// The slot of the constant named `n`.
    #[inline]
    fn slot_of(&self, n: NameId) -> Option<u32> {
        if Self::is_dense(n) {
            let i = *self.dense.get(n.0 as usize)?;
            (i != u32::MAX).then_some(i)
        } else {
            self.map.get(&n).copied()
        }
    }

    /// The constant named `n`, whatever its order.
    #[inline]
    pub fn get(&self, n: NameId) -> Option<Entry<'_>> {
        self.slot_of(n).map(|i| self.entry(i))
    }

    /// Those of `names` that are a Lean release's own here, with all that they're made of ([`crate::own`]): found once, for whoever asks. The
    /// constants' names and terms are `st`'s.
    pub(crate) fn own(&self, st: &Frozen, names: &[NameId]) -> &[NameId] {
        (self.own).get_or_init(|| crate::own::own_of(st, self, names))
    }

    /// Records slot `s` for name `n`; false if the name is taken.
    fn push(&mut self, n: NameId, s: Slot) -> bool {
        if self.slot_of(n).is_some() {
            return false;
        }
        self.own = OnceLock::new();
        let i = place(self.entries.len());
        if Self::is_dense(n) {
            if self.dense.len() <= n.0 as usize {
                self.dense.resize(n.0 as usize + 1, u32::MAX);
            }
            self.dense[n.0 as usize] = i;
        } else {
            self.map.insert(n, i);
        }
        self.entries.push(s);
        true
    }

    /// Adds a constant; returns false if the name is taken.
    pub fn add(&mut self, info: ConstantInfo, order: u32) -> bool {
        let n = info.name();
        if self.slot_of(n).is_some() {
            return false;
        }
        let at = place(self.owned.len()) | OWNED;
        self.owned.push(info);
        self.push(n, Slot { at, order })
    }

    /// Adds the constant declaration `k` of [`Env::of_decls`]' declarations declares (an
    /// [`ExportDecl::Constant`]), read in place; returns false if the name is taken.
    pub fn add_decl(&mut self, k: usize, order: u32) -> bool {
        let ExportDecl::Constant(c) = &self.decls[k] else {
            unreachable!("declaration {k} declares one constant");
        };
        self.push(
            c.name(),
            Slot {
                at: place(k),
                order,
            },
        )
    }

    /// Replaces a constant in place (same name).
    pub fn replace(&mut self, info: ConstantInfo) {
        if let Some(i) = self.slot_of(info.name()) {
            let at = place(self.owned.len()) | OWNED;
            self.owned.push(info);
            self.entries[i as usize].at = at;
        }
    }

    /// Removes constant `n`: it is no longer found (its entry stays, out of reach). Whether it
    /// was there.
    pub fn hide(&mut self, n: NameId) -> bool {
        if Self::is_dense(n) {
            match self.dense.get_mut(n.0 as usize) {
                Some(slot) if *slot != u32::MAX => {
                    *slot = u32::MAX;
                    true
                }
                _ => false,
            }
        } else {
            self.map.remove(&n).is_some()
        }
    }

    /// Iterates over the constants in insertion order.
    pub fn iter(&self) -> impl Iterator<Item = Entry<'_>> {
        (0..self.entries.len() as u32)
            .map(|i| (i, self.entry(i)))
            .filter(|(i, e)| self.slot_of(e.info.name()) == Some(*i))
            .map(|(_, e)| e)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn axiom(n: u32, ty: ExprId) -> ConstantInfo {
        ConstantInfo::Axiom(AxiomVal {
            cval: ConstantVal {
                name: NameId(n),
                level_params: vec![],
                ty,
            },
            is_unsafe: false,
        })
    }

    /// spec 014 FR82: an export with as many declarations as places have no number is declined, one
    /// fewer is not, and no place past them is another's.
    #[test]
    fn a_declaration_past_the_last_place_is_declined() {
        let store = slean_term::Store::new();
        let decls: Vec<ExportDecl> = {
            use slean_term::TermsMut;
            let mut b = store.builder();
            let ty = b.mk_sort(slean_term::LevelId::ZERO);
            let names = ["a", "b", "c"].map(|s| b.mk_name_str(NameId::ANONYMOUS, s));
            names.map(|n| ExportDecl::Constant(axiom(n.0, ty))).to_vec()
        };
        let store = store.freeze();
        let env = crate::build_env_below(4, &store, &decls).expect("fewer than four");
        assert_eq!(env.len(), 3);
        let Err(e) = crate::build_env_below(3, &store, &decls) else {
            panic!("three are not fewer than three");
        };
        assert_eq!((e.decl, e.name.as_str()), (2, "c"));
        assert_eq!(e.error.failure(), crate::error::Failure::Decline);
        assert_eq!(place(OWNED as usize - 1), OWNED - 1);
        for past in [OWNED as usize, 1 << 32] {
            std::panic::catch_unwind(|| place(past)).expect_err("no place");
        }
    }

    /// spec 014 FR69, FR20: a declared constant is read in place from its declaration, an added one is
    /// the environment's own, a name is taken once, the anonymous one like any other, and a hidden
    /// constant is found no more (and its name is free again).
    #[test]
    fn constants_are_read_in_place_and_found_by_name() {
        let decls = vec![
            ExportDecl::Constant(axiom(5, ExprId(1))),
            ExportDecl::Constant(axiom(6, ExprId(2))),
        ];
        let mut env = Env::of_decls(&decls);
        assert!(env.add_decl(0, 0));
        assert!(env.add_decl(1, 1));
        assert!(!env.add(axiom(5, ExprId(3)), 2), "a name is taken once");
        assert!(env.get(NameId::ANONYMOUS).is_none());
        assert!(env.add(axiom(0, ExprId(4)), 2));
        assert!(!env.add(axiom(0, ExprId(4)), 3), "once");
        let e = env.get(NameId::ANONYMOUS).expect("the anonymous name");
        assert_eq!((e.info.cval().ty, e.order), (ExprId(4), 2));
        let e = env.get(NameId(6)).expect("declared");
        assert!(std::ptr::eq(
            e.info,
            match &decls[1] {
                ExportDecl::Constant(c) => c,
                _ => unreachable!(),
            }
        ));
        assert_eq!(e.order, 1);
        assert!(
            env.add(axiom(u32::MAX >> 1, ExprId(5)), 4),
            "a name past the dense index"
        );
        assert!(env.get(NameId(u32::MAX >> 1)).is_some());
        env.replace(axiom(6, ExprId(7)));
        assert_eq!(
            env.get(NameId(6)).map(|e| e.info.cval().ty),
            Some(ExprId(7))
        );
        assert!(env.hide(NameId(5)));
        assert!(env.get(NameId(5)).is_none());
        let names: Vec<u32> = env.iter().map(|e| e.info.name().0).collect();
        assert_eq!(names, vec![6, 0, u32::MAX >> 1]);
        assert!(
            env.add(axiom(5, ExprId(8)), 5),
            "a hidden name is free again"
        );
    }
}
