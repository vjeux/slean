//! Port of Lean v4.36.0's `src/kernel/abstract.cpp` (Copyright Microsoft Corporation,
//! Apache 2.0): `Expr.abstract` and `abstractRange`, which replace free variables or
//! metavariables by loose bound variables (the inverse of `instantiate`).

use crate::obj::*;
use crate::replace::replace_keeping;
use lean_obj::{LArray, Nat, Value};
use lean_types::init::prelude::{Name, NameApi as _};
use slean_base::mem::{for_the_process, with_room};
use std::cell::RefCell;

/// Pooled generation-stamped open-addressed table mapping FVar name hash -> highest index in
/// `subst[..n]`. Built lazily only once an expression actually visits multiple FVar leaves with
/// `n > 8`, avoiding O(n) setup cost on small binder types in `mkLambdaFVars`/`mkForallFVars`.
struct AbstractTable {
    slots: Vec<(u64, u32, u32)>,
    generation: u32,
}

impl AbstractTable {
    fn new() -> Self {
        AbstractTable {
            slots: vec![(0, 0, 0); 64],
            generation: 1,
        }
    }

    fn reset(&mut self, needed_slots: usize) {
        if self.slots.len() < needed_slots {
            for_the_process(|| self.slots.resize(needed_slots, (0, 0, 0)));
            self.slots.fill((0, 0, 0));
            self.generation = 1;
            return;
        }
        self.generation = self.generation.wrapping_add(1);
        if self.generation == 0 {
            self.slots.fill((0, 0, 0));
            self.generation = 1;
        }
    }

    fn populate_fvars(&mut self, slice: &[Expr]) {
        let cap = (slice.len() * 2).next_power_of_two().max(64);
        self.reset(cap);
        let mask = self.slots.len() - 1;
        let live = self.generation;
        for (i, v) in slice.iter().enumerate().rev() {
            if v.kind() != ExprKind::FVar {
                continue;
            }
            let vn = v.fvar_name();
            let h = Name::cast_ref(vn).hash();
            let mut slot = (h as usize) & mask;
            loop {
                let (sh, sg, si) = self.slots[slot];
                if sg != live {
                    self.slots[slot] = (h, live, i as u32);
                    break;
                }
                if sh == h && name_eq(slice[si as usize].fvar_name(), vn) {
                    break;
                }
                slot = (slot + 1) & mask;
            }
        }
    }

    #[inline]
    fn find_fvar(&self, slice: &[Expr], m: &Expr, mn: &ObjRef) -> Option<usize> {
        let mask = self.slots.len() - 1;
        let live = self.generation;
        let h = Name::cast_ref(mn).hash();
        let mut slot = (h as usize) & mask;
        loop {
            let (sh, sg, si) = self.slots[slot];
            if sg != live {
                return None;
            }
            if sh == h {
                let v = &slice[si as usize];
                if v.ptr_eq(m) || name_eq(v.fvar_name(), mn) {
                    return Some(si as usize);
                }
            }
            slot = (slot + 1) & mask;
        }
    }
}

thread_local! {
    static ABSTRACT_TABLES: RefCell<Vec<AbstractTable>> = const { RefCell::new(Vec::new()) };
}

const POOLED_ABSTRACT_SLOTS: usize = 1 << 16;

#[cold]
#[inline(never)]
fn take_abstract_table() -> AbstractTable {
    ABSTRACT_TABLES
        .try_with(|p| p.borrow_mut().pop())
        .ok()
        .flatten()
        .unwrap_or_else(|| for_the_process(AbstractTable::new))
}

#[cold]
#[inline(never)]
fn return_abstract_table(t: AbstractTable) {
    if t.slots.len() <= POOLED_ABSTRACT_SLOTS {
        let _ = ABSTRACT_TABLES.try_with(|p| with_room(&mut *p.borrow_mut()).push(t));
    }
}

struct PooledTable(Option<AbstractTable>);
impl Drop for PooledTable {
    #[inline]
    fn drop(&mut self) {
        if let Some(t) = self.0.take() {
            return_abstract_table(t);
        }
    }
}

#[inline]
fn abstract_fvars_only(e: &Expr, n: usize, slice: &[Expr]) -> Expr {
    let mut table = PooledTable(None);
    let mut fvar_visits: u32 = 0;
    replace_keeping(
        e,
        |m: &Expr, _: u32| !m.has_fvar(),
        |m, offset| {
            if m.kind() != ExprKind::FVar {
                return None;
            }
            let mn = m.fvar_name();
            if n > 8 {
                fvar_visits += 1;
                if fvar_visits >= 3 {
                    let t = table.0.get_or_insert_with(|| {
                        let mut t = take_abstract_table();
                        t.populate_fvars(slice);
                        t
                    });
                    return t.find_fvar(slice, m, mn).map(|i| {
                        let idx = Nat::from_u64((offset as usize + n - i - 1) as u64).into_obj();
                        mk_bvar(&idx)
                    });
                }
            }
            let mut i = n;
            while i > 0 {
                i -= 1;
                let v = &slice[i];
                if v.kind() == ExprKind::FVar && (v.ptr_eq(m) || name_eq(v.fvar_name(), mn)) {
                    let idx = Nat::from_u64((offset as usize + n - i - 1) as u64).into_obj();
                    return Some(mk_bvar(&idx));
                }
            }
            None
        },
    )
}

/// C++ `lean_expr_abstract_core`: the first `n` entries of `subst` (fvars or mvars, outermost
/// first) become loose bound variables.
pub fn abstract_core(e: &Expr, n: usize, subst: &[Expr]) -> Expr {
    if n == 0 || (!e.has_fvar() && !e.has_mvar()) {
        return e.clone();
    }
    let slice = &subst[..n];
    // Fast path: `e` has no MVars -> never scan `slice` upfront and skip non-FVar subtrees.
    if !e.has_mvar() {
        return abstract_fvars_only(e, n, slice);
    }
    let mut has_f = false;
    let mut has_m = false;
    for v in slice {
        match v.kind() {
            ExprKind::FVar => has_f = true,
            ExprKind::MVar => has_m = true,
            _ => {}
        }
        if has_f && has_m {
            break;
        }
    }
    if (!has_f || !e.has_fvar()) && !has_m {
        return e.clone();
    }
    if !has_m {
        return abstract_fvars_only(e, n, slice);
    }
    // General case (MVar or mixed FVar/MVar substitution).
    let keep = |m: &Expr, _: u32| (!has_f || !m.has_fvar()) && !m.has_mvar();
    replace_keeping(e, keep, |m, offset| {
        let kind = m.kind();
        let fv = has_f && kind == ExprKind::FVar;
        let mv = kind == ExprKind::MVar;
        if fv || mv {
            let mut i = n;
            while i > 0 {
                i -= 1;
                let v = &slice[i];
                if (fv
                    && v.kind() == ExprKind::FVar
                    && (v.ptr_eq(m) || name_eq(v.fvar_name(), m.fvar_name())))
                    || (mv
                        && v.kind() == ExprKind::MVar
                        && (v.ptr_eq(m) || name_eq(v.mvar_name(), m.mvar_name())))
                {
                    let idx = Nat::from_u64((offset as usize + n - i - 1) as u64).into_obj();
                    return Some(mk_bvar(&idx));
                }
            }
            return None;
        }
        None
    })
}

// The C entries' functions (slean-frontend's `native fn` lines name them, and Rust callers call
// them directly).

/// `Expr.abstractRange e n subst`: the first `n` entries of `subst` (all of them for a big `n`).
pub fn abstract_range(e: &Expr, n: &Nat, subst: &LArray<Expr>) -> Expr {
    let s = subst.as_slice();
    abstract_core(e, n.cut().min(s.len()), s)
}

/// `Expr.abstract e subst`.
pub fn abstract_(e: &Expr, subst: &LArray<Expr>) -> Expr {
    let s = subst.as_slice();
    abstract_core(e, s.len(), s)
}
