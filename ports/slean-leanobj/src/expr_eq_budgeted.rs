//! Port of Lean v4.37's budgeted expression equality (`src/kernel/expr_eq_fn.cpp`,
//! `budgeted_expr_eq_fn`; Copyright Microsoft Corporation and Lean FRO, Apache 2.0):
//! `lean_expr_eqv_budgeted` and `lean_expr_equal_budgeted`, structural equality that gives up once
//! it has visited `budget` nodes. The result is a `Lean.LBool`: `false` (0), `true` (1) or
//! `undef` (2, the budget ran out). As the C++ notes, pointer sharing can decide whether a
//! comparison finishes within the budget, so callers treat exhaustion as inconclusive. What it
//! consumes is added to the heartbeats when it ends.

use crate::abi::add_heartbeats;
use crate::level::level_eq;
use crate::obj::*;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use slean_base::hash::table::FxHashSet;

lean_obj::import! {
    /// `DataValue.beqExp` (`src/Lean/Data/KVMap.lean`): owned arguments.
    fn lean_data_value_beq(a: ObjRef, b: ObjRef) -> bool = "lean_data_value_beq";
}

/// lean.h's `LeanMPZ`, the tag of a big number object.
const LEAN_MPZ: u8 = 250;

/// `Lean.LBool.false`.
pub const FALSE: u8 = 0;
/// `Lean.LBool.true`.
pub const TRUE: u8 = 1;
/// `Lean.LBool.undef`: the budget ran out.
pub const EXHAUSTED: u8 = 2;

/// C++ `budgeted_expr_eq_fn<CompareBinderInfo>`.
struct BudgetedEq<const COMPARE_BINDER_INFO: bool> {
    cache: FxHashSet<(usize, usize)>,
    initial: usize,
    remaining: usize,
    exhausted: bool,
}

impl<const COMPARE_BINDER_INFO: bool> BudgetedEq<COMPARE_BINDER_INFO> {
    fn new(budget: usize) -> Self {
        BudgetedEq {
            cache: FxHashSet::default(),
            initial: budget,
            remaining: budget,
            exhausted: false,
        }
    }

    /// Whether the pair of shared subterms was compared already (C++ `check_cache`).
    fn check_cache(&mut self, a: &Expr, b: &Expr) -> bool {
        if !a.is_shared() || !b.is_shared() {
            return false;
        }
        !self.cache.insert((a.obj().addr(), b.obj().addr()))
    }

    /// Takes `n` from the budget, or records exhaustion (C++ `consume`).
    fn consume(&mut self, n: usize) -> bool {
        if n > self.remaining {
            self.exhausted = true;
            return false;
        }
        self.remaining -= n;
        true
    }

    /// Charges an object's whole unfolded tree: a constructor's object fields, an array's
    /// elements, a string's bytes (its terminating NUL included, as `lean_string_size`), a big
    /// number's limb bytes; any other runtime object exhausts the budget (C++ `charge_payload`).
    fn charge_payload(&mut self, o: &Obj) -> bool {
        if o.is_scalar() {
            return true;
        }
        if let Some(c) = o.ctor() {
            let fields = c.own_fields();
            if !self.consume(fields.len()) {
                return false;
            }
            return fields.iter().all(|f| self.charge_payload(f));
        }
        if o.is_array() {
            let a = LArray::<Obj>::cast_ref(o);
            if !self.consume(a.len()) {
                return false;
            }
            return a.iter().all(|e| self.charge_payload(e));
        }
        if o.is_string() {
            return self.consume(LString::cast_ref(o).as_bytes().len() + 1);
        }
        if o.tag() == Some(LEAN_MPZ) {
            let limbs = Nat::cast_ref(o).limbs().map_or(0, <[u64]>::len);
            return self.consume(limbs * 8);
        }
        self.exhausted = true;
        false
    }

    /// C++ `string_eq`: equal pointers, or equal sizes and then bytes, charged by their number.
    fn string_eq(&mut self, a: &Obj, b: &Obj) -> bool {
        if a.ptr_eq(b) {
            return true;
        }
        let (a, b) = (
            LString::cast_ref(a).as_bytes(),
            LString::cast_ref(b).as_bytes(),
        );
        if a.len() != b.len() {
            return false;
        }
        self.consume(a.len()) && a == b
    }

    /// C++ `data_value_eq`: a `DataValue` (`ofString` 0, `ofBool`, `ofName`, `ofNat`, `ofInt`,
    /// `ofSyntax` 5); strings by `string_eq`, syntax charged by both unfolded trees first
    /// (`Syntax.structEq` revisits shared nodes), the others by `DataValue.beqExp`.
    fn data_value_eq(&mut self, a: &Obj, b: &Obj) -> bool {
        if a.ptr_eq(b) {
            return true;
        }
        let (ka, kb) = (a.ctor_tag(), b.ctor_tag());
        if ka != kb {
            return false;
        }
        match ka {
            0 => self.string_eq(a.field(0), b.field(0)),
            5 => {
                self.charge_payload(a)
                    && self.charge_payload(b)
                    && lean_data_value_beq(a.clone(), b.clone())
            }
            _ => lean_data_value_beq(a.clone(), b.clone()),
        }
    }

    /// C++ `mdata_eq`: the `KVMap`s' `(Name × DataValue)` lists, one unit per entry pair.
    fn mdata_eq(&mut self, a: &Obj, b: &Obj) -> bool {
        let (mut it1, mut it2) = (a, b);
        while !it1.is_scalar() && !it2.is_scalar() {
            if it1.ptr_eq(it2) {
                return true;
            }
            if !self.consume(1) {
                return false;
            }
            let (e1, e2) = (it1.field(0), it2.field(0));
            if !name_eq(e1.field(0), e2.field(0)) || !self.data_value_eq(e1.field(1), e2.field(1)) {
                return false;
            }
            it1 = it1.field(1);
            it2 = it2.field(1);
        }
        it1.is_scalar() && it2.is_scalar()
    }

    /// C++ `literal_eq`: `natVal` (tag 0) by value, `strVal` (tag 1) by `string_eq`.
    fn literal_eq(&mut self, a: &Obj, b: &Obj) -> bool {
        if a.ctor_tag() != b.ctor_tag() {
            return false;
        }
        if a.ctor_tag() == 1 {
            self.string_eq(a.field(0), b.field(0))
        } else {
            nat_eq(a.field(0), b.field(0))
        }
    }

    fn apply(&mut self, a: &Expr, b: &Expr, root: bool) -> bool {
        if a.ptr_eq(b) {
            return true;
        }
        if a.hash() != b.hash() {
            return false;
        }
        if a.kind() != b.kind() {
            return false;
        }
        match a.kind() {
            ExprKind::BVar => return nat_eq(a.bvar_idx(), b.bvar_idx()),
            ExprKind::Lit => return self.literal_eq(a.lit_value(), b.lit_value()),
            ExprKind::MVar => return name_eq(a.mvar_name(), b.mvar_name()),
            ExprKind::FVar => return name_eq(a.fvar_name(), b.fvar_name()),
            ExprKind::Sort => {
                return level_eq(Level::of(a.sort_level()), Level::of(b.sort_level()));
            }
            _ => {}
        }
        if !root && self.check_cache(a, b) {
            return true;
        }
        if !self.consume(1) {
            return false;
        }
        match a.kind() {
            ExprKind::BVar | ExprKind::Lit | ExprKind::MVar | ExprKind::FVar | ExprKind::Sort => {
                unreachable!()
            }
            ExprKind::MData => {
                self.apply(a.mdata_expr(), b.mdata_expr(), false)
                    && self.mdata_eq(a.mdata_data(), b.mdata_data())
            }
            ExprKind::Proj => {
                self.apply(a.proj_expr(), b.proj_expr(), false)
                    && name_eq(a.proj_sname(), b.proj_sname())
                    && nat_eq(a.proj_idx(), b.proj_idx())
            }
            ExprKind::Const => {
                name_eq(a.const_name(), b.const_name())
                    && levels_eq(a.const_levels(), b.const_levels())
            }
            ExprKind::App => {
                if !self.apply(a.app_arg(), b.app_arg(), false) {
                    return false;
                }
                let (mut curr_a, mut curr_b) = (a.app_fn(), b.app_fn());
                loop {
                    if curr_a.kind() != ExprKind::App {
                        break;
                    }
                    if curr_b.kind() != ExprKind::App {
                        return false;
                    }
                    if !self.consume(1) {
                        return false;
                    }
                    if !self.apply(curr_a.app_arg(), curr_b.app_arg(), false) {
                        return false;
                    }
                    curr_a = curr_a.app_fn();
                    curr_b = curr_b.app_fn();
                }
                self.apply(curr_a, curr_b, false)
            }
            ExprKind::Lambda | ExprKind::Pi => {
                self.apply(a.binding_domain(), b.binding_domain(), false)
                    && self.apply(a.binding_body(), b.binding_body(), false)
                    && (!COMPARE_BINDER_INFO || name_eq(a.binding_name(), b.binding_name()))
                    && (!COMPARE_BINDER_INFO || a.binding_info() == b.binding_info())
            }
            ExprKind::Let => {
                self.apply(a.let_type(), b.let_type(), false)
                    && self.apply(a.let_value(), b.let_value(), false)
                    && self.apply(a.let_body(), b.let_body(), false)
                    && a.let_nondep() == b.let_nondep()
                    && (!COMPARE_BINDER_INFO || name_eq(a.let_name(), b.let_name()))
            }
        }
    }

    fn run(mut self, a: &Expr, b: &Expr) -> u8 {
        if self.apply(a, b, true) {
            TRUE
        } else if self.exhausted {
            EXHAUSTED
        } else {
            FALSE
        }
    }
}

impl<const COMPARE_BINDER_INFO: bool> Drop for BudgetedEq<COMPARE_BINDER_INFO> {
    fn drop(&mut self) {
        let consumed = self.initial - self.remaining;
        if consumed > 0 {
            add_heartbeats(consumed as u64);
        }
    }
}

/// C++ `compare(levels, levels, ==)`.
fn levels_eq(l1: &ObjRef, l2: &ObjRef) -> bool {
    let (mut it1, mut it2) = (list_iter(l1), list_iter(l2));
    loop {
        match (it1.next(), it2.next()) {
            (Some(a), Some(b)) => {
                if !level_eq(Level::of(a), Level::of(b)) {
                    return false;
                }
            }
            (None, None) => return true,
            _ => return false,
        }
    }
}

/// v4.37's `lean_expr_eqv_budgeted a b budget` (`Expr.eqvBudgeted`): alpha equivalence within
/// `budget`, an `LBool`.
pub fn expr_eqv_budgeted(a: &Expr, b: &Expr, budget: usize) -> u8 {
    BudgetedEq::<false>::new(budget).run(a, b)
}

/// v4.37's `lean_expr_equal_budgeted a b budget`: also compares binder names and infos.
pub fn expr_equal_budgeted(a: &Expr, b: &Expr, budget: usize) -> u8 {
    BudgetedEq::<true>::new(budget).run(a, b)
}
