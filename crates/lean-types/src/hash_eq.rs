//! `Hash`/`Eq` of the key types' handles from Lean's own `Hashable`/`BEq` instances (spec 026
//! FR8), through lean-obj's `HashEq`: a Lean hash map shared with compiled code must place keys
//! where Lean does.

use crate::init::prelude::{Name, NameApi, NameView, kinds as prelude_kinds};
use crate::lean::expr::{ExprApi, kinds as expr_kinds};
use crate::lean::level::{LevelApi, kinds as level_kinds};
use lean_obj::{HashEq, LString, Lean, Nat, Obj, Value};

/// `Name.beq` (Init/Prelude.lean; C's `lean_name_eq` is lean.h-inline, so ported here): equal
/// hashes, then the components pairwise.
fn name_beq(a: &Name, b: &Name) -> bool {
    if a.ptr_eq(b) {
        return true;
    }
    if a.obj().is_scalar() || b.obj().is_scalar() {
        return a.obj().unbox().is_some() && a.obj().unbox() == b.obj().unbox();
    }
    if a.hash() != b.hash() {
        return false;
    }
    match (a.view(), b.view()) {
        (NameView::Str { pre: p1, str: s1 }, NameView::Str { pre: p2, str: s2 }) => {
            s1.as_str() == s2.as_str() && name_beq(p1, p2)
        }
        (NameView::Num { pre: p1, i: n1 }, NameView::Num { pre: p2, i: n2 }) => {
            n1 == n2 && name_beq(p1, p2)
        }
        _ => false,
    }
}

impl HashEq for prelude_kinds::Name {
    fn lean_hash(o: &Obj) -> u64 {
        // `instance : Hashable Name := ⟨Name.hash⟩`: the cached hash (anonymous hashes to 1723).
        match o.unbox() {
            Some(_) => 1723,
            None => Name::cast_ref(o).hash(),
        }
    }
    fn lean_beq(a: &Obj, b: &Obj) -> bool {
        name_beq(Name::cast_ref(a), Name::cast_ref(b))
    }
}

impl HashEq for level_kinds::Level {
    fn lean_hash(o: &Obj) -> u64 {
        // `Level.hash u = u.data.hash`, the low 32 bits of the cached data.
        Lean::<level_kinds::Level>::cast_ref(o).data() as u32 as u64
    }
    fn lean_beq(a: &Obj, b: &Obj) -> bool {
        lean_glue::instances::lean_level_eq(a, b)
    }
}

impl HashEq for expr_kinds::Expr {
    fn lean_hash(o: &Obj) -> u64 {
        // `Expr.hash e = e.data.hash`.
        Lean::<expr_kinds::Expr>::cast_ref(o).data() as u32 as u64
    }
    fn lean_beq(a: &Obj, b: &Obj) -> bool {
        lean_glue::instances::lean_expr_eqv(a, b)
    }
}

impl HashEq for expr_kinds::MVarId {
    fn lean_hash(o: &Obj) -> u64 {
        lean_glue::instances::l_Lean_instHashableMVarId_hash(o)
    }
    fn lean_beq(a: &Obj, b: &Obj) -> bool {
        lean_glue::instances::l_Lean_instBEqMVarId_beq(a, b)
    }
}

impl HashEq for expr_kinds::FVarId {
    fn lean_hash(o: &Obj) -> u64 {
        lean_glue::instances::l_Lean_instHashableFVarId_hash(o)
    }
    fn lean_beq(a: &Obj, b: &Obj) -> bool {
        lean_glue::instances::l_Lean_instBEqFVarId_beq(a, b)
    }
}

#[allow(dead_code)]
fn _uses(_: &LString, _: &Nat) {}
