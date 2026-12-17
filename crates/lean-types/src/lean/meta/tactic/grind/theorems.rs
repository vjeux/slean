//! Lean module `Lean.Meta.Tactic.Grind.Theorems`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Meta.Grind.Origin")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <Origin as OriginApi>::decl(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous()))]
pub enum Origin {
    Decl {
        decl_name: crate::init::prelude::Name,
    },
    Fvar {
        fvar_id: crate::lean::expr::FVarId,
    },
    Stx {
        id: crate::init::prelude::Name,
        r#ref: crate::init::prelude::Syntax,
    },
    Local {
        id: crate::init::prelude::Name,
    },
}

#[lean_obj::lean_struct("Lean.Meta.Grind.TheoremLike")]
pub struct TheoremLike<T0> {
    get_symbols: lean_obj::Obj,
    set_symbols: lean_obj::Obj,
    get_origin: lean_obj::Obj,
    get_proof: lean_obj::Obj,
    get_level_params: lean_obj::Obj,
}

#[lean_obj::lean_struct(
    "Lean.Meta.Grind.Theorems",
    ctor = "_private.Lean.Meta.Tactic.Grind.Theorems.0.Lean.Meta.Grind.Theorems.mk"
)]
pub struct Theorems<T0> {
    smap: lean_obj::Obj,
    origins: lean_obj::Obj,
    erased: lean_obj::Obj,
    omap: lean_obj::Obj,
}

/// `Hash`/`Eq` of [`Origin`] from Lean's instances (spec 026 FR8).
impl lean_obj::HashEq for kinds::Origin {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        lean_glue::instances::l_Lean_Meta_Grind_instHashableOrigin___lam__0(o)
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        lean_glue::instances::l_Lean_Meta_Grind_instBEqOrigin___lam__0(a, b)
    }
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Origin;
    pub struct TheoremLike<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Theorems<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
