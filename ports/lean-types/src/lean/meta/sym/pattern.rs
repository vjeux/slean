//! Lean module `Lean.Meta.Sym.Pattern`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Meta.Sym.MatchUnifyResult")]
pub struct MatchUnifyResult {
    us: crate::List<crate::lean::level::Level>,
    args: lean_obj::LArray<crate::lean::expr::Expr>,
    assigned_old: bool,
    unresolved_insts: lean_obj::LArray<crate::lean::expr::MVarId>,
}

#[lean_obj::lean_struct("Lean.Meta.Sym.Pattern")]
#[derive(LeanInhabited)]
#[lean(default = <Pattern as PatternApi>::mk(<crate::List<crate::init::prelude::Name> as crate::ListApi<_>>::nil(), <lean_obj::LArray<crate::lean::expr::Expr>>::new(), <crate::Option<crate::lean::meta::sym::sym_m::ProofInstInfo> as crate::OptionApi<_>>::none(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::data::assoc_list::AssocList<crate::init::prelude::Name, crate::lean::meta::sym::sym_m::ProofInstInfo> as crate::lean::data::assoc_list::AssocListApi<crate::init::prelude::Name, crate::lean::meta::sym::sym_m::ProofInstInfo>>::nil(), <crate::Option<lean_obj::LArray<crate::Boxed<bool>>> as crate::OptionApi<_>>::none()))]
pub struct Pattern {
    level_params: crate::List<crate::init::prelude::Name>,
    var_types: lean_obj::LArray<crate::lean::expr::Expr>,
    #[lean("varInfos?")]
    var_infos_q: crate::Option<crate::lean::meta::sym::sym_m::ProofInstInfo>,
    pattern: crate::lean::expr::Expr,
    fn_infos: crate::lean::data::assoc_list::AssocList<
        crate::init::prelude::Name,
        crate::lean::meta::sym::sym_m::ProofInstInfo,
    >,
    #[lean("checkTypeMask?")]
    check_type_mask_q: crate::Option<lean_obj::LArray<crate::Boxed<bool>>>,
}

#[lean_obj::lean_struct("_private.Lean.Meta.Sym.Pattern.0.Lean.Meta.Sym.DefEqM.Context")]
pub struct DefEqMContext {
    unify: bool,
    zeta_delta: bool,
    lctx_initial_next_index: lean_obj::Nat,
    mvars_new: lean_obj::LArray<crate::lean::expr::MVarId>,
    mvars_to_check_type: lean_obj::LArray<crate::lean::expr::MVarId>,
    mvar_counter_saved: lean_obj::Nat,
}

#[lean_obj::lean_enum("_private.Lean.Meta.Sym.Pattern.0.Lean.Meta.Sym.MkPreResultResult")]
#[lean(skip(Elim))]
pub enum MkPreResultResult {
    Failed,
    Success {
        mvars_to_check_type: lean_obj::LArray<crate::lean::expr::MVarId>,
        inst_m_vars: lean_obj::LArray<crate::lean::expr::MVarId>,
        new_m_vars: lean_obj::LArray<crate::lean::expr::MVarId>,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct MatchUnifyResult;
    pub struct Pattern;
    pub struct DefEqMContext;
    pub struct MkPreResultResult;
}
