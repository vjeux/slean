//! Lean module `Lean.Fmt.FmtM.Main`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Fmt.CommandRendering")]
pub struct CommandRendering {
    rendering: lean_obj::LString,
    units: lean_obj::LArray<RenderedUnit>,
}

#[lean_obj::lean_struct("Lean.Fmt.RenderedUnit")]
#[derive(LeanInhabited)]
#[lean(default =<RenderedUnit as RenderedUnitApi>:: mk (< crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>:: missing () ,<crate::init::prelude::PosRaw as crate::init::prelude::PosRawApi>:: mk (lean_obj::Nat::from_u64 (0)) ,<crate::init::prelude::PosRaw as crate::init::prelude::PosRawApi>:: mk (lean_obj::Nat::from_u64 (0))))]
pub struct RenderedUnit {
    input: crate::init::prelude::Syntax,
    start: crate::init::prelude::PosRaw,
    stop: crate::init::prelude::PosRaw,
}

#[lean_obj::lean_enum("Lean.Fmt.RenderingCheckFailure")]
#[derive(LeanInhabited)]
#[lean(default =<RenderingCheckFailure as RenderingCheckFailureApi>:: parse_error ())]
pub enum RenderingCheckFailure {
    ParseError,
    StopMismatch,
    UnitMismatch {
        unit: RenderedUnit,
        #[lean(scalar = u8)]
        mismatch: UnitMismatch,
    },
}

#[lean_obj::lean_enum("Lean.Fmt.UnitMismatch")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(default = UnitMismatch::TokenCrossesStart)]
pub enum UnitMismatch {
    TokenCrossesStart,
    TokenCrossesStop,
    NoNodeOrToken,
}

#[lean_obj::lean_struct("_private.Lean.Fmt.FmtM.Main.0.Lean.Fmt.SyntaxRanges")]
#[derive(LeanInhabited)]
#[lean(default =<SyntaxRanges as SyntaxRangesApi>:: mk (lean_obj::LArray::from_vec (vec ! []) ,<crate::lean_std::data::hash_map::basic::HashMap<crate::lean::syntax::Range, crate::init::prelude::Syntax> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::lean::syntax::Range, crate::init::prelude::Syntax>>:: mk (< crate::lean_std::data::d_hash_map::basic::DHashMap<crate::lean::syntax::Range, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::lean::syntax::Range, lean_obj::Obj>>:: mk (< crate::lean_std::data::d_hash_map::raw_def::Raw<crate::lean::syntax::Range, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::lean::syntax::Range, lean_obj::Obj>>:: mk (lean_obj::Nat::from_u64 (0), lean_obj::LArray::from_vec (vec ! [< crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::lean::syntax::Range, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::lean::syntax::Range, lean_obj::Obj>>:: nil () ; 16]))))))]
pub struct SyntaxRanges {
    tokens: lean_obj::LArray<crate::lean::syntax::Range>,
    nodes: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::syntax::Range,
        crate::init::prelude::Syntax,
    >,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CommandRendering;
    pub struct RenderedUnit;
    pub struct RenderingCheckFailure;
    pub struct SyntaxRanges;
}
