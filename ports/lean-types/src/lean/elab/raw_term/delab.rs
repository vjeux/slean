//! Lean module `Lean.Elab.RawTerm.Delab`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_enum("_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.Doc")]
#[derive(LeanInhabited)]
#[lean(default =<Doc as DocApi>:: empty ())]
pub enum Doc {
    Empty,
    Str { s: lean_obj::LString },
    Cat { a: Doc, b: Doc },
}

#[lean_obj::lean_struct("_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.Frame")]
#[derive(LeanInhabited)]
#[lean(default =<Frame as FrameApi>:: mk (< Doc as DocApi>:: empty () ,<Doc as DocApi>:: empty () ,<crate::Option<lean_obj::LString> as crate::OptionApi<_>>:: none () ,<crate::lean_std::data::hash_map::basic::HashMap<crate::lean::expr::Expr, lean_obj::LString> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::lean::expr::Expr, lean_obj::LString>>:: mk (< crate::lean_std::data::d_hash_map::basic::DHashMap<crate::lean::expr::Expr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::lean::expr::Expr, lean_obj::Obj>>:: mk (< crate::lean_std::data::d_hash_map::raw_def::Raw<crate::lean::expr::Expr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::lean::expr::Expr, lean_obj::Obj>>:: mk (lean_obj::Nat::from_u64 (0), lean_obj::LArray::from_vec (vec ! [< crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::lean::expr::Expr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::lean::expr::Expr, lean_obj::Obj>>:: nil () ; 16]))))))]
pub struct Frame {
    out: Doc,
    def_out: Doc,
    lead_kw: crate::Option<lean_obj::LString>,
    defs:
        crate::lean_std::data::hash_map::basic::HashMap<crate::lean::expr::Expr, lean_obj::LString>,
}

#[lean_obj::lean_enum("_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.LitPos")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(default =<LitPos as LitPosApi>:: r#const (lean_obj::Nat::from_u64 (0)))]
pub enum LitPos {
    Const { v: lean_obj::Nat },
    Param { p: lean_obj::Nat },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Doc;
    pub struct Frame;
    pub struct LitPos;
}
