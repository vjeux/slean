//! Lean module `Std.Http.Protocol.H1.Input`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_enum("Std.Http.Protocol.H1.LineKind")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(default = LineKind::RequestLine)]
pub enum LineKind {
    RequestLine,
    StatusLine,
    FieldLine,
    ObsFold,
    ChunkSize,
}

#[lean_obj::lean_struct("Std.Http.Protocol.H1.LineScan")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(borrowed(Repr))]
#[lean(default =<LineScan as LineScanApi>:: mk (LineKind::RequestLine, lean_obj::Nat::from_u64 (0), false, lean_obj::Nat::from_u64 (0), Phase::Opaque, lean_obj::Nat::from_u64 (0), lean_obj::Nat::from_u64 (0)))]
pub struct LineScan {
    #[lean(scalar = u8)]
    kind: LineKind,
    tries: lean_obj::Nat,
    active: bool,
    scanned: lean_obj::Nat,
    #[lean(scalar = u8)]
    phase: Phase,
    count: lean_obj::Nat,
    exts: lean_obj::Nat,
}

#[lean_obj::lean_enum("Std.Http.Protocol.H1.LineScan.Phase")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(default = Phase::Opaque)]
pub enum Phase {
    Opaque,
    ReqLead,
    ReqLeadCR,
    ReqMethod,
    ReqTarget,
    ReqVersion,
    StVersion,
    StCode,
    StReason,
    FieldStart,
    FieldName,
    FieldOws,
    FieldValue,
    FieldTrail,
    ChunkZeros,
    ChunkDigits,
    ChunkExtStart,
    ChunkBws,
    ChunkSemi,
    ChunkName,
    ChunkNameWs,
    ChunkEqWs,
    ChunkToken,
    ChunkQuoted,
    ChunkEscape,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct LineScan;
}
