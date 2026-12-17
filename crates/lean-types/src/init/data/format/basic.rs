//! Lean module `Init.Data.Format.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Std.Format")]
#[derive(LeanInhabited)]
#[lean(skip(Elim))]
#[lean(default = <Format as FormatApi>::nil())]
pub enum Format {
    Nil,
    Line,
    Align {
        force: bool,
    },
    Text(lean_obj::LString),
    Nest {
        indent: lean_obj::Int,
        f: Format,
    },
    Append(Format, Format),
    Group {
        #[lean("a._@._internal._hyg.0")]
        a0: Format,
        #[lean(scalar = u8)]
        behavior: FlattenBehavior,
    },
    Tag(lean_obj::Nat, Format),
}

#[lean_obj::lean_enum("Std.Format.FlattenAllowability")]
#[derive(LeanBEq)]
#[lean(skip(Elim))]
pub enum FlattenAllowability {
    Allow { fits: bool },
    Disallow,
}

#[lean_obj::lean_enum("Std.Format.FlattenBehavior")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(skip(Elim))]
#[lean(default = crate::init::data::format::basic::FlattenBehavior::AllOrNone)]
pub enum FlattenBehavior {
    AllOrNone,
    Fill,
}

#[lean_obj::lean_struct("Std.Format.MonadPrettyFormat")]
pub struct MonadPrettyFormat<T0> {
    push_output: lean_obj::Obj,
    push_newline: lean_obj::Obj,
    curr_column: T0,
    start_tag: lean_obj::Obj,
    end_tags: lean_obj::Obj,
}

#[lean_obj::lean_struct("Std.ToFormat", trivial)]
pub struct ToFormat<T0> {
    format: lean_obj::Obj,
}

#[lean_obj::lean_struct("_private.Init.Data.Format.Basic.0.Std.Format.SpaceResult")]
#[derive(LeanInhabited)]
#[lean(inst(Inhabited = "Std.Format.instInhabitedSpaceResult"))]
#[lean(default = <SpaceResult as SpaceResultApi>::mk(false, false, lean_obj::Nat::from_u64(0)))]
pub struct SpaceResult {
    found_line: bool,
    found_flattened_hard_line: bool,
    space: lean_obj::Nat,
}

#[lean_obj::lean_struct("_private.Init.Data.Format.Basic.0.Std.Format.WorkGroup")]
pub struct WorkGroup {
    fla: FlattenAllowability,
    #[lean(scalar = u8)]
    flb: FlattenBehavior,
    items: crate::List<WorkItem>,
}

#[lean_obj::lean_struct("_private.Init.Data.Format.Basic.0.Std.Format.WorkItem")]
pub struct WorkItem {
    f: Format,
    indent: lean_obj::Int,
    active_tags: lean_obj::Nat,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Format;
    pub struct FlattenAllowability;
    pub struct MonadPrettyFormat<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct ToFormat<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct SpaceResult;
    pub struct WorkGroup;
    pub struct WorkItem;
}
