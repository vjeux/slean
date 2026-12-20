//! Lean module `Lean.Fmt.FmtM.Attribute`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Fmt.BacktrackableState", trivial)]
#[derive(LeanInhabited)]
#[lean(default =<BacktrackableState as BacktrackableStateApi>:: mk (< crate::lean_std::data::hash_map::basic::HashMap<crate::lean::syntax::Range, crate::Prod<lean_obj::LArray<lean_obj::Nat>, crate::Boxed<RangeKind>>> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::lean::syntax::Range, crate::Prod<lean_obj::LArray<lean_obj::Nat>, crate::Boxed<RangeKind>>>>:: mk (< crate::lean_std::data::d_hash_map::basic::DHashMap<crate::lean::syntax::Range, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::lean::syntax::Range, lean_obj::Obj>>:: mk (< crate::lean_std::data::d_hash_map::raw_def::Raw<crate::lean::syntax::Range, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::lean::syntax::Range, lean_obj::Obj>>:: mk (lean_obj::Nat::from_u64 (0), lean_obj::LArray::from_vec (vec ! [< crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::lean::syntax::Range, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::lean::syntax::Range, lean_obj::Obj>>:: nil () ; 16]))))))]
pub struct BacktrackableState {
    tags: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::syntax::Range,
        crate::Prod<lean_obj::LArray<lean_obj::Nat>, crate::Boxed<RangeKind>>,
    >,
}

#[lean_obj::lean_struct("Lean.Fmt.Comment")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(default =<Comment as CommentApi>:: mk (< Kind as crate::derive::Inhabited>:: default_value () ,<Placement as crate::derive::Inhabited>:: default_value () ,<crate::lean::syntax::Range as crate::derive::Inhabited>:: default_value () ,<crate::lean::syntax::Range as crate::derive::Inhabited>:: default_value () ,<Whitespace as crate::derive::Inhabited>:: default_value () ,<lean_obj::LArray<lean_obj::LString>>:: new (), false))]
pub struct Comment {
    #[lean(scalar = u8)]
    kind: Kind,
    #[lean(scalar = u8)]
    placement: Placement,
    original_token_range: crate::lean::syntax::Range,
    original_whitespace_range: crate::lean::syntax::Range,
    #[lean(scalar = u8)]
    original_whitespace_kind: Whitespace,
    content: lean_obj::LArray<lean_obj::LString>,
    empty_line_before: bool,
}

#[lean_obj::lean_enum("Lean.Fmt.Comment.Kind")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(default = Kind::LineComment)]
pub enum Kind {
    LineComment,
    BlockComment,
}

#[lean_obj::lean_enum("Lean.Fmt.Comment.Placement")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(default = Placement::AfterToken)]
pub enum Placement {
    AfterToken,
    OnLineBeforeToken,
}

#[lean_obj::lean_enum("Lean.Fmt.Comment.Whitespace")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(default = Whitespace::Leading)]
pub enum Whitespace {
    Leading,
    Trailing,
}

#[lean_obj::lean_struct("Lean.Fmt.FormattedWhitespace")]
#[derive(LeanRepr)]
pub struct FormattedWhitespace {
    formatted_leading_ranges: lean_obj::LArray<crate::lean::syntax::Range>,
    formatted_trailing_ranges: lean_obj::LArray<crate::lean::syntax::Range>,
}

#[lean_obj::lean_struct("Lean.Fmt.Conditional")]
pub struct Conditional {
    if_tk: crate::init::prelude::Syntax,
    cond: TaggedDoc,
    then_tk: crate::init::prelude::Syntax,
    then_body: crate::init::prelude::Syntax,
    else_ifs: lean_obj::LArray<ElseIf>,
    #[lean("elseTk?")]
    else_tk_q: crate::Option<crate::init::prelude::Syntax>,
    #[lean("elseBody?")]
    else_body_q: crate::Option<crate::init::prelude::Syntax>,
}

#[lean_obj::lean_struct("Lean.Fmt.Conditional.ElseIf")]
pub struct ElseIf {
    else_tk: crate::init::prelude::Syntax,
    if_tk: crate::init::prelude::Syntax,
    cond: TaggedDoc,
    then_tk: crate::init::prelude::Syntax,
    body: crate::init::prelude::Syntax,
}

#[lean_obj::lean_struct("Lean.Fmt.InfixOperation")]
#[derive(LeanInhabited)]
#[lean(default =<InfixOperation as InfixOperationApi>:: mk (false, false ,<crate::Option<InfixOperationPrecs> as crate::OptionApi<_>>:: none () ,<crate::lean_std::data::hash_set::basic::HashSet<crate::init::prelude::Name> as crate::lean_std::data::hash_set::basic::HashSetApi<crate::init::prelude::Name>>:: mk (< crate::lean_std::data::hash_map::basic::HashMap<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::init::prelude::Name, lean_obj::Obj>>:: mk (< crate::lean_std::data::d_hash_map::basic::DHashMap<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::init::prelude::Name, lean_obj::Obj>>:: mk (< crate::lean_std::data::d_hash_map::raw_def::Raw<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::init::prelude::Name, lean_obj::Obj>>:: mk (lean_obj::Nat::from_u64 (0), lean_obj::LArray::from_vec (vec ! [< crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::init::prelude::Name, lean_obj::Obj>>:: nil () ; 16])))))))]
pub struct InfixOperation {
    sparse: bool,
    separate_final_operand: bool,
    #[lean("precs?")]
    precs_q: crate::Option<InfixOperationPrecs>,
    extended_chain_kinds:
        crate::lean_std::data::hash_set::basic::HashSet<crate::init::prelude::Name>,
}

#[lean_obj::lean_enum("Lean.Fmt.InfixOperationAssociativity")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(default = InfixOperationAssociativity::Left)]
pub enum InfixOperationAssociativity {
    Left,
    Right,
    Middle,
}

#[lean_obj::lean_struct("Lean.Fmt.InfixOperationPrecs")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(default =<InfixOperationPrecs as InfixOperationPrecsApi>:: mk (lean_obj::Nat::from_u64 (0), lean_obj::Nat::from_u64 (0), lean_obj::Nat::from_u64 (0)))]
pub struct InfixOperationPrecs {
    prec: lean_obj::Nat,
    lhs_prec: lean_obj::Nat,
    rhs_prec: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Fmt.MissingChoiceResolution", trivial)]
pub struct MissingChoiceResolution {
    alternative_kinds: lean_obj::LArray<crate::init::prelude::Name>,
}

#[lean_obj::lean_struct("Lean.Fmt.MissingFormatter", trivial)]
pub struct MissingFormatter {
    kind: crate::init::prelude::Name,
}

#[lean_obj::lean_struct("Lean.Fmt.PartialFormatter")]
pub struct PartialFormatter {
    stx: crate::init::prelude::Syntax,
    formatter_name: crate::init::prelude::Name,
}

#[lean_obj::lean_enum("Lean.Fmt.QuantifierBinders")]
pub enum QuantifierBinders {
    Binders {
        group: lean_obj::LArray<lean_obj::LArray<lean_obj::LArray<crate::init::prelude::Syntax>>>,
    },
    Pred {
        lhs: crate::init::prelude::Syntax,
        rhs: crate::init::prelude::TSyntax,
    },
}

#[lean_obj::lean_struct("Lean.Fmt.QuantifierHeadComponents")]
pub struct QuantifierHeadComponents {
    quantifier: crate::init::prelude::Syntax,
    binders: QuantifierBinders,
    #[lean("typeAscriptionTk?")]
    type_ascription_tk_q: crate::Option<crate::init::prelude::Syntax>,
    #[lean("type?")]
    type_q: crate::Option<crate::init::prelude::Syntax>,
    comma_tk: crate::init::prelude::Syntax,
}

#[lean_obj::lean_struct("Lean.Fmt.QuantifierComponents")]
pub struct QuantifierComponents {
    to_quantifier_head_components: QuantifierHeadComponents,
    body: crate::init::prelude::Syntax,
}

#[lean_obj::lean_enum("Lean.Fmt.RangeKind")]
#[derive(LeanInhabited)]
#[lean(default = RangeKind::Whitespace)]
pub enum RangeKind {
    Whitespace,
    Node,
    Text,
    Raw,
}

#[lean_obj::lean_struct("Lean.Fmt.State")]
pub struct State {
    to_backtrackable_state: BacktrackableState,
    share_common_state: lean_obj::Obj,
    fresh_tag_id: lean_obj::Nat,
    missing_formatters: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::syntax::Range,
        MissingFormatter,
    >,
    partial_formatters: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::syntax::Range,
        PartialFormatter,
    >,
    missing_choice_resolutions: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::syntax::Range,
        MissingChoiceResolution,
    >,
}

#[lean_obj::lean_struct("Lean.Fmt.TaggedDoc")]
#[derive(LeanInhabited)]
#[lean(default =<TaggedDoc as TaggedDocApi>:: mk (< crate::lean::fmt::core::basic::Doc<crate::lean::fmt::core::formatter::DefaultCost> as crate::lean::fmt::core::basic::DocApi<crate::lean::fmt::core::formatter::DefaultCost>>:: failure () ,<crate::List<MetaData> as crate::ListApi<_>>:: nil ()))]
pub struct TaggedDoc {
    doc: crate::lean::fmt::core::basic::Doc<crate::lean::fmt::core::formatter::DefaultCost>,
    meta_data: crate::List<MetaData>,
}

#[lean_obj::lean_struct("Lean.Fmt.TaggedDoc.MetaData")]
pub struct MetaData {
    v: lean_obj::Obj,
    propagate: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Fmt.CommentCollector.Context")]
pub struct CommentCollectorContext {
    env: crate::lean::environment::LeanEnvironment,
    opts: crate::lean::data::options::Options,
    line_infos: lean_obj::LArray<crate::lean::fmt::fmt_m::line_info::SyntaxLineInfo>,
}

#[lean_obj::lean_struct("Lean.Fmt.Context")]
pub struct FmtContext {
    env: crate::lean::environment::LeanEnvironment,
    text: crate::lean::data::position::FileMap,
    resolve_choice_node: lean_obj::Obj,
    opts: crate::lean::data::options::Options,
    line_infos: lean_obj::LArray<crate::lean::fmt::fmt_m::line_info::SyntaxLineInfo>,
}

#[lean_obj::lean_struct("Lean.Fmt.FmtProviderEntry")]
pub struct FmtProviderEntry {
    priority: lean_obj::Nat,
    provider: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Fmt.CommentCollectorEntry")]
pub struct CommentCollectorEntry {
    priority: lean_obj::Nat,
    collector: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct BacktrackableState;
    pub struct Comment;
    pub struct CommentCollectorContext;
    pub struct CommentCollectorEntry;
    pub struct Conditional;
    pub struct ElseIf;
    pub struct FmtContext;
    pub struct FmtProviderEntry;
    pub struct FormattedWhitespace;
    pub struct InfixOperation;
    pub struct InfixOperationPrecs;
    pub struct MissingChoiceResolution;
    pub struct MissingFormatter;
    pub struct PartialFormatter;
    pub struct QuantifierBinders;
    pub struct QuantifierComponents;
    pub struct QuantifierHeadComponents;
    pub struct State;
    pub struct TaggedDoc;
    pub struct MetaData;
}
