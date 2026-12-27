//! Metadata maps (`Lean.KVMap`) and the syntax trees they may contain.
//!
//! The kernel ignores metadata, but the olean reader and writer need every field to
//! round-trip `.olean` files exactly.

use crate::hash;
use crate::ids::*;

/// A natural number inside metadata: inline when it fits in 64 bits.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum NatValue {
    /// Below 2^64.
    Small(u64),
    /// At least 2^64.
    Big(NatId),
}

/// `Lean.DataValue`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum DataValue {
    /// `ofString`
    String(StrId),
    /// `ofBool`
    Bool(bool),
    /// `ofName`
    Name(NameId),
    /// `ofNat`
    Nat(NatValue),
    /// `ofInt`: `mag`, or `-mag` when `neg`.
    Int {
        /// Whether the value is negative.
        neg: bool,
        /// Its absolute value.
        mag: NatValue,
    },
    /// `ofSyntax`
    Syntax(SyntaxId),
    /// No value of Lean's, so that no file and no program can hold one: the whole map is an object of Lean's
    /// that the term's reader keeps (spec 014 FR84, spec 027 FR20).
    Kept(Kept),
}

/// A metadata map that a term's reader keeps.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Kept {
    /// Whose table it's in.
    pub by: Keeper,
    /// The object's number there.
    pub object: u64,
    /// The number of the first object met that Lean's `==` takes for this one: it leaves out where a syntax
    /// stands in the source. The kernel compares these, and gives back the object.
    pub like: u64,
}

impl Kept {
    /// The first one of those that are like this one.
    pub fn first(self) -> Kept {
        Kept {
            object: self.like,
            ..self
        }
    }
}

/// Whose table the numbers of a [`Kept`] are of.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Keeper {
    /// The kernel bridge's, which reads declarations.
    Declarations,
    /// The native Meta engine's, which reads a question.
    Question,
}

/// `Lean.KVMap`: an association list from names to values.
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub struct KVMap(pub Vec<(NameId, DataValue)>);

/// `Substring`: a string with start and stop byte positions.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Substring {
    /// The underlying string.
    pub str: StrId,
    /// Start byte position.
    pub start: u64,
    /// Stop byte position.
    pub stop: u64,
}

/// `Lean.SourceInfo`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum SourceInfo {
    /// `original leading pos trailing endPos`
    Original {
        /// Whitespace and comments before the token.
        leading: Substring,
        /// Start position.
        pos: u64,
        /// Whitespace and comments after the token.
        trailing: Substring,
        /// End position.
        end_pos: u64,
    },
    /// `synthetic pos endPos canonical`
    Synthetic {
        /// Start position.
        pos: u64,
        /// End position.
        end_pos: u64,
        /// The `canonical` flag.
        canonical: bool,
    },
    /// `none`
    None,
}

/// `Lean.Syntax.Preresolved`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Preresolved {
    /// `namespace ns`
    Namespace(NameId),
    /// `decl n fields`
    Decl(NameId, Vec<StrId>),
}

/// `Lean.Syntax`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum SyntaxNode {
    /// `missing`
    Missing,
    /// `node info kind args`
    Node {
        /// Source information.
        info: SourceInfo,
        /// The syntax kind.
        kind: NameId,
        /// The children.
        args: Vec<SyntaxId>,
    },
    /// `atom info val`
    Atom {
        /// Source information.
        info: SourceInfo,
        /// The atom.
        val: StrId,
    },
    /// `ident info rawVal val preresolved`
    Ident {
        /// Source information.
        info: SourceInfo,
        /// The identifier as written.
        raw_val: Substring,
        /// The identifier as a name.
        val: NameId,
        /// Pre-resolved global names.
        preresolved: Vec<Preresolved>,
    },
}

/// Content hashes of the objects metadata refers to.
pub trait ContentHashes {
    /// Lean's `Name.hash` of a name.
    fn name_hash(&self, n: NameId) -> u64;
    /// A string's hash.
    fn str_hash(&self, s: StrId) -> u64;
    /// A big natural's hash.
    fn nat_hash(&self, n: NatId) -> u64;
    /// A syntax node's hash ([`syntax_hash`]).
    fn syntax_hash(&self, s: SyntaxId) -> u64;
}

fn nat_value_hash(v: NatValue, h: &impl ContentHashes) -> u64 {
    match v {
        NatValue::Small(x) => crate::node::nat_small_hash(x),
        NatValue::Big(id) => h.nat_hash(id),
    }
}

fn data_value_hash(v: &DataValue, h: &impl ContentHashes) -> u64 {
    match v {
        DataValue::String(s) => hash::hash1(1, h.str_hash(*s)),
        DataValue::Bool(b) => hash::hash1(2, u64::from(*b)),
        DataValue::Name(n) => hash::hash1(3, h.name_hash(*n)),
        DataValue::Nat(n) => hash::hash1(4, nat_value_hash(*n, h)),
        DataValue::Int { neg, mag } => hash::hash2(5, u64::from(*neg), nat_value_hash(*mag, h)),
        DataValue::Syntax(s) => hash::hash1(6, h.syntax_hash(*s)),
        DataValue::Kept(Kept { by, object, like }) => hash::hash3(7, *by as u64, *object, *like),
    }
}

/// A metadata map's hash, from the hashes of what it holds ([`ContentHashes`]).
pub fn kvmap_hash(m: &KVMap, h: &impl ContentHashes) -> u64 {
    hash::list_hash(
        0x4b56,
        m.0.iter()
            .map(|(k, v)| hash::fold(h.name_hash(*k), data_value_hash(v, h))),
    )
}

fn substring_hash(s: &Substring, h: &impl ContentHashes) -> u64 {
    hash::hash3(7, h.str_hash(s.str), s.start, s.stop)
}

fn info_hash(i: &SourceInfo, h: &impl ContentHashes) -> u64 {
    match i {
        SourceInfo::Original {
            leading,
            pos,
            trailing,
            end_pos,
        } => hash::hash5(
            8,
            substring_hash(leading, h),
            *pos,
            substring_hash(trailing, h),
            *end_pos,
            0,
        ),
        SourceInfo::Synthetic {
            pos,
            end_pos,
            canonical,
        } => hash::hash3(9, *pos, *end_pos, u64::from(*canonical)),
        SourceInfo::None => hash::hash1(10, 0),
    }
}

/// A syntax node's hash, from the hashes of what it holds ([`ContentHashes`]).
pub fn syntax_hash(s: &SyntaxNode, h: &impl ContentHashes) -> u64 {
    match s {
        SyntaxNode::Missing => hash::hash1(11, 0),
        SyntaxNode::Node { info, kind, args } => hash::hash3(
            12,
            info_hash(info, h),
            h.name_hash(*kind),
            hash::list_hash(13, args.iter().map(|a| h.syntax_hash(*a))),
        ),
        SyntaxNode::Atom { info, val } => hash::hash2(14, info_hash(info, h), h.str_hash(*val)),
        SyntaxNode::Ident {
            info,
            raw_val,
            val,
            preresolved,
        } => hash::hash4(
            15,
            info_hash(info, h),
            substring_hash(raw_val, h),
            h.name_hash(*val),
            hash::list_hash(
                16,
                preresolved.iter().map(|p| match p {
                    Preresolved::Namespace(n) => hash::hash1(17, h.name_hash(*n)),
                    Preresolved::Decl(n, fs) => hash::hash2(
                        18,
                        h.name_hash(*n),
                        hash::list_hash(19, fs.iter().map(|f| h.str_hash(*f))),
                    ),
                }),
            ),
        ),
    }
}
