//! Constants as Lean's environment stores them (`Lean.ConstantInfo`): the one set of types for them.
//!
//! `N` is a name, `E` a term and `C` a count. In a store they're its ids and 32 bits. Whoever reads a file takes its
//! counts in 64 bits ([`crate::decl::ConstantInfo`] with `C = u64`), so that a number no store holds is refused where
//! it's compared, and none is cut on the way.

use crate::ids::*;

/// The fields every constant has (`Lean.ConstantVal`).
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct ConstantVal<N = NameId, E = ExprId> {
    /// The constant's name.
    pub name: N,
    /// Its universe parameters.
    pub level_params: Vec<N>,
    /// Its type.
    pub ty: E,
}

/// `Lean.ReducibilityHints`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ReducibilityHints {
    /// Never unfolded by lazy delta reduction before regular definitions.
    Opaque,
    /// Always unfolded first.
    Abbrev,
    /// Unfolded by height: higher heights first.
    Regular(u32),
}

/// `Lean.DefinitionSafety`, numbered as in Lean.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum DefinitionSafety {
    /// `unsafe`
    Unsafe = 0,
    /// Ordinary definitions.
    Safe = 1,
    /// `partial`
    Partial = 2,
}

/// `Lean.QuotKind`, numbered as in Lean.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum QuotKind {
    /// `Quot`
    Type = 0,
    /// `Quot.mk`
    Ctor = 1,
    /// `Quot.lift`
    Lift = 2,
    /// `Quot.ind`
    Ind = 3,
}

impl DefinitionSafety {
    /// The one that Lean numbers `b`.
    pub const fn from_u8(b: u8) -> Option<DefinitionSafety> {
        Some(match b {
            0 => DefinitionSafety::Unsafe,
            1 => DefinitionSafety::Safe,
            2 => DefinitionSafety::Partial,
            _ => return None,
        })
    }
}

impl QuotKind {
    /// The one that Lean numbers `b`.
    pub const fn from_u8(b: u8) -> Option<QuotKind> {
        Some(match b {
            0 => QuotKind::Type,
            1 => QuotKind::Ctor,
            2 => QuotKind::Lift,
            3 => QuotKind::Ind,
            _ => return None,
        })
    }
}

/// `Lean.AxiomVal`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct AxiomVal<N = NameId, E = ExprId> {
    /// Name, universe parameters and type.
    pub cval: ConstantVal<N, E>,
    /// `unsafe axiom`
    pub is_unsafe: bool,
}

/// `Lean.DefinitionVal`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct DefinitionVal<N = NameId, E = ExprId> {
    /// Name, universe parameters and type.
    pub cval: ConstantVal<N, E>,
    /// The body.
    pub value: E,
    /// How eagerly to unfold it.
    pub hints: ReducibilityHints,
    /// Safety.
    pub safety: DefinitionSafety,
    /// The names of the mutual block it belongs to.
    pub all: Vec<N>,
}

/// `Lean.TheoremVal`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct TheoremVal<N = NameId, E = ExprId> {
    /// Name, universe parameters and type.
    pub cval: ConstantVal<N, E>,
    /// The proof.
    pub value: E,
    /// The names of the mutual block it belongs to.
    pub all: Vec<N>,
}

/// `Lean.OpaqueVal`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct OpaqueVal<N = NameId, E = ExprId> {
    /// Name, universe parameters and type.
    pub cval: ConstantVal<N, E>,
    /// The value (never unfolded).
    pub value: E,
    /// `unsafe opaque`
    pub is_unsafe: bool,
    /// The names of the mutual block it belongs to.
    pub all: Vec<N>,
}

/// `Lean.QuotVal`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct QuotVal<N = NameId, E = ExprId> {
    /// Name, universe parameters and type.
    pub cval: ConstantVal<N, E>,
    /// Which of the four quotient constants this is.
    pub kind: QuotKind,
}

/// `Lean.InductiveVal`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct InductiveVal<N = NameId, E = ExprId, C = u32> {
    /// Name, universe parameters and type.
    pub cval: ConstantVal<N, E>,
    /// Number of parameters.
    pub num_params: C,
    /// Number of indices.
    pub num_indices: C,
    /// The types of the mutual block.
    pub all: Vec<N>,
    /// The constructors, in order.
    pub ctors: Vec<N>,
    /// Number of auxiliary types for nested occurrences.
    pub num_nested: C,
    /// Whether the type is recursive.
    pub is_rec: bool,
    /// `unsafe inductive`
    pub is_unsafe: bool,
    /// Whether a constructor has a field that is a function returning the type.
    pub is_reflexive: bool,
}

/// `Lean.ConstructorVal`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct ConstructorVal<N = NameId, E = ExprId, C = u32> {
    /// Name, universe parameters and type.
    pub cval: ConstantVal<N, E>,
    /// The inductive type.
    pub induct: N,
    /// Index among the type's constructors.
    pub cidx: C,
    /// Number of parameters.
    pub num_params: C,
    /// Number of fields.
    pub num_fields: C,
    /// `unsafe`
    pub is_unsafe: bool,
}

/// `Lean.RecursorRule`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct RecursorRule<N = NameId, E = ExprId, C = u32> {
    /// The constructor.
    pub ctor: N,
    /// Number of fields of the constructor.
    pub nfields: C,
    /// The right-hand side.
    pub rhs: E,
}

/// `Lean.RecursorVal`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct RecursorVal<N = NameId, E = ExprId, C = u32> {
    /// Name, universe parameters and type.
    pub cval: ConstantVal<N, E>,
    /// The types of the mutual block.
    pub all: Vec<N>,
    /// Number of parameters.
    pub num_params: C,
    /// Number of indices.
    pub num_indices: C,
    /// Number of motives.
    pub num_motives: C,
    /// Number of minor premises.
    pub num_minors: C,
    /// Computation rules, one per constructor.
    pub rules: Vec<RecursorRule<N, E, C>>,
    /// Whether K-like reduction applies.
    pub k: bool,
    /// `unsafe`
    pub is_unsafe: bool,
}

impl ConstructorVal {
    /// How many arguments the constructor takes: a sum of counts the record states, which 32 bits may not hold
    /// (spec 014 FR82).
    pub fn arity(&self) -> usize {
        self.num_params as usize + self.num_fields as usize
    }
}

impl RecursorVal {
    /// `Lean.RecursorVal.getFirstIndexIdx`: how many arguments come before the indices. A sum of
    /// counts the record states, which 32 bits may not hold (spec 014 FR82).
    pub fn first_index_idx(&self) -> usize {
        self.num_params as usize + self.num_motives as usize + self.num_minors as usize
    }

    /// `Lean.RecursorVal.getMajorIdx`: the position of the major premise.
    pub fn major_idx(&self) -> usize {
        self.first_index_idx() + self.num_indices as usize
    }
}

/// `Lean.ConstantInfo`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum ConstantInfo<N = NameId, E = ExprId, C = u32> {
    /// An axiom.
    Axiom(AxiomVal<N, E>),
    /// A definition.
    Defn(DefinitionVal<N, E>),
    /// A theorem.
    Thm(TheoremVal<N, E>),
    /// An opaque constant.
    Opaque(OpaqueVal<N, E>),
    /// One of the quotient constants.
    Quot(QuotVal<N, E>),
    /// An inductive type.
    Induct(InductiveVal<N, E, C>),
    /// A constructor.
    Ctor(ConstructorVal<N, E, C>),
    /// A recursor.
    Rec(RecursorVal<N, E, C>),
}

impl<N, E, C> ConstantInfo<N, E, C> {
    /// Name, universe parameters and type.
    pub fn cval(&self) -> &ConstantVal<N, E> {
        match self {
            ConstantInfo::Axiom(v) => &v.cval,
            ConstantInfo::Defn(v) => &v.cval,
            ConstantInfo::Thm(v) => &v.cval,
            ConstantInfo::Opaque(v) => &v.cval,
            ConstantInfo::Quot(v) => &v.cval,
            ConstantInfo::Induct(v) => &v.cval,
            ConstantInfo::Ctor(v) => &v.cval,
            ConstantInfo::Rec(v) => &v.cval,
        }
    }

    /// The constant's name.
    pub fn name(&self) -> N
    where
        N: Copy,
    {
        self.cval().name
    }

    /// The value of a definition, theorem or opaque constant.
    pub fn value(&self) -> Option<E>
    where
        E: Copy,
    {
        match self {
            ConstantInfo::Defn(v) => Some(v.value),
            ConstantInfo::Thm(v) => Some(v.value),
            ConstantInfo::Opaque(v) => Some(v.value),
            _ => None,
        }
    }

    /// The constants that belong with it: an inductive type's block and constructors, a constructor's type, a
    /// recursor's block and its rules' constructors.
    pub fn related(&self) -> impl Iterator<Item = &N> {
        type Named<'a, N, E, C> = (&'a [N], &'a [N], Option<&'a N>, &'a [RecursorRule<N, E, C>]);
        let (all, ctors, induct, rules): Named<'_, N, E, C> = match self {
            ConstantInfo::Induct(v) => (&v.all, &v.ctors, None, &[]),
            ConstantInfo::Ctor(v) => (&[], &[], Some(&v.induct), &[]),
            ConstantInfo::Rec(v) => (&v.all, &[], None, &v.rules),
            _ => (&[], &[], None, &[]),
        };
        let types = ctors.iter().chain(all).chain(induct);
        types.chain(rules.iter().map(|r| &r.ctor))
    }

    /// Every name in it but those in its terms: its own, its universe parameters', those of the definitions or
    /// theorems of its block, and [`ConstantInfo::related`].
    pub fn names(&self) -> impl Iterator<Item = &N> {
        let v = self.cval();
        let block: &[N] = match self {
            ConstantInfo::Defn(v) => &v.all,
            ConstantInfo::Thm(v) => &v.all,
            ConstantInfo::Opaque(v) => &v.all,
            _ => &[],
        };
        let own = std::iter::once(&v.name).chain(&v.level_params);
        own.chain(block).chain(self.related())
    }

    /// Its terms: its type, its value, and its rules' right-hand sides.
    pub fn exprs(&self) -> impl Iterator<Item = E>
    where
        E: Copy,
    {
        let rules = match self {
            ConstantInfo::Rec(v) => v.rules.as_slice(),
            _ => &[],
        };
        let own = std::iter::once(self.cval().ty).chain(self.value());
        own.chain(rules.iter().map(|r| r.rhs))
    }

    /// Whether the constant is unsafe (`Lean.ConstantInfo.isUnsafe`).
    pub fn is_unsafe(&self) -> bool {
        match self {
            ConstantInfo::Axiom(v) => v.is_unsafe,
            ConstantInfo::Defn(v) => v.safety == DefinitionSafety::Unsafe,
            ConstantInfo::Thm(_) | ConstantInfo::Quot(_) => false,
            ConstantInfo::Opaque(v) => v.is_unsafe,
            ConstantInfo::Induct(v) => v.is_unsafe,
            ConstantInfo::Ctor(v) => v.is_unsafe,
            ConstantInfo::Rec(v) => v.is_unsafe,
        }
    }

    /// `Lean.ConstantKind.ofConstantInfo`, by its number.
    pub fn kind_number(&self) -> u64 {
        match self {
            ConstantInfo::Defn(_) => 0,
            ConstantInfo::Thm(_) => 1,
            ConstantInfo::Axiom(_) => 2,
            ConstantInfo::Opaque(_) => 3,
            ConstantInfo::Quot(_) => 4,
            ConstantInfo::Induct(_) => 5,
            ConstantInfo::Ctor(_) => 6,
            ConstantInfo::Rec(_) => 7,
        }
    }

    /// What the constant is, in a word.
    pub fn kind_str(&self) -> &'static str {
        match self {
            ConstantInfo::Axiom(_) => "axiom",
            ConstantInfo::Defn(_) => "def",
            ConstantInfo::Thm(_) => "theorem",
            ConstantInfo::Opaque(_) => "opaque",
            ConstantInfo::Quot(_) => "quot",
            ConstantInfo::Induct(_) => "inductive",
            ConstantInfo::Ctor(_) => "constructor",
            ConstantInfo::Rec(_) => "recursor",
        }
    }
}

/// A declaration record of a lean4export file: a single constant, or an inductive
/// block with the constructors and recursors the export states for it (still to be
/// checked against what the kernel generates).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExportDecl<N = NameId, E = ExprId, C = u32> {
    /// An axiom, definition, theorem, opaque constant or quotient constant.
    Constant(ConstantInfo<N, E, C>),
    /// A (mutual) inductive block.
    Inductive {
        /// The inductive types.
        types: Vec<InductiveVal<N, E, C>>,
        /// Their constructors.
        ctors: Vec<ConstructorVal<N, E, C>>,
        /// Their recursors.
        recs: Vec<RecursorVal<N, E, C>>,
    },
}

impl<N, E, C> ExportDecl<N, E, C> {
    /// Its constants, in the file's order: a block's types, then its constructors, then its recursors.
    pub fn into_constants(self) -> Vec<ConstantInfo<N, E, C>> {
        match self {
            ExportDecl::Constant(c) => vec![c],
            ExportDecl::Inductive { types, ctors, recs } => {
                let types = types.into_iter().map(ConstantInfo::Induct);
                let ctors = ctors.into_iter().map(ConstantInfo::Ctor);
                let recs = recs.into_iter().map(ConstantInfo::Rec);
                types.chain(ctors).chain(recs).collect()
            }
        }
    }

    /// [`ExportDecl::into_constants`] of a copy.
    pub fn constants(&self) -> Vec<ConstantInfo<N, E, C>>
    where
        N: Clone,
        E: Clone,
        C: Clone,
    {
        self.clone().into_constants()
    }
}

/// What has a value.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Valued {
    /// A definition.
    Definition,
    /// A theorem.
    Theorem,
    /// An opaque constant.
    Opaque,
}

/// What makes another form's parts of a constant's: its names, its terms and its counts. `map` asks for them in the
/// order of the fields in Lean, which is the order in which an export writes what a constant is made of.
pub trait Parts<N, E, C> {
    /// A name there.
    type Name;
    /// A term there.
    type Expr;
    /// A count there.
    type Count;
    /// Why a part has none.
    type Error;
    /// The name there.
    fn name(&mut self, n: N) -> Result<Self::Name, Self::Error>;
    /// The term there.
    fn expr(&mut self, e: E) -> Result<Self::Expr, Self::Error>;
    /// The value there of what `of` says, for a form that leaves some out.
    fn value(&mut self, e: E, _of: Valued) -> Result<Self::Expr, Self::Error> {
        self.expr(e)
    }
    /// The count there; `what` is Lean's name of the field.
    fn count(&mut self, c: C, what: &'static str) -> Result<Self::Count, Self::Error>;
    /// The names there.
    fn names(&mut self, ns: Vec<N>) -> Result<Vec<Self::Name>, Self::Error> {
        ns.into_iter().map(|n| self.name(n)).collect()
    }
    /// The universe parameters there.
    fn level_params(&mut self, ns: Vec<N>) -> Result<Vec<Self::Name>, Self::Error> {
        self.names(ns)
    }
}

impl<N, E> ConstantVal<N, E> {
    /// These fields in another form.
    pub fn map<C, P: Parts<N, E, C>>(
        self,
        p: &mut P,
    ) -> Result<ConstantVal<P::Name, P::Expr>, P::Error> {
        Ok(ConstantVal {
            name: p.name(self.name)?,
            level_params: p.level_params(self.level_params)?,
            ty: p.expr(self.ty)?,
        })
    }
}

impl<N, E, C> InductiveVal<N, E, C> {
    /// The type in another form.
    pub fn map<P: Parts<N, E, C>>(
        self,
        p: &mut P,
    ) -> Result<InductiveVal<P::Name, P::Expr, P::Count>, P::Error> {
        Ok(InductiveVal {
            cval: self.cval.map(p)?,
            num_params: p.count(self.num_params, "numParams")?,
            num_indices: p.count(self.num_indices, "numIndices")?,
            all: p.names(self.all)?,
            ctors: p.names(self.ctors)?,
            num_nested: p.count(self.num_nested, "numNested")?,
            is_rec: self.is_rec,
            is_unsafe: self.is_unsafe,
            is_reflexive: self.is_reflexive,
        })
    }
}

impl<N, E, C> ConstructorVal<N, E, C> {
    /// The constructor in another form.
    pub fn map<P: Parts<N, E, C>>(
        self,
        p: &mut P,
    ) -> Result<ConstructorVal<P::Name, P::Expr, P::Count>, P::Error> {
        Ok(ConstructorVal {
            cval: self.cval.map(p)?,
            induct: p.name(self.induct)?,
            cidx: p.count(self.cidx, "cidx")?,
            num_params: p.count(self.num_params, "numParams")?,
            num_fields: p.count(self.num_fields, "numFields")?,
            is_unsafe: self.is_unsafe,
        })
    }
}

impl<N, E, C> RecursorVal<N, E, C> {
    /// The recursor in another form.
    pub fn map<P: Parts<N, E, C>>(
        self,
        p: &mut P,
    ) -> Result<RecursorVal<P::Name, P::Expr, P::Count>, P::Error> {
        let rule = |p: &mut P, r: RecursorRule<N, E, C>| {
            Ok(RecursorRule {
                ctor: p.name(r.ctor)?,
                nfields: p.count(r.nfields, "nfields")?,
                rhs: p.expr(r.rhs)?,
            })
        };
        Ok(RecursorVal {
            cval: self.cval.map(p)?,
            all: p.names(self.all)?,
            num_params: p.count(self.num_params, "numParams")?,
            num_indices: p.count(self.num_indices, "numIndices")?,
            num_motives: p.count(self.num_motives, "numMotives")?,
            num_minors: p.count(self.num_minors, "numMinors")?,
            rules: self
                .rules
                .into_iter()
                .map(|r| rule(p, r))
                .collect::<Result<_, _>>()?,
            k: self.k,
            is_unsafe: self.is_unsafe,
        })
    }
}

impl<N, E, C> ConstantInfo<N, E, C> {
    /// The constant in another form: every part goes through `p`, and nothing else changes.
    pub fn map<P: Parts<N, E, C>>(
        self,
        p: &mut P,
    ) -> Result<ConstantInfo<P::Name, P::Expr, P::Count>, P::Error> {
        Ok(match self {
            ConstantInfo::Axiom(v) => ConstantInfo::Axiom(AxiomVal {
                cval: v.cval.map(p)?,
                is_unsafe: v.is_unsafe,
            }),
            ConstantInfo::Defn(v) => ConstantInfo::Defn(DefinitionVal {
                cval: v.cval.map(p)?,
                value: p.value(v.value, Valued::Definition)?,
                hints: v.hints,
                safety: v.safety,
                all: p.names(v.all)?,
            }),
            ConstantInfo::Thm(v) => ConstantInfo::Thm(TheoremVal {
                cval: v.cval.map(p)?,
                value: p.value(v.value, Valued::Theorem)?,
                all: p.names(v.all)?,
            }),
            ConstantInfo::Opaque(v) => ConstantInfo::Opaque(OpaqueVal {
                cval: v.cval.map(p)?,
                value: p.value(v.value, Valued::Opaque)?,
                is_unsafe: v.is_unsafe,
                all: p.names(v.all)?,
            }),
            ConstantInfo::Quot(v) => ConstantInfo::Quot(QuotVal {
                cval: v.cval.map(p)?,
                kind: v.kind,
            }),
            ConstantInfo::Induct(v) => ConstantInfo::Induct(v.map(p)?),
            ConstantInfo::Ctor(v) => ConstantInfo::Ctor(v.map(p)?),
            ConstantInfo::Rec(v) => ConstantInfo::Rec(v.map(p)?),
        })
    }
}

impl<N, E, C> ExportDecl<N, E, C> {
    /// The declaration in another form.
    pub fn map<P: Parts<N, E, C>>(
        self,
        p: &mut P,
    ) -> Result<ExportDecl<P::Name, P::Expr, P::Count>, P::Error> {
        Ok(match self {
            ExportDecl::Constant(c) => ExportDecl::Constant(c.map(p)?),
            ExportDecl::Inductive { types, ctors, recs } => ExportDecl::Inductive {
                types: types
                    .into_iter()
                    .map(|t| t.map(p))
                    .collect::<Result<_, _>>()?,
                ctors: ctors
                    .into_iter()
                    .map(|c| c.map(p))
                    .collect::<Result<_, _>>()?,
                recs: recs
                    .into_iter()
                    .map(|r| r.map(p))
                    .collect::<Result<_, _>>()?,
            },
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 014 FR16: whoever goes through a constant's terms has all of them: its type, its value, and the right-hand side of each of a recursor's
    /// rules, which a file can have as it likes. (The structures are taken apart field by field, as below.)
    #[test]
    fn every_term_in_a_constant_is_there() {
        let next = std::cell::Cell::new(0);
        let term = || {
            next.set(next.get() + 1);
            next.get()
        };
        let cval = || ConstantVal {
            name: (),
            level_params: vec![()],
            ty: term(),
        };
        let constants: Vec<ConstantInfo<(), u32, ()>> = vec![
            ConstantInfo::Axiom(AxiomVal {
                cval: cval(),
                is_unsafe: false,
            }),
            ConstantInfo::Defn(DefinitionVal {
                cval: cval(),
                value: term(),
                hints: ReducibilityHints::Opaque,
                safety: DefinitionSafety::Safe,
                all: vec![()],
            }),
            ConstantInfo::Thm(TheoremVal {
                cval: cval(),
                value: term(),
                all: vec![()],
            }),
            ConstantInfo::Opaque(OpaqueVal {
                cval: cval(),
                value: term(),
                is_unsafe: false,
                all: vec![()],
            }),
            ConstantInfo::Quot(QuotVal {
                cval: cval(),
                kind: QuotKind::Type,
            }),
            ConstantInfo::Induct(InductiveVal {
                cval: cval(),
                num_params: (),
                num_indices: (),
                all: vec![()],
                ctors: vec![()],
                num_nested: (),
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
            }),
            ConstantInfo::Ctor(ConstructorVal {
                cval: cval(),
                induct: (),
                cidx: (),
                num_params: (),
                num_fields: (),
                is_unsafe: false,
            }),
            ConstantInfo::Rec(RecursorVal {
                cval: cval(),
                all: vec![()],
                num_params: (),
                num_indices: (),
                num_motives: (),
                num_minors: (),
                rules: (0..3)
                    .map(|_| RecursorRule {
                        ctor: (),
                        nfields: (),
                        rhs: term(),
                    })
                    .collect(),
                k: false,
                is_unsafe: false,
            }),
        ];
        let mut all: Vec<u32> = constants.iter().flat_map(ConstantInfo::exprs).collect();
        all.sort_unstable();
        assert_eq!(all, (1..=next.get()).collect::<Vec<u32>>());
    }

    /// spec 014 FR16: whoever looks at a constant's names has all of them. What the kernel follows from a constant to others
    /// besides its terms is what [`ConstantInfo::related`] names; and every other name in it is its own, a universe
    /// parameter's or a definition's block's. (The structures are taken apart field by field: one that gets another field isn't,
    /// until it's said here what that is.)
    #[test]
    fn every_name_in_a_constant_is_named() {
        // The names 1, 2, ..., each used once, and those that lead to another constant.
        let next = std::cell::Cell::new(0);
        let own = || {
            next.set(next.get() + 1);
            next.get()
        };
        let leads = std::cell::RefCell::new(Vec::new());
        let other = || {
            leads.borrow_mut().push(own());
            next.get()
        };
        let cval = || ConstantVal {
            name: own(),
            level_params: vec![own(), own()],
            ty: (),
        };
        let safety = DefinitionSafety::Safe;
        let hints = ReducibilityHints::Opaque;
        let of_a_block = |n: u32| (0..n).map(|_| other()).collect::<Vec<u32>>();
        let constants: Vec<ConstantInfo<u32, (), ()>> = vec![
            ConstantInfo::Axiom(AxiomVal {
                cval: cval(),
                is_unsafe: false,
            }),
            ConstantInfo::Defn(DefinitionVal {
                cval: cval(),
                value: (),
                hints,
                safety,
                all: vec![own(), own()],
            }),
            ConstantInfo::Thm(TheoremVal {
                cval: cval(),
                value: (),
                all: vec![own(), own()],
            }),
            ConstantInfo::Opaque(OpaqueVal {
                cval: cval(),
                value: (),
                is_unsafe: false,
                all: vec![own(), own()],
            }),
            ConstantInfo::Quot(QuotVal {
                cval: cval(),
                kind: QuotKind::Type,
            }),
            ConstantInfo::Induct(InductiveVal {
                cval: cval(),
                num_params: (),
                num_indices: (),
                all: of_a_block(3),
                ctors: of_a_block(3),
                num_nested: (),
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
            }),
            ConstantInfo::Ctor(ConstructorVal {
                cval: cval(),
                induct: other(),
                cidx: (),
                num_params: (),
                num_fields: (),
                is_unsafe: false,
            }),
            ConstantInfo::Rec(RecursorVal {
                cval: cval(),
                all: of_a_block(3),
                num_params: (),
                num_indices: (),
                num_motives: (),
                num_minors: (),
                rules: (0..3)
                    .map(|_| RecursorRule {
                        ctor: other(),
                        nfields: (),
                        rhs: (),
                    })
                    .collect(),
                k: false,
                is_unsafe: false,
            }),
        ];
        let sorted = |mut names: Vec<u32>| {
            names.sort_unstable();
            names
        };
        let all = constants.iter().flat_map(|c| c.names().copied()).collect();
        assert_eq!(sorted(all), (1..=next.get()).collect::<Vec<u32>>());
        let related = constants.iter().flat_map(|c| c.related().copied());
        assert_eq!(sorted(related.collect()), leads.take());
    }
}
