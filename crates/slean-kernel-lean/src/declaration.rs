//! Declarations and constant infos over Lean objects (`kernel/declaration.h`,
//! `kernel/declaration.cpp` of Lean v4.36.0).

use crate::obj::ObjExt as _;
use crate::obj::{Obj, list_length};
use lean_obj::Value as _;
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::declaration as decl;
use lean_types::lean::declaration::{
    AxiomValApi as _, ConstantValApi as _, ConstructorValApi as _, DefinitionValApi as _,
    InductiveValApi as _, OpaqueValApi as _, QuotValApi as _, RecursorRuleApi as _,
    RecursorValApi as _,
};
use lean_types::lean::expr::Expr;

fn nat_small(o: &Obj) -> usize {
    o.unbox().unwrap_or(0)
}

fn mk_nat(v: usize) -> lean_obj::Nat {
    lean_obj::Nat::from_u64(v as u64)
}

/// The `ConstantVal` a constant info's value starts with.
fn constant_val(n: &Obj, lparams: &Obj, ty: &Obj) -> decl::ConstantVal {
    decl::ConstantVal::mk(
        Name::cast_ref(n).clone(),
        List::<Name>::cast_ref(lparams).clone(),
        Expr::cast_ref(ty).clone(),
    )
}

/// `definition_safety`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub(crate) enum DefinitionSafety {
    Unsafe = 0,
    Safe = 1,
    Partial = 2,
}

impl DefinitionSafety {
    fn from_u8(b: u8) -> DefinitionSafety {
        match b {
            0 => DefinitionSafety::Unsafe,
            1 => DefinitionSafety::Safe,
            _ => DefinitionSafety::Partial,
        }
    }
}

/// `reducibility_hints_kind`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum HintsKind {
    Opaque,
    Abbreviation,
    Regular,
}

/// The kind of a `ReducibilityHints` object (`opaque` and `abbrev` are scalars).
pub(crate) fn hints_kind(h: &Obj) -> HintsKind {
    match h.obj_tag() {
        0 => HintsKind::Opaque,
        1 => HintsKind::Abbreviation,
        _ => HintsKind::Regular,
    }
}

/// `get_height`.
pub(crate) fn hints_height(h: &Obj) -> u32 {
    match decl::ReducibilityHints::cast_ref(h).view() {
        decl::ReducibilityHintsView::Regular { a0 } => a0,
        _ => 0,
    }
}

/// `ReducibilityHints.opaque` (the scalar `box(0)`).
static OPAQUE: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| Obj::boxed(0));

/// `initialize_declaration`.
pub(crate) fn initialize_declaration() {
    OPAQUE.get();
}

/// `constant_val` accessors (`ConstantVal`: name, levelParams, type).
pub(crate) struct ConstantVal<'a>(pub &'a Obj);
impl<'a> ConstantVal<'a> {
    pub(crate) fn get_name(&self) -> &'a Obj {
        self.0.field(0)
    }
    pub(crate) fn get_lparams(&self) -> &'a Obj {
        self.0.field(1)
    }
    pub(crate) fn get_type(&self) -> &'a Obj {
        self.0.field(2)
    }
}

/// A `*Val` structure whose first field is its `ConstantVal`.
#[derive(Clone, Copy)]
pub(crate) struct Val<'a>(pub &'a Obj);

impl<'a> Val<'a> {
    pub(crate) fn obj(&self) -> &'a Obj {
        self.0
    }
    pub(crate) fn to_constant_val(&self) -> ConstantVal<'a> {
        ConstantVal(self.0.field(0))
    }
    pub(crate) fn get_name(&self) -> &'a Obj {
        self.to_constant_val().get_name()
    }
    pub(crate) fn get_lparams(&self) -> &'a Obj {
        self.to_constant_val().get_lparams()
    }
    pub(crate) fn get_type(&self) -> &'a Obj {
        self.to_constant_val().get_type()
    }
    // DefinitionVal: value (1), hints (2), safety scalar, all.
    pub(crate) fn get_value(&self) -> &'a Obj {
        self.0.field(1)
    }
    pub(crate) fn get_hints(&self) -> &'a Obj {
        self.0.field(2)
    }
    pub(crate) fn get_safety(&self) -> DefinitionSafety {
        DefinitionSafety::from_u8(decl::DefinitionVal::cast_ref(self.0).safety() as u8)
    }
    // InductiveVal: nparams (1), nindices (2), all (3), ctors (4), nnested (5).
    pub(crate) fn ind_nparams(&self) -> usize {
        nat_small(self.0.field(1))
    }
    pub(crate) fn ind_nindices(&self) -> usize {
        nat_small(self.0.field(2))
    }
    pub(crate) fn ind_all(&self) -> &'a Obj {
        self.0.field(3)
    }
    pub(crate) fn ind_cnstrs(&self) -> &'a Obj {
        self.0.field(4)
    }
    pub(crate) fn ind_nnested(&self) -> usize {
        nat_small(self.0.field(5))
    }
    pub(crate) fn inductive_is_rec(&self) -> bool {
        decl::InductiveVal::cast_ref(self.0).is_rec()
    }
    pub(crate) fn inductive_is_unsafe(&self) -> bool {
        decl::InductiveVal::cast_ref(self.0).is_unsafe()
    }
    pub(crate) fn inductive_is_reflexive(&self) -> bool {
        decl::InductiveVal::cast_ref(self.0).is_reflexive()
    }
    // ConstructorVal: induct (1), cidx (2), nparams (3), nfields (4).
    pub(crate) fn ctor_induct(&self) -> &'a Obj {
        self.0.field(1)
    }
    pub(crate) fn ctor_cidx(&self) -> usize {
        nat_small(self.0.field(2))
    }
    pub(crate) fn ctor_nparams(&self) -> usize {
        nat_small(self.0.field(3))
    }
    pub(crate) fn ctor_nfields(&self) -> usize {
        nat_small(self.0.field(4))
    }
    pub(crate) fn constructor_is_unsafe(&self) -> bool {
        decl::ConstructorVal::cast_ref(self.0).is_unsafe()
    }
    // RecursorVal: all (1), nparams (2), nindices (3), nmotives (4), nminors (5), rules (6).
    pub(crate) fn rec_all(&self) -> &'a Obj {
        self.0.field(1)
    }
    pub(crate) fn rec_nparams(&self) -> usize {
        nat_small(self.0.field(2))
    }
    pub(crate) fn rec_nindices(&self) -> usize {
        nat_small(self.0.field(3))
    }
    pub(crate) fn rec_nmotives(&self) -> usize {
        nat_small(self.0.field(4))
    }
    pub(crate) fn rec_nminors(&self) -> usize {
        nat_small(self.0.field(5))
    }
    pub(crate) fn rec_rules(&self) -> &'a Obj {
        self.0.field(6)
    }
    pub(crate) fn rec_is_k(&self) -> bool {
        decl::RecursorVal::cast_ref(self.0).k()
    }
    pub(crate) fn recursor_is_unsafe(&self) -> bool {
        decl::RecursorVal::cast_ref(self.0).is_unsafe()
    }
    pub(crate) fn axiom_is_unsafe(&self) -> bool {
        decl::AxiomVal::cast_ref(self.0).is_unsafe()
    }
    pub(crate) fn opaque_is_unsafe(&self) -> bool {
        decl::OpaqueVal::cast_ref(self.0).is_unsafe()
    }
}

/// `recursor_rule` accessors: ctor (0), nfields (1), rhs (2).
pub(crate) fn rule_cnstr(r: &Obj) -> &Obj {
    r.field(0)
}
pub(crate) fn rule_nfields(r: &Obj) -> usize {
    nat_small(r.field(1))
}
pub(crate) fn rule_rhs(r: &Obj) -> &Obj {
    r.field(2)
}

/// `constant_info_kind`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum ConstantInfoKind {
    Axiom,
    Definition,
    Theorem,
    Opaque,
    Quot,
    Inductive,
    Constructor,
    Recursor,
}

/// `constant_info`.
#[derive(Clone)]
pub(crate) struct ConstantInfo(pub Obj);

impl ConstantInfo {
    pub(crate) fn kind(&self) -> ConstantInfoKind {
        match self.0.obj_tag() {
            0 => ConstantInfoKind::Axiom,
            1 => ConstantInfoKind::Definition,
            2 => ConstantInfoKind::Theorem,
            3 => ConstantInfoKind::Opaque,
            4 => ConstantInfoKind::Quot,
            5 => ConstantInfoKind::Inductive,
            6 => ConstantInfoKind::Constructor,
            _ => ConstantInfoKind::Recursor,
        }
    }
    fn to_val(&self) -> Val<'_> {
        Val(self.0.field(0))
    }
    pub(crate) fn is_inductive(&self) -> bool {
        self.kind() == ConstantInfoKind::Inductive
    }
    pub(crate) fn get_lparams(&self) -> &Obj {
        self.to_val().get_lparams()
    }
    pub(crate) fn get_num_lparams(&self) -> usize {
        list_length(self.get_lparams())
    }
    pub(crate) fn get_type(&self) -> &Obj {
        self.to_val().get_type()
    }
    pub(crate) fn to_inductive_val(&self) -> Val<'_> {
        self.to_val()
    }
    pub(crate) fn to_recursor_val(&self) -> Val<'_> {
        self.to_val()
    }
    /// `is_unsafe`.
    pub(crate) fn is_unsafe(&self) -> bool {
        let v = self.to_val();
        match self.kind() {
            ConstantInfoKind::Axiom => v.axiom_is_unsafe(),
            ConstantInfoKind::Definition => v.get_safety() == DefinitionSafety::Unsafe,
            ConstantInfoKind::Theorem | ConstantInfoKind::Quot => false,
            ConstantInfoKind::Opaque => v.opaque_is_unsafe(),
            ConstantInfoKind::Inductive => v.inductive_is_unsafe(),
            ConstantInfoKind::Constructor => v.constructor_is_unsafe(),
            ConstantInfoKind::Recursor => v.recursor_is_unsafe(),
        }
    }

    /// `constant_info(declaration)` for axioms, definitions, theorems and opaques: the same
    /// object (the constructor tags agree).
    pub(crate) fn of_declaration(d: &Obj) -> ConstantInfo {
        ConstantInfo(d.clone())
    }
    /// `constant_info(definition_val)` (tag 1).
    pub(crate) fn of_definition_val(v: &Obj) -> ConstantInfo {
        ConstantInfo(Obj::mk_cnstr(1, &[v]))
    }
    /// `constant_info(quot_val)` (tag 4).
    pub(crate) fn of_quot_val(v: &Obj) -> ConstantInfo {
        ConstantInfo(Obj::mk_cnstr(4, &[v]))
    }
    /// `constant_info(inductive_val)` (tag 5).
    pub(crate) fn of_inductive_val(v: &Obj) -> ConstantInfo {
        ConstantInfo(Obj::mk_cnstr(5, &[v]))
    }
    /// `constant_info(constructor_val)` (tag 6).
    pub(crate) fn of_constructor_val(v: &Obj) -> ConstantInfo {
        ConstantInfo(Obj::mk_cnstr(6, &[v]))
    }
    /// `constant_info(recursor_val)` (tag 7).
    pub(crate) fn of_recursor_val(v: &Obj) -> ConstantInfo {
        ConstantInfo(Obj::mk_cnstr(7, &[v]))
    }
}

/// `definition_val(...)`.
pub(crate) fn mk_definition_val(
    n: &Obj,
    lparams: &Obj,
    ty: &Obj,
    val: &Obj,
    hints: &Obj,
    safety: DefinitionSafety,
    all: &Obj,
) -> Obj {
    decl::DefinitionVal::mk(
        constant_val(n, lparams, ty),
        Expr::cast_ref(val).clone(),
        decl::ReducibilityHints::cast_ref(hints).clone(),
        decl::DefinitionSafety::from_repr(safety as u8),
        List::<Name>::cast_ref(all).clone(),
    )
    .into_obj()
}

/// `quot_kind`.
#[derive(Clone, Copy)]
#[repr(u8)]
pub(crate) enum QuotKind {
    Type = 0,
    Mk,
    Lift,
    Ind,
}

/// `quot_val(...)`.
pub(crate) fn mk_quot_val(n: &Obj, lparams: &Obj, ty: &Obj, k: QuotKind) -> Obj {
    decl::QuotVal::mk(
        constant_val(n, lparams, ty),
        decl::QuotKind::from_repr(k as u8),
    )
    .into_obj()
}

/// `recursor_rule(cnstr, nfields, rhs)`.
pub(crate) fn mk_recursor_rule(cnstr: &Obj, nfields: usize, rhs: &Obj) -> Obj {
    decl::RecursorRule::mk(
        Name::cast_ref(cnstr).clone(),
        mk_nat(nfields),
        Expr::cast_ref(rhs).clone(),
    )
    .into_obj()
}

/// `inductive_val(...)`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn mk_inductive_val(
    n: &Obj,
    lparams: &Obj,
    ty: &Obj,
    nparams: usize,
    nindices: usize,
    all: &Obj,
    cnstrs: &Obj,
    nnested: usize,
    rec: bool,
    unsafe_: bool,
    is_refl: bool,
) -> Obj {
    decl::InductiveVal::mk(
        constant_val(n, lparams, ty),
        mk_nat(nparams),
        mk_nat(nindices),
        List::<Name>::cast_ref(all).clone(),
        List::<Name>::cast_ref(cnstrs).clone(),
        mk_nat(nnested),
        rec,
        unsafe_,
        is_refl,
    )
    .into_obj()
}

/// `constructor_val(...)`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn mk_constructor_val(
    n: &Obj,
    lparams: &Obj,
    ty: &Obj,
    induct: &Obj,
    cidx: usize,
    nparams: usize,
    nfields: usize,
    unsafe_: bool,
) -> Obj {
    decl::ConstructorVal::mk(
        constant_val(n, lparams, ty),
        Name::cast_ref(induct).clone(),
        mk_nat(cidx),
        mk_nat(nparams),
        mk_nat(nfields),
        unsafe_,
    )
    .into_obj()
}

/// `recursor_val(...)`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn mk_recursor_val(
    n: &Obj,
    lparams: &Obj,
    ty: &Obj,
    all: &Obj,
    nparams: usize,
    nindices: usize,
    nmotives: usize,
    nminors: usize,
    rules: &Obj,
    k: bool,
    unsafe_: bool,
) -> Obj {
    decl::RecursorVal::mk(
        constant_val(n, lparams, ty),
        List::<Name>::cast_ref(all).clone(),
        mk_nat(nparams),
        mk_nat(nindices),
        mk_nat(nmotives),
        mk_nat(nminors),
        List::<decl::RecursorRule>::cast_ref(rules).clone(),
        k,
        unsafe_,
    )
    .into_obj()
}

/// `declaration_kind`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum DeclKind {
    Axiom,
    Definition,
    Theorem,
    Opaque,
    Quot,
    MutualDefinition,
    Inductive,
}

/// `declaration::kind` (`quotDecl` is a scalar).
pub(crate) fn decl_kind(d: &Obj) -> DeclKind {
    match d.obj_tag() {
        0 => DeclKind::Axiom,
        1 => DeclKind::Definition,
        2 => DeclKind::Theorem,
        3 => DeclKind::Opaque,
        4 => DeclKind::Quot,
        5 => DeclKind::MutualDefinition,
        _ => DeclKind::Inductive,
    }
}

/// `declaration::to_*_val` (field 0 of the declaration).
pub(crate) fn decl_val(d: &Obj) -> Val<'_> {
    Val(d.field(0))
}

/// `declaration::is_unsafe`.
pub(crate) fn decl_is_unsafe(d: &Obj) -> bool {
    match decl_kind(d) {
        DeclKind::Definition => decl_val(d).get_safety() == DefinitionSafety::Unsafe,
        DeclKind::Axiom => decl_val(d).axiom_is_unsafe(),
        DeclKind::Theorem | DeclKind::Quot => false,
        DeclKind::Opaque => decl_val(d).opaque_is_unsafe(),
        DeclKind::Inductive => matches!(
            decl::Declaration::cast_ref(d).view(),
            decl::DeclarationView::InductDecl {
                is_unsafe: true,
                ..
            }
        ),
        DeclKind::MutualDefinition => true,
    }
}

/// `inductive_decl` accessors: lparams (0), nparams (1), types (2).
pub(crate) fn ind_decl_lparams(d: &Obj) -> &Obj {
    d.field(0)
}
pub(crate) fn ind_decl_nparams(d: &Obj) -> &Obj {
    d.field(1)
}
pub(crate) fn ind_decl_types(d: &Obj) -> &Obj {
    d.field(2)
}

/// `inductive_type` accessors: name (0), type (1), ctors (2).
pub(crate) fn ind_type_name(t: &Obj) -> &Obj {
    t.field(0)
}
pub(crate) fn ind_type_type(t: &Obj) -> &Obj {
    t.field(1)
}
pub(crate) fn ind_type_cnstrs(t: &Obj) -> &Obj {
    t.field(2)
}

/// `constructor` (a `Prod Name Expr`) accessors.
pub(crate) fn constructor_name(c: &Obj) -> &Obj {
    c.field(0)
}
pub(crate) fn constructor_type(c: &Obj) -> &Obj {
    c.field(1)
}
