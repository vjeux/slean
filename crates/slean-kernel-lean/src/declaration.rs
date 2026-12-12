//! Declarations and constant infos over Lean objects (`kernel/declaration.h`,
//! `kernel/declaration.cpp` of Lean v4.36.0).

use crate::expr::*;
use crate::obj::{Obj, list_length};
use slean_rt::lean::*;
use std::sync::OnceLock;

unsafe extern "C-unwind" {
    fn lean_reducibility_hints_get_height(o: *mut lean_object) -> u32;
    fn lean_axiom_val_is_unsafe(v: *mut lean_object) -> u8;
    fn lean_mk_definition_val(
        n: *mut lean_object,
        lparams: *mut lean_object,
        ty: *mut lean_object,
        value: *mut lean_object,
        hints: *mut lean_object,
        safety: u8,
        all: *mut lean_object,
    ) -> *mut lean_object;
    fn lean_definition_val_get_safety(v: *mut lean_object) -> u8;
    fn lean_opaque_val_is_unsafe(v: *mut lean_object) -> u8;
    fn lean_mk_quot_val(
        n: *mut lean_object,
        lparams: *mut lean_object,
        ty: *mut lean_object,
        k: u8,
    ) -> *mut lean_object;
    fn lean_mk_inductive_val(
        n: *mut lean_object,
        lparams: *mut lean_object,
        ty: *mut lean_object,
        nparams: *mut lean_object,
        nindices: *mut lean_object,
        all: *mut lean_object,
        cnstrs: *mut lean_object,
        nnested: *mut lean_object,
        rec: u8,
        unsafe_: u8,
        is_refl: u8,
    ) -> *mut lean_object;
    fn lean_inductive_val_is_rec(v: *mut lean_object) -> u8;
    fn lean_inductive_val_is_unsafe(v: *mut lean_object) -> u8;
    fn lean_inductive_val_is_reflexive(v: *mut lean_object) -> u8;
    fn lean_mk_constructor_val(
        n: *mut lean_object,
        lparams: *mut lean_object,
        ty: *mut lean_object,
        induct: *mut lean_object,
        cidx: *mut lean_object,
        nparams: *mut lean_object,
        nfields: *mut lean_object,
        unsafe_: u8,
    ) -> *mut lean_object;
    fn lean_constructor_val_is_unsafe(v: *mut lean_object) -> u8;
    fn lean_mk_recursor_val(
        n: *mut lean_object,
        lparams: *mut lean_object,
        ty: *mut lean_object,
        all: *mut lean_object,
        nparams: *mut lean_object,
        nindices: *mut lean_object,
        nmotives: *mut lean_object,
        nminors: *mut lean_object,
        rules: *mut lean_object,
        k: u8,
        unsafe_: u8,
    ) -> *mut lean_object;
    fn lean_recursor_k(v: *mut lean_object) -> u8;
    fn lean_recursor_is_unsafe(v: *mut lean_object) -> u8;
    fn lean_is_unsafe_inductive_decl(d: *mut lean_object) -> u8;
}

fn nat_small(o: &Obj) -> usize {
    lean_unbox(o.raw())
}

fn mk_nat(v: usize) -> *mut lean_object {
    unsafe { lean_usize_to_nat(v) }
}

/// `definition_safety`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum DefinitionSafety {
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
pub enum HintsKind {
    Opaque,
    Abbreviation,
    Regular,
}

/// The kind of a `ReducibilityHints` object (`opaque` and `abbrev` are scalars).
pub fn hints_kind(h: &Obj) -> HintsKind {
    match h.tag() {
        0 => HintsKind::Opaque,
        1 => HintsKind::Abbreviation,
        _ => HintsKind::Regular,
    }
}

/// `is_regular`.
pub fn hints_is_regular(h: &Obj) -> bool {
    hints_kind(h) == HintsKind::Regular
}

/// `get_height`.
pub fn hints_height(h: &Obj) -> u32 {
    unsafe { lean_reducibility_hints_get_height(h.to_obj_arg()) }
}

/// `compare(h1, h2)`.
pub fn compare_hints(h1: &Obj, h2: &Obj) -> i32 {
    let (k1, k2) = (hints_kind(h1), hints_kind(h2));
    if k1 == k2 {
        if k1 == HintsKind::Regular {
            let (a, b) = (hints_height(h1), hints_height(h2));
            if a == b {
                0
            } else if a > b {
                -1
            } else {
                1
            }
        } else {
            0
        }
    } else if k1 == HintsKind::Opaque {
        1
    } else if k2 == HintsKind::Opaque {
        -1
    } else if k1 == HintsKind::Abbreviation {
        -1
    } else if k2 == HintsKind::Abbreviation {
        1
    } else {
        unreachable!()
    }
}

struct DeclGlobals {
    opaque: Obj,
}
unsafe impl Send for DeclGlobals {}
unsafe impl Sync for DeclGlobals {}
static DECL_GLOBALS: OnceLock<DeclGlobals> = OnceLock::new();

/// `initialize_declaration`.
pub fn initialize_declaration() {
    DECL_GLOBALS.get_or_init(|| DeclGlobals {
        opaque: Obj::boxed(0),
    });
}

fn g_opaque() -> &'static Obj {
    initialize_declaration();
    &DECL_GLOBALS.get().expect("initialized").opaque
}

/// `constant_val` accessors (`ConstantVal`: name, levelParams, type).
pub struct ConstantVal<'a>(pub &'a Obj);
impl<'a> ConstantVal<'a> {
    pub fn get_name(&self) -> &'a Obj {
        self.0.field(0)
    }
    pub fn get_lparams(&self) -> &'a Obj {
        self.0.field(1)
    }
    pub fn get_type(&self) -> &'a Obj {
        self.0.field(2)
    }
}

/// A `*Val` structure whose first field is its `ConstantVal`.
#[derive(Clone, Copy)]
pub struct Val<'a>(pub &'a Obj);

impl<'a> Val<'a> {
    pub fn obj(&self) -> &'a Obj {
        self.0
    }
    pub fn to_constant_val(&self) -> ConstantVal<'a> {
        ConstantVal(self.0.field(0))
    }
    pub fn get_name(&self) -> &'a Obj {
        self.to_constant_val().get_name()
    }
    pub fn get_lparams(&self) -> &'a Obj {
        self.to_constant_val().get_lparams()
    }
    pub fn get_type(&self) -> &'a Obj {
        self.to_constant_val().get_type()
    }
    // DefinitionVal: value (1), hints (2), safety scalar, all.
    pub fn get_value(&self) -> &'a Obj {
        self.0.field(1)
    }
    pub fn get_hints(&self) -> &'a Obj {
        self.0.field(2)
    }
    pub fn get_safety(&self) -> DefinitionSafety {
        DefinitionSafety::from_u8(unsafe { lean_definition_val_get_safety(self.0.to_obj_arg()) })
    }
    // InductiveVal: nparams (1), nindices (2), all (3), ctors (4), nnested (5).
    pub fn ind_nparams(&self) -> usize {
        nat_small(self.0.field(1))
    }
    pub fn ind_nindices(&self) -> usize {
        nat_small(self.0.field(2))
    }
    pub fn ind_all(&self) -> &'a Obj {
        self.0.field(3)
    }
    pub fn ind_cnstrs(&self) -> &'a Obj {
        self.0.field(4)
    }
    pub fn ind_ncnstrs(&self) -> usize {
        list_length(self.ind_cnstrs())
    }
    pub fn ind_nnested(&self) -> usize {
        nat_small(self.0.field(5))
    }
    pub fn inductive_is_rec(&self) -> bool {
        unsafe { lean_inductive_val_is_rec(self.0.to_obj_arg()) != 0 }
    }
    pub fn inductive_is_unsafe(&self) -> bool {
        unsafe { lean_inductive_val_is_unsafe(self.0.to_obj_arg()) != 0 }
    }
    pub fn inductive_is_reflexive(&self) -> bool {
        unsafe { lean_inductive_val_is_reflexive(self.0.to_obj_arg()) != 0 }
    }
    // ConstructorVal: induct (1), cidx (2), nparams (3), nfields (4).
    pub fn ctor_induct(&self) -> &'a Obj {
        self.0.field(1)
    }
    pub fn ctor_cidx(&self) -> usize {
        nat_small(self.0.field(2))
    }
    pub fn ctor_nparams(&self) -> usize {
        nat_small(self.0.field(3))
    }
    pub fn ctor_nfields(&self) -> usize {
        nat_small(self.0.field(4))
    }
    pub fn constructor_is_unsafe(&self) -> bool {
        unsafe { lean_constructor_val_is_unsafe(self.0.to_obj_arg()) != 0 }
    }
    // RecursorVal: all (1), nparams (2), nindices (3), nmotives (4), nminors (5), rules (6).
    pub fn rec_all(&self) -> &'a Obj {
        self.0.field(1)
    }
    pub fn rec_nparams(&self) -> usize {
        nat_small(self.0.field(2))
    }
    pub fn rec_nindices(&self) -> usize {
        nat_small(self.0.field(3))
    }
    pub fn rec_nmotives(&self) -> usize {
        nat_small(self.0.field(4))
    }
    pub fn rec_nminors(&self) -> usize {
        nat_small(self.0.field(5))
    }
    pub fn rec_major_idx(&self) -> usize {
        self.rec_nparams() + self.rec_nmotives() + self.rec_nminors() + self.rec_nindices()
    }
    pub fn rec_rules(&self) -> &'a Obj {
        self.0.field(6)
    }
    pub fn rec_is_k(&self) -> bool {
        unsafe { lean_recursor_k(self.0.to_obj_arg()) != 0 }
    }
    pub fn recursor_is_unsafe(&self) -> bool {
        unsafe { lean_recursor_is_unsafe(self.0.to_obj_arg()) != 0 }
    }
    /// `recursor_val::get_major_induct`.
    pub fn rec_major_induct(&self) -> &'a Obj {
        let n = self.rec_major_idx();
        let mut t = self.get_type();
        for _ in 0..n {
            t = binding_body(t);
        }
        t = binding_domain(t);
        t = get_app_fn(t);
        const_name(t)
    }
    pub fn axiom_is_unsafe(&self) -> bool {
        unsafe { lean_axiom_val_is_unsafe(self.0.to_obj_arg()) != 0 }
    }
    pub fn opaque_is_unsafe(&self) -> bool {
        unsafe { lean_opaque_val_is_unsafe(self.0.to_obj_arg()) != 0 }
    }
}

/// `recursor_rule` accessors: ctor (0), nfields (1), rhs (2).
pub fn rule_cnstr(r: &Obj) -> &Obj {
    r.field(0)
}
pub fn rule_nfields(r: &Obj) -> usize {
    nat_small(r.field(1))
}
pub fn rule_rhs(r: &Obj) -> &Obj {
    r.field(2)
}

/// `constant_info_kind`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ConstantInfoKind {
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
pub struct ConstantInfo(pub Obj);

impl ConstantInfo {
    pub fn kind(&self) -> ConstantInfoKind {
        match self.0.tag() {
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
    pub fn is_eqp(&self, o: &ConstantInfo) -> bool {
        self.0.ptr_eq(&o.0)
    }
    pub fn is_definition(&self) -> bool {
        self.kind() == ConstantInfoKind::Definition
    }
    pub fn is_axiom(&self) -> bool {
        self.kind() == ConstantInfoKind::Axiom
    }
    pub fn is_theorem(&self) -> bool {
        self.kind() == ConstantInfoKind::Theorem
    }
    pub fn is_opaque(&self) -> bool {
        self.kind() == ConstantInfoKind::Opaque
    }
    pub fn is_inductive(&self) -> bool {
        self.kind() == ConstantInfoKind::Inductive
    }
    pub fn is_constructor(&self) -> bool {
        self.kind() == ConstantInfoKind::Constructor
    }
    pub fn is_recursor(&self) -> bool {
        self.kind() == ConstantInfoKind::Recursor
    }
    pub fn is_quot(&self) -> bool {
        self.kind() == ConstantInfoKind::Quot
    }
    pub fn get_name(&self) -> &Obj {
        self.to_val().get_name()
    }
    pub fn get_lparams(&self) -> &Obj {
        self.to_val().get_lparams()
    }
    pub fn get_num_lparams(&self) -> usize {
        list_length(self.get_lparams())
    }
    pub fn get_type(&self) -> &Obj {
        self.to_val().get_type()
    }
    /// `has_value` (theorems and definitions).
    pub fn has_value(&self) -> bool {
        self.is_theorem() || self.is_definition()
    }
    /// `get_value` (a copy, as in C++).
    pub fn get_value(&self) -> Obj {
        self.to_val().get_value().clone()
    }
    /// `get_hints`.
    pub fn get_hints(&self) -> &Obj {
        if self.is_definition() {
            self.to_val().get_hints()
        } else {
            g_opaque()
        }
    }
    pub fn to_definition_val(&self) -> Val<'_> {
        self.to_val()
    }
    pub fn to_inductive_val(&self) -> Val<'_> {
        self.to_val()
    }
    pub fn to_constructor_val(&self) -> Val<'_> {
        self.to_val()
    }
    pub fn to_recursor_val(&self) -> Val<'_> {
        self.to_val()
    }
    pub fn to_quot_val(&self) -> Val<'_> {
        self.to_val()
    }
    /// `is_unsafe`.
    pub fn is_unsafe(&self) -> bool {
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
    pub fn of_declaration(d: &Obj) -> ConstantInfo {
        ConstantInfo(d.clone())
    }
    /// `constant_info(definition_val)` (tag 1).
    pub fn of_definition_val(v: &Obj) -> ConstantInfo {
        ConstantInfo(Obj::mk_cnstr(1, &[v]))
    }
    /// `constant_info(quot_val)` (tag 4).
    pub fn of_quot_val(v: &Obj) -> ConstantInfo {
        ConstantInfo(Obj::mk_cnstr(4, &[v]))
    }
    /// `constant_info(inductive_val)` (tag 5).
    pub fn of_inductive_val(v: &Obj) -> ConstantInfo {
        ConstantInfo(Obj::mk_cnstr(5, &[v]))
    }
    /// `constant_info(constructor_val)` (tag 6).
    pub fn of_constructor_val(v: &Obj) -> ConstantInfo {
        ConstantInfo(Obj::mk_cnstr(6, &[v]))
    }
    /// `constant_info(recursor_val)` (tag 7).
    pub fn of_recursor_val(v: &Obj) -> ConstantInfo {
        ConstantInfo(Obj::mk_cnstr(7, &[v]))
    }
}

/// `definition_val(...)`.
pub fn mk_definition_val(
    n: &Obj,
    lparams: &Obj,
    ty: &Obj,
    val: &Obj,
    hints: &Obj,
    safety: DefinitionSafety,
    all: &Obj,
) -> Obj {
    unsafe {
        Obj::from_owned(lean_mk_definition_val(
            n.to_obj_arg(),
            lparams.to_obj_arg(),
            ty.to_obj_arg(),
            val.to_obj_arg(),
            hints.to_obj_arg(),
            safety as u8,
            all.to_obj_arg(),
        ))
    }
}

/// `quot_kind`.
#[derive(Clone, Copy)]
#[repr(u8)]
pub enum QuotKind {
    Type = 0,
    Mk,
    Lift,
    Ind,
}

/// `quot_val(...)`.
pub fn mk_quot_val(n: &Obj, lparams: &Obj, ty: &Obj, k: QuotKind) -> Obj {
    unsafe {
        Obj::from_owned(lean_mk_quot_val(
            n.to_obj_arg(),
            lparams.to_obj_arg(),
            ty.to_obj_arg(),
            k as u8,
        ))
    }
}

/// `recursor_rule(cnstr, nfields, rhs)`.
pub fn mk_recursor_rule(cnstr: &Obj, nfields: usize, rhs: &Obj) -> Obj {
    let n = unsafe { Obj::from_owned(mk_nat(nfields)) };
    Obj::mk_cnstr(0, &[cnstr, &n, rhs])
}

/// `inductive_val(...)`.
#[allow(clippy::too_many_arguments)]
pub fn mk_inductive_val(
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
    unsafe {
        Obj::from_owned(lean_mk_inductive_val(
            n.to_obj_arg(),
            lparams.to_obj_arg(),
            ty.to_obj_arg(),
            mk_nat(nparams),
            mk_nat(nindices),
            all.to_obj_arg(),
            cnstrs.to_obj_arg(),
            mk_nat(nnested),
            u8::from(rec),
            u8::from(unsafe_),
            u8::from(is_refl),
        ))
    }
}

/// `constructor_val(...)`.
#[allow(clippy::too_many_arguments)]
pub fn mk_constructor_val(
    n: &Obj,
    lparams: &Obj,
    ty: &Obj,
    induct: &Obj,
    cidx: usize,
    nparams: usize,
    nfields: usize,
    unsafe_: bool,
) -> Obj {
    unsafe {
        Obj::from_owned(lean_mk_constructor_val(
            n.to_obj_arg(),
            lparams.to_obj_arg(),
            ty.to_obj_arg(),
            induct.to_obj_arg(),
            mk_nat(cidx),
            mk_nat(nparams),
            mk_nat(nfields),
            u8::from(unsafe_),
        ))
    }
}

/// `recursor_val(...)`.
#[allow(clippy::too_many_arguments)]
pub fn mk_recursor_val(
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
    unsafe {
        Obj::from_owned(lean_mk_recursor_val(
            n.to_obj_arg(),
            lparams.to_obj_arg(),
            ty.to_obj_arg(),
            all.to_obj_arg(),
            mk_nat(nparams),
            mk_nat(nindices),
            mk_nat(nmotives),
            mk_nat(nminors),
            rules.to_obj_arg(),
            u8::from(k),
            u8::from(unsafe_),
        ))
    }
}

/// `declaration_kind`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DeclKind {
    Axiom,
    Definition,
    Theorem,
    Opaque,
    Quot,
    MutualDefinition,
    Inductive,
}

/// `declaration::kind` (`quotDecl` is a scalar).
pub fn decl_kind(d: &Obj) -> DeclKind {
    match d.tag() {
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
pub fn decl_val(d: &Obj) -> Val<'_> {
    Val(d.field(0))
}

/// `declaration::is_unsafe`.
pub fn decl_is_unsafe(d: &Obj) -> bool {
    match decl_kind(d) {
        DeclKind::Definition => decl_val(d).get_safety() == DefinitionSafety::Unsafe,
        DeclKind::Axiom => decl_val(d).axiom_is_unsafe(),
        DeclKind::Theorem | DeclKind::Quot => false,
        DeclKind::Opaque => decl_val(d).opaque_is_unsafe(),
        DeclKind::Inductive => unsafe { lean_is_unsafe_inductive_decl(d.to_obj_arg()) != 0 },
        DeclKind::MutualDefinition => true,
    }
}

/// `inductive_decl` accessors: lparams (0), nparams (1), types (2).
pub fn ind_decl_lparams(d: &Obj) -> &Obj {
    d.field(0)
}
pub fn ind_decl_nparams(d: &Obj) -> &Obj {
    d.field(1)
}
pub fn ind_decl_types(d: &Obj) -> &Obj {
    d.field(2)
}

/// `inductive_type` accessors: name (0), type (1), ctors (2).
pub fn ind_type_name(t: &Obj) -> &Obj {
    t.field(0)
}
pub fn ind_type_type(t: &Obj) -> &Obj {
    t.field(1)
}
pub fn ind_type_cnstrs(t: &Obj) -> &Obj {
    t.field(2)
}

/// `constructor` (a `Prod Name Expr`) accessors.
pub fn constructor_name(c: &Obj) -> &Obj {
    c.field(0)
}
pub fn constructor_type(c: &Obj) -> &Obj {
    c.field(1)
}
