//! Lean's closed terms in the vocabulary ports (the constants, names and strings Lean/Expr.lean,
//! Lean/Declaration.lean and the recognizers build from literals): each built once, outside the
//! heartbeat budget (`lean_obj::LeanLazy`), and returned shared on every call, as Lean's compiled
//! code shares its closed terms (spec 002 FR16). One static per distinct term, as Lean's
//! closed-term cache shares identical terms across definitions.

use lean_obj::{LString, LeanLazy};
use lean_types::List;
use lean_types::init::prelude::{Name, NameApi};
use lean_types::lean::expr::{Expr, ExprApi};
use lean_types::lean::level::{Level, LevelApi};
use lean_types::prelude::*;

/// The name with these dot-separated string components (each a closed string).
pub fn mk_name(s: &str) -> Name {
    s.split('.')
        .fold(Name::anonymous(), |n, p| Name::str(n, LString::new(p)))
}

macro_rules! names {
    ($($id:ident = $s:literal;)*) => {$(
        pub static $id: LeanLazy<Name> = LeanLazy::new(|| mk_name($s));
    )*};
}
macro_rules! strings {
    ($($id:ident = $s:literal;)*) => {$(
        pub static $id: LeanLazy<LString> = LeanLazy::new(|| LString::new($s));
    )*};
}
macro_rules! consts {
    ($($id:ident = $n:ident;)*) => {$(
        pub static $id: LeanLazy<Expr> =
            LeanLazy::new(|| Expr::r#const($n.get().clone(), List::nil()));
    )*};
}

names! {
    NAT = "Nat";
    STRING = "String";
    UNIT = "Unit";
    UNDERSCORE = "_";
    INST_OF_NAT_NAT = "instOfNatNat";
    OF_NAT_OF_NAT = "OfNat.ofNat";
    CHAR_OF_NAT = "Char.ofNat";
    DECIDABLE_IS_TRUE = "Decidable.isTrue";
    DECIDABLE_IS_FALSE = "Decidable.isFalse";
    OUT_PARAM = "outParam";
    SEMI_OUT_PARAM = "semiOutParam";
    OPT_PARAM = "optParam";
    AUTO_PARAM = "autoParam";
    FALSE = "False";
    TRUE = "True";
    BOOL_FALSE = "Bool.false";
    BOOL_TRUE = "Bool.true";
    NEG_NEG = "Neg.neg";
    INACCESSIBLE = "_inaccessible";
    PAT_WITH_REF = "_patWithRef";
    LHS_GOAL = "_lhsGoal";
    EQ = "Eq";
    NE = "Ne";
    IFF = "Iff";
    NOT = "Not";
    OR = "Or";
    AND = "And";
    HEQ = "HEq";
    NAT_ADD = "Nat.add";
    ITE = "ite";
    DITE = "dite";
    LIST_NIL = "List.nil";
    LIST_CONS = "List.cons";
    LIST_TO_ARRAY = "List.toArray";
    PROD = "Prod";
    SORRY_AX = "sorryAx";
    QUOT = "Quot";
    CLASSICAL_EM = "Classical.em";
    NAT_SUCC = "Nat.succ";
    INT = "Int";
    PP_EXPLICIT = "pp.explicit";
    PP_UNIVERSES = "pp.universes";
    PP_PI_BINDER_TYPES = "pp.piBinderTypes";
    PP_FUN_BINDER_TYPES = "pp.funBinderTypes";
    PP_NUMERIC_TYPES = "pp.numericTypes";
}

strings! {
    REC = "rec";
    BVAR = "bvar";
    FVAR = "fvar";
    MVAR = "mvar";
    SORT = "sort";
    CONST = "const";
    APP = "app";
    LAM = "lam";
    FORALL_E = "forallE";
    LET_E = "letE";
    LIT = "lit";
    MDATA = "mdata";
    PROJ = "proj";
}

consts! {
    C_NAT = NAT;
    C_STRING = STRING;
    C_UNIT = UNIT;
    C_INST_OF_NAT_NAT = INST_OF_NAT_NAT;
    C_DECIDABLE_IS_TRUE = DECIDABLE_IS_TRUE;
    C_DECIDABLE_IS_FALSE = DECIDABLE_IS_FALSE;
    C_TRUE = TRUE;
    C_NOT = NOT;
    C_OR = OR;
    C_AND = AND;
    C_IFF = IFF;
    C_CLASSICAL_EM = CLASSICAL_EM;
    C_NAT_SUCC = NAT_SUCC;
    C_INT = INT;
}

/// `Level.one` (`succ zero`).
pub static LEVEL_ONE: LeanLazy<Level> = LeanLazy::new(|| Level::succ(Level::zero()));
/// `mkConst ``OfNat.ofNat [Level.zero]`.
pub static C_OF_NAT_OF_NAT_0: LeanLazy<Expr> = LeanLazy::new(|| {
    Expr::r#const(
        OF_NAT_OF_NAT.get().clone(),
        List::from_vec(vec![Level::zero()]),
    )
});
