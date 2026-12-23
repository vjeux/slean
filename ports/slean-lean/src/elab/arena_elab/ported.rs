//! Which syntax kinds the native elaborator takes, and when: a kind only while Lean itself would run
//! the built-in elaborator the engine is the port of, on the forms that elaborator gets (spec 027
//! FR48).

use super::*;
use crate::env::keyed_decls_attribute::get_entries;
use lean_types::lean::keyed_decls_attribute::AttributeEntry;

/// A syntax kind, the built-in elaborator the engine ports for it, and the kind's built-in macros,
/// which rewrite the forms that elaborator does not take before it runs.
struct Ported {
    kind: &'static LeanLazy<Name>,
    elab: &'static LeanLazy<Name>,
    macros: &'static [&'static LeanLazy<Name>],
}

const fn ported(kind: &'static LeanLazy<Name>, elab: &'static LeanLazy<Name>) -> Ported {
    Ported {
        kind,
        elab,
        macros: &[],
    }
}

names! {
    pub(crate) APP = "Lean.Elab.Term.elabApp";
    IDENT = "Lean.Elab.Term.elabIdent";
    pub(crate) PROJ = "Lean.Elab.Term.elabProj";
    PIPE_PROJ = "Lean.Elab.Term.elabPipeProj";
    DOT_IDENT = "Lean.Elab.Term.elabDotIdent";
    pub(crate) EXPLICIT = "Lean.Elab.Term.elabExplicit";
    EXPAND_EXPLICIT_FUN = "Lean.Elab.Term.expandExplicitFun";
    EXPLICIT_UNIV = "Lean.Elab.Term.elabExplicitUniv";
    NUM_LIT = "Lean.Elab.Term.elabNumLit";
    STR_LIT = "Lean.Elab.Term.elabStrLit";
    CHAR_LIT = "Lean.Elab.Term.elabCharLit";
    QUOTED_NAME = "Lean.Elab.Term.elabQuotedName";
    HOLE = "Lean.Elab.Term.elabHole";
    SYNTHETIC_HOLE = "Lean.Elab.Term.elabSyntheticHole";
    PROP = "Lean.Elab.Term.elabProp";
    pub(crate) SORT = "Lean.Elab.Term.elabSort";
    TYPE = "Lean.Elab.Term.elabTypeStx";
    ARROW = "Lean.Elab.Term.elabArrow";
    DEP_ARROW = "Lean.Elab.Term.elabDepArrow";
    FORALL = "Lean.Elab.Term.elabForall";
    EXPAND_FORALL = "Lean.Elab.Term.expandForall";
    pub(crate) FUN = "Lean.Elab.Term.elabFun";
    EXPAND_FUN = "Lean.Elab.Term.expandFun";
    LET = "Lean.Elab.Term.elabLetDecl";
    HAVE = "Lean.Elab.Term.elabHaveDecl";
    BINOP = "Lean.Elab.Term.Op.elabBinOp";
    BINREL = "Lean.Elab.Term.Op.elabBinRel";
    UNOP = "Lean.Elab.Term.Op.elabUnOp";
    ANONYMOUS_CTOR = "Lean.Elab.Term.elabAnonymousCtor";
    TYPE_ASCRIPTION = "Lean.Elab.Term.elabTypeAscription";
    EXPAND_TYPE_ASCRIPTION = "Lean.Elab.Term.expandTypeAscription";
    STRUCT_INST = "Lean.Elab.Term.StructInst.elabStructInst";
    EXPAND_STRUCT_INST_FIELDS = "Lean.Elab.Term.StructInst.expandStructInstFields";
    EXPAND_STRUCT_INST_EXPECTED_TYPE = "Lean.Elab.Term.StructInst.expandStructInstExpectedType";
}

/// How many kinds [`PORTED`] has.
pub(super) const COUNT: usize = 28;

/// The kinds the engine takes. Parentheses are none of them: Lean has no elaborator for them, only
/// `expandParen`, a macro run like any other.
static PORTED: [Ported; COUNT] = [
    ported(&KIND_IDENT, &IDENT),
    ported(&KIND_APP, &APP),
    ported(&KIND_NUM, &NUM_LIT),
    ported(&KIND_BINOP, &BINOP),
    ported(&KIND_BINREL, &BINREL),
    ported(&KIND_UNOP, &UNOP),
    ported(&lval::KIND_PROJ, &PROJ),
    ported(&lval::KIND_PIPE_PROJ, &PIPE_PROJ),
    ported(&KIND_DOT_IDENT, &DOT_IDENT),
    ported(&KIND_HOLE, &HOLE),
    ported(&KIND_SYNTHETIC_HOLE, &SYNTHETIC_HOLE),
    ported(&KIND_ARROW, &ARROW),
    ported(&binders::KIND_DEP_ARROW, &DEP_ARROW),
    ported(&binders::KIND_LET, &LET),
    ported(&binders::KIND_HAVE, &HAVE),
    ported(&KIND_ANONYMOUS_CTOR, &ANONYMOUS_CTOR),
    ported(&KIND_PROP, &PROP),
    ported(&KIND_TYPE, &TYPE),
    ported(&KIND_SORT, &SORT),
    ported(&KIND_STR, &STR_LIT),
    ported(&KIND_CHAR, &CHAR_LIT),
    ported(&KIND_QUOTED_NAME, &QUOTED_NAME),
    ported(&KIND_EXPLICIT_UNIV, &EXPLICIT_UNIV),
    Ported {
        kind: &KIND_EXPLICIT,
        elab: &EXPLICIT,
        macros: &[&EXPAND_EXPLICIT_FUN],
    },
    Ported {
        kind: &binders::KIND_FORALL,
        elab: &FORALL,
        macros: &[&EXPAND_FORALL],
    },
    Ported {
        kind: &binders::KIND_FUN,
        elab: &FUN,
        macros: &[&EXPAND_FUN],
    },
    Ported {
        kind: &KIND_TYPE_ASCRIPTION,
        elab: &TYPE_ASCRIPTION,
        macros: &[&EXPAND_TYPE_ASCRIPTION],
    },
    Ported {
        kind: &KIND_STRUCT_INST,
        elab: &STRUCT_INST,
        macros: &[
            &EXPAND_STRUCT_INST_FIELDS,
            &EXPAND_STRUCT_INST_EXPECTED_TYPE,
        ],
    },
];

/// `kind`'s place in [`PORTED`].
pub(super) fn index(kind: &Name) -> Option<usize> {
    PORTED.iter().position(|p| kind == p.kind.get())
}

/// Whether Lean would elaborate the `i`-th kind in `env`, its macros run, with the elaborator the
/// engine ports: the only one the kind has left there. A user's elaborator in front of it, or in the
/// place of an erased one, runs through `elabUsingElabFns`, and so does an erased one's error. Its
/// built-in macros must be there too, so that only the forms it takes reach it.
pub(super) fn runs(env: &LeanEnvironment, i: usize) -> bool {
    let p = &PORTED[i];
    let decl = |e: &AttributeEntry<lean_obj::Obj>| e.to_o_lean_entry().decl_name().clone();
    let elabs = get_entries(
        crate::lean_globals::lean::elab::term::term_elab_m::TERM_ELAB_ATTRIBUTE.get(),
        env.clone(),
        p.kind.get(),
    );
    let mut elabs = elabs.iter();
    let only = match (elabs.next(), elabs.next()) {
        (Some(e), None) => decl(e) == *p.elab.get(),
        _ => false,
    };
    only && (p.macros.is_empty() || {
        let macros = get_entries(
            crate::lean_globals::lean::elab::util::MACRO_ATTRIBUTE.get(),
            env.clone(),
            p.kind.get(),
        );
        p.macros
            .iter()
            .all(|m| macros.iter().any(|e| decl(e) == *m.get()))
    })
}

/// Each kind with its elaborator and macros, for the unit test that holds them against Lean's
/// sources.
#[doc(hidden)]
pub fn table() -> impl Iterator<Item = (&'static Name, &'static Name, Vec<&'static Name>)> {
    PORTED.iter().map(|p| {
        (
            p.kind.get(),
            p.elab.get(),
            p.macros.iter().map(|m| m.get()).collect(),
        )
    })
}
