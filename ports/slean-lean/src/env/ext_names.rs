//! spec 036 FR4: the names of environment extensions. Up to v4.35 an `EnvExtension` has no `name` field, and slean
//! needs one: what a command reads and writes of an extension is recorded under it (spec 031 FR88), and the rules
//! that know an extension by its name (`reuse::lean`'s `PARSER` and `DECL_KEYED`) go by it. Without, all extensions
//! were one there: a change to any looked like a change to each, and no such rule ever applied.

use lean_obj::{LString, Nat, Obj, Value as _};
use lean_types::init::prelude::{Name, NameApi as _};
use lean_types::lean::environment::{
    EnvExtension, EnvExtensionApi as _, PersistentEnvExtensionApi as _,
};
use slean_base::session_cache::Fresh as _;
use std::cell::RefCell;

/// Lean's extensions that aren't persistent, each with the name v4.36.0 gives it: its declaration's, or that of the
/// function that registers it.
macro_rules! plain {
    ($($global:ident $symbol:literal $name:literal;)*) => {
        mod globals {
            lean_obj::global! {
                $(pub static $global: lean_obj::Obj = $symbol;)*
            }
        }
        static PLAIN: &[(&lean_obj::ffi::Global<Obj>, &str)] = &[$((&globals::$global, $name),)*];
    };
}

plain! {
    DEF_HEIGHT_OVERRIDE "l_Lean_defHeightOverrideExt" "Lean.defHeightOverrideExt";
    PP "l_Lean_ppExt" "Lean.ppExt";
    RESERVED_NAME_PREDICATES "l_Lean_reservedNamePredicatesExt" "Lean.reservedNamePredicatesExt";
    STRUCTURE_RESOLUTION "l_Lean_structureResolutionExt" "Lean.structureResolutionExt";
    PUBLIC_DECLS "l___private_Lean_Compiler_LCNF_PublicDeclsExt_0__Lean_Compiler_LCNF_publicDeclsExt" "Lean.Compiler.LCNF.mkOrderedDeclSetExt";
    CATEGORY_PARSER_FN "l_Lean_Parser_categoryParserFnExtension" "Lean.Parser.categoryParserFnExtension";
    PARSER_ALIAS "l_Lean_Parser_aliasExtension" "Lean.Parser.aliasExtension";
    CLOSED_TERM_CACHE "l_Lean_closedTermCacheExt" "Lean.closedTermCacheExt";
    BASE_TYPE "l_Lean_Compiler_LCNF_baseTypeExt" "Lean.Compiler.LCNF.CacheExtension.register";
    AUX_DECL_CACHE "l_Lean_Compiler_LCNF_auxDeclCacheExt" "Lean.Compiler.LCNF.CacheExtension.register";
    BASE_TRANSPARENT_DECLS "l___private_Lean_Compiler_LCNF_PhaseExt_0__Lean_Compiler_LCNF_baseTransparentDeclsExt" "Lean.Compiler.LCNF.mkOrderedDeclSetExt";
    MONO_TRANSPARENT_DECLS "l___private_Lean_Compiler_LCNF_PhaseExt_0__Lean_Compiler_LCNF_monoTransparentDeclsExt" "Lean.Compiler.LCNF.mkOrderedDeclSetExt";
    IMPURE_TRANSPARENT_DECLS "l___private_Lean_Compiler_LCNF_PhaseExt_0__Lean_Compiler_LCNF_impureTransparentDeclsExt" "Lean.Compiler.LCNF.mkOrderedDeclSetExt";
    IMPURE "l_Lean_Compiler_LCNF_impureExt" "Lean.Compiler.LCNF.impureExt";
    DECL_ORDER "l_Lean_Compiler_LCNF_declOrderExt" "Lean.Compiler.LCNF.mkOrderedDeclSetExt";
    SIMPLE_GROUND_DECL "l___private_Lean_Compiler_LCNF_SimpleGroundExpr_0__Lean_Compiler_LCNF_simpleGroundDeclExt" "_private.Lean.Compiler.LCNF.SimpleGroundExpr.0.Lean.Compiler.LCNF.simpleGroundDeclExt";
    MOD_DOCSTRING_STATE "l___private_Lean_Elab_DocString_0__Lean_Doc_modDocstringStateExt" "_private.Lean.Elab.DocString.0.Lean.Doc.modDocstringStateExt";
    AUX_LEMMAS "l_Lean_Meta_auxLemmasExt" "Lean.Meta.auxLemmasExt";
    EQNS "l_Lean_Meta_eqnsExt" "Lean.Meta.eqnsExt";
    MATCH_EQNS "l_Lean_Meta_Match_matchEqnsExt" "Lean.Meta.Match.matchEqnsExt";
    SPARSE_CASES_ON_CACHE "l___private_Lean_Meta_Constructions_SparseCasesOn_0__Lean_Meta_sparseCasesOnCacheExt" "_private.Lean.Meta.Constructions.SparseCasesOn.0.Lean.Meta.sparseCasesOnCacheExt";
    MATCHER "l___private_Lean_Meta_Match_Match_0__Lean_Meta_Match_matcherExt" "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.matcherExt";
    CBV_THEOREMS_LOOKUP "l___private_Lean_Meta_Tactic_Cbv_TheoremsLookup_0__Lean_Meta_Tactic_Cbv_cbvTheoremsLookup" "_private.Lean.Meta.Tactic.Cbv.TheoremsLookup.0.Lean.Meta.Tactic.Cbv.cbvTheoremsLookup";
    LEAN_OUTPUT "l___private_Lean_Elab_DocString_Builtin_0__Lean_Doc_leanOutputExt" "_private.Lean.Elab.DocString.Builtin.0.Lean.Doc.leanOutputExt";
    STORED_TRACES "l___private_Lean_PostprocessTraces_StoredTraces_0__Lean_PostprocessTraces_storedTracesExt" "_private.Lean.PostprocessTraces.StoredTraces.0.Lean.PostprocessTraces.storedTracesExt";
}

/// The name that prints as `s`: a number is one of its numbers.
fn dotted(s: &str) -> Name {
    s.split('.')
        .fold(Name::anonymous(), |pre, c| match c.parse() {
            Ok(n) => Name::num(pre, Nat::from_u64(n)),
            Err(_) => Name::str(pre, LString::new(c)),
        })
}

/// The name of the extension at the index `idx` of this session's registry: the one a persistent extension is
/// registered under, one of Lean's own [`PLAIN`] ones', and `EnvExtension.<idx>` for another, a package's.
pub(crate) fn of_index(idx: &Nat) -> Name {
    slean_base::session_cache! {
        static NAMES: RefCell<Vec<Option<Name>>> = const { RefCell::new(Vec::new()) };
    }
    let unnamed = || Name::num(dotted("EnvExtension"), idx.clone());
    // (Lean's own are registered while the process starts, and their globals set after that)
    let Some(i) = idx.to_small().filter(|i| *i < 1 << 16) else {
        return unnamed();
    };
    if lean_types::externs::init::system::io::initializing() {
        return unnamed();
    }
    if let Some(name) = NAMES.with_fresh(|n| n.borrow().get(i).cloned().flatten()) {
        return name;
    }
    let here = |idx: &Nat| idx.to_small() == Some(i);
    let persistent = crate::env::module_data::persistent_env_extensions();
    let mut persistent = persistent.iter();
    let persistent = persistent.find(|e| here(e.to_env_extension().idx()));
    let plain = || {
        let is = |g: &Obj| here(EnvExtension::<Obj>::cast_ref(g).idx());
        let mut named = PLAIN.iter().filter(|(global, _)| is(global.get()));
        named.next().map(|(_, name)| dotted(name))
    };
    let Some(name) = persistent.map(|e| e.name().clone()).or_else(plain) else {
        // (it may be on its way to become a persistent one: `registerPersistentEnvExtension`)
        return unnamed();
    };
    NAMES.with_fresh(|n| {
        let mut n = n.borrow_mut();
        if n.len() <= i {
            n.resize(i + 1, None);
        }
        n[i] = Some(name.clone());
    });
    name
}
