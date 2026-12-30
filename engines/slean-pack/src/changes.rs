//! spec 043 FR34: of which names a module says something else after it was built again.
//!
//! After an edit a module above runs again, unless the record of its last run has none of these names (`proofs/ChangedNames.lean`: `kept`). What they
//! are is asked here, of the two packs ([`steps`]): the names for which one has a row that the other hasn't, or another one ([`Changed`]). Whatever else differs is an error, after which every module above runs: what one got from a table that's read as a whole, from a header
//! or by the order of the imports isn't the answer for a name.

use crate::adapter::{Error, PartInfo, part_infos};
use crate::form::gathered::{Gathered, Map};
use crate::format::{ConstRow, NONE, Ref, const_kind};
use crate::raw::{Consts, Error as PackError, Lists, Pack, Values};
use crate::terms::TermTables;
use slean_base::hash::string_hash;
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_base::name;
use slean_base::names::{Name, NameLit, Part};
use slean_base::part::Part as FilePart;
use slean_base::record::{EACH_MODULE, Id, Record};
use slean_olean::{Image, ModuleData};
use slean_term::Store;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

type Result<T> = std::result::Result<T, Error>;

/// Names, by the hash that Lean gives them (`Name.hash`), which is what they're compared by; the text is for people.
pub type Names = BTreeMap<u64, String>;

/// Of what a module says something else than before: more, something else, or nothing any more.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Changed {
    /// The names of constants, functions and helpers, or of what a table has an entry for.
    pub names: Names,
    /// Those of them by which code that names them runs otherwise: that are there or gone, or whose code is another.
    pub codes: BTreeSet<u64>,
    /// The theorems that have another proof, and else are as they were: who only uses one is told nothing else.
    pub proofs: Names,
    /// What `names` end in, by `String.hash`. (Two names can share a hash, and end otherwise.)
    pub ends: BTreeSet<u64>,
    /// The namespaces that it has and hadn't or the other way round, or that it shows to others.
    pub spaces: Names,
    /// The declarations that stand elsewhere in the source.
    pub moved: Names,
    /// The tables that have other entries, by their names.
    pub tables: Names,
}

/// What a module above sees of one: which of its files it's given.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum View {
    /// Of one of the module system what it shows to everybody, and its code (`import`).
    Plain,
    /// All of them (`import all`, and whoever isn't in the module system).
    All,
}

impl View {
    pub const EACH: [View; 2] = [View::Plain, View::All];

    /// The files that it has. (`lean` opens the server's with the private one alone: `ImportArtifacts.oleanParts`.)
    pub fn files(self) -> &'static [FilePart] {
        match self {
            View::Plain => &[FilePart::Olean, FilePart::IrSig, FilePart::Ir],
            View::All => &FilePart::LEVELS,
        }
    }

    fn has(self, part: &PartInfo) -> bool {
        FilePart::of_level(part.level).is_some_and(|file| self.files().contains(&file))
    }
}

impl Changed {
    /// The module says something else of `name`.
    fn name(&mut self, name: &Name, code: bool) {
        let hash = name.lean_hash();
        if code {
            self.codes.insert(hash);
        }
        // (a number at the end is no word that anybody could ask for)
        let end = name.last().and_then(Part::as_bytes);
        self.ends.extend(end.map(string_hash));
        self.names.insert(hash, name.to_string());
    }

    /// Takes out all that `later` has, too.
    pub(crate) fn without(&mut self, later: &Changed) {
        let Changed {
            names,
            codes,
            proofs,
            ends,
            spaces,
            moved,
            tables,
        } = later;
        let each = [
            (&mut self.names, names),
            (&mut self.proofs, proofs),
            (&mut self.spaces, spaces),
            (&mut self.moved, moved),
            (&mut self.tables, tables),
        ];
        for (its, later) in each {
            its.retain(|hash, _| !later.contains_key(hash));
        }
        self.codes.retain(|hash| !codes.contains(hash));
        self.ends.retain(|end| !ends.contains(end));
    }

    /// What the record `r` of a module above has of it, if anything: that module's answer may be another one now, so it
    /// runs again. (`proofs/ChangedNames.lean`: `Untouched`, for each question that's `noted`.) `module` is this module's
    /// name, by its hash.
    pub fn asked_in(&self, r: &Record<Id>, module: u64) -> Option<String> {
        let one_of = |what: &str, names: &Names, asked: &BTreeSet<Id>| {
            let hit = names.iter().find(|(h, _)| asked.contains(&Id::of(**h)));
            hit.map(|(_, name)| format!("{what} {name}"))
        };
        let end = || self.ends.iter().find(|h| r.ends.contains(&Id::of(**h)));
        let given = |t: &u64| {
            let of = |module: u64| r.tables.contains(&(Id::of(*t), Id::of(module)));
            of(module) || of(EACH_MODULE)
        };
        (one_of("the name", &self.names, &r.names))
            .or_else(|| one_of("the function", &self.names, &r.codes))
            .or_else(|| one_of("the proof of", &self.proofs, &r.proofs))
            .or_else(|| one_of("the namespace", &self.spaces, &r.spaces))
            .or_else(|| one_of("the place of", &self.moved, &r.places))
            .or_else(|| end().map(|_| "the names that end as one of these does".to_string()))
            .or_else(|| {
                let table = self.tables.iter().find(|(t, _)| given(t));
                table.map(|(_, name)| format!("all of the table {name}"))
            })
    }
}

/// Why a module has to run again, whose pack keeps `r` of its last run's record, if it has to. `below`: the modules that it loads and that changed, each by its
/// name's hash and with how, more than once if it changed several times; `elsewhere(name, i)`: whether it loads another module than the one at place
/// `i` of `below` that has the name now, or had it before; `comes_to(given, changed)`: whether one of the functions `given` comes to one of `changed` in
/// the modules that it loads ([`crate::calls`]), if anybody can say; the run was given functions of the packages', too, which aren't among `given`.
/// (`proofs/ChangedNames.lean`: `again`, `kept_by_lake`.)
pub fn why_again<'a>(
    r: &Record<Id>,
    below: impl IntoIterator<Item = (u64, std::result::Result<&'a Changed, &'a String>)>,
    elsewhere: impl Fn(u64, usize) -> bool,
    comes_to: impl FnOnce(&BTreeSet<Id>, &BTreeSet<u64>) -> Option<bool>,
) -> Option<String> {
    if let Some(why) = r.whole.first() {
        return Some(why.to_string());
    }
    let mut codes = BTreeSet::new();
    for (i, (module, how)) in below.into_iter().enumerate() {
        let changed = match how {
            Err(what) => return Some(format!("not only by names: {what}")),
            Ok(changed) => changed,
        };
        if let Some(why) = changed.asked_in(r, module) {
            return Some(why);
        }
        if let Some((_, name)) = changed.names.iter().find(|(h, _)| elsewhere(**h, i)) {
            return Some(format!("two modules have {name}"));
        }
        codes.extend(&changed.codes);
    }
    if codes.is_empty() {
        return None;
    }
    match comes_to(&r.codes, &codes) {
        Some(false) => None,
        Some(true) => {
            Some("a function that it was given comes to one that's otherwise".to_string())
        }
        None => Some("nobody knows what the functions come to that it was given".to_string()),
    }
}

/// Where an entry of a table has the declaration that it's about.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Key {
    /// It's the name.
    Own,
    /// Its first field.
    First,
    /// The first field of its first field.
    Second,
}

impl Key {
    /// How many first fields down it is.
    fn fields(self) -> usize {
        match self {
            Key::Own => 0,
            Key::First => 1,
            Key::Second => 2,
        }
    }
}

/// What an entry of a table is for the name that it's about.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum As {
    /// Something that's asked of the module that has the name.
    Entry,
    /// The same, and code that names it runs by that: its body, the C function that it is, or what C calls it by.
    Code,
    /// Where it stands in the source: the one thing that may be otherwise for a name that was there.
    Place,
    /// That it's a namespace, which it can be without being anything else.
    Namespace,
}

/// The tables of Lean's own that answer for a name with the entry that the module declaring it has, and with nothing
/// else, each under the function that reads it. Importing them does nothing, but for three: `Match.Extension`, `classExtension` and
/// `namespacesExt` make a map of all entries by name. (`attribute [class] C` puts one for another module's `C` into this one's table: then two modules
/// say something of `C`.)
#[rustfmt::skip]
pub const BY_NAME: &[(NameLit, Key, As)] = &[
    // `IR.findEnvDecl`
    (name!("Lean.IR.declMapExt"), Key::First, As::Code),
    // `TagDeclarationExtension.isTagged`
    (name!("Lean.protectedExt"), Key::Own, As::Entry),
    (name!("Lean.auxRecExt"), Key::Own, As::Entry),
    (name!("_private.Lean.AuxRecursor.0.Lean.sparseCasesOnExt"), Key::Own, As::Entry),
    (name!("Lean.noncomputableExt"), Key::Own, As::Entry),
    (name!("recExt"), Key::Own, As::Entry),
    (name!("Lean.Meta.completionBlackListExt"), Key::Own, As::Entry),
    (name!("Lean.Meta.matcherLikeExt"), Key::Own, As::Entry),
    (name!("_private.Lean.Compiler.MetaAttr.0.Lean.metaExt"), Key::Own, As::Entry),
    // `isDeclMeta` (which asks the module that has `f._boxed` for `f`)
    (name!("_private.Lean.Compiler.MetaAttr.0.Lean.declMetaExt"), Key::Own, As::Entry),
    // `TagAttribute.hasTag`
    (name!("Lean.defeqAttr"), Key::Own, As::Entry),
    (name!("Lean.backwardDefeqAttr"), Key::Own, As::Entry),
    (name!("Lean.matchPatternAttr"), Key::Own, As::Entry),
    (name!("Lean.Meta.coeDeclAttr"), Key::Own, As::Entry),
    (name!("Lean.ppNoDotAttr"), Key::Own, As::Entry),
    (name!("Lean.ppUsingAnonymousConstructorAttr"), Key::Own, As::Entry),
    (name!("Lean.Elab.incrementalAttr"), Key::Own, As::Entry),
    (name!("Lean.Elab.Term.elabAsElim"), Key::Own, As::Entry),
    (name!("Lean.Elab.Term.elabWithoutExpectedTypeAttr"), Key::Own, As::Entry),
    (name!("Lean.Elab.ComputedFields.computedFieldAttr"), Key::Own, As::Entry),
    (name!("Lean.Elab.Tactic.noFallbackAttr"), Key::Own, As::Entry),
    (name!("Lean.Elab.Tactic.Do.SpecAttr.specInvariantAttr"), Key::Own, As::Entry),
    (name!("Lean.Compiler.nospecializeAttr"), Key::Own, As::Entry),
    (name!("Lean.Compiler.weakSpecializeAttr"), Key::Own, As::Entry),
    (name!("Lean.neverExtractAttr"), Key::Own, As::Entry),
    (name!("Lean.IR.UnboxResult.unboxAttr"), Key::Own, As::Entry),
    (name!("_private.Lean.Compiler.LCNF.ToImpure.0.Lean.Compiler.LCNF.taggedReturnAttr"), Key::Own, As::Entry),
    // `ParametricAttribute.getParam?`
    (name!("Lean.Linter.deprecatedAttr"), Key::First, As::Entry),
    (name!("Lean.Compiler.implementedByAttr"), Key::First, As::Entry),
    (name!("Lean.Compiler.specializeAttr"), Key::First, As::Entry),
    (name!("Lean.Meta.recursorAttribute"), Key::First, As::Entry),
    (name!("_private.Lean.Meta.MethodSpecs.0.Lean.methodSpecsAttr"), Key::First, As::Entry),
    // the same, and for a function's code `LeanEnv::is_extern_in` (whoever takes all that a module exports says so)
    (name!("Lean.externAttr"), Key::First, As::Code),
    (name!("Lean.exportAttr"), Key::First, As::Code),
    // `EnumAttributes.getValue`
    (name!("Lean.Compiler.inlineAttrs"), Key::First, As::Entry),
    // `MapDeclarationExtension.find?`
    (name!("Lean.declRangeExt"), Key::First, As::Place),
    (name!("Lean.docStringExt"), Key::First, As::Entry),
    (name!("_private.Lean.DocString.Extension.0.Lean.inheritDocStringExt"), Key::First, As::Entry),
    (name!("Lean.versoDocStringExt"), Key::First, As::Entry),
    (name!("_private.Lean.OriginalConstKind.0.Lean.privateConstKindsExt"), Key::First, As::Entry),
    (name!("Lean.noConfusionExt"), Key::First, As::Entry),
    (name!("Lean.projectionFnInfoExt"), Key::First, As::Entry),
    (name!("Lean.auxParentProjInfoExt"), Key::First, As::Entry),
    (name!("Lean.Meta.congrKindsExt"), Key::First, As::Entry),
    (name!("Lean.Meta.funIndInfoExt"), Key::First, As::Entry),
    (name!("Lean.Meta.structuralRecArgPosExt"), Key::First, As::Entry),
    (name!("_private.Lean.Meta.Constructions.SparseCasesOn.0.Lean.Meta.sparseCasesOnInfoExt"), Key::First, As::Entry),
    (name!("Lean.Elab.Structural.eqnInfoExt"), Key::First, As::Entry),
    (name!("Lean.Elab.WF.eqnInfoExt"), Key::First, As::Entry),
    (name!("Lean.Elab.PartialFixpoint.eqnInfoExt"), Key::First, As::Entry),
    (name!("_private.Lean.Compiler.LCNF.MonoTypes.0.Lean.Compiler.LCNF.trivialStructureInfoExt"), Key::First, As::Entry),
    (name!("Lean.Compiler.LCNF.monoTypeExt"), Key::First, As::Entry),
    (name!("_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureTypeExt"), Key::First, As::Entry),
    (name!("_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureTrivialStructureInfoExt"), Key::First, As::Entry),
    (name!("_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.ctorLayoutExt"), Key::First, As::Entry),
    // `getReducibilityStatusCore`
    (name!("reducibilityCore"), Key::First, As::Entry),
    // `ExportedAxiomsState.find?`
    (name!("_private.Lean.Util.CollectAxioms.0.Lean.exportedAxiomsExt"), Key::First, As::Entry),
    // `getStructureInfo?`
    (name!("_private.Lean.Structure.0.Lean.structureExt"), Key::First, As::Entry),
    // `isClass`, `getOutParamPositions?`, `getOutLevelParamPositions?`
    (name!("Lean.classExtension"), Key::First, As::Entry),
    // `Match.Extension.getMatcherInfo?`
    (name!("Lean.Meta.Match.Extension.extension"), Key::First, As::Entry),
    // `getBaseDecl?`, `getMonoDecl?`, `getImpureSignature?`, `getSpecParamInfo?`, `getFunctionSummary?`
    (name!("Lean.Compiler.LCNF.baseExt"), Key::Second, As::Entry),
    (name!("Lean.Compiler.LCNF.monoExt"), Key::Second, As::Entry),
    (name!("Lean.Compiler.LCNF.impureSigExt"), Key::First, As::Entry),
    (name!("Lean.Compiler.LCNF.specExtension"), Key::First, As::Entry),
    (name!("Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt"), Key::First, As::Entry),
    // `Environment.isNamespace`
    (name!("_private.Lean.Namespace.0.Lean.namespacesExt"), Key::Own, As::Namespace),
];

/// The tables that are only read by asking for one module's part.
#[rustfmt::skip]
pub const ITS_OWN: &[NameLit] = &[
    name!("_private.Lean.DocString.Extension.0.Lean.moduleDocExt"),
    name!("_private.Lean.DocString.Extension.0.Lean.versoModuleDocExt"),
    name!("_private.Lean.ExtraModUses.0.Lean.extraModUses"),
    name!("Lean.Linter.lintLogExt"),
    name!("Lean.Linter.codeQualityLogExt"),
];

/// Lean's other tables: nobody notes who is given something of one, so an entry more there is something else to everybody. (Every table that Lean registers itself is in one of
/// these three lists, or a run's record says that nothing can be said: `environment.rs`, `before_programs`. One that's in none is a program's: its runs note it wherever its entries go.)
#[rustfmt::skip]
pub const UNNOTED: &[NameLit] = &[
    name!("Lean.CodeAction.cmdCodeActionExt"),
    name!("Lean.CodeAction.holeCodeActionExt"),
    name!("Lean.Compiler.CSimp.ext"),
    name!("Lean.Compiler.LCNF.Simp.ConstantFold.folderExt"),
    name!("Lean.Compiler.LCNF.passManagerExt"),
    name!("Lean.Compiler.LCNF.postponedCompileDeclsExt"),
    name!("Lean.Doc.DeferredCheck.handlerExt"),
    name!("Lean.Doc.codeBlockSuggestionExt"),
    name!("Lean.Doc.codeSuggestionExt"),
    name!("Lean.Doc.deferredCheckExt"),
    name!("Lean.Doc.docBlockMdExt"),
    name!("Lean.Doc.docCodeBlockExt"),
    name!("Lean.Doc.docCommandExt"),
    name!("Lean.Doc.docDirectiveExt"),
    name!("Lean.Doc.docInlineMdExt"),
    name!("Lean.Doc.docRoleExt"),
    name!("Lean.Elab.Command.assertExistsExt"),
    name!("Lean.Elab.Command.commandElabAttribute"),
    name!("Lean.Elab.Command.inductiveElabAttr"),
    name!("Lean.Elab.Do.controlInfoElemAttribute"),
    name!("Lean.Elab.Do.doElemElabAttribute"),
    name!("Lean.Elab.Tactic.Do.SpecAttr.mvcgenSimpExt"),
    name!("Lean.Elab.Tactic.Do.SpecAttr.mvcgenSimpExt.moduleSummary"),
    name!("Lean.Elab.Tactic.Grind.grindTacElabAttribute"),
    name!("Lean.Elab.Tactic.Grind.symDSimprocElabAttribute"),
    name!("Lean.Elab.Tactic.Grind.symDischargerElabAttribute"),
    name!("Lean.Elab.Tactic.Grind.symSimprocElabAttribute"),
    name!("Lean.Elab.Tactic.Omega.bitvec_to_nat"),
    name!("Lean.Elab.Tactic.Omega.bitvec_to_nat.moduleSummary"),
    name!("Lean.Elab.Tactic.Try.trySuggestionExtension"),
    name!("Lean.Elab.Tactic.Try.tryTacticElabAttribute"),
    name!("Lean.Elab.Tactic.VCGen.frameProcExt"),
    name!("Lean.Elab.Tactic.VCGen.rintroExt"),
    name!("Lean.Elab.Tactic.VCGen.vcgenSimpExt"),
    name!("Lean.Elab.Tactic.tacticElabAttribute"),
    name!("Lean.Elab.Term.Quotation.precheckAttribute"),
    name!("Lean.Elab.Term.termElabAttribute"),
    name!("Lean.Elab.WF.wfPreprocessSimpExtension"),
    name!("Lean.Elab.WF.wfPreprocessSimpExtension.moduleSummary"),
    name!("Lean.Elab.deprecatedArgExt"),
    name!("Lean.Elab.deprecatedSyntaxExt"),
    name!("Lean.Elab.deprecatedSyntaxReplacementExt"),
    name!("Lean.Elab.macroAttribute"),
    name!("Lean.LibrarySuggestions.librarySuggestionsAttr"),
    name!("Lean.LibrarySuggestions.librarySuggestionsExt"),
    name!("Lean.LibrarySuggestions.moduleDenyListExt"),
    name!("Lean.LibrarySuggestions.nameDenyListExt"),
    name!("Lean.LibrarySuggestions.typePrefixDenyListExt"),
    name!("Lean.Linter.CodeQuality.packageCheckExt"),
    name!("Lean.Linter.EnvLinter.envLinterExt"),
    name!("Lean.Linter.MissingDocs.missingDocsExt"),
    name!("Lean.Linter.linterSetsExt"),
    name!("Lean.Linter.unusedVariablesIgnoreFnsExt"),
    name!("Lean.Meta.Ext.extExtension"),
    name!("Lean.Meta.Grind.grindExt"),
    name!("Lean.Meta.Grind.homoExt"),
    name!("Lean.Meta.Grind.homoPredExt"),
    name!("Lean.Meta.Grind.homoSourceTypesExt"),
    name!("Lean.Meta.Grind.liaExt"),
    name!("Lean.Meta.Grind.normExt"),
    name!("Lean.Meta.Grind.normExt.moduleSummary"),
    name!("Lean.Meta.Grind.normSymExt"),
    name!("Lean.Meta.Monotonicity.monotoneExt"),
    name!("Lean.Meta.NormCast.normCastExt.down"),
    name!("Lean.Meta.NormCast.normCastExt.down.moduleSummary"),
    name!("Lean.Meta.NormCast.normCastExt.squash"),
    name!("Lean.Meta.NormCast.normCastExt.squash.moduleSummary"),
    name!("Lean.Meta.NormCast.normCastExt.up"),
    name!("Lean.Meta.NormCast.normCastExt.up.moduleSummary"),
    name!("Lean.Meta.NormCast.pushCastExt"),
    name!("Lean.Meta.NormCast.pushCastExt.moduleSummary"),
    name!("Lean.Meta.Rfl.reflExt"),
    name!("Lean.Meta.Simp.simprocDeclExt"),
    name!("Lean.Meta.Simp.simprocExtension"),
    name!("Lean.Meta.Simp.simprocSEvalExtension"),
    name!("Lean.Meta.Sym.Simp.symSimpExtension"),
    name!("Lean.Meta.Symm.symmExt"),
    name!("Lean.Meta.Tactic.BVDecide.bvNormalizeExt"),
    name!("Lean.Meta.Tactic.BVDecide.metaIntToBitVecExt"),
    name!("Lean.Meta.Tactic.BVDecide.metaIntToBitVecExt.moduleSummary"),
    name!("Lean.Meta.Tactic.BVDecide.symIntToBitVecExt"),
    name!("Lean.Meta.Tactic.Cbv.cbvSimprocDeclExt"),
    name!("Lean.Meta.coeExt"),
    name!("Lean.Meta.congrExtension"),
    name!("Lean.Meta.customEliminatorExt"),
    name!("Lean.Meta.defaultInstanceExtension"),
    name!("Lean.Meta.eqnOptionsExt"),
    name!("Lean.Meta.instanceExtension"),
    name!("Lean.Meta.instanceExtension.moduleSummary"),
    name!("Lean.Meta.sevalSimpExtension"),
    name!("Lean.Meta.sevalSimpExtension.moduleSummary"),
    name!("Lean.Meta.simpExtension"),
    name!("Lean.Meta.simpExtension.moduleSummary"),
    name!("Lean.Meta.unificationHintExtension"),
    name!("Lean.Parser.Tactic.Doc.knownTacticTagExt"),
    name!("Lean.Parser.Tactic.Doc.tacticAlternativeExt"),
    name!("Lean.Parser.Tactic.Doc.tacticDocExtExt"),
    name!("Lean.Parser.Tactic.Doc.tacticNameExt"),
    name!("Lean.Parser.Tactic.Doc.tacticTagExt"),
    name!("Lean.Parser.Term.Doc.recommendedSpellingByNameExt"),
    name!("Lean.Parser.Term.Doc.recommendedSpellingExt"),
    name!("Lean.Parser.parserExtension"),
    name!("Lean.PrettyPrinter.Delaborator.appUnexpanderAttribute"),
    name!("Lean.PrettyPrinter.Delaborator.delabAttribute"),
    name!("Lean.PrettyPrinter.categoryParenthesizerAttribute"),
    name!("Lean.PrettyPrinter.formatterAttribute"),
    name!("Lean.PrettyPrinter.mkCombinatorFormatterAttribute"),
    name!("Lean.PrettyPrinter.mkCombinatorParenthesizerAttribute"),
    name!("Lean.PrettyPrinter.parenthesizerAttribute"),
    name!("Lean.Server.codeActionProviderExt"),
    name!("Lean.Server.userRpcProcedures"),
    name!("Lean.aliasExtension"),
    name!("Lean.attributeExtension"),
    name!("Lean.bool_to_prop"),
    name!("Lean.bool_to_prop.moduleSummary"),
    name!("Lean.builtinInitAttr"),
    name!("Lean.deprecatedModuleExt"),
    name!("Lean.errorExplanationExt"),
    name!("Lean.identifierSuggestForAttr.existingToIncorrect"),
    name!("Lean.identifierSuggestForAttr.incorrectToExisting"),
    name!("Lean.indirectModUseExt"),
    name!("Lean.regularInitAttr"),
    name!("Std.Internal.treeTacExt"),
    name!("Std.Internal.treeTacExt.moduleSummary"),
    name!("_private.Lean.Compiler.LCNF.Specialize.0.Lean.Compiler.LCNF.Specialize.specCacheExt"),
    name!("_private.Lean.Compiler.ModPkgExt.0.Lean.modPkgExt"),
    name!("_private.Lean.Elab.Tactic.Grind.Annotated.0.Lean.Elab.Tactic.Grind.grindAnnotatedExt"),
    name!("_private.Lean.Elab.Tactic.Grind.Lint.0.Lean.Elab.Tactic.Grind.muteExt"),
    name!("_private.Lean.Elab.Tactic.Grind.Lint.0.Lean.Elab.Tactic.Grind.skipExt"),
    name!("_private.Lean.Elab.Tactic.Grind.Lint.0.Lean.Elab.Tactic.Grind.skipSuffixExt"),
    name!("_private.Lean.ExtraModUses.0.Lean.isExtraRevModUseExt"),
    name!("_private.Lean.LibrarySuggestions.SineQuaNon.0.Lean.LibrarySuggestions.SineQuaNon.triggerDenyListExt"),
    name!("_private.Lean.Meta.MethodSpecs.0.Lean.methodSpecsSimpExtension"),
    name!("_private.Lean.Meta.MethodSpecs.0.Lean.methodSpecsSimpExtension.moduleSummary"),
    name!("_private.Lean.Meta.Tactic.Grind.EMatchTheorem.0.Lean.Meta.Grind.symbolPrioExt"),
    name!("_private.Lean.Widget.UserWidget.0.Lean.Widget.moduleRegistry"),
    name!("_private.Lean.Widget.UserWidget.0.Lean.Widget.panelWidgetsExt"),
    name!("cbvEvalExt"),
    name!("cbvOpaqueExt"),
    name!("cbvSimprocExt"),
    name!("envLinterSnapshotExt"),
    name!("internalSpecMap"),
    name!("reducibilityExtra"),
    name!("specMap"),
    name!("symDSimpVariantExtension"),
    name!("symSimpVariantExtension"),
    // Lake's, which a process of `lake` registers as it starts
    name!("Lake.defaultScriptAttr"),
    name!("Lake.defaultTargetAttr"),
    name!("Lake.externLibAttr"),
    name!("Lake.inputDirAttr"),
    name!("Lake.inputFileAttr"),
    name!("Lake.leanExeAttr"),
    name!("Lake.leanLibAttr"),
    name!("Lake.libraryFacetAttr"),
    name!("Lake.lintDriverAttr"),
    name!("Lake.moduleFacetAttr"),
    name!("Lake.packageAttr"),
    name!("Lake.packageDepAttr"),
    name!("Lake.packageFacetAttr"),
    name!("Lake.postUpdateAttr"),
    name!("Lake.scriptAttr"),
    name!("Lake.targetAttr"),
    name!("Lake.testDriverAttr"),
];

/// Whether an entry more in a table of Lean's own can be an addition, one of [`BY_NAME`] or [`ITS_OWN`]: `is` says if the table has a
/// name. None where it's in no list.
pub fn may_grow(is: impl Fn(NameLit) -> bool) -> Option<bool> {
    let by_name = BY_NAME.iter().map(|(name, ..)| *name);
    let grows = by_name.chain(ITS_OWN.iter().copied()).any(&is);
    (grows || UNNOTED.iter().copied().any(&is)).then_some(grows)
}

/// One of the two packs, and its rows' ids in the tables that both share: two rows of one id say the same.
struct Side<'a> {
    terms: TermTables<'a>,
    values: Values<'a>,
    lists: Lists<'a>,
    consts: Consts<'a>,
    module: u32,
    parts: Vec<PartInfo>,
    map: Map,
}

/// A row of a list or a table: the name that it's about, by its id in the tables that both packs share and in its own,
/// and what it says.
struct Row<T> {
    name: u32,
    own: u32,
    says: T,
}

impl Side<'_> {
    fn row<T>(&self, own: u32, says: T) -> Result<Row<T>> {
        let name = self.map.name(own)?;
        Ok(Row { name, own, says })
    }

    /// The name `own` of this pack, by its hash and for people.
    fn named(&self, own: u32) -> Result<(u64, String)> {
        let name = self.terms.kept_name(own)?;
        Ok((name.lean_hash(), name.to_string()))
    }

    /// The constants of `part`, each with all that its row says.
    fn constants(&self, part: &PartInfo) -> Result<Vec<Row<[u32; 7]>>> {
        let some = |x: u32, id: &dyn Fn(u32) -> Result<u32>| match x {
            NONE => Ok(NONE),
            x => id(x),
        };
        let row = |id| {
            let ConstRow {
                name,
                kind,
                flags,
                level,
                level_params,
                ty,
                value,
                extra,
                module: _,
            } = self.consts.get(id)?;
            let says = [
                kind.into(),
                flags.into(),
                level.into(),
                self.map.list(level_params)?,
                self.map.expr(ty)?,
                some(value, &|x| Ok(self.map.expr(x)?))?,
                some(extra, &|x| Ok(self.map.value(x)?))?,
            ];
            self.row(name, says)
        };
        (part.consts.0..part.consts.1).map(row).collect()
    }

    /// The names that `part` has besides its constants: its functions'.
    fn functions(&self, part: &PartInfo) -> Result<Vec<Row<()>>> {
        let names = self.lists.get(part.extra)?;
        names.map(|n| self.row(n, ())).collect()
    }

    /// The tables of `part` that have entries, each with its entries' row.
    fn tables(&self, part: &PartInfo) -> Result<Vec<Row<u32>>> {
        let table = |pair: std::result::Result<Ref, PackError>| -> Result<Row<u32>> {
            if let Ref::Value(pair) = pair?
                && let (Ref::Name(name), Ref::Value(entries)) = (
                    self.values.get(pair)?.field(0)?,
                    self.values.get(pair)?.field(1)?,
                )
            {
                return self.row(name, entries);
            }
            Err(Error::Pack(PackError::Truncated("a table")))
        };
        let pairs = self.values.get(part.entries)?;
        pairs.fields().map(table).collect()
    }

    /// The entries `entries` of a table, each by the declaration that it's about. `None` where one is about none.
    fn entries(&self, entries: u32, key: Key) -> Result<Option<Vec<Row<Ref>>>> {
        let mut all = Vec::new();
        for r in self.values.get(entries)?.fields() {
            let r = r?;
            let mut about = r;
            for _ in 0..key.fields() {
                let Ref::Value(v) = about else {
                    return Ok(None);
                };
                let Ok(first) = self.values.get(v)?.field(0) else {
                    return Ok(None);
                };
                about = first;
            }
            let Ref::Name(name) = about else {
                return Ok(None);
            };
            all.push(self.row(name, self.map.reference(r)?)?);
        }
        Ok(Some(all))
    }

    /// Which of `list` the table is that this pack calls `table`.
    fn which<'l, T>(
        &self,
        table: u32,
        list: &'l [T],
        name: impl Fn(&T) -> NameLit,
    ) -> Result<Option<&'l T>> {
        let is = self.terms.kept_name(table)?;
        Ok(list.iter().find(|x| name(x).is(is.parts())))
    }
}

/// The names of which each module of `pack` says something, by their hashes, in whichever of its parts: its constants,
/// functions and helpers, and what a table that answers by name has an entry for.
pub fn names_in(pack: &Pack) -> Result<Vec<Vec<u64>>> {
    let bad = |what| Error::Pack(PackError::Truncated(what));
    let (terms, values) = (TermTables::of(pack)?, pack.values()?);
    let (lists, consts) = (pack.lists()?, pack.consts()?);
    let mut all = vec![Vec::new(); pack.modules()?.len() as usize];
    for part in part_infos(pack)? {
        let its = all.get_mut(part.module as usize);
        let its = its.ok_or_else(|| bad("a part's module"))?;
        for id in part.consts.0..part.consts.1 {
            its.push(terms.name_hash(consts.get(id)?.name)?);
        }
        for name in lists.get(part.extra)? {
            its.push(terms.name_hash(name)?);
        }
        for table in values.get(part.entries)?.fields() {
            let Ref::Value(table) = table? else {
                return Err(bad("a table"));
            };
            let table = values.get(table)?;
            let (Ref::Name(name), Ref::Value(entries)) = (table.field(0)?, table.field(1)?) else {
                return Err(bad("a table"));
            };
            let name = terms.kept_name(name)?;
            let is_it = |t: &&(NameLit, Key, As)| {
                t.0.is(name.parts()) && matches!(t.2, As::Entry | As::Code)
            };
            let Some((_, key, _)) = BY_NAME.iter().find(is_it) else {
                continue;
            };
            for e in values.get(entries)?.fields() {
                let mut about = e?;
                for _ in 0..key.fields() {
                    let Ref::Value(v) = about else {
                        return Err(bad("an entry that is about a name"));
                    };
                    about = values.get(v)?.field(0)?;
                }
                let Ref::Name(about) = about else {
                    return Err(bad("an entry that is about a name"));
                };
                its.push(terms.name_hash(about)?);
            }
        }
    }
    all.iter_mut().for_each(|its| {
        its.sort_unstable();
        its.dedup();
    });
    Ok(all)
}

/// The functions of `pack`'s modules that aren't in the module system, helpers among them, by their hashes, in order. (Such a module has their code in its one
/// file, and the pack's index of functions, [`crate::index::IrIndex`], has those of the others alone.)
pub fn functions_beside(pack: &Pack) -> Result<Vec<u64>> {
    let (terms, lists) = (TermTables::of(pack)?, pack.lists()?);
    let mut all = Vec::new();
    for part in part_infos(pack)?.iter().filter(|part| !part.is_module) {
        for name in lists.get(part.extra)? {
            all.push(terms.name_hash(name)?);
        }
    }
    all.sort_unstable();
    all.dedup();
    Ok(all)
}

/// The same of a module that's in no pack but in `files`, Lean's own.
pub fn names_in_files(files: &[(FilePart, &Path)]) -> Result<Vec<u64>> {
    let mut all = Vec::new();
    for img in images_of(files)? {
        for part in img.parts() {
            let m = ModuleData::read(&img, part.root())?;
            let mut names: Vec<_> = m
                .const_names
                .iter()
                .chain(&m.extra_const_names)
                .copied()
                .collect();
            for (table, key, kind) in BY_NAME {
                if !matches!(kind, As::Entry | As::Code) {
                    continue;
                }
                if let Some(entries) = m.entries_of(&img, *table)? {
                    for mut about in img.array(entries)? {
                        for _ in 0..key.fields() {
                            about = img.obj(about)?.field(0)?;
                        }
                        names.push(about);
                    }
                }
            }
            // (`Name.hash` is the first of its scalar fields)
            let hashes = names.into_iter().map(|n| img.obj(n)?.scalar_u64(0));
            all.extend(hashes.collect::<std::result::Result<Vec<_>, _>>()?);
        }
    }
    all.sort_unstable();
    all.dedup();
    Ok(all)
}

/// Hashes of names, looked for in files of Lean's own as words. A name is an object there that has its hash in it, at an address that 8 divides (where [`names_in_files`] and Lean's programs
/// read it), but for the name without parts, which is none. So a module in whose files one is no word says nothing of the name, and its code doesn't name it; and nobody has to look at what its
/// objects are, thousands of modules' for the few names of an edit.
pub struct Words<'a> {
    hashes: &'a BTreeSet<u64>,
    /// Which two bytes one of them ends in, a bit for each. (An address has none there, and an object's head few.)
    ends: Box<[u64; 1024]>,
}

impl<'a> Words<'a> {
    pub fn of(hashes: &'a BTreeSet<u64>) -> Words<'a> {
        let mut ends = Box::new([0; 1024]);
        for hash in hashes {
            let end = (hash >> 48) as usize;
            ends[end / 64] |= 1 << (end % 64);
        }
        Words { hashes, ends }
    }

    /// Those that are words in one of `files`, and the one of the name without parts, if it's among them.
    pub fn in_files(&self, files: &[(FilePart, &Path)]) -> Result<Vec<u64>> {
        const NO_PARTS: u64 = slean_base::names::ANONYMOUS_HASH;
        let mut found: BTreeSet<u64> = self.hashes.get(&NO_PARTS).into_iter().copied().collect();
        for img in images_of(files)? {
            for part in img.parts() {
                // (an address that 8 divides is such a place in the file, too, where the one that the file begins at is)
                if !part.base().is_multiple_of(8) {
                    return Err(Error::Pack(PackError::Truncated("a file's address")));
                }
                for word in part.bytes().as_chunks::<8>().0 {
                    let word = u64::from_le_bytes(*word);
                    let end = (word >> 48) as usize;
                    if self.ends[end / 64] >> (end % 64) & 1 == 1 && self.hashes.contains(&word) {
                        found.insert(word);
                    }
                }
            }
        }
        Ok(found.into_iter().collect())
    }
}

/// The files of a module as they were saved: the data's together, and the code's.
pub(crate) fn images_of(files: &[(FilePart, &Path)]) -> Result<Vec<Image>> {
    let mut images = Vec::new();
    for chain in [&FilePart::DATA[..], &FilePart::CODE[..]] {
        let its = |part: &FilePart| {
            files
                .iter()
                .find(|(of, _)| of == part)
                .map(|(_, file)| file)
        };
        let its: Vec<_> = chain.iter().filter_map(its).collect();
        if !its.is_empty() {
            images.push(Image::open_chain(&its)?);
        }
    }
    Ok(images)
}

/// How the rows `new` differ from `old`, each for a name.
struct Differ<'a, T> {
    /// Those for names that `old` has none for.
    more: Vec<&'a Row<T>>,
    /// Those that aren't the `same` as before.
    other: Vec<&'a Row<T>>,
    /// `old`'s for names that `new` has none for.
    gone: Vec<&'a Row<T>>,
}

/// How the rows `new` differ from `old`; a name that has two of either, if there's one. (`proofs/ChangedNames.lean`: `differ`.)
///
/// Not asked: whether they're in the same order. Who sees that went through all of them, and its record says so. (Lean
/// keeps a module's constants in a hash map, which puts a few of the old ones otherwise as it grows.)
fn differ<'a, T>(
    (was, old): (&Side<'_>, &'a [Row<T>]),
    (is, new): (&Side<'_>, &'a [Row<T>]),
    mut same: impl FnMut(&Row<T>, &Row<T>) -> bool,
) -> Result<std::result::Result<Differ<'a, T>, String>> {
    let mut left = FxHashMap::default();
    for y in old {
        if left.insert(y.name, y).is_some() {
            return Ok(Err(was.named(y.own)?.1));
        }
    }
    let mut seen = FxHashSet::default();
    let (mut more, mut other) = (Vec::new(), Vec::new());
    for x in new {
        if !seen.insert(x.name) {
            return Ok(Err(is.named(x.own)?.1));
        }
        match left.remove(&x.name) {
            None => more.push(x),
            Some(y) if !same(y, x) => other.push(x),
            Some(_) => {}
        }
    }
    let gone = old.iter().filter(|y| left.contains_key(&y.name)).collect();
    Ok(Ok(Differ { more, other, gone }))
}

/// How the module of the pack `new` differs from what it was in `old`, as one that sees all of it has it ([`steps`]).
pub fn compare(old: &Pack, new: &Pack) -> Result<std::result::Result<Changed, String>> {
    let [_, all] = steps(old, new)?;
    Ok(all)
}

/// How the module of the pack `new` differs from what it was in `old`, its pack before it was built again, as each
/// [`View::EACH`] has it; an error where more is otherwise than what it says of names, or nobody can tell.
pub fn steps(old: &Pack, new: &Pack) -> Result<[std::result::Result<Changed, String>; 2]> {
    let each = |how: std::result::Result<Changed, &str>| {
        let how = how.map_err(str::to_string);
        Ok([how.clone(), how])
    };
    if old.content_id == new.content_id {
        return each(Ok(Changed::default()));
    }
    if old.modules()?.len() != 1 || new.modules()?.len() != 1 {
        return each(Err("a pack of several modules"));
    }
    if old.profile != new.profile {
        return each(Err("what it is"));
    }
    let store = Store::new();
    let mut all = Gathered::new(store.builder());
    let mut side = |p| {
        Ok::<_, Error>(Side {
            terms: TermTables::of(p)?,
            values: p.values()?,
            lists: p.lists()?,
            consts: p.consts()?,
            module: p.modules()?.get(0)?.name,
            parts: part_infos(p)?,
            map: all.add(p)?,
        })
    };
    let (mut old, mut new) = (side(old)?, side(new)?);
    if old.map.name(old.module)? != new.map.name(new.module)? {
        return each(Err("its name"));
    }
    let all = step(&old, &new)?;
    for side in [&mut old, &mut new] {
        side.parts.retain(|part| View::Plain.has(part));
    }
    Ok([step(&old, &new)?, all])
}

/// All that the row `says` of a theorem but its proof ([`Side::constants`]); none for another constant's, of which nobody asks for a part.
fn statement(says: &[u32; 7]) -> Option<[u32; 6]> {
    let [kind, flags, level, level_params, ty, _, extra] = *says;
    let is_theorem = kind == u32::from(const_kind::THM);
    is_theorem.then_some([kind, flags, level, level_params, ty, extra])
}

/// How what `new` has of a module differs from what `old` has of it.
fn step(old: &Side<'_>, new: &Side<'_>) -> Result<std::result::Result<Changed, String>> {
    let otherwise = |why: &str| Ok(Err(why.to_string()));
    // (where a part would lie in memory goes by its size)
    let head = |side: &Side<'_>| -> Result<Vec<_>> {
        let part = |p: &PartInfo| {
            let PartInfo {
                level,
                version,
                flags,
                base_addr: _,
                lean_version,
                githash,
                is_module,
                imports,
                entries: _,
                extra: _,
                consts: _,
                module: _,
            } = p;
            let its = (*level, *version, *flags, *is_module);
            Ok((
                its,
                lean_version.clone(),
                githash.clone(),
                side.map.value(*imports)?,
            ))
        };
        side.parts.iter().map(part).collect()
    };
    if head(old)? != head(new)? {
        return otherwise("its header or its imports");
    }
    let mut is = Changed::default();
    for (was, part) in old.parts.iter().zip(&new.parts) {
        let (a, z) = (old.constants(was)?, new.constants(part)?);
        let mut consts = match differ((old, &a), (new, &z), |x, y| x.says == y.says)? {
            Err(name) => return otherwise(&name),
            Ok(consts) => consts,
        };
        // (of a theorem that only has another proof, that's told)
        let stated: FxHashMap<u32, _> = (a.iter().map(|x| (x.name, statement(&x.says)))).collect();
        let is_as_stated = |z: &&Row<[u32; 7]>| {
            let is = statement(&z.says);
            is.is_some() && stated.get(&z.name) == Some(&is)
        };
        let (proofs, other): (Vec<_>, Vec<_>) = consts.other.into_iter().partition(is_as_stated);
        consts.other = other;
        for theorem in proofs {
            is.proofs.extend([new.named(theorem.own)?]);
        }
        let (a, z) = (old.functions(was)?, new.functions(part)?);
        let functions = differ((old, &a), (new, &z), |_, _| true)?;
        let functions = match functions {
            Err(name) => return otherwise(&name),
            Ok(functions) => functions,
        };
        // (each by its name, and whether code that names it runs otherwise: whether a constant is there says which module has the name)
        type Named = Vec<(u32, bool)>;
        let of = |rows: &[&Row<[u32; 7]>], code| -> Named {
            rows.iter().map(|r| (r.own, code)).collect()
        };
        let its = |rows: &[&Row<()>]| -> Named { rows.iter().map(|r| (r.own, true)).collect() };
        let there = [
            of(&consts.more, true),
            of(&consts.other, false),
            its(&functions.more),
        ]
        .concat();
        let gone = [of(&consts.gone, true), its(&functions.gone)].concat();
        for (side, names) in [(new, there), (old, gone)] {
            for (name, code) in names {
                is.name(&side.terms.kept_name(name)?, code);
            }
        }
        let (a, z) = (old.tables(was)?, new.tables(part)?);
        // (one that has no entry isn't there)
        let tables = match differ((old, &a), (new, &z), |_, _| true)? {
            Err(table) => return otherwise(&table),
            Ok(tables) => tables,
        };
        let there = z.iter().map(|t| (new, t.own, t.name, Some(t.says)));
        let gone = tables.gone.iter().map(|t| (old, t.own, t.name, None));
        for (side, own, id, z) in there.chain(gone) {
            let had = a.iter().find(|x| x.name == id).map(|x| x.says);
            let shared = had.map(|x| old.map.value(x)).transpose()?;
            if shared == z.map(|z| new.map.value(z)).transpose()? {
                continue;
            }
            let (hash, table) = side.named(own)?;
            is.tables.insert(hash, table.clone());
            if side.which(own, UNNOTED, |n| *n)?.is_some() {
                return otherwise(&table);
            }
            // (one of a program's, or that's asked of one module alone: whoever is given something of it says so)
            let Some((_, key, kind)) = side.which(own, BY_NAME, |t| t.0)? else {
                continue;
            };
            let entries = |side: &Side<'_>, t: Option<u32>| {
                t.map_or(Ok(Some(Vec::new())), |t| side.entries(t, *key))
            };
            let (Some(a), Some(z)) = (entries(old, had)?, entries(new, z)?) else {
                return otherwise(&table);
            };
            let differ = match differ((old, &a), (new, &z), |x, y| x.says == y.says)? {
                Err(name) => return otherwise(&format!("{table}: {name}")),
                Ok(differ) => differ,
            };
            let there = (differ.more.iter().chain(&differ.other)).map(|r| (new, r.own));
            let gone = differ.gone.iter().map(|r| (old, r.own));
            for (side, name) in there.chain(gone) {
                match kind {
                    As::Entry | As::Code => {
                        is.name(&side.terms.kept_name(name)?, *kind == As::Code);
                    }
                    As::Place => is.moved.extend([side.named(name)?]),
                    As::Namespace => is.spaces.extend([side.named(name)?]),
                }
            }
        }
    }
    Ok(Ok(is))
}
