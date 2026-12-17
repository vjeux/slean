//! The derived instances of the generated types (spec 002 FR17): which types' instances Lean's
//! deriving handlers generated, and the `#[derive(lean_derive::..)]` attributes that describe
//! those types to lean-derive (its crate documentation gives the attribute syntax).

use crate::safe_views::fty;
use crate::types::{DerivedFn, Field, Inductive, RustTy, TypeDb};
use crate::views::CtorView;
use rustc_hash::{FxHashMap, FxHashSet};
use slean_term::{ExprId, ExprView, Terms};
use std::path::PathBuf;

/// The classes lean-derive implements, with the method of the handler's instance function.
/// The `path` of a derived row (`TypeDb::derive_emitted`) for a one-field structure: the prefix
/// before its field's Rust type.
pub const TRIVIAL_PATH: &str = "trivial:";

pub const CLASSES: &[(&str, &str)] = &[
    ("ToJson", "toJson"),
    ("FromJson", "fromJson"),
    ("BEq", "beq"),
    ("Hashable", "hash"),
    ("Repr", "repr"),
    ("Inhabited", "default"),
    ("DecidableEq", "decEq"),
    ("Ord", "ord"),
];

/// lean-types' base impls for types whose Lean instances are hand-written (derive_hand.rs, spec
/// 002 FR17): a view or enumeration path and the classes it has one for.
const HAND_BASE: &[(&str, &[&str])] = &[
    ("lean::expr::Expr", &["BEq", "Hashable"]),
    ("lean::level::Level", &["BEq", "Hashable"]),
    ("lean::expr::FVarId", &["Repr"]),
    ("lean::expr::MVarId", &["Repr"]),
    // `instance : Repr LMVarId` (Lean/Level.lean), declared after the derived
    // `instReprLevelMVarId`: instance resolution gives every field the hand-written one.
    ("lean::level::LevelMVarId", &["Repr"]),
    ("init::prelude::PosRaw", &["BEq", "Repr"]),
    ("init::system::file_path::FilePath", &["Repr"]),
    ("lean::data::json_rpc::RequestID", &["ToJson", "FromJson"]),
    ("lean::data::json::basic::Json", &["BEq", "Hashable"]),
    ("lean::data::json::basic::JsonNumber", &["BEq"]),
    (
        "lean::data::lsp::diagnostics::DiagnosticCode",
        &["ToJson", "FromJson"],
    ),
    (
        "lean::data::lsp::diagnostics::LeanDiagnosticTag",
        &["ToJson", "FromJson"],
    ),
    (
        "lean::data::lsp::language_features::ParameterInformationLabel",
        &["ToJson", "FromJson"],
    ),
    (
        "lean::data::lsp::language_features::InlayHintTooltip",
        &["ToJson", "FromJson"],
    ),
    (
        "lean::data::lsp::language_features::InlayHintLabel",
        &["ToJson", "FromJson"],
    ),
    (
        "lean::data::lsp::language_features::InlayHintKind",
        &["ToJson", "FromJson"],
    ),
    (
        "lean::data::lsp::basic::DocumentChange",
        &["ToJson", "FromJson"],
    ),
    ("init::core::Sum", &["Repr"]),
    ("lean_std::data::hash_map::basic::HashMap", &["Repr"]),
    // `Std.TreeMap.ofList` of its entries (Std/Data/TreeMap/Basic.lean).
    ("lean_std::data::tree_map::basic::TreeMap", &["Repr"]),
    ("lean_std::data::tree_set::basic::TreeSet", &["Repr"]),
    ("lean::data::s_map::SMap", &["Repr"]),
    ("lean::metavar_context::LocalInstance", &["BEq", "Hashable"]),
    ("lean::expr::Literal", &["Hashable"]),
    ("lean::meta::discr_tree::types::Key", &["Hashable"]),
    ("lean::meta::sym::simp::theorems::Theorem", &["BEq"]),
    (
        "lean::util::lean_options::LeanOptionValue",
        &["ToJson", "FromJson"],
    ),
    (
        "lean::util::lean_options::LeanOptions",
        &["ToJson", "FromJson"],
    ),
    ("lean::setup::ImportArtifacts", &["ToJson", "FromJson"]),
    // `#[module, isPrivate, isAll, isMeta]` (Lean/Data/Lsp/Internal.lean).
    (
        "lean::data::lsp::internal::ImportInfo",
        &["ToJson", "FromJson"],
    ),
    // Their `Dynamic`'s type name (Lean/DocString/Extension.lean).
    ("lean::doc_string::extension::ElabInline", &["Repr"]),
    ("lean::doc_string::extension::ElabBlock", &["Repr"]),
    ("lean::setup::Plugin", &["FromJson"]),
    (
        "lean_std::time::date_time::DateTime",
        &["ToJson", "FromJson"],
    ),
    ("lean::data::json_rpc::Message", &["ToJson", "FromJson"]),
    ("init::prelude::SubstringRaw", &["BEq", "Repr"]),
    ("init::prelude::Syntax", &["BEq"]),
    ("init::prelude::TSyntax", &["BEq"]),
    (
        "lean::data::lsp::window::MessageType",
        &["ToJson", "FromJson"],
    ),
    (
        "lean::data::lsp::language_features::SymbolKind",
        &["ToJson", "FromJson"],
    ),
    (
        "lean::data::lsp::language_features::SymbolTag",
        &["ToJson", "FromJson"],
    ),
    (
        "lean::data::lsp::text_sync::TextDocumentSyncKind",
        &["ToJson", "FromJson"],
    ),
    (
        "lean::data::lsp::language_features::SignatureHelpTriggerKind",
        &["ToJson", "FromJson"],
    ),
    (
        "lean::data::lsp::extra::LeanFileProgressKind",
        &["ToJson", "FromJson"],
    ),
    (
        "lean::data::lsp::diagnostics::DiagnosticSeverity",
        &["ToJson", "FromJson"],
    ),
    (
        "lean::data::lsp::diagnostics::DiagnosticTag",
        &["ToJson", "FromJson"],
    ),
    (
        "lean::data::lsp::language_features::DocumentHighlightKind",
        &["ToJson"],
    ),
    (
        "lean::data::lsp::workspace::FileChangeType",
        &["ToJson", "FromJson"],
    ),
    (
        "lean::data::lsp::code_actions::CodeActionTriggerKind",
        &["ToJson", "FromJson"],
    ),
    (
        "lean::data::lsp::language_features::CompletionItemKind",
        &["ToJson", "FromJson"],
    ),
    (
        "lean::data::lsp::language_features::CompletionItemTag",
        &["ToJson", "FromJson"],
    ),
    (
        "lean::data::lsp::basic::MarkupKind",
        &["ToJson", "FromJson"],
    ),
    (
        "lean::data::lsp::language_features::FoldingRangeKind",
        &["ToJson"],
    ),
];

/// Derived instances of a type whose lean-types impl is the hand-written instance its fields
/// get (HAND_BASE): view path, class, and the function in derive_hand.rs that is the derived
/// instance itself, for its export.
pub const HAND_DERIVED: &[(&str, &str, &str)] = &[(
    "lean::level::LevelMVarId",
    "Repr",
    "level_mvar_id_derived_repr",
)];
/// spec 002 FR17: derived instances of parametric types whose method reaches the values of a
/// parameter through that parameter's instance object (`[BEq α]`), which lean-derive's `#[derive]`
/// (`T: BEq`) cannot take: the declaration, its function in lean-types' derive_hand.rs, the export's
/// parameters (name, type) as `abi-gen --exports` types them, and its result.
pub const PARAMETRIC_HAND_DERIVED: &[(&str, &str, &[(&str, &str)], &str)] = &[
    (
        "FloatArray.instBEq.beq",
        "float_array_beq",
        &[
            ("a", "lean_types::FloatArray"),
            ("b", "lean_types::FloatArray"),
        ],
        "bool",
    ),
    (
        "instBEqOption.beq",
        "option_beq_by_inst",
        &[
            ("inst", "lean_types::init::prelude::BEq<lean_obj::Obj>"),
            ("a", "lean_types::Option<lean_obj::Obj>"),
            ("b", "lean_types::Option<lean_obj::Obj>"),
        ],
        "bool",
    ),
    (
        "Std.Sat.AIG.instHashableDecl.hash",
        "aig_decl_hash_by_inst",
        &[
            ("inst", "lean_types::init::prelude::Hashable<lean_obj::Obj>"),
            (
                "x",
                "lean_types::lean_std::sat::aig::basic::Decl<lean_obj::Obj>",
            ),
        ],
        "u64",
    ),
    (
        "Std.Sat.AIG.instDecidableEqDecl.decEq",
        "aig_decl_dec_eq_by_inst",
        &[
            ("inst", "lean_obj::Obj"),
            (
                "a",
                "lean_types::lean_std::sat::aig::basic::Decl<lean_obj::Obj>",
            ),
            (
                "b",
                "lean_types::lean_std::sat::aig::basic::Decl<lean_obj::Obj>",
            ),
        ],
        "bool",
    ),
    (
        "Std.Tactic.BVDecide.instHashableBVBit.hash",
        "bv_bit_hash",
        &[(
            "x",
            "&lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBit",
        )],
        "u64",
    ),
    (
        "Std.Tactic.BVDecide.instDecidableEqBVBit.decEq",
        "bv_bit_dec_eq",
        &[
            (
                "a",
                "&lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBit",
            ),
            (
                "b",
                "&lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBit",
            ),
        ],
        "bool",
    ),
    (
        "Std.Tactic.BVDecide.BVExpr.instHashablePackedBitVec.hash",
        "packed_bit_vec_hash",
        &[(
            "x",
            "&lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVec",
        )],
        "u64",
    ),
    (
        "Std.Tactic.BVDecide.BVExpr.instDecidableEqPackedBitVec.decEq",
        "packed_bit_vec_dec_eq",
        &[
            (
                "a",
                "&lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVec",
            ),
            (
                "b",
                "&lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVec",
            ),
        ],
        "bool",
    ),
    (
        "Std.Tactic.BVDecide.instHashableBVPred.hash",
        "bv_pred_hash",
        &[(
            "x",
            "&lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVPred",
        )],
        "u64",
    ),
    (
        "Std.Tactic.BVDecide.instReprBVBit.repr",
        "bv_bit_repr",
        &[
            (
                "x",
                "lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBit",
            ),
            ("prec", "&lean_obj::Nat"),
        ],
        "lean_types::init::data::format::basic::Format",
    ),
];
/// A `derive_emitted` path prefix, `scalar-default:<rust>|<value>`: a one-field structure over a
/// scalar's derived default, a scalar constant (spec 016 FR36).
pub const SCALAR_DEFAULT_PATH: &str = "scalar-default:";
/// A `derive_emitted` path prefix: the row's export calls its HAND_DERIVED function.
pub const HAND_DERIVED_PATH: &str = "hand-derived:";

/// One-field structures over a scalar whose instances fields reach through a wrapper in
/// derive_hand.rs (`via`): Lean type, classes, wrapper.
const VIA: &[(&str, &[&str], &str)] = &[
    (
        "Lean.Lsp.RpcRef",
        &["ToJson", "FromJson"],
        "crate::derive_hand::RpcRefJson",
    ),
    // The ilean maps' hand-written instances (Lean/Data/Lsp/Internal.lean), the runtime's port.
    (
        "Lean.Lsp.ModuleRefs",
        &["ToJson", "FromJson"],
        "crate::lean::data::lsp::internal::ModuleRefsJson",
    ),
    (
        "Lean.Lsp.Decls",
        &["ToJson", "FromJson"],
        "crate::lean::data::lsp::internal::DeclsJson",
    ),
    // One-field structures stored as their scalar, whose derived `Repr` is a structure's
    // (`{ val := n }`), not their field's.
    (
        "Lake.Hash",
        &["Repr"],
        "crate::lake::build::trace::HashRepr",
    ),
    (
        "Lean.Meta.CanUnfoldPredicateConfig",
        &["Repr"],
        "crate::lean::meta::basic::CanUnfoldPredicateConfigRepr",
    ),
    // `Lake.Hash`'s own (a hex string), not its `UInt64` field's.
    (
        "Lake.Hash",
        &["ToJson", "FromJson"],
        "crate::lake::build::trace::HashJson",
    ),
];

/// The object type such a value reads as inside an object (an argument of a generic type), with
/// the same instances (lean-derive's `cast`): Lean type, classes, type.
const VIA_BOXED: &[(&str, &[&str], &str)] = &[(
    "Lean.Lsp.RpcRef",
    &["ToJson", "FromJson"],
    "crate::derive_hand::RpcRefBoxed",
)];

/// The object type a boxed value of Lean type head `head` reads as for `class`.
pub fn via_boxed(class: &str, head: &str) -> Option<&'static str> {
    VIA_BOXED
        .iter()
        .find(|(t, cs, _)| *t == head && cs.contains(&class))
        .map(|(_, _, w)| *w)
}

/// The wrapper a field of Lean type head `head` reaches its class through.
pub fn via(class: &str, head: &str) -> Option<&'static str> {
    VIA.iter()
        .find(|(t, cs, _)| *t == head && cs.contains(&class))
        .map(|(_, _, w)| *w)
}

/// A generic type's arguments, `<T0, T2>` (empty for none): its type parameters' names.
pub fn generic_args(params: &[u32]) -> String {
    if params.is_empty() {
        return String::new();
    }
    let names: Vec<String> = params.iter().map(|i| format!("T{i}")).collect();
    format!("<{}>", names.join(", "))
}

/// The derive_hand.rs function of a HAND_DERIVED instance.
pub fn hand_derived_fn(class: &str, path: &str) -> Option<&'static str> {
    HAND_DERIVED
        .iter()
        .find(|(p, c, _)| *p == path && *c == class)
        .map(|(_, _, f)| *f)
}

fn hand_base(class: &str, path: &str) -> bool {
    HAND_BASE
        .iter()
        .any(|(p, cs)| *p == path && cs.contains(&class))
}

/// Whether `class` is computed over the constructor's own fields (parents whole) rather than
/// the flattened structure fields.
fn raw_class(class: &str) -> bool {
    matches!(class, "BEq" | "Hashable" | "Repr" | "DecidableEq" | "Ord")
}

/// A type's shape for the derives.
pub(crate) enum Shape {
    /// A Rust enum: the constructors' names.
    Enumeration(Vec<String>),
    Structure(CtorView),
    Inductive(Vec<CtorView>),
}

/// A flattened structure field: Lean name, getter path, type.
pub(crate) struct Flat {
    pub(crate) name: String,
    pub(crate) get: Vec<String>,
    pub(crate) ty: RustTy,
    /// The field's Lean type.
    pub(crate) expr: Option<ExprId>,
    /// The structure that declares the field (its projection is `<owner>.<name>`).
    pub(crate) owner: String,
}

fn hygienic(n: &str) -> bool {
    n.contains("_@") || n.contains("_hyg")
}

impl TypeDb {
    /// Records, for every type, the classes of [`CLASSES`] whose instance Lean's deriving handler
    /// generated: an IR declaration `<namespace>.inst<Class><Type>.<method>` in the type's module
    /// (a hand-written instance's code is `<inst>._lam_N` or `<inst>._private_N` instead).
    pub fn find_derived(&mut self, search: &[PathBuf]) -> Result<(), String> {
        let mut by_module: FxHashMap<String, Vec<String>> = FxHashMap::default();
        // One-field structures too: compiled code holds the field itself, and their `BEq` and
        // `Hashable` derive through the field's ([`TypeDb::trivial_field_rust`]).
        let mut names: Vec<String> = self
            .impure
            .keys()
            .chain(self.trivial.keys())
            .cloned()
            .collect();
        names.sort();
        names.dedup();
        for n in names {
            if let Some(ind) = self.inductive(&n) {
                by_module.entry(ind.module).or_default().push(n);
            }
        }
        let mut modules: Vec<_> = by_module.into_iter().collect();
        modules.sort();
        self.struct_search = search.to_vec();
        for (module, _) in &modules {
            let entries = module_structures(search, module);
            for (s, _) in &entries {
                self.structures.insert(s.clone());
            }
            self.struct_fields
                .lock()
                .expect("struct_fields")
                .insert(module.clone(), entries.into_iter().collect());
        }
        if std::env::var_os("SLEAN_DERIVE_DEBUG").is_some() {
            eprintln!("derive: {} structures", self.structures.len());
        }
        // Instances a `deriving instance … for T` command put in another module than `T`'s, or
        // named after its own namespace (Init/Meta/Defs.lean's `Lean.Syntax.instRepr`): that
        // module -> (type, class, method, instance).
        let index = self.instance_index();
        // A type with two instances of a class (a derived one and a hand-written one on an
        // abbreviation: `instReprLevelMVarId`, `instReprLMVarId`): which one a field gets is
        // instance resolution's, so derives over it as a field stay compiled.
        for ((t, c), insts) in &index {
            // Lake's instances are invisible where Lean's own types derive theirs.
            let core = insts
                .iter()
                .filter(|i| !self.module_of(i).is_some_and(|m| m.starts_with("Lake")))
                .count();
            if core > 1 {
                if let Some(p) = self.view_path(t) {
                    self.ambiguous_inst.insert((p, *c));
                }
            }
        }
        let mut elsewhere: FxHashMap<String, Vec<(String, &'static str, &'static str, String)>> =
            FxHashMap::default();
        for (module, types) in modules {
            let Some(decls) = ir_decls(search, &module) else {
                continue;
            };
            for t in types {
                let (ns, last) = match t.rsplit_once('.') {
                    Some((ns, last)) => (format!("{ns}."), last.to_string()),
                    None => (String::new(), t.clone()),
                };
                // `deriving RpcEncodable`'s `enc`/`dec` (crate::derive_rpc).
                self.register_rpc_derived(&decls, &t);
                for &(c, m) in CLASSES {
                    let inst = format!("{ns}inst{c}{last}");
                    if self.register_derived(&decls, &t, c, m, &inst) {
                        continue;
                    }
                    for other in index.get(&(t.clone(), c)).into_iter().flatten() {
                        match self.module_of(other) {
                            Some(o) if o == module => {
                                if *other != inst && self.register_derived(&decls, &t, c, m, other)
                                {
                                    break;
                                }
                            }
                            Some(o) => {
                                elsewhere.entry(o).or_default().push((
                                    t.clone(),
                                    c,
                                    m,
                                    other.clone(),
                                ));
                            }
                            None => {}
                        }
                    }
                }
            }
        }
        let mut elsewhere: Vec<_> = elsewhere.into_iter().collect();
        elsewhere.sort();
        for (module, items) in elsewhere {
            let Some(decls) = ir_decls(search, &module) else {
                continue;
            };
            for (t, c, m, inst) in items {
                if self
                    .derived
                    .get(&t)
                    .is_some_and(|cs| cs.iter().any(|(k, _)| *k == c))
                {
                    continue;
                }
                self.register_derived(&decls, &t, c, m, &inst);
            }
        }
        self.find_type_names(search);
        Ok(())
    }

    /// `deriving TypeName` (Lean/Elab/Deriving/TypeName.lean) writes `unsafe def instImpl :
    /// TypeName T := .mk _ `T`, an opaque `inst` implemented by it, and `instance : TypeName T :=
    /// inst`. `TypeName.mk` casts the name, so each compiled one is `T`'s `Name`.
    fn find_type_names(&mut self, search: &[PathBuf]) {
        let mut by_module: FxHashMap<String, Vec<(String, String)>> = FxHashMap::default();
        for r in self.db.consts() {
            let (head, args) = self.head_args(ExprId(r.ty));
            if head.as_deref() != Some("TypeName") || args.len() != 1 {
                continue;
            }
            let (Some(ty), targs) = self.head_args(args[0]) else {
                continue;
            };
            if !targs.is_empty() {
                continue;
            }
            let name = self.name(slean_term::NameId(r.name));
            // The handler's own constants: `instImpl._@…`, or an instance whose value is its
            // `inst._@…` (a hand-written `TypeName` instance is FR46's).
            let derived = name.contains(".instImpl._@.")
                || (r.kind == slean_db::format::kind::DEFN
                    && r.value != slean_db::format::NONE
                    && self
                        .head_args(ExprId(r.value))
                        .0
                        .is_some_and(|v| v.contains(".inst._@.")));
            if !derived {
                continue;
            }
            if let Some(m) = self.module_of(&name) {
                by_module.entry(m).or_default().push((name, ty));
            }
        }
        let mut modules: Vec<_> = by_module.into_iter().collect();
        modules.sort();
        for (module, items) in modules {
            let Some(decls) = ir_decls(search, &module) else {
                continue;
            };
            for (name, ty) in items {
                if decls.get(&name).is_some_and(|(p, _)| p.is_empty()) {
                    self.type_names.push((name, ty));
                }
            }
        }
        self.type_names.sort();
        // A constant's exported and private versions are two records.
        self.type_names.dedup();
    }

    /// The instances of the derive classes, by (type, class): every constant whose name's last
    /// component starts with `inst` and whose type is `∀ …, C (T …)`.
    fn instance_index(&self) -> FxHashMap<(String, &'static str), Vec<String>> {
        let classes: FxHashMap<&str, &'static str> = [
            ("Lean.ToJson", "ToJson"),
            ("Lean.FromJson", "FromJson"),
            ("BEq", "BEq"),
            ("Hashable", "Hashable"),
            ("Repr", "Repr"),
            ("Inhabited", "Inhabited"),
            ("DecidableEq", "DecidableEq"),
            ("Ord", "Ord"),
        ]
        .into_iter()
        .collect();
        let t = self.db.terms();
        let mut out: FxHashMap<(String, &'static str), Vec<String>> = FxHashMap::default();
        for r in self.db.consts() {
            let name = self.name(slean_term::NameId(r.name));
            if !name
                .rsplit('.')
                .next()
                .is_some_and(|l| l.starts_with("inst"))
            {
                continue;
            }
            let mut e = ExprId(r.ty);
            while let ExprView::Pi(_, _, body, _) = t.expr_view(e) {
                e = body;
            }
            let (head, args) = self.head_args(e);
            let Some(class) = head.as_deref().and_then(|h| classes.get(h)) else {
                continue;
            };
            let Some(&a) = args.last() else {
                continue;
            };
            if let (Some(ty), _) = self.head_args(a) {
                out.entry((self.unfold_abbrev(ty), *class))
                    .or_default()
                    .push(name);
            }
        }
        for v in out.values_mut() {
            v.sort();
        }
        out
    }

    /// Type `name` through its `abbrev`s (`LMVarId` is `LevelMVarId`): instance resolution
    /// unfolds them, so an instance on the abbreviation is one on the type.
    fn unfold_abbrev(&self, mut name: String) -> String {
        for _ in 0..8 {
            let Some(i) = self.record(&name) else {
                break;
            };
            let r = self.db.consts()[i as usize];
            if r.kind != slean_db::format::kind::DEFN || (r.misc >> 2) & 3 != 1 {
                break;
            }
            match self.head_args(ExprId(r.value)) {
                (Some(h), args) if args.is_empty() => name = h,
                _ => break,
            }
        }
        name
    }

    /// Records `inst.m` as type `t`'s derived `class` instance function when `decls` has it.
    fn register_derived(
        &mut self,
        decls: &FxHashMap<String, (Vec<bool>, String)>,
        t: &str,
        class: &'static str,
        m: &str,
        inst: &str,
    ) -> bool {
        let mut f = format!("{inst}.{m}");
        // A mutual block's `deriving Inhabited` names its defaults `default_1` (IR's `Alt` and
        // `FnBody`).
        if !decls.contains_key(&f)
            && m == "default"
            && decls.contains_key(&format!("{inst}.default_1"))
        {
            f = format!("{inst}.default_1");
            self.derived_decl.insert((t.to_string(), class), f.clone());
        }
        if !decls.contains_key(&f) {
            // A private type's instance is private, but the `deriving` handler's own
            // definitions (`.default`) are not: `_private.M.0.N.instInhabitedT` has
            // `N.instInhabitedT.default` (LCNF.ToLCNF's Element, FuzzyMatching's Score).
            if let Some(public) = inst
                .strip_prefix("_private.")
                .and_then(|r| r.split_once(".0."))
                .map(|(_, n)| format!("{n}.{m}"))
            {
                if decls.contains_key(&public) {
                    self.derived_decl
                        .insert((t.to_string(), class), public.clone());
                    f = public;
                }
            }
        }
        let Some((b, sym)) = decls.get(&f) else {
            return false;
        };
        let inst_const = decls.get(inst).is_some_and(|(p, _)| p.is_empty());
        self.derived_fns.insert(
            f,
            DerivedFn {
                closure_sym: sym.clone(),
                arity: b.len(),
                inst_const,
            },
        );
        let classes = self.derived.entry(t.to_string()).or_default();
        if !classes.iter().any(|(k, _)| *k == class) {
            classes.push((class, b.clone()));
        }
        let (ns, last) = match t.rsplit_once('.') {
            Some((ns, last)) => (format!("{ns}."), last),
            None => (String::new(), t),
        };
        if inst != format!("{ns}inst{class}{last}") {
            self.derived_inst
                .insert((t.to_string(), class), inst.to_string());
        }
        true
    }

    /// The Rust type of a one-field structure's field (compiled code holds the field itself),
    /// when it is a type lean-types derives `BEq` and `Hashable` for (spec 002 FR17): the
    /// structure's derived instances are its field's, its hash mixed into 0 as a structure's is.
    pub fn trivial_field_rust(&self, name: &str) -> Option<&'static str> {
        let t = self.trivial.get(name)?;
        let ind = self.inductive(name)?;
        if ind.num_params != 0 {
            return None;
        }
        let heads = self.ctor_field_heads(&ind, &t.ctor);
        let (_, head) = heads.get(t.field_idx as usize)?;
        Some(match head.as_deref()? {
            "Nat" => "lean_obj::Nat",
            "Int" => "lean_obj::Int",
            "String" => "lean_obj::LString",
            "Lean.Name" => "lean_types::init::prelude::Name",
            // A structure over a scalar: compiled code passes the scalar (OptionFlags, RpcRef).
            "Bool" => "bool",
            "Float" => "f64",
            "UInt8" => "u8",
            "UInt16" => "u16",
            "UInt32" => "u32",
            "UInt64" => "u64",
            "USize" => "usize",
            _ => return None,
        })
    }

    /// The scalar a one-field structure over a signed integer (`Int16`: FuzzyMatching's `Score`)
    /// is to compiled code: the unsigned integer of its width. Only its derived default uses it
    /// (a signed integer's `Repr` and `Hashable` are not the unsigned one's).
    pub(crate) fn trivial_signed_rust(&self, name: &str) -> Option<&'static str> {
        let t = self.trivial.get(name)?;
        let ind = self.inductive(name)?;
        if ind.num_params != 0 {
            return None;
        }
        let heads = self.ctor_field_heads(&ind, &t.ctor);
        let (_, head) = heads.get(t.field_idx as usize)?;
        Some(match head.as_deref()? {
            "Int8" => "u8",
            "Int16" => "u16",
            "Int32" => "u32",
            "Int64" => "u64",
            "ISize" => "usize",
            _ => return None,
        })
    }

    pub(crate) fn derive_shape(&self, ind: &Inductive) -> Option<Shape> {
        if self
            .impure
            .get(&ind.name)
            .copied()
            .and_then(|i| i.scalar())
            .is_some()
            && !self.structures.contains(&ind.name)
        {
            return Some(Shape::Enumeration(
                ind.ctors
                    .iter()
                    .map(|c| c.rsplit('.').next().unwrap_or(c).to_string())
                    .collect(),
            ));
        }
        // A generic type derives with its type parameters bounded by the class (phase 6); a
        // generic structure with parents stays compiled.
        let g = self.type_params(ind);
        if !g.is_empty()
            && ind.ctors.iter().any(|c| {
                (0..self.ctor_fields(ind, c).len()).any(|i| self.parent_of(ind, c, i).is_some())
            })
        {
            return None;
        }
        // A computed-field type (Expr, Level): its runtime constructors `<ctor>._impl` hold the
        // computed fields first, which the derives skip (`..`): they read the constructor's own.
        let runtime = self.inductive(&format!("{}._impl", ind.name));
        if self.trivial.contains_key(&ind.name) {
            return if runtime.is_none() {
                self.trivial_shape(ind)
            } else {
                None
            };
        }
        let is_computed = runtime.is_some();
        let mut ctors: Vec<CtorView> = runtime
            .map_or_else(|| ind.ctors.clone(), |i| i.ctors)
            .iter()
            .map(|c| self.ctor_view(ind, c, &g))
            .collect();
        if !is_computed && ctors.iter().any(|c| !c.computed.is_empty()) {
            return None;
        }
        // The names `emit_safe_type` gives colliding variants and constructor functions.
        let (mut variants, mut fns) = (FxHashSet::default(), FxHashSet::default());
        for (i, c) in ctors.iter_mut().enumerate() {
            if !variants.insert(c.variant.clone()) {
                c.variant = format!("{}{i}", c.variant);
                variants.insert(c.variant.clone());
            }
            if !fns.insert(c.ident.clone()) {
                c.ident = format!("{}_{i}", c.ident.trim_start_matches("r#"));
                fns.insert(c.ident.clone());
            }
        }
        // Lean's `isStructure` (`structureExt`): an empty structure is one too, and a
        // one-constructor inductive is not.
        let structure = if self.structures.is_empty() {
            ctors.len() == 1 && (!ctors[0].fields.is_empty() || ctors[0].num_objs > 0)
        } else {
            ctors.len() == 1 && self.structures.contains(&ind.name)
        };
        Some(if structure {
            Shape::Structure(ctors.into_iter().next().expect("one constructor"))
        } else {
            Shape::Inductive(ctors)
        })
    }

    /// Whether type `name` has computed fields (its runtime type is `<name>._impl`).
    fn computed_type(&self, name: &str) -> bool {
        self.inductive(&format!("{name}._impl")).is_some()
    }

    /// A one-field structure's shape (spec 002 FR17): compiled code holds the field itself, which
    /// the view's getter reads, so its derived instances are a one-field structure's. A structure
    /// over a scalar has none: its view is the scalar's Rust type.
    fn trivial_shape(&self, ind: &Inductive) -> Option<Shape> {
        let tr = self.trivial.get(&ind.name)?;
        // A generic one-field structure (`ListItem α`): its constructor's one field over the
        // type parameters, as a generic structure's.
        let g = self.type_params(ind);
        if !g.is_empty() {
            let cv = self.ctor_view(ind, &tr.ctor, &g);
            return (cv.fields.len() == 1).then_some(Shape::Structure(cv));
        }
        let (fname, ty, getter) = self.trivial_field(ind)?;
        getter.as_ref()?;
        let mut cv = self.ctor_view(ind, &tr.ctor, &[]);
        if cv.fields.len() != 1 {
            return None;
        }
        cv.fields[0].ident = getter?;
        cv.fields[0].lean_name = fname;
        cv.fields[0].ty = ty;
        Some(Shape::Structure(cv))
    }

    /// A one-field structure's field: its name, its Rust type as the view types it, and the
    /// view's getter (`safe_trivial`), none when the view is the field's scalar type itself.
    fn trivial_field(&self, ind: &Inductive) -> Option<(String, RustTy, Option<String>)> {
        let tr = self.trivial.get(&ind.name)?;
        if ind.ctors.len() != 1 || tr.field_idx != 0 || !self.type_params(ind).is_empty() {
            return None;
        }
        let mut fields = self.ctor_fields(ind, &tr.ctor);
        if fields.len() != 1 {
            return None;
        }
        let (fname, ty) = fields.remove(0);
        let ty = crate::views::generic_or_obj(ty, &[]);
        if matches!(&ty, RustTy::View { path, .. } if Some(path.as_str()) == self.view_path(&ind.name).as_deref())
        {
            return None;
        }
        let getter = (!matches!(
            ty,
            RustTy::Erased | RustTy::Bool | RustTy::Scalar(_) | RustTy::Char | RustTy::Enum { .. }
        ))
        .then(|| crate::views::field_ident(&fname, 0));
        Some((fname, ty, getter))
    }

    /// The parent structure a constructor field is the subobject of, if it is one: a field
    /// `to<Parent>` whose type is the one-constructor structure `Parent`.
    /// Whether field `field` of structure `ind` is a subobject field, from its module's
    /// `structureExt` (read on first use): `Some(Some(parent))` for a subobject field, `Some(None)`
    /// for another field, `None` when the .olean files say nothing about `ind`.
    fn subobject_parent(&self, ind: &Inductive, field: &str) -> Option<Option<String>> {
        let mut cache = self.struct_fields.lock().expect("struct_fields");
        if !cache.contains_key(&ind.module) {
            let entries = module_structures(&self.struct_search, &ind.module);
            cache.insert(ind.module.clone(), entries.into_iter().collect());
        }
        let fields = cache.get(&ind.module)?.get(&ind.name)?;
        Some(
            fields
                .iter()
                .find(|(f, _)| f == field)
                .and_then(|(_, p)| p.clone()),
        )
    }

    fn parent_of(&self, ind: &Inductive, ctor: &str, i: usize) -> Option<Inductive> {
        let (name, head) = self.ctor_field_heads(ind, ctor).into_iter().nth(i)?;
        let head = head?;
        let p = match self.subobject_parent(ind, &name) {
            // The .olean's `structureExt` says, whatever the field's name (`extends config : C`).
            Some(parent) => {
                let parent = parent?;
                if std::env::var_os("SLEAN_DERIVE_DEBUG_SUBOBJ").is_some() {
                    eprintln!("subobject: {}.{name} : {parent}", ind.name);
                }
                self.inductive(&parent)?
            }
            None => {
                let last = head.rsplit('.').next().unwrap_or(&head);
                if name != format!("to{last}") {
                    return None;
                }
                self.inductive(&head)?
            }
        };
        (p.ctors.len() == 1 && p.num_params == 0).then_some(p)
    }

    /// The generic parent structure of field `i`, a subobject (`SerialMessage extends
    /// BaseMessage String`): the JSON and `Repr` flatten it with the parent's type parameters
    /// replaced by the arguments ([`Self::flattened`]).
    fn generic_parent_ind(&self, ind: &Inductive, ctor: &str, i: usize) -> Option<Inductive> {
        let (name, head) = self.ctor_field_heads(ind, ctor).into_iter().nth(i)?;
        let head = head?;
        let parent = match self.subobject_parent(ind, &name) {
            Some(p) => p,
            None => {
                let last = head.rsplit('.').next().unwrap_or(&head);
                (name == format!("to{last}")).then(|| head.clone())
            }
        };
        parent
            .and_then(|p| self.inductive(&p))
            .filter(|p| p.num_params > 0 && p.ctors.len() == 1)
    }

    /// The structure's fields with its parents' flattened in (`getStructureFieldsFlattened`
    /// without subobject fields); `None` when a parent's shape is not handled.
    pub(crate) fn flattened(
        &self,
        ind: &Inductive,
        cv: &CtorView,
        prefix: &[String],
        depth: u32,
    ) -> Option<Vec<Flat>> {
        if depth > 8 {
            return None;
        }
        let exprs = self.ctor_field_types(&cv.lean_name, ind.num_params);
        let mut out = Vec::new();
        for (i, f) in cv.fields.iter().enumerate() {
            let expr = exprs.get(i).map(|(_, e)| *e);
            let mut get = prefix.to_vec();
            get.push(f.ident.clone());
            // A generic parent at concrete arguments (`SerialMessage extends BaseMessage
            // String`): its fields, its type parameters replaced by the arguments.
            if let Some(p) = self.generic_parent_ind(ind, &cv.lean_name, i) {
                let RustTy::View { args, .. } = &f.ty else {
                    return None;
                };
                let g = self.type_params(&p);
                let pcv = self.ctor_view(&p, &p.ctors[0], &g);
                let flat = self.flattened(&p, &pcv, &get, depth + 1)?;
                out.extend(flat.into_iter().map(|mut fl| {
                    fl.ty = crate::derive_default::subst(&fl.ty, &g, args);
                    fl
                }));
                continue;
            }
            if let Some(p) = self.parent_of(ind, &cv.lean_name, i) {
                if self.trivial.contains_key(&p.name) {
                    // Represented by its only field, which the subobject view's own getter
                    // reads (a scalar's view is the field itself).
                    let (pname, pty, getter) = self.trivial_field(&p)?;
                    let pexpr = self
                        .ctor_field_types(&p.ctors[0], 0)
                        .first()
                        .map(|(_, e)| *e);
                    if let Some(g) = getter {
                        get.push(g);
                    }
                    out.push(Flat {
                        name: pname,
                        get,
                        ty: pty,
                        expr: pexpr,
                        owner: p.name.clone(),
                    });
                } else {
                    let pcv = self.ctor_view(&p, &p.ctors[0], &[]);
                    out.extend(self.flattened(&p, &pcv, &get, depth + 1)?);
                }
                continue;
            }
            out.push(Flat {
                name: f.lean_name.clone(),
                get,
                ty: f.ty.clone(),
                expr,
                owner: ind.name.clone(),
            });
        }
        Some(out)
    }

    /// The constructor expression of a structure over its flattened fields' variables (a
    /// field's variable is its getter path's last segment).
    fn structure_mk(
        &self,
        ind: &Inductive,
        rust: &str,
        gargs: &str,
        cv: &CtorView,
    ) -> Option<String> {
        let mut args = Vec::new();
        for (i, f) in cv.fields.iter().enumerate() {
            if let Some(p) = self.generic_parent_ind(ind, &cv.lean_name, i) {
                let RustTy::View { args: targs, .. } = &f.ty else {
                    return None;
                };
                let g = self.type_params(&p);
                let pcv = self.ctor_view(&p, &p.ctors[0], &g);
                let prust = format!("crate::{}", self.view_path(&p.name)?);
                let pargs: Vec<String> = targs.iter().map(crate::derive_default::want_ty).collect();
                let pargs = format!("<{}>", pargs.join(", "));
                args.push(self.structure_mk(&p, &prust, &pargs, &pcv)?);
                continue;
            }
            if let Some(p) = self.parent_of(ind, &cv.lean_name, i) {
                if !self.trivial.contains_key(&p.name) {
                    let pcv = self.ctor_view(&p, &p.ctors[0], &[]);
                    let prust = format!("crate::{}", self.view_path(&p.name)?);
                    args.push(self.structure_mk(&p, &prust, "", &pcv)?);
                    continue;
                }
                // A one-field parent built from its field's variable (`flattened`).
                if let (_, _, Some(g)) = self.trivial_field(&p)? {
                    let prust = format!("crate::{}", self.view_path(&p.name)?);
                    args.push(format!("<{prust} as {prust}Api>::mk({g})"));
                    continue;
                }
            }
            args.push(f.ident.clone());
        }
        // The view's constructor function: `mk` for a structure view (fields or objects), else
        // the constructor's own (an empty structure's view is an inductive one).
        let f = if !cv.fields.is_empty() || cv.num_objs > 0 {
            "mk".to_string()
        } else {
            cv.ident.clone()
        };
        Some(format!(
            "<{rust}{gargs} as {rust}Api{gargs}>::{f}({})",
            args.join(", ")
        ))
    }

    /// Whether lean-derive can derive `class` for values of `ty`: lean-types' base instances, or
    /// a type in `ok` (deriving it).
    /// Whether each constructor field (after the parameters) is an explicit binder.
    fn ctor_explicit(&self, ind: &Inductive, ctor: &str) -> Vec<bool> {
        let Some(rec) = self.record(ctor) else {
            return Vec::new();
        };
        let t = self.db.terms();
        let mut e = ExprId(self.db.consts()[rec as usize].ty);
        let mut k = 0u32;
        let mut out = Vec::new();
        while let ExprView::Pi(_, _, body, bi) = t.expr_view(e) {
            if k >= ind.num_params {
                out.push(bi == slean_term::BinderInfo::Default);
            }
            k += 1;
            e = body;
        }
        out
    }

    /// A type expression's head constant and arguments.
    /// spec 002 FR17: the instance each field's `Repr` goes through in the derived `reprPrec` of the
    /// type `ind`, as Lean's handler wrote it (`@repr α inst x.f`, `@reprArg α inst a`, read from the
    /// derived function's kernel value), by the field's Lean type (`Std.Time.Day.Ordinal` ->
    /// `Std.Time.Day.instReprOrdinal`): an instance that is a constant, or one applied to literals
    /// (`Std.Time.Second.instReprOrdinal true`, the key its arguments follow: `inst_literal_args`).
    /// A type shown through two different instances has none.
    /// How a field of Lean type `e` whose `Repr` Lean's handler took from `inst`
    /// (`repr_type_insts`) is shown in Rust: through the instance object (`Ok(Some(inst))`), or by
    /// its type's lean-derive impl when `inst` is that type's own derived instance (`Err(path)`,
    /// whatever other `Repr` instances the type has elsewhere: `Std.Time.Format`'s `PlainDate`'s).
    /// A derived instance of another type is neither (`Ok(None)`): when its type has no Rust
    /// `Repr` it stays compiled, with no Rust value to take.
    /// spec 002 FR17: the declarations with a Rust value in the workspace: each entry of a crate's
    /// ports.txt, pending ones included (their functions exist), read from the working directory's
    /// `crates` (the instance objects a derived `Repr` can take for fields, `field_repr`).
    fn rust_valued(&self) -> &FxHashSet<String> {
        self.rust_valued.get_or_init(|| {
            let mut out = FxHashSet::default();
            let Ok(dirs) = std::fs::read_dir("crates") else {
                return out;
            };
            for d in dirs.flatten() {
                // Every crate's port list, an attributed crate's included (spec 016 FR67).
                let Some(text) = crate::port_list(&d.path()) else {
                    continue;
                };
                for l in text.lines() {
                    let l = l
                        .strip_prefix("# pending (")
                        .and_then(|r| r.split_once("): "))
                        .map_or(l, |(_, r)| r);
                    if let Some((decl, _)) = l.split_once(" = ").filter(|_| !l.starts_with('#')) {
                        out.insert(decl.trim().to_string());
                    }
                }
            }
            out
        })
    }

    fn field_repr(&self, e: ExprId, inst: &str) -> Result<Option<String>, String> {
        if !self.derived_fns.contains_key(&format!("{inst}.repr")) {
            // Only an instance with a Rust value (an instance applied to literals: its function's).
            let decl = inst.split(' ').next().unwrap_or(inst);
            return Ok(self.rust_valued().contains(decl).then(|| inst.to_string()));
        }
        let own = self.head_args(e).0.and_then(|t| {
            let (ns, last) = match t.rsplit_once('.') {
                Some((ns, last)) => (format!("{ns}."), last.to_string()),
                None => (String::new(), t.clone()),
            };
            let decl = self
                .derived_decl
                .get(&(t.clone(), "Repr"))
                .cloned()
                .unwrap_or_else(|| format!("{ns}instRepr{last}.repr"));
            (decl == format!("{inst}.repr"))
                .then(|| self.view_path(&t))
                .flatten()
        });
        own.map_or(Ok(None), Err)
    }

    pub(crate) fn repr_type_insts(&self, ind: &Inductive) -> FxHashMap<ExprId, String> {
        let mut out: FxHashMap<ExprId, Option<String>> = FxHashMap::default();
        let (ns, last) = match ind.name.rsplit_once('.') {
            Some((ns, last)) => (format!("{ns}."), last.to_string()),
            None => (String::new(), ind.name.clone()),
        };
        let decl = self
            .derived_decl
            .get(&(ind.name.clone(), "Repr"))
            .cloned()
            .unwrap_or_else(|| format!("{ns}instRepr{last}.repr"));
        let Some(rec) = self.record(&decl) else {
            return FxHashMap::default();
        };
        let t = self.db.terms();
        let mut stack = vec![ExprId(self.db.consts()[rec as usize].value)];
        let mut seen = FxHashSet::default();
        while let Some(e) = stack.pop() {
            if !seen.insert(e) {
                continue;
            }
            let (head, args) = self.head_args(e);
            if matches!(head.as_deref(), Some("repr" | "reprArg")) && args.len() == 3 {
                let (ih, iargs) = self.head_args(args[1]);
                let key = ih.and_then(|i| {
                    let lits = self.inst_literal_args(&i, &iargs)?;
                    Some(if lits.is_empty() {
                        i
                    } else {
                        format!("{i} {}", lits.join(" "))
                    })
                });
                let slot = out.entry(args[0]).or_insert_with(|| key.clone());
                if *slot != key {
                    *slot = None;
                }
            }
            match t.expr_view(e) {
                ExprView::App(f, a) => stack.extend([f, a]),
                ExprView::Lam(_, ty, b, _) | ExprView::Pi(_, ty, b, _) => stack.extend([ty, b]),
                ExprView::Let(_, ty, v, b, _) => stack.extend([ty, v, b]),
                ExprView::MData(_, b) | ExprView::Proj(_, _, b) => stack.push(b),
                _ => {}
            }
        }
        out.into_iter()
            .filter_map(|(k, v)| v.map(|v| (k, v)))
            .collect()
    }

    /// The arguments of an instance function `inst` applied to `args`, as the Rust literals its
    /// port takes (`repr_type_insts`' key): an argument the compiled function erases (a type, a
    /// proof, a relation into `Prop`: its binder's type ends in a sort) is left out, a `Bool`
    /// literal is `true`/`false`, an `Int` or `Nat` literal (`OfNat.ofNat _ n _`, `Int.negSucc`
    /// not taken) is `int:n`/`nat:n`; `None` for any other argument.
    fn inst_literal_args(&self, inst: &str, args: &[ExprId]) -> Option<Vec<String>> {
        let t = self.db.terms();
        let rec = self.record(inst)?;
        let mut ty = ExprId(self.db.consts()[rec as usize].ty);
        let mut out = Vec::new();
        for a in args {
            let ExprView::Pi(_, dom, body, _) = t.expr_view(ty) else {
                return None;
            };
            ty = body;
            // Past the binder's own arrows: a sort is a type former (`Sort u`, `Int → Int → Prop`).
            let mut end = dom;
            while let ExprView::Pi(_, _, b, _) = t.expr_view(end) {
                end = b;
            }
            if matches!(t.expr_view(end), ExprView::Sort(_)) {
                continue;
            }
            let (h, xs) = self.head_args(*a);
            out.push(match (h.as_deref(), xs.as_slice()) {
                (Some("Bool.true"), []) => "true".to_string(),
                (Some("Bool.false"), []) => "false".to_string(),
                (Some("OfNat.ofNat"), [ty_arg, n, _]) => {
                    let kind = match self.head_args(*ty_arg).0.as_deref() {
                        Some("Int") => "int",
                        Some("Nat") => "nat",
                        _ => return None,
                    };
                    match t.expr_view(*n) {
                        ExprView::NatSmall(v) => format!("{kind}:{v}"),
                        _ => return None,
                    }
                }
                _ => return None,
            });
        }
        Some(out)
    }

    /// Whether the instance `decl` is a class's at a proposition (`instInhabitedTrue : Inhabited
    /// True`, from `deriving instance Inhabited for True`): no lean-types view has a proposition,
    /// so lean-derive never derives it (spec 016 FR46: the constants generator's).
    pub fn instance_of_prop(&self, decl: &str) -> bool {
        let t = self.db.terms();
        let Some(rec) = self.record(decl) else {
            return false;
        };
        let (_, args) = self.head_args(ExprId(self.db.consts()[rec as usize].ty));
        let Some((Some(h), xs)) = args.first().map(|a| self.head_args(*a)) else {
            return false;
        };
        xs.is_empty()
            && self.record(&h).is_some_and(|r| {
                matches!(
                    t.expr_view(ExprId(self.db.consts()[r as usize].ty)),
                    ExprView::Sort(l) if matches!(t.level_view(l), slean_term::LevelView::Zero)
                )
            })
    }

    pub(crate) fn head_args(&self, e: ExprId) -> (Option<String>, Vec<ExprId>) {
        let t = self.db.terms();
        let mut args = Vec::new();
        let mut h = e;
        while let ExprView::App(f, a) = t.expr_view(h) {
            args.push(a);
            h = f;
        }
        args.reverse();
        let head = match t.expr_view(h) {
            ExprView::Const(c, _) => Some(self.name(c)),
            _ => None,
        };
        (head, args)
    }

    /// The type a value of `ty` (Lean type `e`) reads as when some boxed position in it has its own
    /// object type (`VIA_BOXED`): `StrictOrLazy … RpcRef` as `StrictOrLazy<…, RpcRefBoxed>`; `None`
    /// when nothing changes.
    pub(crate) fn cast_ty(
        &self,
        classes: &[&str],
        ty: &RustTy,
        e: Option<ExprId>,
    ) -> Option<String> {
        let (head, args) = e.map_or((None, Vec::new()), |e| self.head_args(e));
        let arg = |i: usize| args.get(i).copied();
        let sub = |t: &RustTy, i: usize| -> (String, bool) {
            match self.cast_ty(classes, t, arg(i)) {
                Some(s) => (s, true),
                None => (crate::safe_views::sty(t, &[]), false),
            }
        };
        match ty {
            RustTy::Bool | RustTy::Scalar(_) => {
                let h = head?;
                classes
                    .iter()
                    .find_map(|c| via_boxed(c, &h))
                    .map(String::from)
            }
            RustTy::Array(t) => {
                let (s, c) = sub(t, 0);
                c.then(|| format!("lean_obj::LArray<{s}>"))
            }
            RustTy::List(t) => {
                let (s, c) = sub(t, 0);
                c.then(|| format!("crate::List<{s}>"))
            }
            RustTy::Option(t) => {
                let (s, c) = sub(t, 0);
                c.then(|| format!("crate::Option<{s}>"))
            }
            RustTy::Prod(a, b) => {
                let ((sa, ca), (sb, cb)) = (sub(a, 0), sub(b, 1));
                (ca || cb).then(|| format!("crate::Prod<{sa}, {sb}>"))
            }
            RustTy::View {
                path, args: targs, ..
            } if !targs.is_empty() => {
                let parts: Vec<(String, bool)> =
                    targs.iter().enumerate().map(|(i, t)| sub(t, i)).collect();
                parts.iter().any(|(_, c)| *c).then(|| {
                    let ss: Vec<&str> = parts.iter().map(|(s, _)| s.as_str()).collect();
                    format!("crate::{path}<{}>", ss.join(", "))
                })
            }
            // A `NameMap α` (a definition, untyped in the views) reads as the `Std.TreeMap`
            // it is for `Repr` (NameMap's instance is TreeMap's, `inferInstanceAs`) and JSON.
            RustTy::Obj
                if classes
                    .iter()
                    .any(|c| matches!(*c, "Repr" | "ToJson" | "FromJson")) =>
            {
                let (a, aty) = self.name_map_arg(head.as_deref()?, arg(0))?;
                let s = self
                    .cast_ty(classes, &aty, Some(a))
                    .unwrap_or_else(|| crate::safe_views::sty(&aty, &[]));
                Some(format!(
                    "crate::lean_std::data::tree_map::basic::TreeMap<crate::init::prelude::Name, {s}>"
                ))
            }
            _ => None,
        }
    }

    /// For a `Lean.NameMap α` head and its argument: the argument and its Rust type.
    fn name_map_arg(&self, head: &str, a: Option<ExprId>) -> Option<(ExprId, RustTy)> {
        if head != "Lean.NameMap" {
            return None;
        }
        let a = a?;
        let ty = self.rust_type(a, 0, 0);
        (!matches!(ty, RustTy::Obj | RustTy::Param(_))).then_some((a, ty))
    }

    fn field_ok(
        &self,
        class: &str,
        ty: &RustTy,
        e: Option<ExprId>,
        ok: &FxHashSet<String>,
    ) -> bool {
        self.field_via(class, ty, e).is_some() || self.derive_ty_ok(class, ty, e, ok)
    }

    /// A direct field's `VIA` wrapper (`via = W`), or an option's of one (`via_opt = W`):
    /// the wrapper and whether it is the option's.
    pub(crate) fn field_via(
        &self,
        class: &str,
        ty: &RustTy,
        e: Option<ExprId>,
    ) -> Option<(String, bool)> {
        let (head, args) = e.map_or((None, Vec::new()), |e| self.head_args(e));
        if let Some(w) = head.as_deref().and_then(|h| self.via_of(class, h)) {
            return Some((w, false));
        }
        if let (RustTy::Option(inner), Some(&a)) = (ty, args.first()) {
            if matches!(**inner, RustTy::Bool | RustTy::Scalar(_)) {
                let h = self.head_args(a).0?;
                return self.via_of(class, &h).map(|w| (w, true));
            }
        }
        None
    }

    /// The wrapper a field of Lean type `head` reaches `class` through: `VIA`'s, or a one-field
    /// structure over a scalar with that derived JSON (`<Type>Json`, emitted by safe_views).
    pub(crate) fn via_of(&self, class: &str, head: &str) -> Option<String> {
        if let Some(w) = via(class, head) {
            return Some(w.to_string());
        }
        if !matches!(class, "ToJson" | "FromJson") {
            return None;
        }
        let (path, _, _) = self.trivial_json(head)?;
        self.derived
            .get(head)
            .is_some_and(|cs| cs.iter().any(|(c, _)| *c == class))
            .then(|| format!("crate::{path}Json"))
    }

    /// A one-field structure over a `Bool`, `UInt64` or `USize` with derived JSON: its path, its
    /// field's Rust type and its field's name (its JSON wrapper's).
    pub(crate) fn trivial_json(&self, name: &str) -> Option<(String, &'static str, String)> {
        if !self
            .derived
            .get(name)
            .is_some_and(|cs| cs.iter().any(|(c, _)| matches!(*c, "ToJson" | "FromJson")))
        {
            return None;
        }
        let ind = self.inductive(name)?;
        let t = self.trivial.get(name)?;
        let (rust, field) = match self.trivial_field_rust(name) {
            Some(rust) => (
                rust,
                self.ctor_fields(&ind, &t.ctor)
                    .get(t.field_idx as usize)
                    .map(|(n, _)| n.clone())?,
            ),
            // A structure extending one such structure with no field of its own
            // (`DocumentColorOptions extends WorkDoneProgressOptions`): the JSON flattens the
            // parent's field.
            None => {
                let p = self.parent_of(&ind, &t.ctor, t.field_idx as usize)?;
                let (_, rust, field) = self.trivial_json(&p.name)?;
                (rust, field)
            }
        };
        if !matches!(rust, "bool" | "u64" | "usize") {
            return None;
        }
        Some((self.view_path(name)?, rust, field))
    }

    /// Whether lean-derive can derive the class for values of `ty` (Lean type `e`): lean-types'
    /// base instances, or a type in `ok`. A single-field structure over a scalar has the scalar's
    /// Rust type but instances of its own, so a scalar type must come from the scalar itself.
    fn derive_ty_ok(
        &self,
        class: &str,
        ty: &RustTy,
        e: Option<ExprId>,
        ok: &FxHashSet<String>,
    ) -> bool {
        let raw = raw_class(class);
        let repr = class == "Repr";
        // `Ord` has no instance for `Name` or pairs in Lean's library.
        let ord = class == "Ord";
        // `Repr` shows a type or a proof as `_`.
        if repr && matches!(ty, RustTy::Erased) {
            return true;
        }
        let (head, args) = e.map_or((None, Vec::new()), |e| self.head_args(e));
        // A boxed one-field structure over a scalar with an object type of its own (`cast`).
        if matches!(ty, RustTy::Bool | RustTy::Scalar(_))
            && head
                .as_deref()
                .is_some_and(|h| via_boxed(class, h).is_some())
        {
            return true;
        }
        // `Float` is a one-field structure too, its instances lean-types' `f64` ones; so are
        // `Lean.Firefox.Milliseconds`'s and `Microseconds`'s JSON instances (Lean/Util/
        // Profiler.lean: `toJson x.ms`, `Milliseconds.mk <$> fromJson? j`), their field's.
        // So is `Char` (its `val` and a proof), stored as its `u32`: `#[lean(char)]` shows it.
        let char = matches!(ty, RustTy::Char) && head.as_deref() == Some("Char");
        let float = matches!(ty, RustTy::Scalar(crate::types::Scalar::F64))
            && (head.as_deref() == Some("Float")
                || (matches!(
                    head.as_deref(),
                    Some("Lean.Firefox.Milliseconds" | "Lean.Firefox.Microseconds")
                ) && matches!(class, "ToJson" | "FromJson")));
        // A one-field structure stored as its scalar with a wrapper of its own (`VIA`).
        if matches!(ty, RustTy::Bool | RustTy::Scalar(_))
            && head.as_deref().is_some_and(|h| via(class, h).is_some())
        {
            return true;
        }
        if matches!(
            ty,
            RustTy::Bool | RustTy::Scalar(_) | RustTy::Char | RustTy::Enum { .. }
        ) && head.as_ref().is_none_or(|h| self.trivial.contains_key(h))
            && !float
            && !char
        {
            return false;
        }
        let arg = |i: usize| args.get(i).copied();
        let last = args.last().copied();
        if let RustTy::View { path, .. } | RustTy::Enum { path, .. } = ty {
            if self
                .ambiguous_inst
                .iter()
                .any(|(p, c)| p == path && *c == class)
                && !hand_base(class, path)
            {
                return false;
            }
        }
        match ty {
            // A `NameMap α` field's `Repr` or JSON: TreeMap's over `α`'s (`cast_ty`; NameMap's
            // JSON instances are `NameMap.toJson`/`fromJson?`, written for `TreeMap Name α`).
            RustTy::Obj if repr || matches!(class, "ToJson" | "FromJson") => head
                .as_deref()
                .and_then(|h| self.name_map_arg(h, arg(0)))
                .is_some_and(|(a, aty)| self.derive_ty_ok(class, &aty, Some(a), ok)),
            // A generic type's parameter: the impl bounds it by the class.
            RustTy::Param(_) => true,
            RustTy::Bool | RustTy::Nat | RustTy::Int | RustTy::Str => true,
            RustTy::Scalar(crate::types::Scalar::U64 | crate::types::Scalar::USize) => true,
            RustTy::Scalar(
                crate::types::Scalar::U8 | crate::types::Scalar::U16 | crate::types::Scalar::U32,
            ) => raw,
            // A `Char` is a `u32`: its comparisons and hash are `UInt32`'s; its `Repr` is
            // `Char.quote`'s, through `#[lean(char)]` (lean-types' `repr_char`).
            RustTy::Char => raw || repr,
            RustTy::Enum { path, .. } => ok.contains(path) || hand_base(class, path),
            // `Std.TreeMap String α compare`'s `ToJson` and `FromJson` (Lean/Data/Json/FromToJson/
            // Extra.lean).
            RustTy::View { path, args, .. }
                if (class == "ToJson" || class == "FromJson")
                    && path == "lean_std::data::tree_map::basic::TreeMap"
                    && args.len() == 2
                    && matches!(args[0], RustTy::Str) =>
            {
                self.derive_ty_ok(class, &args[1], arg(1), ok)
            }
            // Single-field structures deriving the class, or with a hand-written base instance in
            // lean-types.
            RustTy::View {
                path,
                args,
                trivial: true,
            } => {
                // A generic type's application (`ListItem (Block i b)`, a hand-written base's
                // `Std.HashMap α β`): its arguments too.
                (args.is_empty()
                    || ((ok.contains(path) || hand_base(class, path))
                        && args
                            .iter()
                            .enumerate()
                            .all(|(i, a)| self.derive_ty_ok(class, a, arg(i), ok))))
                    && (ok.contains(path)
                        || hand_base(class, path)
                        // `ToJson` and `FromJson`: Lean's are hand-written, and so are
                        // lean-types' base impls.
                        || (!raw
                            && [
                                "lean::expr::FVarId",
                                "lean::expr::MVarId",
                                "init::system::file_path::FilePath",
                            ]
                            .contains(&path.as_str())))
            }
            RustTy::View {
                path,
                args,
                trivial: false,
            } => {
                // A generic type's application (`TaggedText SubexprInfo`, a hand-written base's
                // `Sum α β`): its arguments too.
                (args.is_empty()
                    || ((ok.contains(path) || hand_base(class, path))
                        && args
                            .iter()
                            .enumerate()
                            .all(|(i, a)| self.derive_ty_ok(class, a, arg(i), ok))))
                    && (ok.contains(path)
                        || hand_base(class, path)
                        || (path == "init::prelude::Name" && !ord)
                        || (!raw
                            && (path == "lean::data::json::basic::Json"
                                || path == "lean::data::json::basic::JsonNumber")))
            }
            // `Float`'s `ToJson` and `FromJson` (derive_hand.rs).
            RustTy::Scalar(crate::types::Scalar::F64) => {
                matches!(class, "ToJson" | "FromJson")
            }
            RustTy::Array(t) | RustTy::List(t) | RustTy::Option(t) => {
                self.derive_ty_ok(class, t, last, ok)
            }
            RustTy::Prod(a, b) => {
                !ord && self.derive_ty_ok(class, a, arg(0), ok)
                    && self.derive_ty_ok(class, b, arg(1), ok)
            }
            _ => false,
        }
    }

    /// The types to derive `class` for: those whose instance the handler generated, whose shape
    /// lean-derive handles, and whose fields' types all have an instance (iterated to a fixpoint).
    /// The types whose derived `Inhabited` default lean-derive can build: each default value's
    /// kernel term translated (crate::derive_default), the defaults it reaches through other
    /// derived instances included. Records the expressions and what is left out, and why.
    fn derivable_inhabited(&self, chosen: &[Inductive]) -> FxHashSet<String> {
        let cands: Vec<&Inductive> = chosen
            .iter()
            .filter(|ind| {
                self.derived
                    .get(&ind.name)
                    .is_some_and(|cs| cs.iter().any(|(c, _)| *c == "Inhabited"))
                    && self.view_path(&ind.name).is_some()
                    && self.derive_shape(ind).is_some()
            })
            .collect();
        let inst_name = |n: &str| match n.rsplit_once('.') {
            Some((ns, last)) => format!("{ns}.instInhabited{last}"),
            None => format!("instInhabited{n}"),
        };
        let insts: FxHashMap<String, String> = cands
            .iter()
            .map(|ind| (inst_name(&ind.name), ind.name.clone()))
            .collect();
        let mut ok: FxHashSet<String> = cands.iter().map(|ind| ind.name.clone()).collect();
        let mut skipped = Vec::new();
        loop {
            let mut exprs = FxHashMap::default();
            let mut bad = Vec::new();
            for ind in cands.iter().filter(|ind| ok.contains(&ind.name)) {
                let mut cx = crate::derive_default::DefaultCx {
                    insts: &insts,
                    ok: &ok,
                    deps: Vec::new(),
                };
                match self.inhabited_value(ind, &mut cx) {
                    Ok(e) => {
                        exprs.insert(ind.name.clone(), e);
                    }
                    Err(r) => bad.push((ind.name.clone(), r)),
                }
            }
            if bad.is_empty() {
                if std::env::var_os("SLEAN_DERIVE_DEBUG").is_some() {
                    eprintln!(
                        "derive Inhabited: {} of {} candidates",
                        exprs.len(),
                        cands.len()
                    );
                    for (k, v) in &exprs {
                        eprintln!("derive Inhabited: {k} = {v}");
                    }
                }
                *self.inhabited.lock().expect("inhabited") = exprs;
                skipped.sort();
                *self.inhabited_skipped.lock().expect("inhabited") = skipped;
                // The classes' sets hold view paths.
                return ok.iter().filter_map(|n| self.view_path(n)).collect();
            }
            for (n, r) in bad {
                ok.remove(&n);
                skipped.push(format!("{n} ({r})"));
            }
        }
    }

    pub fn derivable(&self, chosen: &[Inductive], class: &str) -> FxHashSet<String> {
        if class == "Inhabited" {
            return self.derivable_inhabited(chosen);
        }
        let mut cands: FxHashMap<String, Vec<(RustTy, Option<ExprId>)>> = FxHashMap::default();
        // `Repr` (`field_repr`): per type, by the field's position, the instance object a field goes
        // through (with its name), or the type whose own derived instance Lean took for it.
        let mut via: FxHashMap<String, Vec<Option<(String, String)>>> = FxHashMap::default();
        let mut native: FxHashMap<String, Vec<Option<String>>> = FxHashMap::default();
        for ind in chosen {
            if !self
                .derived
                .get(&ind.name)
                .is_some_and(|cs| cs.iter().any(|(c, _)| *c == class))
            {
                continue;
            }
            let Some(path) = self.view_path(&ind.name) else {
                continue;
            };
            // A base impl in lean-types stands for the instance fields get (LevelMVarId's `Repr`):
            // the type's own derived instance stays compiled.
            if hand_base(class, &path) {
                continue;
            }
            // A computed-field type's values are built through its compiled `_override`s: only the
            // classes that read them.
            if class == "FromJson" && self.computed_type(&ind.name) {
                continue;
            }
            let tys = match self.derive_shape(ind) {
                Some(Shape::Enumeration(_)) => Vec::new(),
                Some(Shape::Structure(cv)) if raw_class(class) => {
                    let exprs = self.ctor_field_types(&cv.lean_name, ind.num_params);
                    // spec 002 FR17: a field with no storage (a proof) is no field of the
                    // comparison or hash, as Lean's handlers skip proofs.
                    let kept: Vec<_> = cv
                        .fields
                        .iter()
                        .enumerate()
                        .filter(|(_, f)| !stored_not(f))
                        .collect();
                    if class == "Repr" && init_or_std(&ind.module) {
                        let insts = self.repr_type_insts(ind);
                        let reprs: Vec<_> = kept
                            .iter()
                            .map(|(i, f)| {
                                exprs.get(*i).and_then(|(_, e)| {
                                    let r = self.field_repr(*e, insts.get(e)?);
                                    Some((f.lean_name.clone(), r))
                                })
                            })
                            .collect();
                        split_reprs(&mut via, &mut native, &path, reprs);
                    }
                    kept.into_iter()
                        .map(|(i, f)| (f.ty.clone(), exprs.get(i).map(|(_, e)| *e)))
                        .collect()
                }
                Some(Shape::Structure(cv)) => match self.flattened(ind, &cv, &[], 0) {
                    Some(fs) => fs.into_iter().map(|f| (f.ty, f.expr)).collect(),
                    None => {
                        self.derive_skipped.lock().expect("derive_skipped").push(format!(
                            "{} {class} (a field lean-derive cannot flatten: one depending on another field)",
                            ind.name
                        ));
                        continue;
                    }
                },
                Some(Shape::Inductive(cs)) => cs
                    .iter()
                    .flat_map(|c| {
                        let exprs = self.ctor_field_types(&c.lean_name, ind.num_params);
                        // `Repr` shows the explicit arguments only.
                        let explicit = self.ctor_explicit(ind, &c.lean_name);
                        c.fields
                            .iter()
                            .enumerate()
                            .filter(|(i, _)| {
                                class != "Repr" || explicit.get(*i).copied().unwrap_or(true)
                            })
                            // spec 002 FR17: a proof (no storage) is `_` to `Repr` and nothing to
                            // the other classes, as Lean's handlers treat it.
                            .filter(|(_, f)| class == "Repr" || !stored_not(f))
                            .map(|(i, f)| {
                                let e = exprs.get(i).map(|(_, e)| *e);
                                if stored_not(f) {
                                    return (RustTy::Erased, None);
                                }
                                // An unboxed argument has no wrapper (`via` is structures').
                                if matches!(f.ty, RustTy::Bool | RustTy::Scalar(_))
                                    && self.field_via(class, &f.ty, e).is_some()
                                {
                                    return (RustTy::Obj, None);
                                }
                                (f.ty.clone(), e)
                            })
                            .collect::<Vec<_>>()
                    })
                    .collect(),
                None => continue,
            };
            // `Repr` of an inductive type: each explicit constructor argument's instance, keyed
            // `<constructor>.<argument>` (argument names repeat across constructors).
            if class == "Repr"
                && init_or_std(&ind.module)
                && let Some(Shape::Inductive(cs)) = self.derive_shape(ind)
            {
                let insts = self.repr_type_insts(ind);
                let mut v = Vec::new();
                for c in &cs {
                    let exprs = self.ctor_field_types(&c.lean_name, ind.num_params);
                    let explicit = self.ctor_explicit(ind, &c.lean_name);
                    for (i, f) in c
                        .fields
                        .iter()
                        .enumerate()
                        .filter(|(i, _)| explicit.get(*i).copied().unwrap_or(true))
                    {
                        v.push(exprs.get(i).filter(|_| !stored_not(f)).and_then(|(_, e)| {
                            let r = self.field_repr(*e, insts.get(e)?);
                            Some((format!("{}.{}", c.lean_name, f.lean_name), r))
                        }));
                    }
                }
                split_reprs(&mut via, &mut native, &path, v);
            }
            cands.insert(path, tys);
        }
        // A field is derivable through its own type, or (`Repr`) through its instance object.
        let field_via =
            |p: &str, i: usize| via.get(p).and_then(|v| v.get(i)).and_then(|x| x.clone());
        let field_native = |p: &str, i: usize, ok: &FxHashSet<String>| {
            native
                .get(p)
                .and_then(|v| v.get(i))
                .and_then(|x| x.as_ref())
                .is_some_and(|t| ok.contains(t))
        };
        let mut ok: FxHashSet<String> = cands.keys().cloned().collect();
        loop {
            let bad: Vec<String> = ok
                .iter()
                .filter(|p| {
                    !cands[*p].iter().enumerate().all(|(i, (t, e))| {
                        self.field_ok(class, t, *e, &ok)
                            || field_via(p, i).is_some()
                            || field_native(p, i, &ok)
                    })
                })
                .cloned()
                .collect();
            if bad.is_empty() {
                // The fields going through their instance objects: those whose type has none.
                let mut repr_via = self.repr_via.lock().expect("repr_via");
                for p in &ok {
                    let vs: Vec<(String, String)> = cands[p]
                        .iter()
                        .enumerate()
                        .filter(|(i, (t, e))| {
                            !self.field_ok(class, t, *e, &ok) && !field_native(p, *i, &ok)
                        })
                        .filter_map(|(i, _)| field_via(p, i))
                        .collect();
                    if !vs.is_empty() {
                        repr_via.insert(p.clone(), vs);
                    }
                }
                drop(repr_via);
                let mut skipped = self.derive_skipped.lock().expect("derive_skipped");
                for (p, tys) in &cands {
                    if !ok.contains(p) {
                        let t = tys
                            .iter()
                            .enumerate()
                            .find(|(i, (t, e))| {
                                !self.field_ok(class, t, *e, &ok)
                                    && field_via(p, *i).is_none()
                                    && !field_native(p, *i, &ok)
                            })
                            .map(|(_, (t, _))| t);
                        if std::env::var_os("SLEAN_DERIVE_DEBUG").is_some() {
                            eprintln!("derive {class} {p}: field type {t:?}");
                        }
                        skipped.push(format!("{p} {class} (field type {t:?})"));
                    }
                }
                return ok;
            }
            for b in bad {
                ok.remove(&b);
            }
        }
    }

    /// The derive attributes of type `ind` for `classes` (empty when none applies): for an
    /// enumeration, the enum's attributes and each variant's; otherwise its marker's.
    pub fn derive_attrs(&self, ind: &Inductive, classes: &[&str]) -> Option<(String, Vec<String>)> {
        if classes.is_empty() {
            return None;
        }
        let path = self.view_path(&ind.name)?;
        let rust = format!("crate::{path}");
        // A generic type's arguments (`<T0>`), on the type and on its Api trait.
        let gargs = generic_args(&self.type_params(ind));
        let rust_t = format!("{rust}{gargs}");
        if self.trivial.contains_key(&ind.name) && classes == ["LeanConfig"] {
            return self.trivial_config_attrs(ind, &rust);
        }
        let derives = classes
            .iter()
            .map(|c| format!("lean_derive::{c}"))
            .collect::<Vec<_>>()
            .join(", ");
        let mut s = format!("#[derive({derives})]\n");
        if classes.contains(&"Inhabited") {
            let e = self
                .inhabited
                .lock()
                .expect("inhabited")
                .get(&ind.name)
                .cloned()?;
            s.push_str(&format!("#[lean(default = {e})]\n"));
        }
        match self.derive_shape(ind)? {
            Shape::Enumeration(ctors) => {
                s.push_str(&format!(
                    "#[lean(name = \"{}\", rust = {rust_t}, enumeration)]\n",
                    ind.name
                ));
                if classes.contains(&"LeanConfig") && self.config_unsupported(ind) {
                    s.push_str("#[lean(config_unsupported)]\n");
                }
                let vs = ctors
                    .iter()
                    .zip(&ind.ctors)
                    .map(|(c, full)| format!("#[lean(ctor = \"{c}\", full = \"{full}\")]"))
                    .collect();
                Some((s, vs))
            }
            Shape::Structure(cv) => {
                s.push_str(&format!(
                    "#[lean(name = \"{}\", rust = {rust_t}, structure)]\n",
                    ind.name
                ));
                if classes.iter().any(|c| !raw_class(c)) {
                    for f in self.flattened(ind, &cv, &[], 0)? {
                        // A field reaching its JSON through a wrapper (`VIA`); a `Repr`
                        // wrapper is its `reprfield`'s.
                        let w = classes
                            .iter()
                            .filter(|c| **c != "Repr")
                            .find_map(|c| self.field_via(c, &f.ty, f.expr))
                            .map(|(w, opt)| {
                                format!(", {} = {w}", if opt { "via_opt" } else { "via" })
                            })
                            .or_else(|| {
                                self.cast_ty(classes, &f.ty, f.expr)
                                    .or_else(|| {
                                        rpc_only(classes)
                                            .then(|| self.rpc_cast(&f.ty, f.expr))
                                            .flatten()
                                    })
                                    .map(|c| format!(", cast = {c}"))
                            })
                            .unwrap_or_default();
                        s.push_str(&format!(
                            "#[lean(field = \"{}\", get = {}, ty = {}{w})]\n",
                            f.name,
                            f.get.join("."),
                            fty(&f.ty, &[])
                        ));
                    }
                }
                if classes.contains(&"LeanConfig") {
                    if self.config_unsupported(ind) {
                        s.push_str("#[lean(config_unsupported)]\n");
                    } else {
                        for f in self.flattened(ind, &cv, &[], 0)? {
                            s.push_str(&format!(
                                "#[lean(proj = \"{}.{}\", of = \"{}\")]\n",
                                f.owner, f.name, f.name
                            ));
                        }
                        for f in &cv.fields {
                            s.push_str(&format!(
                                "#[lean(arg = {}, ty = {})]\n",
                                f.ident,
                                fty(&f.ty, &[])
                            ));
                        }
                        s.push_str(&format!("#[lean(struct_ctor = \"{}\")]\n", ind.ctors[0]));
                        if let Some(d) = self.config_default_items(ind, &cv, 0) {
                            s.push_str(&d);
                        }
                    }
                }
                if classes
                    .iter()
                    .any(|c| matches!(*c, "BEq" | "Hashable" | "DecidableEq" | "Ord"))
                {
                    for f in cv.fields.iter().filter(|f| !stored_not(f)) {
                        s.push_str(&format!("#[lean(raw = {})]\n", f.ident));
                    }
                }
                if classes.contains(&"Repr") {
                    let exprs = self.ctor_field_types(&cv.lean_name, ind.num_params);
                    for (i, f) in cv.fields.iter().enumerate() {
                        if matches!(f.ty, RustTy::Erased) || stored_not(f) {
                            s.push_str(&format!("#[lean(reprfield = \"{}\")]\n", f.lean_name));
                        } else if let Some(inst) = self
                            .repr_via
                            .lock()
                            .expect("repr_via")
                            .get(&path)
                            .and_then(|v| v.iter().find(|(n, _)| *n == f.lean_name))
                            .map(|(_, i)| i.clone())
                        {
                            // Through the instance Lean's handler chose (`repr_field_insts`).
                            s.push_str(&format!(
                                "#[lean(reprfield = \"{}\", get = {}, inst = \"{inst}\")]\n",
                                f.lean_name, f.ident
                            ));
                        } else if let Some(w) = matches!(f.ty, RustTy::Bool | RustTy::Scalar(_))
                            .then(|| {
                                exprs
                                    .get(i)
                                    .and_then(|(_, e)| self.head_args(*e).0)
                                    .and_then(|h| via("Repr", &h))
                            })
                            .flatten()
                        {
                            // A one-field structure stored as its scalar: its wrapper's (`VIA`).
                            s.push_str(&format!(
                                "#[lean(reprfield = \"{}\", get = {}, via = {w})]\n",
                                f.lean_name, f.ident
                            ));
                        } else if matches!(f.ty, RustTy::Char) {
                            // A `Char` (its `u32`): `Char.quote`'s.
                            s.push_str(&format!(
                                "#[lean(reprfield = \"{}\", get = {}, char)]\n",
                                f.lean_name, f.ident
                            ));
                        } else {
                            // A field read as another type for its `Repr` (`cast_ty`).
                            let cast = matches!(f.ty, RustTy::Obj)
                                .then(|| {
                                    self.cast_ty(&["Repr"], &f.ty, exprs.get(i).map(|(_, e)| *e))
                                })
                                .flatten()
                                .map(|c| format!(", cast = {c}"))
                                .unwrap_or_default();
                            s.push_str(&format!(
                                "#[lean(reprfield = \"{}\", get = {}{cast})]\n",
                                f.lean_name, f.ident
                            ));
                        }
                    }
                }
                if classes.contains(&"FromJson") || classes.contains(&"RpcEncodable") {
                    // An empty structure with no runtime data is an enumeration in Rust: its one
                    // variant.
                    let mk = if self
                        .impure
                        .get(&ind.name)
                        .copied()
                        .and_then(|i| i.scalar())
                        .is_some()
                    {
                        let c = &ind.ctors[0];
                        format!(
                            "{rust}::{}",
                            crate::views::upper_camel(c.rsplit('.').next().unwrap_or(c))
                        )
                    } else {
                        self.structure_mk(ind, &rust, &gargs, &cv)?
                    };
                    s.push_str(&format!("#[lean(mk = {mk})]\n"));
                }
                Some((s, Vec::new()))
            }
            Shape::Inductive(ctors) => {
                s.push_str(&format!(
                    "#[lean(name = \"{}\", rust = {rust_t}, inductive)]\n",
                    ind.name
                ));
                if classes.contains(&"LeanConfig") && self.config_unsupported(ind) {
                    s.push_str("#[lean(config_unsupported)]\n");
                }
                for c in &ctors {
                    let short = c.lean_name.rsplit('.').next().unwrap_or(&c.lean_name);
                    let args: Vec<String> = c
                        .fields
                        .iter()
                        .filter(|f| !stored_not(f))
                        .map(|f| f.ident.clone())
                        .collect();
                    let exprs = self.ctor_field_types(&c.lean_name, ind.num_params);
                    let fields: Vec<String> = c
                        .fields
                        .iter()
                        .enumerate()
                        // A proof has no storage: not in the view, not a constructor argument.
                        .filter(|(_, f)| !stored_not(f))
                        .map(|(i, f)| {
                            let user = if hygienic(&f.lean_name) {
                                "_".to_string()
                            } else {
                                format!("\"{}\"", f.lean_name)
                            };
                            let e = exprs.get(i).map(|(_, e)| *e);
                            let cast = self
                                .cast_ty(classes, &f.ty, e)
                                .or_else(|| {
                                    rpc_only(classes).then(|| self.rpc_cast(&f.ty, e)).flatten()
                                })
                                .map(|c| format!(" as {c}"))
                                .unwrap_or_default();
                            format!("{}: {}{cast} = {user}", f.ident, fty(&f.ty, &[]))
                        })
                        .collect();
                    s.push_str(&format!(
                        "#[lean(ctor = \"{short}\", variant = {}, mk = <{rust_t} as {rust}Api{gargs}>::{}({}), fields({}))]\n",
                        c.variant,
                        c.ident,
                        args.join(", "),
                        fields.join(", ")
                    ));
                    if classes.contains(&"Repr") {
                        let explicit = self.ctor_explicit(ind, &c.lean_name);
                        let args: Vec<String> = c
                            .fields
                            .iter()
                            .enumerate()
                            .filter(|(i, _)| explicit.get(*i).copied().unwrap_or(true))
                            .map(|(_, f)| {
                                if matches!(f.ty, RustTy::Erased) || stored_not(f) {
                                    "_".to_string()
                                } else if let Some(inst) =
                                    self.repr_via.lock().expect("repr_via").get(&path).and_then(
                                        |v| {
                                            let k = format!("{}.{}", c.lean_name, f.lean_name);
                                            v.iter().find(|(n, _)| *n == k).map(|(_, i)| i.clone())
                                        },
                                    )
                                {
                                    // Through the instance Lean's handler chose.
                                    format!("{} = \"{inst}\"", f.ident)
                                } else if matches!(f.ty, RustTy::Char) {
                                    format!("{} = char", f.ident)
                                } else {
                                    f.ident.clone()
                                }
                            })
                            .collect();
                        s.push_str(&format!(
                            "#[lean(reprctor = \"{}\", variant = {}, args({}))]\n",
                            c.lean_name,
                            c.variant,
                            args.join(", ")
                        ));
                    }
                }
                Some((s, Vec::new()))
            }
        }
    }
}

impl TypeDb {
    /// Whether the declaration's result (past its parameters) is a `Bool` or a `Decidable`
    /// proposition: a `bool` to typed glue.
    pub fn returns_bool(&self, name: &str) -> bool {
        let Some(r) = self.record(name) else {
            return false;
        };
        let t = self.db.terms();
        let mut e = ExprId(self.db.consts()[r as usize].ty);
        while let ExprView::Pi(_, _, body, _) = t.expr_view(e) {
            e = body;
        }
        matches!(
            self.head_args(e).0.as_deref(),
            Some("Bool" | "Decidable" | "DecidableEq" | "DecidableRel" | "DecidablePred")
        )
    }

    /// `declare_config_elab`'s derived `EvalExpr` instances (`ensureEvalExpr`, spec 002 FR17):
    /// (configuration type, instance, its `evalExpr`), for every instance constant named
    /// `…instEvalExpr…` of type `Lean.Elab.ConfigEval.EvalExpr S` with an `evalExpr` definition.
    pub fn eval_expr_instances(&self) -> Vec<(String, String, String)> {
        self.config_eval_instances("EvalExpr", "evalExpr")
    }

    /// Whether `name` is an enumeration (an inductive type of nullary constructors only, a
    /// scalar to compiled code).
    pub fn is_enumeration(&self, name: &str) -> bool {
        self.inductive(name).is_some_and(|ind| {
            ind.num_params == 0
                && ind.num_indices == 0
                && ind.ctors.len() > 1
                && ind
                    .ctors
                    .iter()
                    .all(|c| self.ctor_fields(&ind, c).is_empty())
        })
    }

    /// The derived `EvalTerm` instances (`ensureEvalTerm`, `ensure_eval_term_expr_instances`):
    /// (configuration type, instance, its `evalTerm`).
    pub fn eval_term_instances(&self) -> Vec<(String, String, String)> {
        self.config_eval_instances("EvalTerm", "evalTerm")
    }

    fn config_eval_instances(&self, class: &str, method: &str) -> Vec<(String, String, String)> {
        let t = self.db.terms();
        let mut out = Vec::new();
        let prefix = format!("inst{class}");
        let class = format!("Lean.Elab.ConfigEval.{class}");
        for c in self.db.consts() {
            let name = self.name(slean_term::NameId(c.name));
            if !name
                .rsplit('.')
                .next()
                .is_some_and(|l| l.starts_with(prefix.as_str()))
            {
                continue;
            }
            let ExprView::App(f, a) = t.expr_view(ExprId(c.ty)) else {
                continue;
            };
            let (ExprView::Const(fc, _), ExprView::Const(s, _)) = (t.expr_view(f), t.expr_view(a))
            else {
                continue;
            };
            if self.name(fc) != class {
                continue;
            }
            let eval = format!("{name}.{method}");
            if self.record(&eval).is_some() {
                out.push((self.name(s), name, eval));
            }
        }
        out.sort();
        out
    }

    /// The types `#[derive(LeanConfig)]` describes (spec 002 FR20, DEC-12): every `S` some
    /// constant has an `EvalConfigItem S`, `EvalExpr S` or `EvalTerm S` type for (the
    /// `def_eval_config_item` definitions and the derived instances) and, transitively, the
    /// inductive types their constructors' fields mention, except the types `Instances.lean`
    /// gives hand-written evaluators (lean-types implements `LeanConfigTy` for those).
    pub fn config_types(&self) -> FxHashSet<String> {
        const BASE: &[&str] = &[
            "Bool",
            "Nat",
            "Int",
            "String",
            "Lean.Name",
            "Option",
            "List",
            "Array",
            "Prod",
            "Lean.DataValue",
        ];
        const CLASSES: &[&str] = &[
            "Lean.Elab.ConfigEval.EvalConfigItem",
            "Lean.Elab.ConfigEval.EvalExpr",
            "Lean.Elab.ConfigEval.EvalTerm",
        ];
        let t = self.db.terms();
        let mut stack: Vec<String> = Vec::new();
        for c in self.db.consts() {
            // The result type, past any parameters (`elabSimpConfigAux.evalConfigItem` takes the
            // elaborator's own arguments first).
            let mut e = ExprId(c.ty);
            while let ExprView::Pi(_, _, body, _) = t.expr_view(e) {
                e = body;
            }
            if let ExprView::App(f, a) = t.expr_view(e) {
                if let (ExprView::Const(fc, _), ExprView::Const(s, _)) =
                    (t.expr_view(f), t.expr_view(a))
                {
                    if CLASSES.contains(&self.name(fc).as_str()) {
                        stack.push(self.name(s));
                    }
                }
            }
        }
        let mut out = FxHashSet::default();
        while let Some(s) = stack.pop() {
            if BASE.contains(&s.as_str()) || out.contains(&s) {
                continue;
            }
            let Some(ind) = self.inductive(&s) else {
                continue;
            };
            out.insert(s);
            for ctor in &ind.ctors {
                for (_, dom) in self.ctor_field_types(ctor, ind.num_params) {
                    let mut todo = vec![dom];
                    while let Some(e) = todo.pop() {
                        match t.expr_view(e) {
                            ExprView::App(f, a) => {
                                todo.push(f);
                                todo.push(a);
                            }
                            ExprView::Const(c, _) => {
                                let n = self.name(c);
                                if self.inductive(&n).is_some() {
                                    stack.push(n);
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
        }
        out
    }

    /// Whether Lean's `EvalTerm`/`EvalExpr` deriving handlers reject `ind` (`getIndType` and
    /// `extraDeps` in `DeriveEvalExpr.lean`/`DeriveEvalTerm.lean`): universe parameters,
    /// parameters or indices, nested or reflexive recursion, or a constructor it uses (public,
    /// hygiene-free, of the type itself) with an implicit or dependent field.
    pub fn config_unsupported(&self, ind: &Inductive) -> bool {
        use slean_olean::decode::ConstantInfo;
        let Some(i) = self.record(&ind.name) else {
            return true;
        };
        let Ok(ConstantInfo::Induct {
            cv,
            num_params,
            num_indices,
            num_nested,
            is_reflexive,
            ..
        }) = self.db.constant(i)
        else {
            return true;
        };
        if !cv.level_params.is_empty() || num_params != 0 || num_indices != 0 {
            return true;
        }
        if num_nested > 0 || is_reflexive {
            return true;
        }
        let t = self.db.terms();
        for ctor in &ind.ctors {
            let Some(short) = ctor.strip_prefix(&format!("{}.", ind.name)) else {
                continue;
            };
            if short.contains('.') || hygienic(short) || ctor.starts_with("_private.") {
                continue;
            }
            let Some(rec) = self.record(ctor) else {
                return true;
            };
            let mut e = ExprId(self.db.consts()[rec as usize].ty);
            while let ExprView::Pi(_, dom, body, bi) = t.expr_view(e) {
                if bi != slean_term::BinderInfo::Default || t.expr(dom).loose_bvar_range() > 0 {
                    return true;
                }
                e = body;
            }
        }
        false
    }
}

impl TypeDb {
    /// The `LeanConfig` attributes of a trivial structure (represented by its only relevant
    /// field) whose field is a configuration structure, such as `Simp.ConfigCtx` over
    /// `Simp.Config`: the same object at runtime, so its descriptor is its field's under its own
    /// name (spec 002 FR20).
    fn trivial_config_attrs(&self, ind: &Inductive, rust: &str) -> Option<(String, Vec<String>)> {
        let tr = self.trivial.get(&ind.name)?;
        let (fname, head) = self
            .ctor_field_heads(ind, &tr.ctor)
            .into_iter()
            .nth(tr.field_idx as usize)?;
        let p = self.inductive(&head?)?;
        // The structure the chain of trivial wrappers ends at (`Grind.CutsatConfig` wraps
        // `NoopConfig`, which wraps `Config`): its fields are the ones defaults override. A
        // trivial parent must be a configuration type itself (its own `LeanConfig` descriptor).
        let mut base = p.clone();
        for _ in 0..8 {
            let Some(btr) = self.trivial.get(&base.name) else {
                break;
            };
            self.trivial_config_attrs(&base, "_")?;
            let (_, bhead) = self
                .ctor_field_heads(&base, &btr.ctor)
                .into_iter()
                .nth(btr.field_idx as usize)?;
            base = self.inductive(&bhead?)?;
        }
        if !matches!(self.derive_shape(&base)?, Shape::Structure(_)) {
            return None;
        }
        let ppath = format!("crate::{}", self.view_path(&p.name)?);
        let getter = crate::views::field_ident(&fname, 0);
        let mut s = format!(
            "#[derive(lean_derive::LeanConfig)]\n#[lean(name = \"{}\", rust = {rust}, trivial)]\n#[lean(arg = {getter}, ty = {ppath})]\n#[lean(struct_ctor = \"{}\")]\n",
            ind.name, tr.ctor
        );
        // Its default: the field's, with the fields this structure overrides.
        let pcv = self.ctor_view(&base, &base.ctors[0], &[]);
        if self.config_default_items(&base, &pcv, 0).is_some() {
            s.push_str(&format!(
                "#[lean(dflt_arg = <{ppath} as crate::derive_config::LeanDefault>::lean_default())]\n"
            ));
            for f in self.flattened(&base, &pcv, &[], 0).unwrap_or_default() {
                if let Some(v) = self.field_default(&ind.name, &f.name) {
                    s.push_str(&format!(
                        "#[lean(dflt_set = \"{}\", value = {v})]\n",
                        f.name
                    ));
                }
            }
        }
        Some((s, Vec::new()))
    }
}

impl TypeDb {
    /// The Rust expression of a structure field's declared default (`S.f._default := id T v`), or
    /// `None` when lean-abi-gen cannot state it: a Boolean, a `Nat` numeral or literal, a string
    /// literal, `none`, an enumeration's constructor, or a constant whose definition is one of
    /// these.
    fn config_default(&self, e: ExprId, depth: u32) -> Option<String> {
        if depth > 4 {
            return None;
        }
        let t = self.db.terms();
        let (mut head, mut args) = (e, Vec::new());
        while let ExprView::App(f, a) = t.expr_view(head) {
            args.push(a);
            head = f;
        }
        args.reverse();
        match t.expr_view(head) {
            ExprView::Const(c, _) => {
                let n = self.name(c);
                match (n.as_str(), args.len()) {
                    ("id", 2) => self.config_default(args[1], depth),
                    ("Bool.true", 0) => Some("true".into()),
                    ("Bool.false", 0) => Some("false".into()),
                    ("OfNat.ofNat", 3) => match (t.expr_view(args[0]), t.expr_view(args[1])) {
                        (ExprView::Const(nat, _), ExprView::NatSmall(v))
                            if self.name(nat) == "Nat" =>
                        {
                            Some(format!("lean_obj::Nat::from_u64({v})"))
                        }
                        _ => None,
                    },
                    ("Option.none", 1) => Some("crate::Option::none()".into()),
                    (_, 0) => {
                        if let Some(v) = self.enum_ctor_rust(&n) {
                            return Some(v);
                        }
                        let i = self.record(&n)?;
                        match self.db.constant(i).ok()? {
                            slean_olean::decode::ConstantInfo::Defn { value, .. } => {
                                self.config_default(value, depth + 1)
                            }
                            _ => None,
                        }
                    }
                    _ => None,
                }
            }
            ExprView::NatSmall(v) if args.is_empty() => {
                Some(format!("lean_obj::Nat::from_u64({v})"))
            }
            ExprView::Str(s) if args.is_empty() => {
                Some(format!("lean_obj::LString::new({:?})", t.str(s)))
            }
            _ => None,
        }
    }

    /// The Rust path of an enumeration's constructor `n` (the variant names `safe_enum` gives).
    fn enum_ctor_rust(&self, n: &str) -> Option<String> {
        let (ind_name, _) = n.rsplit_once('.')?;
        let ind = self.inductive(ind_name)?;
        self.impure
            .get(&ind.name)
            .copied()
            .and_then(|i| i.scalar())?;
        let path = self.view_path(&ind.name)?;
        let mut seen = FxHashSet::default();
        for (i, c) in ind.ctors.iter().enumerate() {
            let mut v = crate::views::upper_camel(c.rsplit('.').next().unwrap_or(c));
            if !seen.insert(v.clone()) {
                v = format!("{v}{i}");
            }
            if c == n {
                return Some(format!("crate::{path}::{v}"));
            }
        }
        None
    }

    /// The default of field `f` of structure `s` as `s` declares it (`s.f._default`, the most
    /// specific declaration: a structure overriding an inherited field's default declares its
    /// own).
    fn field_default(&self, s: &str, f: &str) -> Option<String> {
        let i = self.record(&format!("{s}.{f}._default"))?;
        match self.db.constant(i).ok()? {
            slean_olean::decode::ConstantInfo::Defn { value, .. } => self.config_default(value, 0),
            _ => None,
        }
    }

    /// The `dflt_arg`/`dflt_set` items of a LeanConfig structure (`LeanDefault`): each constructor
    /// field's default (a parent's `lean_default()`), and the inherited fields whose default the
    /// structure overrides; `None` when some field has no default lean-abi-gen can state.
    fn config_default_items(&self, ind: &Inductive, cv: &CtorView, depth: u32) -> Option<String> {
        if depth > 8 {
            return None;
        }
        let mut s = String::new();
        for (i, f) in cv.fields.iter().enumerate() {
            let arg = if let Some(p) = self.parent_of(ind, &cv.lean_name, i) {
                let pcv = self.ctor_view(&p, &p.ctors[0], &[]);
                self.config_default_items(&p, &pcv, depth + 1)?;
                format!(
                    "<crate::{} as crate::derive_config::LeanDefault>::lean_default()",
                    self.view_path(&p.name)?
                )
            } else {
                self.field_default(&ind.name, &f.lean_name)?
            };
            s.push_str(&format!("#[lean(dflt_arg = {arg})]\n"));
        }
        for f in self.flattened(ind, cv, &[], 0)? {
            if f.owner != ind.name {
                if let Some(v) = self.field_default(&ind.name, &f.name) {
                    s.push_str(&format!(
                        "#[lean(dflt_set = \"{}\", value = {v})]\n",
                        f.name
                    ));
                }
            }
        }
        Some(s)
    }
}

/// The structures `module` declares: its `structureExt` entries (a private name) in its .olean
/// (`StructureInfo.structName`), what Lean's `isStructure` reads.
fn module_structures(
    search: &[PathBuf],
    module: &str,
) -> Vec<(String, Vec<(String, Option<String>)>)> {
    let name = slean_ir::name::Name::from_dotted(module);
    let Some(olean) = crate::calls::resolve_olean(search, &name) else {
        if std::env::var_os("SLEAN_DERIVE_DEBUG").is_some() {
            eprintln!("derive: no .olean for {module} in {search:?}");
        }
        return Vec::new();
    };
    let read = || -> slean_olean::Result<Vec<(String, Vec<(String, Option<String>)>)>> {
        let img = slean_olean::image::Image::open_chain(&[&olean])?;
        let md = slean_olean::module::ModuleData::read(&img, img.root())?;
        let mut out = Vec::new();
        if std::env::var_os("SLEAN_DERIVE_DEBUG_EXT").is_some() {
            for &(n, _) in &md.entries {
                eprintln!("derive: ext {}", img.name_string(n)?);
            }
        }
        if let Some(arr) = md.entries_of(&img, "_private.Lean.Structure.0.Lean.structureExt")? {
            for p in img.array(arr)? {
                // `StructureInfo`: `structName`, `fieldNames`, `fieldInfo`, `parentInfo`.
                let info = img.obj(p)?;
                let mut fields = Vec::new();
                for f in img.array(info.field(2)?)? {
                    // `StructureFieldInfo`: `fieldName`, `projFn`, `subobject? : Option Name`, …
                    let f = img.obj(f)?;
                    let sub = f.field(2)?;
                    let sub = if sub.is_scalar() {
                        None
                    } else {
                        Some(img.name_string(img.obj(sub)?.field(0)?)?)
                    };
                    fields.push((img.name_string(f.field(0)?)?, sub));
                }
                out.push((img.name_string(info.field(0)?)?, fields));
            }
        }
        Ok(out)
    };
    match read() {
        Ok(v) => v,
        Err(e) => {
            if std::env::var_os("SLEAN_DERIVE_DEBUG").is_some() {
                eprintln!("derive: structureExt of {module}: {e}");
            }
            Vec::new()
        }
    }
}

/// A module's IR declarations: each one's name -> whether it borrows each parameter, and its
/// closure symbol (the `___boxed` form when EmitC gives it one: a parameter borrowed or unboxed,
/// or an unboxed result).
fn ir_decls(search: &[PathBuf], module: &str) -> Option<FxHashMap<String, (Vec<bool>, String)>> {
    let ir = crate::calls::module_ir(search, module).ok()?;
    Some(
        ir.decls
            .iter()
            .map(|d| {
                let ps = d.params();
                let boxed = !ps.is_empty()
                    && (d.result_type().is_scalar()
                        || ps.iter().any(|p| p.borrow || p.ty.is_scalar()));
                let sym = d.name().mangle("l_");
                (
                    d.name().to_string(),
                    (
                        ps.iter().map(|p| p.borrow).collect::<Vec<bool>>(),
                        if boxed { format!("{sym}___boxed") } else { sym },
                    ),
                )
            })
            .collect(),
    )
}

/// Whether `RpcEncodable` is the one class of `classes` that reads the fields (its `cast`s, for
/// `SubExpr.Pos` and a widget's `props`, are not the other classes').
fn rpc_only(classes: &[&str]) -> bool {
    classes.contains(&"RpcEncodable")
        && classes
            .iter()
            .all(|c| matches!(*c, "RpcEncodable" | "Inhabited"))
}

/// spec 002 FR17: a field with no storage (a proof, a type): not in the view, not a constructor
/// argument; Lean's derive handlers skip it (`Repr` shows it as `_`).
fn stored_not(f: &crate::views::FieldView) -> bool {
    matches!(f.place, Field::Erased | Field::Void)
}

/// Whether `module` is one of Init's or Std's, whose derived instances slean-init exports on its
/// own derive runtime (spec 002 FR29): the one whose `ReprRt::inst` answers the instance objects
/// a derived `Repr` takes for fields (`TypeDb::repr_type_insts`).
fn init_or_std(module: &str) -> bool {
    ["Init", "Std"]
        .iter()
        .any(|r| module == *r || module.strip_prefix(r).is_some_and(|m| m.starts_with('.')))
}

/// Splits a type's fields' `field_repr`s (by position: name and repr) into `derivable`'s instance
/// objects (`via`) and own derived instances (`native`).
fn split_reprs(
    via: &mut FxHashMap<String, Vec<Option<(String, String)>>>,
    native: &mut FxHashMap<String, Vec<Option<String>>>,
    path: &str,
    reprs: Vec<Option<(String, Result<Option<String>, String>)>>,
) {
    let (v, n) = reprs
        .into_iter()
        .map(|r| match r {
            Some((name, Ok(Some(inst)))) => (Some((name, inst)), None),
            Some((_, Err(t))) => (None, Some(t)),
            _ => (None, None),
        })
        .unzip();
    via.insert(path.to_string(), v);
    native.insert(path.to_string(), n);
}
