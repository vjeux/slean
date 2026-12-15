//! spec 002 FR19: the registry of what builtin attributes register. A ported function carrying
//! `#[builtin_term_elab(..)]`, `#[builtin_tactic(..)]` and the like (lean-obj-macros) adds one entry
//! per registration (the attribute's own, its doc string, its declaration ranges) to the
//! `slean_builtins` link section; a module's `init!` steps run the entry in place of the
//! original's matching `_regBuiltin…` init entry, so the registrations keep Lean's order.
//!
//! Entries are data only: the linker keeps every one in every binary that links its crate, and an
//! entry referring to code would pull that code (and the Lean symbols it calls) into binaries
//! that never initialize a module. The code performing a registration (slean-core's
//! `rt::builtin::run`) is reached from the `init!` steps alone.

use crate::Obj;
use std::sync::OnceLock;

/// What an entry registers: the kind of the `_regBuiltin…` init entry it replaces.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum BuiltinKind {
    /// The attribute's own registration (`addBuiltin`, `addBuiltinParser`, …).
    Declare = 0,
    /// `addBuiltinDocString`.
    DocString = 1,
    /// `addBuiltinDeclarationRanges`.
    DeclRange = 2,
    /// `registerBuiltinSimproc` / `registerBuiltinDSimproc` (a hygienic `declare_N` entry,
    /// spec 016 FR44).
    SimprocDecl = 3,
    /// `addSimprocBuiltinAttr` (`@[builtin_simproc]`'s `simp` set).
    SimprocAttr = 4,
    /// `addSEvalprocBuiltinAttr` (the `seval` set).
    SEvalprocAttr = 5,
    /// `registerBuiltinCbvSimproc` (`@[builtin_cbv_simproc]`'s declaration).
    CbvSimprocDecl = 6,
    /// `addCbvSimprocBuiltinAttr`.
    CbvSimprocAttr = 7,
    /// `registerBuiltinUpwardPropagator` (`@[builtin_grind_propagator ↑]`).
    GrindUpPropagator = 8,
    /// `registerBuiltinDownwardPropagator` (`@[builtin_grind_propagator ↓]`).
    GrindDownPropagator = 9,
}

/// The `KeyedDeclsAttribute` table a keyed builtin attribute adds to.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum BuiltinTable {
    /// `Lean.Elab.Term.termElabAttribute` (`@[builtin_term_elab]`).
    TermElab,
    /// `Lean.Elab.Tactic.tacticElabAttribute` (`@[builtin_tactic]`).
    Tactic,
    /// `Lean.Elab.Command.commandElabAttribute` (`@[builtin_command_elab]`).
    CommandElab,
    /// `Lean.Elab.Tactic.Grind.grindTacElabAttribute` (`@[builtin_grind_tactic]`).
    GrindTactic,
    /// `Lean.Elab.macroAttribute` (`@[builtin_macro]`).
    Macro,
    /// `Lean.Elab.Tactic.Grind.symSimprocElabAttribute` (`@[builtin_sym_simproc]`).
    SymSimproc,
    /// `Lean.Elab.Tactic.Grind.symDSimprocElabAttribute` (`@[builtin_sym_dsimproc]`).
    SymDSimproc,
    /// `Lean.Elab.Tactic.Grind.symDischargerElabAttribute` (`@[builtin_sym_discharger]`).
    SymDischarger,
    /// `Lean.PrettyPrinter.formatterAttribute` (a parser's `X.formatter`).
    Formatter,
    /// `Lean.PrettyPrinter.parenthesizerAttribute` (a parser's `X.parenthesizer`).
    Parenthesizer,
    /// `Lean.PrettyPrinter.categoryParenthesizerAttribute` (a syntax category's parenthesizer).
    CategoryParenthesizer,
    /// `Lean.PrettyPrinter.Delaborator.delabAttribute` (`@[builtin_delab]`).
    Delab,
    /// `Lean.Elab.Term.Quotation.precheckAttribute` (`@[builtin_quot_precheck]`).
    QuotPrecheck,
    /// `Lean.Elab.Do.doElemElabAttribute` (`@[builtin_doElem_elab]`).
    DoElem,
    /// `Lean.Elab.Do.controlInfoElemAttribute` (`@[builtin_doElem_control_info]`).
    ControlInfoElem,
    /// `Lean.Elab.Tactic.Try.tryTacticElabAttribute` (`@[builtin_try_tactic]`).
    TryTactic,
    /// `Lean.Elab.Command.inductiveElabAttr` (`@[builtin_inductive_elab]`): its values are
    /// descriptors (the declaration's constant), not closures.
    InductiveElab,
}

/// A position of a declaration range: line, column and UTF-16 column.
pub type BuiltinPos = (u64, u64, u64);

/// What an entry registers, as data.
#[derive(Clone, Debug)]
pub enum BuiltinData {
    /// `addBuiltin table key decl v`, `v` the closure of the declaration: its boxed entry `boxed`
    /// (a C symbol) of `arity` arguments; with `arity` 0, the declaration's constant: the value of
    /// its global `boxed` (a descriptor table's, `InductiveElab`).
    Keyed {
        table: BuiltinTable,
        key: &'static str,
        boxed: &'static str,
        arity: u32,
    },
    /// `addBuiltinDocString decl doc`.
    DocString { doc: &'static str },
    /// `addBuiltinDeclarationRanges decl { range, selectionRange }` (start and end of each).
    DeclRange {
        range: (BuiltinPos, BuiltinPos),
        selection: (BuiltinPos, BuiltinPos),
    },
    /// `registerBuiltinSimproc decl keys proc` (`registerBuiltinDSimproc` when `dsimproc`): the
    /// simproc's discrimination-tree keys, one string per key (`c:<name>:<arity>`, `*`, `o`,
    /// `->`, `n:<nat>`, `s:<string>`, `p:<structure>:<index>:<arity>`), and the closure of the
    /// declaration (its boxed entry `boxed` of `arity` arguments).
    SimprocDecl {
        dsimproc: bool,
        keys: &'static [&'static str],
        boxed: &'static str,
        arity: u32,
    },
    /// `addSimprocBuiltinAttr decl post proc` (`addSEvalprocBuiltinAttr` when `seval`), `proc` the
    /// declaration's closure as `Sum.inl` (`Sum.inr` when `dsimproc`).
    SimprocAttr {
        seval: bool,
        post: bool,
        dsimproc: bool,
        boxed: &'static str,
        arity: u32,
    },
    /// `registerBuiltinCbvSimproc decl keys proc` (keys as [`BuiltinData::SimprocDecl`]'s).
    CbvSimprocDecl {
        keys: &'static [&'static str],
        boxed: &'static str,
        arity: u32,
    },
    /// `addCbvSimprocBuiltinAttr decl phase proc`, `phase` the `CbvSimprocPhase` (`pre` 0, `eval`
    /// 1, `post` 2).
    CbvSimprocAttr {
        phase: u8,
        boxed: &'static str,
        arity: u32,
    },
    /// `registerBuiltinUpwardPropagator key proc` (`registerBuiltinDownwardPropagator` when not
    /// `up`), `key` the function symbol the propagator handles (the attribute's `↑And`/`↓And`),
    /// not the propagator's own name.
    GrindPropagator {
        up: bool,
        key: &'static str,
        boxed: &'static str,
        arity: u32,
    },
    /// `addBuiltinLeadingParser category decl p prio` (`addBuiltinTrailingParser` when not
    /// `leading`), `p` the parser constant: the value of the declaration's global `global` (a C
    /// symbol, a `lean_object*` variable).
    Parser {
        category: &'static str,
        leading: bool,
        global: &'static str,
        prio: u32,
    },
    /// A registrar's call (`registrar`, the Lean function: `addBuiltinIncrementalElab decl`,
    /// `MissingDocs.addBuiltinHandler key v`, `Doc.addBuiltinRoleExpander role wrapper v`, …): its
    /// name arguments `names` and, unless `boxed` is empty, the declaration's value: the closure of
    /// its boxed entry `boxed` of `arity` arguments, or with `arity` 0 its constant (global `boxed`).
    /// Unless `wrap` is empty, the value is the closure of the wrapper's boxed entry `wrap` of
    /// `wrap_arity` arguments with that one fixed (`SimpleHandler.toHandler D`).
    Call {
        registrar: &'static str,
        names: &'static [&'static str],
        boxed: &'static str,
        arity: u32,
        wrap: &'static str,
        wrap_arity: u32,
    },
}

/// A registration of the declaration `decl` of `module` (both Lean names, printed), run when the
/// module initializes.
#[derive(Clone, Debug)]
pub struct BuiltinEntry {
    pub module: &'static str,
    pub decl: &'static str,
    /// Which of the declaration's registrations of this kind it is, from 0: a declaration Lean
    /// registers under several keys (an attribute applied with several keys) has one Declare step
    /// per key, in init order.
    pub ordinal: u32,
    pub data: BuiltinData,
}

/// Pointer wrapper placed in COFF `.slean$m` on Windows (spec 035 FR11): every slot in `.slean$a`
/// .. `.slean$z` is a single pointer (`size == align == 8`), so COFF inter-object section padding
/// (zero bytes, read as null pointers and skipped) can never misalign `BuiltinEntry` structs.
#[cfg(windows)]
#[repr(transparent)]
pub struct BuiltinEntryPtr(pub *const BuiltinEntry);

#[cfg(windows)]
// SAFETY: `BuiltinEntryPtr` points exclusively to immutable `'static BuiltinEntry` statics.
unsafe impl Sync for BuiltinEntryPtr {}

impl BuiltinEntry {
    /// The kind of `_regBuiltin…` init entry the entry replaces.
    pub fn kind(&self) -> BuiltinKind {
        match self.data {
            BuiltinData::Keyed { .. } => BuiltinKind::Declare,
            BuiltinData::DocString { .. } => BuiltinKind::DocString,
            BuiltinData::DeclRange { .. } => BuiltinKind::DeclRange,
            BuiltinData::SimprocDecl { .. } => BuiltinKind::SimprocDecl,
            BuiltinData::SimprocAttr { seval: false, .. } => BuiltinKind::SimprocAttr,
            BuiltinData::SimprocAttr { seval: true, .. } => BuiltinKind::SEvalprocAttr,
            BuiltinData::CbvSimprocDecl { .. } => BuiltinKind::CbvSimprocDecl,
            BuiltinData::CbvSimprocAttr { .. } => BuiltinKind::CbvSimprocAttr,
            BuiltinData::GrindPropagator { up: true, .. } => BuiltinKind::GrindUpPropagator,
            BuiltinData::GrindPropagator { up: false, .. } => BuiltinKind::GrindDownPropagator,
            BuiltinData::Parser { .. } => BuiltinKind::Declare,
            BuiltinData::Call { .. } => BuiltinKind::Declare,
        }
    }
}

/// `builtin_entry!(NAME = BuiltinEntry { .. })`: adds the entry to the registry (a static in the
/// `slean_builtins` link section, kept by the linker; Mach-O names it `__DATA,slean_builtins`;
/// PE/COFF groups pointers in `.slean$a`/`.slean$m`/`.slean$z`, spec 035 FR11).
#[macro_export]
macro_rules! builtin_entry {
    ($name:ident = $entry:expr) => {
        #[cfg(not(target_os = "windows"))]
        #[used]
        #[cfg_attr(target_os = "linux", unsafe(link_section = "slean_builtins"))]
        #[cfg_attr(target_os = "macos", unsafe(link_section = "__DATA,slean_builtins"))]
        static $name: $crate::builtin::BuiltinEntry = $entry;

        #[cfg(target_os = "windows")]
        const _: () = {
            static ENTRY: $crate::builtin::BuiltinEntry = $entry;
            #[used]
            #[unsafe(link_section = ".slean$m")]
            static $name: $crate::builtin::BuiltinEntryPtr =
                $crate::builtin::BuiltinEntryPtr(&ENTRY as *const $crate::builtin::BuiltinEntry);
        };
    };
}

// The section exists even in a binary with no other entry (the linker defines its bounds only
// then); lookups never match this one's empty module.
builtin_entry!(
    SENTINEL = BuiltinEntry {
        module: "",
        decl: "",
        ordinal: 0,
        data: BuiltinData::DocString { doc: "" },
    }
);

#[cfg(not(windows))]
unsafe extern "C" {
    // The bounds of the section the linker defines (markers, not values): ELF linkers'
    // `__start_`/`__stop_<section>`, ld64's `section$start$<segment>$<section>` (a name LLVM
    // must not mangle: the `\u{1}` prefix).
    #[cfg_attr(
        target_os = "macos",
        link_name = "\u{1}section$start$__DATA$slean_builtins"
    )]
    static __start_slean_builtins: u8;
    #[cfg_attr(
        target_os = "macos",
        link_name = "\u{1}section$end$__DATA$slean_builtins"
    )]
    static __stop_slean_builtins: u8;
}

#[cfg(windows)]
#[used]
#[unsafe(link_section = ".slean$a")]
static SLEAN_BUILTINS_START: [BuiltinEntryPtr; 0] = [];

#[cfg(windows)]
#[used]
#[unsafe(link_section = ".slean$z")]
static SLEAN_BUILTINS_STOP: [BuiltinEntryPtr; 0] = [];

/// Every entry of the binary.
pub fn entries() -> &'static [BuiltinEntry] {
    #[cfg(not(windows))]
    // SAFETY: the linker places the `builtin_entry!` statics, all of type `BuiltinEntry` (one size
    // and alignment, so no padding between them), contiguously in `slean_builtins` and defines
    // `__start_`/`__stop_slean_builtins` at its bounds; the sentinel makes the section nonempty.
    // The entries are immutable statics, alive for the whole process.
    unsafe {
        let start = (&raw const __start_slean_builtins).cast::<BuiltinEntry>();
        let stop = (&raw const __stop_slean_builtins).cast::<BuiltinEntry>();
        let n = (stop as usize - start as usize) / size_of::<BuiltinEntry>();
        std::slice::from_raw_parts(start, n)
    }
    #[cfg(windows)]
    {
        static ENTRIES: OnceLock<Vec<BuiltinEntry>> = OnceLock::new();
        ENTRIES.get_or_init(|| {
            // SAFETY: `.slean$a`..`.slean$z` holds pointer-aligned `BuiltinEntryPtr` slots (and
            // any zero-filled inter-object COFF alignment padding, which reads as null and is
            // skipped); every non-null slot points to an immutable `'static BuiltinEntry`.
            unsafe {
                let start = (&raw const SLEAN_BUILTINS_START).cast::<*const BuiltinEntry>();
                let stop = (&raw const SLEAN_BUILTINS_STOP).cast::<*const BuiltinEntry>();
                let n = (stop as usize - start as usize) / size_of::<*const BuiltinEntry>();
                let ptrs = std::slice::from_raw_parts(start, n);
                ptrs.iter()
                    .copied()
                    .filter(|p| !p.is_null())
                    .map(|p| (*p).clone())
                    .collect()
            }
        })
    }
}

/// The length of `decl` without its macro scope (`X._@.M._hygCtx._hyg.N` → `X`'s).
const fn erased_len(d: &[u8]) -> usize {
    let mut i = 0;
    while i + 4 <= d.len() {
        if d[i] == b'.' && d[i + 1] == b'_' && d[i + 2] == b'@' && d[i + 3] == b'.' {
            return i;
        }
        i += 1;
    }
    d.len()
}

/// `decl`'s bytes without its macro scope.
fn erased(d: &str) -> &[u8] {
    &d.as_bytes()[..erased_len(d.as_bytes())]
}

/// spec 002 FR19: the registry's index key of a step: FNV-1a over the module, the declaration
/// with any macro scope erased, the kind and the ordinal (little-endian). `const`, so the glue's
/// init steps carry theirs as constants (the startup check: a SipHash-keyed map cost ~6 M
/// instructions).
pub const fn key(module: &str, decl: &str, kind: BuiltinKind, ordinal: u32) -> u64 {
    use slean_hash::fnv1a;
    let h = fnv1a(slean_hash::FNV1A_OFFSET, module.as_bytes());
    // Separators no name byte equals (names are UTF-8).
    let h = fnv1a(h, &[0xff]);
    let d = decl.as_bytes();
    let h = fnv1a(h, d.split_at(erased_len(d)).0);
    let h = fnv1a(h, &[0xfe, kind as u8]);
    fnv1a(h, &ordinal.to_le_bytes())
}

/// The entry registering the `ordinal`-th `kind` step (from 0) of the declaration `decl` of
/// `module`, if a ported function carries it. An entry's declaration is found by its name with
/// any macro scope erased (`X._@.M._hygCtx._hyg.N` as `X`), the name the init steps give a
/// macro-declared declaration; the entry still registers its full name.
pub fn find(
    module: &str,
    decl: &str,
    kind: BuiltinKind,
    ordinal: u32,
) -> Option<&'static BuiltinEntry> {
    find_key(
        key(module, decl, kind, ordinal),
        module,
        decl,
        kind,
        ordinal,
    )
}

/// [`find`] with the step's [`key`] already computed (the glue's constant).
pub fn find_key(
    k: u64,
    module: &str,
    decl: &str,
    kind: BuiltinKind,
    ordinal: u32,
) -> Option<&'static BuiltinEntry> {
    // The entries' keys, sorted: built once, on the first lookup.
    static INDEX: OnceLock<Vec<(u64, u32)>> = OnceLock::new();
    let index = INDEX.get_or_init(|| {
        let mut v: Vec<(u64, u32)> = entries()
            .iter()
            .enumerate()
            .filter(|(_, e)| !e.module.is_empty())
            .map(|(i, e)| (key(e.module, e.decl, e.kind(), e.ordinal), i as u32))
            .collect();
        // Equal keys sort by entry index: a step registered twice finds its first entry, as before.
        v.sort_unstable();
        v
    });
    let hit = |k: u64, ordinal: u32| -> Option<&'static BuiltinEntry> {
        let from = index.partition_point(|&(x, _)| x < k);
        index[from..]
            .iter()
            .take_while(|&&(x, _)| x == k)
            .map(|&(_, i)| &entries()[i as usize])
            .find(|e| {
                // The 64-bit key covers the module and the erased declaration too: comparing
                // their strings at each of the start-up lookups cost ~1.25% of an empty file's
                // start-up cycles (runtime's profile, Dec 12). Debug builds still compare them.
                let same = e.kind() == kind && e.ordinal == ordinal;
                debug_assert!(
                    !same || (e.module == module && erased(e.decl) == erased(decl)),
                    "builtin registry: key {k:#x} of {module} {decl} names {} {}",
                    e.module,
                    e.decl
                );
                same
            })
    };
    if let Some(e) = hit(k, ordinal) {
        return Some(e);
    }
    // A declaration's later doc string or ranges step registers them again (Lean's
    // `builtin_doc` on a declaration whose other builtin attribute already registers them: one
    // `addBuiltinDocString`/`addBuiltinDeclarationRanges` each, of the same values): its
    // entry is the ordinal-0 one.
    let again = matches!(kind, BuiltinKind::DocString | BuiltinKind::DeclRange) && ordinal > 0;
    again.then(|| hit(key(module, decl, kind, 0), 0)).flatten()
}

/// spec 002 FR19: the closure of a function declaration, as `mkConst` of it compiles: its boxed
/// entry `boxed` (the running executable's function: the port's export or the original) of
/// `arity` arguments, none fixed. Aborts when the executable lacks it.
pub fn decl_closure(boxed: &str, arity: u32) -> crate::closure::Closure {
    decl_pap(boxed, arity, Vec::new())
}

/// spec 002 FR19: [`decl_closure`] with its first arguments `fixed` (fewer than `arity`), as a
/// wrapper applied to a declaration compiles (`SimpleHandler.toHandler D`: `pap(toHandler, [D])`).
pub fn decl_pap(boxed: &str, arity: u32, fixed: Vec<Obj>) -> crate::closure::Closure {
    use std::ffi::{CString, c_void};
    let name = CString::new(boxed).expect("a C symbol");
    let f = crate::dynsym::dlsym_addr(&name) as *const c_void;
    if f.is_null() {
        eprintln!("slean: {boxed} is not linked");
        std::process::abort();
    }
    // SAFETY: `dlsym_addr` searches the executable/loaded modules; a found boxed entry takes
    // `arity` boxed arguments, of which `fixed` (owned objects, fewer than `arity`, checked by
    // `Closure::pap`) are the first.
    unsafe { crate::closure::Closure::pap(f, arity, fixed) }
}

/// spec 002 FR19: the value of a constant, its global `global` (the C symbol of a `lean_object*`
/// variable its module's initializer set), shared: a parser registration's parser. Aborts when
/// the binary lacks it.
pub fn decl_global(global: &str) -> Obj {
    let addr = crate::dynsym::lookup(global.as_bytes()).unwrap_or_else(|| {
        crate::dynsym::dlsym_addr(&std::ffi::CString::new(global).expect("a C symbol"))
    });
    if addr == 0 {
        eprintln!("slean: {global} is not linked");
        std::process::abort();
    }
    // SAFETY: `addr` is a `lean_object*` variable of the executable, a constant's global, which
    // its module's initializer set before the module's registrations run (Lean's order); the
    // slot outlives the borrow, and the clone takes its own reference.
    unsafe {
        let slot = &*(addr as *const *mut crate::ffi::lean_object);
        crate::ffi::borrow::<Obj>(slot).clone()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    builtin_entry!(
        TEST_ENTRY = BuiltinEntry {
            module: "Slean.Test",
            decl: "Slean.Test.elab",
            ordinal: 0,
            data: BuiltinData::DocString { doc: "a doc" },
        }
    );

    /// spec 002 FR19: an entry added with `builtin_entry!` is found by module, declaration and
    /// kind, and no other kind of the same declaration matches.
    #[test]
    fn entries_are_found_by_module_declaration_and_kind() {
        assert!(entries().len() >= 2);
        let e = find("Slean.Test", "Slean.Test.elab", BuiltinKind::DocString, 0).expect("found");
        assert_eq!(e.decl, "Slean.Test.elab");
        assert!(matches!(e.data, BuiltinData::DocString { doc: "a doc" }));
        assert!(find("Slean.Test", "Slean.Test.elab", BuiltinKind::Declare, 0).is_none());
        // A macro-declared declaration is found by its name without the macro scope.
        assert!(
            find(
                "Slean.Test",
                "Slean.Test.elab._@.Slean.Test.1._hygCtx._hyg.3",
                BuiltinKind::DocString,
                0
            )
            .is_some()
        );
        // A later doc string step registers the declaration's doc string again: its entry.
        assert!(
            find("Slean.Test", "Slean.Test.elab", BuiltinKind::DocString, 1)
                .is_some_and(|again| std::ptr::eq(again, e))
        );
        // Another Declare ordinal is another step.
        assert!(find("Slean.Test", "Slean.Test.elab", BuiltinKind::Declare, 1).is_none());
        assert!(find("", "", BuiltinKind::DocString, 0).is_none());
    }
}
