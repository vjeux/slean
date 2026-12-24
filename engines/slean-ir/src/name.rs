//! Hierarchical Lean names as IR declarations use them: printing and C symbol mangling.
//!
//! Printing is a port of `src/Init/Data/ToString/Name.lean` and the character classes of
//! `src/Init/Meta/Defs.lean`; mangling is a port of `src/Lean/Compiler/NameMangling.lean`
//! (Lean v4.37.0).

use std::fmt::{self, Write};
use std::sync::Arc;

use crate::code::{FnId, FxMap};
use slean_base::chars::{is_id_first, is_id_first_ascii, is_id_rest, is_id_rest_ascii};
use slean_base::name;
use slean_base::names::{self, NameLit, Part};
use slean_base::number::Natural;
pub use slean_base::symbol::Phases as IrPhases;
use slean_base::symbol::{self, Symbol};
use slean_base::sync::{Mutex, OnceLock};

/// The modules that all of Lean's own library lies below.
pub const LEANS: [NameLit; 4] = [name!("Init"), name!("Std"), name!("Lean"), name!("Lake")];

/// One component of a hierarchical name.
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum Comp {
    Str(Arc<str>),
    Num(u64),
    /// A number from 2^64 on ([`Comp::of`]).
    Long(Arc<Natural>),
}

impl From<Part<'_>> for Comp {
    fn from(part: Part<'_>) -> Comp {
        match part {
            Part::Str(s) => Comp::Str(s.into()),
            Part::Num(n) => Comp::Num(n),
            Part::Big(digits) => {
                Comp::of(Natural::from_decimal(digits.as_bytes()).expect("its digits"))
            }
        }
    }
}

impl Comp {
    /// The component of the number `n`.
    pub fn of(n: Natural) -> Comp {
        match n.to_u64() {
            Some(n) => Comp::Num(n),
            None => Comp::Long(n.into()),
        }
    }
}

/// A hierarchical name, root component first. Cloning is cheap.
///
/// It can say whose function it is ([`Name::of`]): two are one name only when both are the same one's, or nobody's. A
/// name read from Lean's data says nothing of it, whatever its components are, and is what the environment that is
/// asked gives.
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct Name(Arc<[Comp]>, Option<Owner>);

/// Whose function a name is ([`Name::of`]). Stock Lean looks up the names in the bodies that it interprets, and runs the
/// native code of the others, whose calls were bound when it was linked. Nothing reserves a name that the compiler gives
/// to a helper (`f._closed_4`, `f._lam_0`): another module may declare it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum Owner {
    /// spec 015 FR74: Lean's own library's (`Init`, `Std`, `Lean`): what a name in its code means, whoever runs it.
    Library,
    /// spec 015 FR73: that of the module of this name which the environment that is asked imports, or is elaborating.
    Module(FnId),
    /// spec 015 FR77: that of a module of a precompiled library, as one build made it. Only what reads such a library
    /// makes one ([`Owner::of`]).
    Build(u32),
    /// spec 015 FR78: nobody's: the code of the module of this name can mean several modules' by it, and nothing says which.
    Unclear(FnId),
}

impl Owner {
    /// The owner of what the build `version` of the module `m` declares: one for each of a process.
    pub(crate) fn of(m: &Name, version: [u8; 32]) -> Owner {
        type Owners = Mutex<FxMap<(Name, [u8; 32]), u32>>;
        static OWNERS: OnceLock<Owners> = OnceLock::new();
        let mut owners = OWNERS.get_or_init(Default::default).lock().unwrap();
        let next = owners.len() as u32;
        Owner::Build(*owners.entry((m.clone(), version)).or_insert(next))
    }
}

impl From<NameLit> for Name {
    fn from(lit: NameLit) -> Name {
        Name::of_parts(lit.parts())
    }
}

impl Default for Name {
    fn default() -> Name {
        Name::anonymous()
    }
}

impl Name {
    pub fn anonymous() -> Name {
        Name(Arc::from(Vec::new()), None)
    }

    /// The bytes this name's own allocations hold: its components' array and their strings
    /// (counted whole, though a clone shares them).
    pub fn heap_bytes(&self) -> usize {
        // An `Arc`'s two counts before its value.
        const COUNTS: usize = 2 * std::mem::size_of::<usize>();
        COUNTS
            + self.0.len() * std::mem::size_of::<Comp>()
            + self
                .0
                .iter()
                .map(|c| match c {
                    Comp::Str(s) => COUNTS + s.len(),
                    Comp::Num(_) => 0,
                    Comp::Long(n) => COUNTS + size_of::<Natural>() + 8 * n.limbs().len(),
                })
                .sum::<usize>()
    }

    pub fn from_comps(comps: Vec<Comp>) -> Name {
        Name(Arc::from(comps), None)
    }

    /// The function of this name that is `owner`'s.
    pub fn of(&self, owner: Owner) -> Name {
        Name(self.0.clone(), Some(owner))
    }

    /// Whose function it is, where it says so ([`Name::of`]).
    pub fn owner(&self) -> Option<Owner> {
        self.1
    }

    /// spec 015 FR77: whether it's a function of a module of a precompiled library, as one build made it.
    pub fn is_a_builds(&self) -> bool {
        matches!(self.1, Some(Owner::Build(_)))
    }

    /// spec 015 FR2: whether Lean v4.37.0's interpreter works a call of the C function of this name out by itself, with its
    /// scalars as they are, where it boxes them for any other (`g_prims` in `src/library/ir_interpreter.cpp`).
    pub fn is_worked_out(&self) -> bool {
        const BOTH: [&str; 13] = [
            "add",
            "sub",
            "mul",
            "div",
            "mod",
            "land",
            "lor",
            "xor",
            "shiftLeft",
            "shiftRight",
            "decEq",
            "decLt",
            "decLe",
        ];
        let [Comp::Str(of), Comp::Str(f)] = &*self.0 else {
            return false;
        };
        match &**of {
            "USize" => BOTH.contains(&&**f) || matches!(&**f, "ofNat" | "toNat" | "toUInt64"),
            "UInt64" => BOTH.contains(&&**f) || &**f == "toUSize",
            "Array" => matches!(&**f, "uget" | "ugetBorrowed" | "uset" | "usize"),
            _ => false,
        }
    }

    /// The name alone, whosever function it is.
    pub fn plain(&self) -> Name {
        Name(self.0.clone(), None)
    }

    /// What code whose names are `names`' ([`crate::code::Code::names`]) means by this name in its body.
    pub fn used_by(&self, names: Option<Owner>) -> Name {
        Name(self.0.clone(), self.1.or(names))
    }

    /// The function that Lean's compiler makes a function of this name for, if it makes one of such a name
    /// ([`slean_base::compilers_names::made_for`]).
    pub fn made_for(&self) -> Option<Name> {
        let texts = self.0.iter().map(|c| match c {
            Comp::Str(s) => Some(&**s),
            Comp::Num(_) | Comp::Long(_) => None,
        });
        let texts: Vec<Option<&str>> = texts.collect();
        let of = slean_base::compilers_names::made_for(&texts)?;
        Some(self.beside(of.into_iter().map(|i| self.0[i].clone()).collect()))
    }

    /// A name with these components, of the module this one is of: of its boxed version, or of the
    /// function it is the boxed version of.
    fn beside(&self, comps: Vec<Comp>) -> Name {
        Name(Arc::from(comps), self.1)
    }

    /// The name that Lean reads `text` as, if any ([`names::read`]).
    pub fn read(text: &str) -> Option<Name> {
        Some(Name::of_parts(names::read(text)?.into_iter()))
    }

    /// [`Name::read`] of a text that has to be a name: one that a tool is given, or a test's. The names in slean's own
    /// code are `Name::from(name!(…))`.
    pub fn from_dotted(text: &str) -> Name {
        Name::read(text).unwrap_or_else(|| panic!("Lean reads no name in {text:?}"))
    }

    /// The name that [`Display`](fmt::Display) printed as `text` ([`names::printed`]).
    pub fn printed(text: &str) -> Name {
        Name::of_parts(names::printed(text))
    }

    /// The name of these parts.
    fn of_parts<'a>(parts: impl Iterator<Item = Part<'a>>) -> Name {
        Name::from_comps(parts.map(Comp::from).collect())
    }

    pub fn comps(&self) -> &[Comp] {
        &self.0
    }

    /// The address of the name's components, the same for every clone of it, and whose it is: an identity for
    /// caches that keep a clone alive (so the address is not reused).
    pub fn addr(&self) -> (usize, Option<Owner>) {
        (Arc::as_ptr(&self.0) as *const Comp as usize, self.1)
    }

    pub fn is_anonymous(&self) -> bool {
        self.0.is_empty()
    }

    /// `Name.isPrefixOf`.
    pub fn is_prefix_of(&self, other: &Name) -> bool {
        other.0.starts_with(&self.0)
    }

    /// `n ++ s`, appending a string component.
    pub fn str(&self, s: &str) -> Name {
        let mut v = self.0.to_vec();
        v.push(Comp::Str(s.into()));
        self.beside(v)
    }

    /// `n ++ i`, appending a numeric component.
    pub fn num(&self, i: u64) -> Name {
        let mut v = self.0.to_vec();
        v.push(Comp::Num(i));
        self.beside(v)
    }

    /// `n` and the component `c`.
    pub fn with(&self, c: Comp) -> Name {
        let mut v = self.0.to_vec();
        v.push(c);
        self.beside(v)
    }

    /// The name without its last component.
    pub fn prefix(&self) -> Name {
        match self.0.split_last() {
            Some((_, init)) => self.beside(init.to_vec()),
            None => Name::anonymous(),
        }
    }

    pub fn last(&self) -> Option<&Comp> {
        self.0.last()
    }

    /// The last component if it is a string.
    pub fn last_str(&self) -> Option<&str> {
        match self.0.last() {
            Some(Comp::Str(s)) => Some(s),
            _ => None,
        }
    }

    /// `Name.isInaccessibleUserName`.
    fn is_inaccessible_user_name(&self) -> bool {
        for c in self.0.iter().rev() {
            match c {
                Comp::Str(s) => return s.contains('✝') || &**s == "_inaccessible",
                Comp::Num(_) | Comp::Long(_) => continue,
            }
        }
        false
    }

    /// `Name.hasMacroScopes`.
    pub fn has_macro_scopes(&self) -> bool {
        for c in self.0.iter().rev() {
            match c {
                Comp::Str(s) => return &**s == "_hyg",
                Comp::Num(_) | Comp::Long(_) => continue,
            }
        }
        false
    }

    /// `Name.toStringWithToken.maybePseudoSyntax`.
    fn maybe_pseudo_syntax(&self) -> bool {
        if self.0.len() == 1 && matches!(&self.0[0], Comp::Str(s) if &**s == "_") {
            return true;
        }
        match self.0.first() {
            Some(Comp::Str(s)) => s.starts_with('#') || s.starts_with('?'),
            _ => false,
        }
    }

    /// The name as Lean's C++ code prints it (`operator<<` on a `name`): its components joined with
    /// `.`, none escaped (`_@` stays bare where `Name.toString` writes `«_@»`), `[anonymous]` for the
    /// anonymous name. The interpreter's messages, ported from `ir_interpreter.cpp`, print names so.
    pub fn display_cpp(&self) -> String {
        self.to_string_escaped(false)
    }

    /// `Name.toString (escape := escape)`.
    pub fn to_string_escaped(&self, escape: bool) -> String {
        if self.0.is_empty() {
            return "[anonymous]".to_string();
        }
        let escape = escape
            && !self.is_inaccessible_user_name()
            && !self.has_macro_scopes()
            && !self.maybe_pseudo_syntax();
        let mut r = String::new();
        for (i, c) in self.0.iter().enumerate() {
            if i > 0 {
                r.push('.');
            }
            match c {
                Comp::Str(s) => {
                    if escape {
                        match escape_part(s) {
                            Some(e) => r.push_str(&e),
                            None => r.push_str(s),
                        }
                    } else {
                        r.push_str(s)
                    }
                }
                Comp::Num(n) => {
                    let _ = write!(r, "{n}");
                }
                Comp::Long(n) => {
                    let _ = write!(r, "{n}");
                }
            }
        }
        r
    }

    /// `Name.hash`, the hash Lean caches in every name object: `mixHash` of the prefix's hash and
    /// the last component's (`String.hash`, or the number itself, 17 from 2^64 on), from 1723 for `anonymous`.
    pub fn lean_hash(&self) -> u64 {
        self.0.iter().fold(1723, |h, c| {
            slean_base::hash::mix_hash(
                h,
                match c {
                    Comp::Str(s) => slean_base::hash::string_hash(s.as_bytes()),
                    Comp::Num(n) => *n,
                    Comp::Long(_) => 17,
                },
            )
        })
    }

    /// `Name.demangle?` (Lean.Compiler.NameMangling): the name whose mangling (`Name.mangle n ""`)
    /// is `s`, if any.
    pub fn demangle(s: &str) -> Option<Name> {
        let comps = symbol::read_exactly(s, Vec::new(), |mut comps, part| {
            comps.push(part.into());
            comps
        });
        comps.map(Name::from_comps)
    }

    /// `Name.mangle pre`: the C symbol of this name with the given prefix (usually `l_`).
    pub fn mangle(&self, pre: &str) -> String {
        // Room for the usual symbol (a separator per component, few escapes): growing the string
        // a character at a time cost as much as mangling it.
        let len: usize = self
            .0
            .iter()
            .map(|c| match c {
                Comp::Str(s) => s.len() + 4,
                Comp::Num(_) => 8,
                Comp::Long(n) => 20 * n.limbs().len() + 2,
            })
            .sum();
        let mut r = String::with_capacity(pre.len() + len);
        r.push_str(pre);
        let mut symbol = Symbol::new(&mut r);
        for c in &*self.0 {
            match c {
                Comp::Str(s) => symbol.text(s),
                Comp::Num(n) => symbol.number(*n),
                Comp::Long(n) => symbol.digits(&n.to_string()),
            }
        }
        r
    }
}

impl fmt::Display for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_string_escaped(true))
    }
}

fn needs_no_escape(s: &str) -> bool {
    let b = s.as_bytes();
    if is_id_first_ascii(b[0]) && b[1..].iter().all(|&c| is_id_rest_ascii(c)) {
        return true;
    }
    let mut cs = s.chars();
    let first = cs.next().unwrap();
    is_id_first(first) && cs.all(is_id_rest)
}

/// `Name.escapePart s (force := false)`.
fn escape_part(s: &str) -> Option<String> {
    if !s.is_empty() && needs_no_escape(s) {
        Some(s.to_string())
    } else if s.contains('»') {
        None
    } else {
        Some(format!("«{s}»"))
    }
}

/// `mkModuleInitializationFunctionName`.
pub fn module_init_fn_name(module: &Name, pkg: Option<&str>, phases: IrPhases) -> String {
    module.mangle(&symbol::initializer_prefix(pkg, phases))
}

/// The module that the C function `symbol` initializes ([`module_init_fn_name`]), for whichever phase, if that's one of no
/// package, as Lean's are.
pub fn initialized_by(symbol: &str) -> Option<Name> {
    let module = Name::demangle(symbol.split_once("initialize_")?.1)?;
    let mut phases = [IrPhases::All, IrPhases::Runtime, IrPhases::Comptime].into_iter();
    let is = |phase| module_init_fn_name(&module, None, phase) == symbol;
    phases.any(is).then_some(module)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 015 FR19: the interpreter's messages name a declaration as Lean's C++ `operator<<`
    /// does, unescaped: a hygienic `_@` component stays bare where `Name.toString` writes `«_@»`
    /// (perf-corpus-lake: verso-slides' "cannot evaluate code because '…' uses 'sorry'").
    #[test]
    fn names_display_as_cpp_does() {
        let n = Name::from_comps(vec![
            Comp::Str("Verso".into()),
            Comp::Str("_tmp".into()),
            Comp::Str("_@".into()),
            Comp::Str("VersoManual".into()),
            Comp::Str("_hyg".into()),
            Comp::Num(2278),
            Comp::Str("spec".into()),
        ]);
        assert_eq!(n.display_cpp(), "Verso._tmp._@.VersoManual._hyg.2278.spec");
        assert!(n.to_string().contains("«_@»"), "{n}");
        assert_eq!(Name::from_comps(vec![]).display_cpp(), "[anonymous]");
    }

    /// spec 002 FR5: `init!` names a computed constant by its printed name; a private one has a
    /// numeric component, and an escaped component holds dots.
    #[test]
    fn printed_names_parse_back() {
        let private = Name::from_dotted("_private.Lean.Parser.Term.Basic")
            .num(0)
            .str("Lean")
            .str("Parser")
            .str("binderDefaultM");
        assert_eq!(Name::printed(&private.to_string()), private);
        let escaped = Name::from_dotted("a").str("0").str("b.c").num(3);
        assert_eq!(Name::printed(&escaped.to_string()), escaped);
    }

    fn n(s: &str) -> Name {
        Name::from_dotted(s)
    }

    #[test]
    fn print() {
        assert_eq!(n("Lean.IR.declMapExt").to_string(), "Lean.IR.declMapExt");
        assert_eq!(Name::anonymous().to_string(), "[anonymous]");
        assert_eq!(n("a").str("b c").to_string(), "a.«b c»");
        assert_eq!(n("Nat.add").num(3).to_string(), "Nat.add.3");
        assert_eq!(n("x").str("").to_string(), "x.«»");
        assert_eq!(n("α.β₁").to_string(), "α.β₁");
        assert_eq!(n("_x").str("a✝").to_string(), "_x.a✝");
    }

    #[test]
    fn mangle() {
        assert_eq!(n("Lean.IR.declMapExt").mangle("l_"), "l_Lean_IR_declMapExt");
        assert_eq!(n("List.map").mangle("l_"), "l_List_map");
        assert_eq!(n("foo_bar").mangle("l_"), "l_foo__bar");
        assert_eq!(n("a").str("_private").mangle("l_"), "l_a___private");
        assert_eq!(
            n("_private.Init.Data").num(0).str("x").mangle("l_"),
            "l___private_Init_Data_0__x"
        );
        assert_eq!(n("x").str("1").mangle("l_"), "l_x_001");
        assert_eq!(n("«1x»").mangle("l_"), "l_001x");
        assert_eq!(n("a.b'").mangle("l_"), "l_a_b_x27");
        assert_eq!(n("α").mangle("l_"), "l_00_u03b1");
        assert_eq!(
            module_init_fn_name(&n("Init.Data"), None, IrPhases::All),
            "initialize_Init_Data"
        );
        assert_eq!(
            module_init_fn_name(&n("Mathlib.Tactic"), Some("mathlib"), IrPhases::Comptime),
            "meta_initialize_mathlib_Mathlib_Tactic"
        );
    }

    /// spec 014 FR78: a number of 2^64 or more in a name's symbol, in what is printed, and back. The symbol and the hash are
    /// stock Lean's (`Name.mangle`, `Name.hash`: 17 for each such number).
    #[test]
    fn a_long_number_is_mangled_and_read_back() {
        let n = Name::printed("F.18446744073709551616.g");
        assert_eq!(n.comps().len(), 3);
        assert_eq!(n.mangle("l_"), "l_F_18446744073709551616__g");
        assert_eq!(Name::demangle("F_18446744073709551616__g"), Some(n.clone()));
        assert_eq!(n.to_string(), "F.18446744073709551616.g");
        let next = Name::printed("F.18446744073709551617.g");
        assert_ne!(n, next);
        assert_eq!(n.lean_hash(), next.lean_hash());
        let last = Name::printed("F.18446744073709551615");
        assert!(matches!(last.last(), Some(Comp::Num(u64::MAX))));
    }

    /// spec 015 FR34: `Name.hash` as Lean caches it in name objects (Lean v4.36.0: `` `Nat.hash ``
    /// is `mixHash 1723 "Nat".hash`, a number component hashes as itself), 1723 for `anonymous`.
    #[test]
    fn names_hash_as_lean_does() {
        assert_eq!(Name::anonymous().lean_hash(), 1723);
        let nat = slean_base::hash::mix_hash(1723, 7337748955408223552);
        assert_eq!(n("Nat").lean_hash(), nat);
        assert_eq!(
            n("Nat").num(3).lean_hash(),
            slean_base::hash::mix_hash(nat, 3)
        );
        assert_eq!(
            n("Nat").str("add").lean_hash(),
            slean_base::hash::mix_hash(nat, slean_base::hash::string_hash(b"add"))
        );
    }
}
