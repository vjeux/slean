//! Hierarchical Lean names as IR declarations use them: printing and C symbol mangling.
//!
//! Printing is a port of `src/Init/Data/ToString/Name.lean` and the character classes of
//! `src/Init/Meta/Defs.lean`; mangling is a port of `src/Lean/Compiler/NameMangling.lean`
//! (Lean v4.37.0).

use std::fmt;

use crate::code::{FnId, FxMap};
use slean_base::name;
use slean_base::names::{self, NameLit, Part};
pub use slean_base::symbol::Phases as IrPhases;
use slean_base::symbol::{self, Symbol};
use slean_base::sync::{Mutex, OnceLock};

/// The packages that Lean's own library is made of, each by its module of that name.
pub const LEANS: [NameLit; 4] = [name!("Init"), name!("Std"), name!("Lean"), name!("Lake")];

/// The modules that all of Lean's own library lies below: `Lake` alone doesn't import Lake's command line.
pub fn all_of_leans() -> impl Iterator<Item = Name> {
    LEANS.into_iter().chain([name!("Lake.All")]).map(Name::from)
}

/// The name of a function or of a module: a name ([`names::Name`]), which can say whose function it is ([`Name::of`]): two are
/// one name only when both are the same one's, or nobody's. A name read from Lean's data says nothing of it, whatever its parts
/// are, and is what the environment that is asked gives.
#[derive(Clone, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Name(names::Name, Option<Owner>);

impl std::ops::Deref for Name {
    type Target = names::Name;
    fn deref(&self) -> &names::Name {
        &self.0
    }
}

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

impl From<names::Name> for Name {
    fn from(name: names::Name) -> Name {
        Name(name, None)
    }
}

impl From<NameLit> for Name {
    fn from(lit: NameLit) -> Name {
        Name(lit.into(), None)
    }
}

impl<'a> FromIterator<Part<'a>> for Name {
    fn from_iter<I: IntoIterator<Item = Part<'a>>>(parts: I) -> Name {
        Name(parts.into_iter().collect(), None)
    }
}

impl Name {
    /// The same name for a table of the process's ([`names::Name::for_the_process`]).
    pub fn for_the_process(&self) -> Name {
        Name(self.0.for_the_process(), self.1)
    }

    pub fn anonymous() -> Name {
        Name::default()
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
        let mut parts = self.0.parts();
        let (Some(Part::Str(of)), Some(Part::Str(f)), None) =
            (parts.next(), parts.next(), parts.next())
        else {
            return false;
        };
        match of {
            "USize" => BOTH.contains(&f) || matches!(f, "ofNat" | "toNat" | "toUInt64"),
            "UInt64" => BOTH.contains(&f) || f == "toUSize",
            "Array" => matches!(f, "uget" | "ugetBorrowed" | "uset" | "usize"),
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
        let parts: Vec<Part<'_>> = self.parts().collect();
        let of = slean_base::compilers_names::made_for(&parts)?;
        Some(Name(of.into_iter().map(|i| parts[i]).collect(), self.1))
    }

    /// The name that Lean reads `text` as, if any ([`names::read`]).
    pub fn read(text: &str) -> Option<Name> {
        Some(names::read(text)?.into_iter().collect())
    }

    /// [`Name::read`] of a text that has to be a name: one that a tool is given, or a test's. The names in slean's own
    /// code are `Name::from(name!(…))`.
    pub fn from_dotted(text: &str) -> Name {
        Name::read(text).unwrap_or_else(|| panic!("Lean reads no name in {text:?}"))
    }

    /// The name that [`Display`](fmt::Display) printed as `text` ([`names::printed`]).
    pub fn printed(text: &str) -> Name {
        names::printed(text).collect()
    }

    /// The same function's name as an object that holds the hash `hash` ([`names::Name::holding`]).
    pub fn holding(self, hash: u64) -> Name {
        Name(self.0.holding(hash), self.1)
    }

    /// This name with one more part, of the same module: a function's boxed version, say.
    pub fn with(&self, part: Part<'_>) -> Name {
        Name(self.0.with(part), self.1)
    }

    pub fn str(&self, s: &str) -> Name {
        self.with(Part::Str(s))
    }

    pub fn num(&self, i: u64) -> Name {
        self.with(Part::Num(i))
    }

    /// The name without its last part, of the same module: the function that this one is the boxed version of.
    pub fn prefix(&self) -> Name {
        Name(self.0.prefix(), self.1)
    }

    /// The last part if it's a text.
    pub fn last_str(&self) -> Option<&str> {
        self.last().and_then(Part::as_str)
    }

    /// The name as the interpreter's messages have it, ported from `ir_interpreter.cpp` ([`names::text_in_cpp`]).
    pub fn display_cpp(&self) -> String {
        names::text_in_cpp(self.parts())
    }

    /// `Name.demangle?` (Lean.Compiler.NameMangling): the name whose mangling (`Name.mangle n ""`)
    /// is `s`, if any.
    pub fn demangle(s: &str) -> Option<Name> {
        symbol::read_exactly(s, Name::anonymous(), |name, part| name.with(part))
    }

    /// `Name.mangle pre`: the C symbol of this name with the given prefix (usually `l_`).
    pub fn mangle(&self, pre: &str) -> String {
        // Room for the usual symbol (a separator per part, few escapes): growing the string
        // a character at a time cost as much as mangling it.
        let len = |part: Part<'_>| match part {
            Part::Num(_) => 8,
            Part::Big(digits) => digits.len() + 4,
            string => string.as_bytes().map_or(0, <[u8]>::len) + 4,
        };
        let mut r = String::with_capacity(pre.len() + self.parts().map(len).sum::<usize>());
        r.push_str(pre);
        let mut symbol = Symbol::new(&mut r);
        self.parts().for_each(|part| symbol.part(part));
        r
    }
}

/// Lean's `Name.toString`; whose function it is isn't in it.
impl fmt::Display for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

impl fmt::Debug for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.0, f)?;
        self.1.map_or(Ok(()), |owner| write!(f, " of {owner:?}"))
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
        let n = Name::printed("Verso._tmp._@.VersoManual._hyg.2278.spec");
        assert_eq!(n.display_cpp(), "Verso._tmp._@.VersoManual._hyg.2278.spec");
        assert!(n.to_string().contains("«_@»"), "{n}");
        assert_eq!(Name::anonymous().display_cpp(), "[anonymous]");
        assert_eq!(n.str("").display_cpp(), format!("{}.«»", n.display_cpp()));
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
        assert_eq!(n.parts().count(), 3);
        assert_eq!(n.mangle("l_"), "l_F_18446744073709551616__g");
        assert_eq!(Name::demangle("F_18446744073709551616__g"), Some(n.clone()));
        assert_eq!(n.to_string(), "F.18446744073709551616.g");
        let next = Name::printed("F.18446744073709551617.g");
        assert_ne!(n, next);
        assert_eq!(n.lean_hash(), next.lean_hash());
        let last = Name::printed("F.18446744073709551615");
        assert_eq!(last.last(), Some(Part::Num(u64::MAX)));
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
