//! Lake's 64-bit content hashes (`lake/Lake/Build/Trace.lean`) and the Lean names and
//! `Hashable` instances they are computed from (`Init/Data/Hashable.lean`).
//!
//! Every function here reproduces Lean v4.36.0 bit for bit: slean writes the same `depHash`
//! as Lake, so a build by either tool is up to date for the other.

use slean_term::hash::{lean_mix_hash, lean_string_hash, murmur64a};
use std::cmp::Ordering;
use std::fmt;

/// A Lake content hash (`Lake.Hash`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default, PartialOrd, Ord)]
pub struct Hash(pub u64);

impl Hash {
    /// `Hash.nil`, the same value as `Name.anonymous.hash`.
    pub const NIL: Hash = Hash(1723);

    /// `Hash.mix`.
    #[inline]
    pub fn mix(self, other: Hash) -> Hash {
        Hash(lean_mix_hash(self.0, other.0))
    }

    /// `Hash.ofHashable` of a value whose Lean `hash` is `h`.
    #[inline]
    pub fn of_hashable(h: u64) -> Hash {
        Hash::NIL.mix(Hash(h))
    }

    /// `Hash.ofString`: the hash of a string, without line-ending normalization.
    pub fn of_string(s: &str) -> Hash {
        Hash::of_hashable(lean_string_hash(s))
    }

    /// `Hash.ofText`: the hash of a string after `\r\n` is normalized to `\n`.
    pub fn of_text(s: &str) -> Hash {
        if s.contains("\r\n") {
            Hash::of_string(&s.replace("\r\n", "\n"))
        } else {
            Hash::of_string(s)
        }
    }

    /// `Hash.ofByteArray`: the hash of a binary file's contents.
    pub fn of_bytes(bytes: &[u8]) -> Hash {
        Hash::of_hashable(murmur64a(bytes, 11))
    }

    /// The hash of a text file's contents (`computeTextFileHash`). Invalid UTF-8 is hashed
    /// as bytes, which is what Lean would see after its own (lossless) read.
    pub fn of_text_bytes(bytes: &[u8]) -> Hash {
        match std::str::from_utf8(bytes) {
            Ok(s) => Hash::of_text(s),
            Err(_) => Hash::of_bytes(bytes),
        }
    }

    /// The hash as 16 lowercase hex digits (`Hash.hex`).
    pub fn hex(self) -> String {
        format!("{:016x}", self.0)
    }

    /// Parses 16 hex digits (`Hash.ofHex?`).
    pub fn from_hex(s: &str) -> Option<Hash> {
        if s.len() != 16 {
            return None;
        }
        u64::from_str_radix(s, 16).ok().map(Hash)
    }
}

impl fmt::Display for Hash {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:016x}", self.0)
    }
}

/// `pureHash` of a `Bool` (`Hashable Bool`: `true` is 11, `false` is 13).
pub fn pure_hash_bool(b: bool) -> Hash {
    Hash::of_hashable(if b { 11 } else { 13 })
}

/// `pureHash` of an `Option String` (`Hashable (Option α)`).
pub fn pure_hash_option_string(s: Option<&str>) -> Hash {
    Hash::of_hashable(match s {
        None => 11,
        Some(s) => lean_mix_hash(lean_string_hash(s), 13),
    })
}

/// `pureHash` of an `Array String`: Lake's `ComputeHash (Array α)` folds `Hash.mix` over the
/// elements' hashes, starting from `Hash.nil`.
pub fn pure_hash_string_array(items: &[String]) -> Hash {
    items
        .iter()
        .fold(Hash::NIL, |h, s| h.mix(Hash::of_string(s)))
}

const MURMUR_M: u64 = 0xc6a4a7935bd1e995;

/// The inverse of `MURMUR_M` modulo 2^64 (Newton's iteration doubles the correct bits).
const fn murmur_m_inv() -> u64 {
    let mut x: u64 = MURMUR_M; // correct to 3 bits, as for any odd number
    let mut i = 0;
    while i < 6 {
        x = x.wrapping_mul(2u64.wrapping_sub(MURMUR_M.wrapping_mul(x)));
        i += 1;
    }
    x
}

const MURMUR_M_INV: u64 = murmur_m_inv();

/// The transformation `mixHash` applies to its second argument before folding it in.
fn mix_k(k: u64) -> u64 {
    let k = k.wrapping_mul(MURMUR_M);
    (k ^ (k >> 47)) ^ MURMUR_M
}

fn mix_k_inv(y: u64) -> u64 {
    let x = y ^ MURMUR_M;
    let x = x ^ (x >> 47); // a 47-bit xorshift is its own inverse
    x.wrapping_mul(MURMUR_M_INV)
}

/// Given `mix(h, k)` and `k`, returns `h`: `mixHash` is a bijection in each argument, which is
/// how slean recovers the trace of a target only Lake can evaluate from a hash Lake computed.
pub fn unmix_left(mixed: Hash, k: Hash) -> Hash {
    Hash(mixed.0.wrapping_mul(MURMUR_M_INV) ^ mix_k(k.0))
}

/// Given `mix(h, k)` and `h`, returns `k`.
pub fn unmix_right(mixed: Hash, h: Hash) -> Hash {
    Hash(mix_k_inv(mixed.0.wrapping_mul(MURMUR_M_INV) ^ h.0))
}

/// One component of a Lean `Name`.
#[derive(Clone, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub enum NamePart {
    Str(String),
    Num(u64),
}

/// A Lean `Name`, stored as its components from the root (`Foo.Bar` is `[Foo, Bar]`).
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default, PartialOrd, Ord)]
pub struct Name(pub Vec<NamePart>);

impl Name {
    pub fn anonymous() -> Name {
        Name(Vec::new())
    }

    pub fn is_anonymous(&self) -> bool {
        self.0.is_empty()
    }

    /// A name with string components separated by `.`, without escapes (for module and option
    /// names written in configuration files and file paths).
    pub fn from_dotted(s: &str) -> Name {
        if s.is_empty() {
            return Name::anonymous();
        }
        Name(s.split('.').map(|p| NamePart::Str(p.to_string())).collect())
    }

    pub fn str(mut self, s: &str) -> Name {
        self.0.push(NamePart::Str(s.to_string()));
        self
    }

    pub fn num(mut self, n: u64) -> Name {
        self.0.push(NamePart::Num(n));
        self
    }

    /// `Name.append`.
    pub fn append(&self, other: &Name) -> Name {
        let mut parts = self.0.clone();
        parts.extend(other.0.iter().cloned());
        Name(parts)
    }

    /// `Name.hash`.
    pub fn lean_hash(&self) -> u64 {
        self.0.iter().fold(1723u64, |h, p| match p {
            NamePart::Str(s) => lean_mix_hash(h, lean_string_hash(s)),
            NamePart::Num(n) => lean_mix_hash(h, *n),
        })
    }

    /// `pureHash` of the name.
    pub fn pure_hash(&self) -> Hash {
        Hash::of_hashable(self.lean_hash())
    }

    /// `Name.isPrefixOf`.
    pub fn is_prefix_of(&self, other: &Name) -> bool {
        self.0.len() <= other.0.len() && self.0[..] == other.0[..self.0.len()]
    }

    /// `Name.getPrefix`.
    pub fn prefix(&self) -> Name {
        let mut parts = self.0.clone();
        parts.pop();
        Name(parts)
    }

    /// `Name.quickCmp`, the order of `NameMap`: by hash, then component by component from the
    /// last one (`quickCmpAux`).
    pub fn quick_cmp(&self, other: &Name) -> Ordering {
        match self.lean_hash().cmp(&other.lean_hash()) {
            Ordering::Equal => quick_cmp_aux(&self.0, &other.0),
            ord => ord,
        }
    }

    /// The string components as a path (`Lean.modToFilePath` without the base directory).
    pub fn to_rel_path(&self, ext: &str) -> std::path::PathBuf {
        let mut path = std::path::PathBuf::new();
        for p in &self.0 {
            match p {
                NamePart::Str(s) => path.push(s),
                NamePart::Num(n) => path.push(n.to_string()),
            }
        }
        if !ext.is_empty() {
            let mut os = path.into_os_string();
            os.push(".");
            os.push(ext);
            path = os.into();
        }
        path
    }
}

fn quick_cmp_aux(a: &[NamePart], b: &[NamePart]) -> Ordering {
    match (a.split_last(), b.split_last()) {
        (None, None) => Ordering::Equal,
        (None, Some(_)) => Ordering::Less,
        (Some(_), None) => Ordering::Greater,
        (Some((x, xs)), Some((y, ys))) => match (x, y) {
            (NamePart::Num(v), NamePart::Num(w)) => match v.cmp(w) {
                Ordering::Equal => quick_cmp_aux(xs, ys),
                ord => ord,
            },
            (NamePart::Num(_), NamePart::Str(_)) => Ordering::Less,
            (NamePart::Str(_), NamePart::Num(_)) => Ordering::Greater,
            (NamePart::Str(s), NamePart::Str(t)) => match s.cmp(t) {
                Ordering::Equal => quick_cmp_aux(xs, ys),
                ord => ord,
            },
        },
    }
}

/// Lean's `isLetterLike` (`Init/Meta/Defs.lean`).
pub fn is_letter_like(c: char) -> bool {
    let c = c as u32;
    (0x3b1..=0x3c9).contains(&c) && c != 0x3bb
        || (0x391..=0x3A9).contains(&c) && c != 0x3A0 && c != 0x3A3
        || (0x3ca..=0x3fb).contains(&c)
        || (0x1f00..=0x1ffe).contains(&c)
        || (0x2100..=0x214f).contains(&c)
        || (0x1d49c..=0x1d59f).contains(&c)
        || (0x00c0..=0x00ff).contains(&c) && c != 0x00d7 && c != 0x00f7
        || (0x0100..=0x017f).contains(&c)
}

/// Lean's `isSubScriptAlnum`.
pub fn is_sub_script_alnum(c: char) -> bool {
    let c = c as u32;
    (0x2080..=0x2089).contains(&c)
        || (0x2090..=0x209c).contains(&c)
        || (0x1d62..=0x1d6a).contains(&c)
        || c == 0x2c7c
}

/// Lean's `isIdFirst`.
pub fn is_id_first(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_' || is_letter_like(c)
}

/// Lean's `isIdRest`.
pub fn is_id_rest(c: char) -> bool {
    c.is_ascii_alphanumeric()
        || c == '_'
        || c == '\''
        || c == '!'
        || c == '?'
        || is_letter_like(c)
        || is_sub_script_alnum(c)
}

pub const ID_BEGIN_ESCAPE: char = '«';
pub const ID_END_ESCAPE: char = '»';

fn escape_part(s: &str) -> Option<String> {
    let mut chars = s.chars();
    match chars.next() {
        Some(c) if is_id_first(c) && chars.all(is_id_rest) => Some(s.to_string()),
        _ if s.contains(ID_END_ESCAPE) => None,
        _ => Some(format!("{ID_BEGIN_ESCAPE}{s}{ID_END_ESCAPE}")),
    }
}

impl Name {
    /// `Name.hasMacroScopes`.
    pub fn has_macro_scopes(&self) -> bool {
        for p in self.0.iter().rev() {
            match p {
                NamePart::Str(s) => return s == "_hyg",
                NamePart::Num(_) => continue,
            }
        }
        false
    }

    /// `Name.isInaccessibleUserName`.
    pub fn is_inaccessible_user_name(&self) -> bool {
        for p in self.0.iter().rev() {
            match p {
                NamePart::Str(s) => return s.contains('✝') || s == "_inaccessible",
                NamePart::Num(_) => continue,
            }
        }
        false
    }

    fn maybe_pseudo_syntax(&self) -> bool {
        if self.0.len() == 1 && self.0[0] == NamePart::Str("_".to_string()) {
            return true;
        }
        match self.0.first() {
            Some(NamePart::Str(s)) => s.starts_with('#') || s.starts_with('?'),
            _ => false,
        }
    }
}

impl fmt::Display for Name {
    /// `Name.toString` (with escaping and no token table), which Lake uses for the option
    /// names it prints into hashed `-D` flags.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.0.is_empty() {
            return write!(f, "[anonymous]");
        }
        let escape = !self.is_inaccessible_user_name()
            && !self.has_macro_scopes()
            && !self.maybe_pseudo_syntax();
        for (i, p) in self.0.iter().enumerate() {
            if i > 0 {
                write!(f, ".")?;
            }
            match p {
                NamePart::Str(s) if escape => match escape_part(s) {
                    Some(e) => write!(f, "{e}")?,
                    None => write!(f, "{s}")?,
                },
                NamePart::Str(s) => write!(f, "{s}")?,
                NamePart::Num(n) => write!(f, "{n}")?,
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Expected values come from the `.trace` files Lake v4.36.0 writes (see tests/lake.rs).
    #[test]
    fn lake_pure_hashes() {
        assert_eq!(Hash::NIL.hex(), "00000000000006bb");
        assert_eq!(pure_hash_bool(true).hex(), "760fcc16989f4b9b");
        assert_eq!(pure_hash_bool(false).hex(), "feefd2a0d3a1847e");
        assert_eq!(
            Name::from_dotted("Foo.Basic").pure_hash().hex(),
            "d841fc0f51e8466d"
        );
        assert_eq!(
            Name::from_dotted("Foo").pure_hash().hex(),
            "28f2f3902f6e97a6"
        );
        assert_eq!(
            Name::from_dotted("Bar").pure_hash().hex(),
            "64e45efdfbe9d94d"
        );
        assert_eq!(
            pure_hash_option_string(Some("foo")).hex(),
            "1bb882cb5dcb1b84"
        );
        assert_eq!(
            pure_hash_option_string(Some("bar")).hex(),
            "f95373d22bc57495"
        );
        assert_eq!(pure_hash_string_array(&[]).hex(), "00000000000006bb");
        assert_eq!(
            Hash::of_string("-DautoImplicit=false").hex(),
            "4a85acb881fd49d0"
        );
        assert_eq!(
            Hash::of_string("611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9").hex(),
            "bd5dd4b1191d6a49"
        );
        assert_eq!(
            Hash::of_text(
                "module\n\npublic def hello := \"world\"\ntheorem t : 1 + 1 = 2 := rfl\n"
            )
            .hex(),
            "b67cc517d76aebb5"
        );
        // `importArts` mixes the import's `.olean` hash into a nil trace.
        assert_eq!(
            Hash::NIL
                .mix(Hash::from_hex("1e59ea4021d7d9bd").unwrap())
                .hex(),
            "0b103bac88b5c0f9"
        );
    }

    #[test]
    fn unmix_inverts_mix() {
        assert_eq!(MURMUR_M.wrapping_mul(MURMUR_M_INV), 1);
        for (h, k) in [
            (1723u64, 1723u64),
            (0, 0),
            (u64::MAX, 12345),
            (0x0123456789abcdef, 0xfedcba9876543210),
        ] {
            let m = Hash(h).mix(Hash(k));
            assert_eq!(unmix_left(m, Hash(k)), Hash(h));
            assert_eq!(unmix_right(m, Hash(h)), Hash(k));
        }
    }

    #[test]
    fn text_hash_normalizes_crlf() {
        assert_eq!(Hash::of_text("a\r\nb"), Hash::of_string("a\nb"));
        assert_ne!(Hash::of_text("a\rb"), Hash::of_string("ab"));
    }

    #[test]
    fn names() {
        let n = Name::from_dotted("Mathlib.Logic.Basic");
        assert!(Name::from_dotted("Mathlib").is_prefix_of(&n));
        assert!(!Name::from_dotted("Mathlib.L").is_prefix_of(&n));
        assert_eq!(n.prefix(), Name::from_dotted("Mathlib.Logic"));
        assert_eq!(n.to_string(), "Mathlib.Logic.Basic");
        assert_eq!(Name::from_dotted("a.b c").to_string(), "a.«b c»");
    }
}
