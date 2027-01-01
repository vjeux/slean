//! Which name a text is (spec 002 FR44). A text that comes from outside is read by [`read`], Lean's own rule; a name that
//! stands in slean's source is checked when slean is compiled ([`name!`](crate::name)); and [`printed`] reads what Lean
//! prints. All three give the name's parts, of which each form that a name has here is made. Nothing else makes a name
//! of a text, by cutting it at its points least of all: `«Nat.add»`, one part, is another name than `Nat.add`, and any file
//! can declare it.
//!
//! And which name slean keeps: a [`Name`], in every table of its own that has names. Its text ([`text`], Lean's `Name.toString`)
//! is for messages. It's never a key, and nothing compares it: `«Nat.add»` and `Nat.add` have one text without quotes.

use crate::chars::{is_id_first, is_id_first_ascii, is_id_rest, is_id_rest_ascii};
use crate::hash::{mix_hash, string_hash};
use crate::lean_text::Text;
use crate::number::{NatForm, Natural};
use crate::utf8;
use std::borrow::Cow;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::sync::Arc;

/// A part of a name. Two are equal exactly when they are one part to Lean. Their order is slean's own: texts by their bytes,
/// then numbers.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Part<'a> {
    Str(&'a str),
    Num(u64),
    /// Any other number. One from 2^64 on is its decimal digits, without a zero in front. One that Lean itself never makes so is another number than the one that
    /// its digits say ([`NatForm`]), and has a sign in front: a `-` is below zero, and a `+` any other. Behind that stands a `0` for each limb of zeros above the
    /// digits, and then these, none for a zero. [`Number::of_object`] writes it, and [`object_of`] reads it.
    Big(&'a str),
    /// A string that is no text.
    NoText(NoText<'a>),
}

/// A number that is a part of a name, by itself: what [`Part::Num`] and [`Part::Big`] borrow.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Number {
    Word(u64),
    Text(String),
}

impl Number {
    /// The one that Lean has as an object with this sign and these limbs, little-endian.
    pub fn of_object(below_zero: bool, limbs: &[u64]) -> Number {
        let sign = match (NatForm::of(below_zero, limbs), limbs) {
            (NatForm::Leans, [n]) => return Number::Word(*n),
            (NatForm::Leans, _) => "",
            (NatForm::BelowZero, _) => "-",
            (NatForm::Another, _) => "+",
        };
        let digits = limbs
            .iter()
            .rposition(|l| *l != 0)
            .map_or(0, |last| last + 1);
        let (digits, zeros) = limbs.split_at(digits);
        let mut text = sign.to_string() + &"0".repeat(zeros.len());
        if !digits.is_empty() {
            text += &Natural::from_limbs(digits.to_vec()).to_string();
        }
        Number::Text(text)
    }

    pub fn part(&self) -> Part<'_> {
        match self {
            Number::Word(n) => Part::Num(*n),
            Number::Text(text) => Part::Big(text),
        }
    }
}

/// The bytes of a string that are no UTF-8, which `unsafe` code, C code and a false axiom can make (spec 010 FR84). Only
/// [`Part::of_bytes`] makes one, so no name has two forms.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct NoText<'a>(&'a [u8]);

/// The part without the quotes that Lean may write around it, as somebody reads it.
impl fmt::Display for Part<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Part::Str(s) => f.write_str(s),
            Part::Num(n) => n.fmt(f),
            Part::Big(text) if text.starts_with('-') => write!(f, "-{}", digits(text)),
            Part::Big(text) => f.write_str(digits(text)),
            Part::NoText(b) => f.write_str(&utf8::read(b.0)),
        }
    }
}

impl<'a> Part<'a> {
    /// The part that is a string of these bytes.
    pub fn of_bytes(bytes: &'a [u8]) -> Part<'a> {
        std::str::from_utf8(bytes).map_or(Part::NoText(NoText(bytes)), Part::Str)
    }

    /// The text that it is; a number has none, nor a string that is no text.
    pub fn as_str(self) -> Option<&'a str> {
        match self {
            Part::Str(s) => Some(s),
            Part::Num(_) | Part::Big(_) | Part::NoText(_) => None,
        }
    }

    /// The bytes of the string that it is; a number has none.
    pub fn as_bytes(self) -> Option<&'a [u8]> {
        match self {
            Part::Str(s) => Some(s.as_bytes()),
            Part::NoText(b) => Some(b.0),
            Part::Num(_) | Part::Big(_) => None,
        }
    }

    pub fn is_number(self) -> bool {
        self.as_bytes().is_none()
    }

    /// What `Nat.repr` gives of the number that it is. (Of one below zero that's its lowest word, without the sign; Lean's C++
    /// code writes the number itself, as `Display` does here.)
    pub fn repr(self) -> Option<Cow<'a, str>> {
        match self {
            Part::Num(n) => Some(Cow::Owned(n.to_string())),
            Part::Big(text) => Some(match object_of(text) {
                (true, limbs) => Cow::Owned(limbs.first().unwrap_or(&0).to_string()),
                (false, _) => Cow::Borrowed(digits(text)),
            }),
            Part::Str(_) | Part::NoText(_) => None,
        }
    }

    /// The string that it is as somebody reads it, character by character ([`utf8::read`]). It's not to be compared with
    /// another part's: two can read alike.
    pub fn reading(self) -> Option<Cow<'a, str>> {
        self.as_bytes().map(utf8::read)
    }

    /// The part that is written so: what is between its first character and its last where the first is a `«`.
    pub fn of(written: &'a str) -> Part<'a> {
        match written.strip_prefix('«') {
            Some(s) => {
                let last = s.chars().next_back().map_or(0, char::len_utf8);
                Part::Str(&s[..s.len() - last])
            }
            None if written.bytes().all(|c| c.is_ascii_digit()) && !written.is_empty() => {
                let digits = || Part::Big(written.trim_start_matches('0'));
                written.parse().map_or_else(|_| digits(), Part::Num)
            }
            None => Part::Str(written),
        }
    }
}

/// The digits of a number's text ([`Part::Big`]), as somebody reads them.
fn digits(text: &str) -> &str {
    let digits = text.trim_start_matches(['-', '+', '0']);
    if digits.is_empty() { "0" } else { digits }
}

/// Which object of Lean's a number's text says ([`Part::Big`]): whether it's below zero, and its limbs, little-endian.
pub fn object_of(text: &str) -> (bool, Vec<u64>) {
    let its = text.trim_start_matches(['-', '+']);
    let digits = its.trim_start_matches('0');
    // (a zero has no digits)
    let number = Natural::from_decimal(digits.as_bytes()).unwrap_or_default();
    let mut limbs = number.limbs().to_vec();
    limbs.extend(std::iter::repeat_n(0, its.len() - digits.len()));
    (text.starts_with('-'), limbs)
}

/// The name that `text` is to Lean (`String.toName`, `src/Init/Meta/Defs.lean` of Lean v4.36.0). `None` where it is none:
/// Lean's name is the anonymous one then.
pub fn read(text: &str) -> Option<Vec<Part<'_>>> {
    let parts = Text::new(text).name_lit(0)?.into_iter();
    Some(parts.map(|(at, stop)| Part::of(&text[at..stop])).collect())
}

/// The name that Lean prints as `text` (`Name.toString`). It's what [`read`] gives where that takes the text. But Lean
/// quotes no part of a name that has macro scopes (`f._@.M.12._hygCtx._hyg.3`), and there a part is what stands between two
/// points.
pub fn printed(text: &str) -> impl Iterator<Item = Part<'_>> {
    let mut rest = (!text.is_empty()).then_some(text);
    std::iter::from_fn(move || {
        let text = rest?;
        let quoted = text.strip_prefix('«').and_then(|s| s.find('»'));
        let end = match quoted {
            Some(at) => '«'.len_utf8() + at + '»'.len_utf8(),
            None => text.find('.').unwrap_or(text.len()),
        };
        let (written, after) = text.split_at(end);
        rest = after.strip_prefix('.');
        Some(Part::of(written))
    })
}

impl Ord for Part<'_> {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        let (a, b) = (&mut [0; 8], &mut [0; 8]);
        Raw::of(*self, a).key().cmp(&Raw::of(*other, b).key())
    }
}

impl PartialOrd for Part<'_> {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

/// Whether the names with these parts are one.
pub fn same<'a, 'b>(
    a: impl IntoIterator<Item = Part<'a>>,
    b: impl IntoIterator<Item = Part<'b>>,
) -> bool {
    let (mut a, mut b) = (a.into_iter(), b.into_iter());
    loop {
        match (a.next(), b.next()) {
            (None, None) => return true,
            (Some(a), Some(b)) if a == b => {}
            _ => return false,
        }
    }
}

/// A name, kept: one block for all that it is. A copy costs nothing, and two are equal exactly when they are one name to Lean: when they have the same parts, and their objects hold the same hash
/// ([`Name::holding`]).
///
/// The block has Lean's hash of the name, so that two names are seen to differ by that; how many bytes a number has behind it, the least that will do for all of them; how many parts there are; each
/// part's head ([`Raw::head`]); and the parts' bytes, one's behind the other's. So a name has one such block and no other.
#[derive(Clone, Default, PartialEq, Eq)]
pub struct Name(Option<Arc<[u8]>>);

/// How long a block's hash is.
const HASH: usize = 8;

/// A part as a name's block has it: its kind and its bytes.
#[derive(Clone, Copy)]
struct Raw<'a>(u64, &'a [u8]);

const STR: u64 = 0;
/// (its bytes: the lowest one first, without the zeros at the end)
const NUM: u64 = 1;
const BIG: u64 = 2;
const NO_TEXT: u64 = 3;

impl<'a> Raw<'a> {
    /// (a number's bytes are in `room` then)
    fn of(part: Part<'a>, room: &'a mut [u8; 8]) -> Raw<'a> {
        match part {
            Part::Str(s) => Raw(STR, s.as_bytes()),
            Part::Num(n) => {
                *room = n.to_le_bytes();
                Raw(NUM, &room[..long(n)])
            }
            Part::Big(digits) => Raw(BIG, digits.as_bytes()),
            Part::NoText(b) => Raw(NO_TEXT, b.0),
        }
    }

    /// How many bytes it has, and in the last two bits its kind.
    fn head(self) -> u64 {
        (self.1.len() as u64) << 2 | self.0
    }

    fn part(self) -> Part<'a> {
        let text = || std::str::from_utf8(self.1).expect("the bytes of a text");
        match self.0 {
            STR => Part::Str(text()),
            NUM => Part::Num(number(self.1)),
            BIG => Part::Big(text()),
            _ => Part::NoText(NoText(self.1)),
        }
    }

    /// `Name.hash` of the name `prefix.part`, `prefix` being the prefix's.
    fn hash(self, prefix: u64) -> u64 {
        let own = match self.0 {
            NUM => number(self.1),
            BIG => big_number_hash(self.1),
            _ => string_hash(self.1),
        };
        mix_hash(prefix, own)
    }

    /// By this a part is in its place among others: texts by their bytes, then numbers.
    fn key(self) -> (u64, u64, &'a [u8]) {
        match self.0 {
            NUM => (1, number(self.1), &[]),
            // (a number from 2^64 on is the larger, the more digits it has; the order of those with a sign is none of Lean's)
            BIG => (2, self.1.len() as u64, self.1),
            _ => (0, 0, self.1),
        }
    }
}

/// The number whose lowest byte is the first of these, eight at the most.
fn number(bytes: &[u8]) -> u64 {
    // (a part of fewer than 64 bytes has a head of one)
    if let [byte] = bytes {
        return u64::from(*byte);
    }
    let mut all = [0; 8];
    all[..bytes.len()].copy_from_slice(bytes);
    u64::from_le_bytes(all)
}

/// How many bytes `number` has without the zeros in front.
fn long(number: u64) -> usize {
    (u64::BITS - number.leading_zeros()).div_ceil(8) as usize
}

/// A name's parts as its block has them, from both ends.
#[derive(Clone, Copy)]
struct Raws<'a> {
    /// How many bytes a head has, 8 at the most.
    wide: usize,
    heads: &'a [u8],
    bytes: &'a [u8],
}

impl<'a> Raws<'a> {
    fn heads(self) -> impl ExactSizeIterator<Item = u64> + Clone + 'a {
        self.heads.chunks_exact(self.wide).map(number)
    }
}

impl<'a> Iterator for Raws<'a> {
    type Item = Raw<'a>;

    fn next(&mut self) -> Option<Raw<'a>> {
        let (head, heads) = self.heads.split_at_checked(self.wide)?;
        let head = number(head);
        // fits: as many bytes as there are
        let (its, bytes) = self.bytes.split_at((head >> 2) as usize);
        (self.heads, self.bytes) = (heads, bytes);
        Some(Raw(head & 3, its))
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let n = self.heads.len() / self.wide;
        (n, Some(n))
    }
}

impl DoubleEndedIterator for Raws<'_> {
    fn next_back(&mut self) -> Option<Self::Item> {
        let at = self.heads.len().checked_sub(self.wide)?;
        let (heads, head) = self.heads.split_at(at);
        let head = number(head);
        // fits: as many bytes as there are
        let (bytes, its) = (self.bytes).split_at(self.bytes.len() - (head >> 2) as usize);
        (self.heads, self.bytes) = (heads, bytes);
        Some(Raw(head & 3, its))
    }
}

impl ExactSizeIterator for Raws<'_> {}

/// `Name.hash` of the name `prefix.part`, `prefix` being the prefix's: the hash that every name object of Lean's holds.
pub fn hash(prefix: u64, part: Part<'_>) -> u64 {
    Raw::of(part, &mut [0; 8]).hash(prefix)
}

/// `Name.hash` of the anonymous name.
pub const ANONYMOUS_HASH: u64 = 1723;

/// What `Name.hash` takes for every number from 2^64 on.
pub const BIG_NUMBER_HASH: u64 = 17;

/// What `Name.hash` takes for the number that Lean has as an object with this sign and these limbs: what `UInt64.ofNat` makes of it, if it's less than 2^64 to Lean's runtime. One below zero is, and
/// so is one with two limbs of which the upper one is 0; but one with more limbs never is, whatever they say.
pub fn number_hash(below_zero: bool, limbs: &[u64]) -> u64 {
    match limbs {
        [n, ..] if below_zero => n.wrapping_neg(),
        [] => 0,
        [n] | [n, 0] => *n,
        _ => BIG_NUMBER_HASH,
    }
}

/// The same of the number with this text ([`Part::Big`]).
fn big_number_hash(text: &[u8]) -> u64 {
    match (text, std::str::from_utf8(text)) {
        ([b'-' | b'+', ..], Ok(text)) => {
            let (below_zero, limbs) = object_of(text);
            number_hash(below_zero, &limbs)
        }
        _ => BIG_NUMBER_HASH,
    }
}

impl Name {
    /// Lean's `Name.anonymous`, the name without a part.
    pub const ANONYMOUS: Name = Name(None);

    pub fn is_anonymous(&self) -> bool {
        self.0.is_none()
    }

    /// `Name.hash`: the hash that Lean's own object of this name holds.
    pub fn lean_hash(&self) -> u64 {
        let own = |block: &Arc<[u8]>| number(&block[..HASH]);
        self.0.as_ref().map_or(ANONYMOUS_HASH, own)
    }

    fn raws(&self) -> Raws<'_> {
        let Some(block) = self.0.as_deref() else {
            return Raws {
                wide: 1,
                heads: &[],
                bytes: &[],
            };
        };
        let wide = usize::from(block[HASH]);
        let (count, rest) = block[HASH + 1..].split_at(wide);
        // fits: as many heads as there are
        let (heads, bytes) = rest.split_at(number(count) as usize * wide);
        Raws { wide, heads, bytes }
    }

    /// The name with this hash whose parts are `its` and, behind them, `last`.
    fn of_raws(hash: u64, its: Raws<'_>, last: Option<Raw<'_>>) -> Name {
        let n = its.len() + usize::from(last.is_some());
        if n == 0 {
            return Name::ANONYMOUS;
        }
        let head = last.map(Raw::head);
        let last = last.map_or(&[][..], |last| last.1);
        // (all of them have as many bytes together, bit by bit, as the largest one)
        let all = its
            .heads()
            .chain(head)
            .fold(n as u64, |all, head| all | head);
        let wide = long(all);
        let heads = HASH + 1 + wide;
        let from = heads + n * wide;
        let long = from + its.bytes.len() + last.len();
        let mut block: Arc<[u8]> = std::iter::repeat_n(0, long).collect();
        let (front, bytes) =
            (Arc::get_mut(&mut block).expect("nobody else has it yet")).split_at_mut(from);
        front[..HASH].copy_from_slice(&hash.to_le_bytes());
        // fits: 8 at the most
        front[HASH] = wide as u8;
        let numbers = [n as u64].into_iter().chain(its.heads()).chain(head);
        for (to, number) in front[HASH + 1..].chunks_exact_mut(wide).zip(numbers) {
            to.copy_from_slice(&number.to_le_bytes()[..wide]);
        }
        let (before, behind) = bytes.split_at_mut(its.bytes.len());
        before.copy_from_slice(its.bytes);
        behind.copy_from_slice(last);
        Name(Some(block))
    }

    /// The name's parts, the first one first.
    pub fn parts(&self) -> impl DoubleEndedIterator<Item = Part<'_>> + ExactSizeIterator + Clone {
        self.raws().map(Raw::part)
    }

    pub fn last(&self) -> Option<Part<'_>> {
        self.parts().next_back()
    }

    /// The name with these parts whose object of Lean's holds the hash `hash`. That's the one that the parts make as a rule, and then it's this name. `unsafe` code, C code and a module's file can have an
    /// object with another one, which is another name to Lean: nobody who looks for it finds what's under the usual one.
    pub fn holding(self, hash: u64) -> Name {
        match hash == self.lean_hash() || self.is_anonymous() {
            true => self,
            false => Name::of_raws(hash, self.raws(), None),
        }
    }

    /// The name without its last part, with the hash that its parts make: another one that its object may hold isn't known here. (The anonymous one has none to lose.)
    pub fn prefix(&self) -> Name {
        let mut its = self.raws();
        its.next_back();
        let own = its.fold(ANONYMOUS_HASH, |prefix, part| part.hash(prefix));
        Name::of_raws(own, its, None)
    }

    /// This name with one more part.
    pub fn with(&self, part: Part<'_>) -> Name {
        let room = &mut [0; 8];
        let last = Raw::of(part, room);
        Name::of_raws(last.hash(self.lean_hash()), self.raws(), Some(last))
    }

    /// `Name.isPrefixOf`: whether `other` begins with all of this name's parts.
    pub fn is_prefix_of(&self, other: &Name) -> bool {
        let mut others = other.parts();
        self.parts().all(|part| others.next() == Some(part))
    }

    /// The same name for a table of the process's: it shares nothing with this one, which is of the module that asks first, where what stays has a place of its own
    /// ([`crate::mem::for_the_process`]).
    pub fn for_the_process(&self) -> Name {
        match crate::mem::is_apart() {
            true => crate::mem::for_the_process(|| Name(self.0.as_deref().map(Arc::from))),
            false => self.clone(),
        }
    }

    /// The bytes that this name holds on the heap, counted whole though its copies share them.
    pub fn heap_bytes(&self) -> usize {
        // (an `Arc` has two counts before its value)
        const COUNTS: usize = 2 * size_of::<usize>();
        self.0.as_ref().map_or(0, |block| COUNTS + block.len())
    }

    /// Lean's text of it ([`text`]).
    fn text(&self, quote: bool) -> String {
        let parts: Vec<Part<'_>> = self.parts().collect();
        text(&parts, quote)
    }

    /// Its text without quotes, `Name.toString (escape := false)`.
    pub fn unquoted(&self) -> String {
        self.text(false)
    }
}

impl<'a> FromIterator<Part<'a>> for Name {
    fn from_iter<I: IntoIterator<Item = Part<'a>>>(parts: I) -> Name {
        let mut own = ANONYMOUS_HASH;
        let (mut heads, mut bytes) = (Vec::new(), Vec::new());
        for part in parts {
            let room = &mut [0; 8];
            let part = Raw::of(part, room);
            own = part.hash(own);
            heads.extend_from_slice(&part.head().to_le_bytes());
            bytes.extend_from_slice(part.1);
        }
        let its = Raws {
            wide: 8,
            heads: &heads,
            bytes: &bytes,
        };
        Name::of_raws(own, its, None)
    }
}

impl From<NameLit> for Name {
    fn from(lit: NameLit) -> Name {
        lit.parts().collect()
    }
}

impl Hash for Name {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u64(self.lean_hash());
    }
}

/// By their parts, the first one first ([`Part`]), and of two with the same parts by their hashes ([`Name::holding`]). It's no order of Lean's.
impl Ord for Name {
    fn cmp(&self, other: &Name) -> std::cmp::Ordering {
        let by_parts = self.raws().map(Raw::key).cmp(other.raws().map(Raw::key));
        by_parts.then_with(|| self.lean_hash().cmp(&other.lean_hash()))
    }
}

impl PartialOrd for Name {
    fn partial_cmp(&self, other: &Name) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

/// Lean's `Name.toString`.
impl fmt::Display for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.pad(&self.text(true))
    }
}

impl fmt::Debug for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "`{self}")
    }
}

/// Lean's text of the name with these parts, as somebody reads it: [`string`] where no word is one of a grammar.
pub fn text(parts: &[Part<'_>], quote: bool) -> String {
    String::from_utf8(string(parts, quote, &mut |_| false))
        .unwrap_or_else(|e| utf8::read(e.as_bytes()).into_owned())
}

/// The bytes of the string that Lean makes of the name with these parts (`Name.toStringWithToken`,
/// `src/Init/Data/ToString/Name.lean` of Lean v4.36.0): no text only where a part is none. With `quote`, a part that is no
/// identifier stands between `«` and `»`, and so does one that ends a prefix that `is_token` takes for a word of the grammar.
pub fn string(parts: &[Part<'_>], quote: bool, is_token: &mut dyn FnMut(&[u8]) -> bool) -> Vec<u8> {
    joined(parts, ".", quote && !is_shown_only(parts), is_token)
}

/// Whether the name with these parts is one that no source file has, so that Lean quotes no part of it.
fn is_shown_only(parts: &[Part<'_>]) -> bool {
    let last = last_text(parts.iter().copied());
    last.is_some_and(|s| has_macro_scopes(&s) || is_inaccessible(&s)) || is_pseudo_syntax(parts)
}

/// The last of these parts that is a string, as it reads. [`has_macro_scopes`] and [`is_inaccessible`] ask for it: what they
/// look for has no `A`, which is how a byte of no character reads.
pub fn last_text<'a>(parts: impl DoubleEndedIterator<Item = Part<'a>>) -> Option<Cow<'a, str>> {
    parts.rev().find_map(Part::reading)
}

/// `Name.hasMacroScopes` of a name whose last text is `last`: `f._@.M._hyg.3`.
pub fn has_macro_scopes(last: &str) -> bool {
    last == "_hyg"
}

/// `Name.isInaccessibleUserName` of a name whose last text is `last`: it's shown as `x✝`.
pub fn is_inaccessible(last: &str) -> bool {
    last.contains('✝') || last == "_inaccessible"
}

/// `Name.toStringWithToken.maybePseudoSyntax`: whether the name stands for a hole, or for a variable or a universe without a name (`_`,
/// `#0`, `?u.1`).
pub fn is_pseudo_syntax(parts: &[Part<'_>]) -> bool {
    match parts {
        [Part::Str("_")] => true,
        [root, ..] => matches!(root.as_bytes(), Some([b'#' | b'?', ..])),
        [] => false,
    }
}

/// `Name.toStringWithSep`: the parts between `sep`s, quoted as [`string`] says.
pub fn joined(
    parts: &[Part<'_>],
    sep: &str,
    quote: bool,
    is_token: &mut dyn FnMut(&[u8]) -> bool,
) -> Vec<u8> {
    if parts.is_empty() {
        return b"[anonymous]".to_vec();
    }
    let mut out = Vec::new();
    let put = |out: &mut Vec<u8>, s: &[u8], force: bool| {
        let quoted = quote.then(|| quoted(s, force)).flatten();
        out.extend_from_slice(quoted.as_deref().unwrap_or(s));
    };
    // (what stands before a number is asked of no grammar)
    let after = parts.iter().rposition(|p| p.is_number());
    let words = after.map_or(0, |i| i + 1);
    for (i, part) in parts.iter().enumerate() {
        if i > 0 {
            out.extend_from_slice(sep.as_bytes());
        }
        let at = out.len();
        match part.as_bytes() {
            Some(s) if i == 0 => put(&mut out, s, words == 0 && is_token(s)),
            Some(s) => {
                put(&mut out, s, false);
                if quote && i >= words && is_token(&out) {
                    out.truncate(at);
                    put(&mut out, s, true);
                }
            }
            None => out.extend_from_slice(part.repr().unwrap_or_default().as_bytes()),
        }
    }
    out
}

/// `Name.escapePart`: the part `s` as Lean reads it again, between `«` and `»` where it's no identifier or `force` asks for that;
/// none where it can't be, as it has a `»` itself.
pub fn quoted(s: &[u8], force: bool) -> Option<Cow<'_, [u8]>> {
    let text = utf8::read(s);
    if !force && is_identifier(&text) {
        Some(Cow::Borrowed(s))
    } else if text.contains('»') {
        None
    } else {
        Some(Cow::Owned(["«".as_bytes(), s, "»".as_bytes()].concat()))
    }
}

/// `Name.needsNoEscape`: whether `s` is an identifier as it stands.
fn is_identifier(s: &str) -> bool {
    let ascii = |b: &[u8]| match b {
        [first, rest @ ..] => {
            is_id_first_ascii(*first) && rest.iter().all(|c| is_id_rest_ascii(*c))
        }
        [] => false,
    };
    let any =
        |mut cs: std::str::Chars<'_>| cs.next().is_some_and(is_id_first) && cs.all(is_id_rest);
    ascii(s.as_bytes()) || any(s.chars())
}

/// The name with these parts as Lean's C++ code prints it, the kernel and the interpreter (`operator<<`, `src/util/name.cpp`): no
/// part is quoted but an empty one. (Its messages become strings of Lean's by [`utf8::lossy`].)
pub fn text_in_cpp<'a>(parts: impl IntoIterator<Item = Part<'a>>) -> String {
    let mut out = String::new();
    for part in parts {
        if !out.is_empty() {
            out.push('.');
        }
        match part {
            Part::Str("") => out.push_str("«»"),
            Part::NoText(b) => out.push_str(&utf8::lossy(b.0)),
            part => out.push_str(&part.to_string()),
        }
    }
    match out.is_empty() {
        true => "[anonymous]".to_string(),
        false => out,
    }
}

/// The literal of the name with these parts, each as it's written: `` `a.«b c» ``.
pub fn literal<'a>(written: impl Iterator<Item = &'a str>) -> String {
    let mut text = String::new();
    for part in written {
        text.push(if text.is_empty() { '`' } else { '.' });
        text.push_str(part);
    }
    text
}

/// A name that stands in slean's source, as it does in Lean's: `` `Nat.add ``. [`name!`](crate::name) makes it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct NameLit(&'static str);

impl NameLit {
    /// The name that Lean reads `text` as, or else the compilation ends ([`NameLit::wrong`]).
    pub const fn new(text: &'static str) -> NameLit {
        match NameLit::wrong(text) {
            Some(why) => panic!("{}", why),
            None => NameLit(text),
        }
    }

    /// What is wrong with `text` as a name in slean's source: Lean reads none, a part has a point in it, or a number isn't
    /// written as Lean writes it.
    const fn wrong(text: &str) -> Option<&'static str> {
        const LETTERS: &str =
            "Lean reads no name here: a part that isn't a word of ASCII's letters stands in «»";
        let s = text.as_bytes();
        let mut i = 0;
        loop {
            if i == s.len() {
                return Some("a part of the name is missing");
            }
            let from = i;
            if s[i] == 0xc2 && s[i + 1] == 0xab {
                i += 2;
                loop {
                    if i == s.len() {
                        return Some("the `»` is missing");
                    } else if s[i] == b'.' {
                        return Some("no name of Lean's has a point inside of a part");
                    } else if s[i] == 0xc2 && s[i + 1] == 0xbb {
                        break;
                    }
                    i += 1;
                }
                i += 2;
            } else if s[i].is_ascii_digit() {
                while i < s.len() && s[i].is_ascii_digit() {
                    i += 1;
                }
                if i > from + 1 && s[from] == b'0' || i > from + 19 {
                    return Some("a number of a name has no zeros in front and at most 19 digits");
                }
            } else if s[i].is_ascii_alphabetic() || s[i] == b'_' {
                while i < s.len()
                    && (s[i].is_ascii_alphanumeric() || matches!(s[i], b'_' | b'\'' | b'!' | b'?'))
                {
                    i += 1;
                }
            } else {
                return Some(LETTERS);
            }
            if i == s.len() {
                return None;
            } else if s[i] != b'.' {
                return Some(LETTERS);
            }
            i += 1;
        }
    }

    /// The name's text.
    pub const fn text(self) -> &'static str {
        self.0
    }

    pub fn parts(self) -> impl Iterator<Item = Part<'static>> {
        printed(self.0)
    }

    /// `Name.hash` of it.
    pub fn lean_hash(self) -> u64 {
        self.parts().fold(ANONYMOUS_HASH, hash)
    }

    /// Whether it's the name with these parts.
    pub fn is<'a>(self, mut parts: impl Iterator<Item = Part<'a>>) -> bool {
        self.parts().all(|own| parts.next() == Some(own)) && parts.next().is_none()
    }
}

/// A name of Lean's, `name!("Nat.add")`: a [`NameLit`](crate::names::NameLit), checked when slean is compiled.
///
/// ```
/// use slean_base::{name, names::Part};
/// let parts: Vec<_> = name!("Lean.«term_+_».1").parts().collect();
/// assert_eq!(parts, [Part::Str("Lean"), Part::Str("term_+_"), Part::Num(1)]);
/// ```
/// Lean reads no name in the first of these, and the second is one part, `Quot.sound`:
/// ```compile_fail
/// slean_base::name!("Lean.term_+_");
/// ```
/// ```compile_fail
/// slean_base::name!("«Quot.sound»");
/// ```
#[macro_export]
macro_rules! name {
    // (a constant with a name is computed by `cargo check` too, `const {}` only when code is made)
    ($text:expr) => {{
        const NAME: $crate::names::NameLit = $crate::names::NameLit::new($text);
        NAME
    }};
}

#[cfg(test)]
mod tests {
    use super::*;

    fn all(parts: Option<Vec<Part<'_>>>) -> String {
        let show = |p: &Part<'_>| match p {
            Part::Str(s) => format!("[{s}]"),
            Part::Num(n) => format!("#{n}"),
            Part::Big(digits) => format!("##{digits}"),
            Part::NoText(b) => format!("{b:?}"),
        };
        parts.map_or("none".into(), |p| p.iter().map(show).collect())
    }

    /// spec 002 FR44: what `String.toName` of Lean v4.36.0 gives.
    #[test]
    fn a_text_is_the_name_that_lean_reads() {
        for (text, name) in [
            ("Nat.add", "[Nat][add]"),
            ("«Nat.add»", "[Nat.add]"),
            ("Quot.«sound»", "[Quot][sound]"),
            ("«Quot.sound».x", "[Quot.sound][x]"),
            ("a.1.b", "[a]#1[b]"),
            ("a.«1».b", "[a][1][b]"),
            ("007", "#7"),
            ("18446744073709551615", "#18446744073709551615"),
            ("0", "#0"),
            ("0018446744073709551616", "##18446744073709551616"),
            ("«»", "[]"),
            ("«a«b»", "[a«b]"),
            ("«\0propext»", "[\0propext]"),
            ("x'.y?.z!.ℕ.a₁", "[x'][y?][z!][ℕ][a₁]"),
        ] {
            assert_eq!(all(read(text)), name, "{text}");
            assert_eq!(all(Some(printed(text).collect())), name, "{text}");
        }
        for text in [
            "",
            ".",
            "a.",
            ".a",
            "a..b",
            "a b",
            "1a",
            "«a",
            "a»",
            "«a»b",
            "a._@.b",
            "a.+",
            "\0propext",
            "₁",
            "a\n",
            " a",
        ] {
            assert_eq!(read(text), None, "{text}");
        }
    }

    /// spec 010 FR127: a name is one block, in which each of its parts is found from either end, however long it is and however many there are: around the lengths and counts from which on a number in the block
    /// has one byte more, with numbers of each length, and with parts that have none. (proofs/NameInOneBlock.lean says it of all.)
    #[test]
    fn a_name_is_found_in_its_block() {
        let long = [0, 1, 63, 64, 65, 16_383, 16_384, 1 << 22].map(|n| "x".repeat(n));
        let numbers = (0..=u64::BITS).flat_map(|n| {
            let first = 1u64.checked_shl(n).unwrap_or(0);
            [first.wrapping_sub(1), first, first.wrapping_add(1)]
        });
        let numbers: Vec<Part<'_>> = numbers.map(Part::Num).collect();
        let bytes = [0xed, 0xa0, 0x80, 0xff];
        let others = [
            Part::Big("18446744073709551616"),
            Part::Big("-1"),
            Part::NoText(NoText(&bytes)),
            Part::Str("ä"),
        ];
        let mut all: Vec<Vec<Part<'_>>> = vec![numbers, others.into(), vec![]];
        all.extend(
            long.iter()
                .map(|s| vec![Part::Str("a"), Part::Str(s), Part::Num(7)]),
        );
        all.extend([1, 2, 254, 255, 256, 65_535, 65_536].map(|n| vec![Part::Str("p"); n]));
        for parts in all {
            let name: Name = parts.iter().copied().collect();
            assert!(name.parts().eq(parts.iter().copied()));
            assert!(name.parts().rev().eq(parts.iter().rev().copied()));
            assert_eq!(name.parts().len(), parts.len());
            let mut its = name.parts();
            assert_eq!(
                (its.next(), its.next_back()),
                match parts[..] {
                    [] => (None, None),
                    [one] => (Some(one), None),
                    [first, .., last] => (Some(first), Some(last)),
                }
            );
            assert!(its.eq(parts.iter().copied().take(parts.len().max(1) - 1).skip(1)));
            let own = parts
                .iter()
                .fold(ANONYMOUS_HASH, |own, part| hash(own, *part));
            assert_eq!(name.lean_hash(), own);
            // (the same block, whichever way it was made)
            let Some((last, before)) = parts.split_last() else {
                assert_eq!((name.is_anonymous(), name.heap_bytes()), (true, 0));
                continue;
            };
            let prefix: Name = before.iter().copied().collect();
            assert_eq!(name.prefix(), prefix);
            assert_eq!(prefix.with(*last), name);
            assert_eq!(name.for_the_process(), name);
            let texts = parts.iter().map(|p| match p {
                Part::Num(n) => n.to_string().len().min(8),
                Part::Big(digits) => digits.len(),
                its => its.as_bytes().unwrap().len(),
            });
            // (two counts, the hash, how wide a number is, and of each part and for how many there are a number of four bytes at the most)
            assert!(name.heap_bytes() <= 25 + 4 * (parts.len() + 1) + texts.sum::<usize>());
        }
    }

    /// spec 002 FR45: a kept name is its parts: equal, hashed and in order by them, whatever it was made of; and two names with
    /// one text without quotes are two.
    #[test]
    fn a_kept_name_is_its_parts() {
        let big = "18446744073709551616";
        let names: Vec<Name> = [
            "",
            "a",
            "a.b",
            "«a.b»",
            "a.b.c",
            "a.«1»",
            "b",
            "a.1",
            "a.2",
            "a.10",
            &format!("a.{big}"),
            &format!("a.9{big}"),
            &format!("a.{big}0"),
        ]
        .map(|text| printed(text).collect())
        .into();
        for (i, a) in names.iter().enumerate() {
            for (j, b) in names.iter().enumerate() {
                assert_eq!(
                    (a == b, a.lean_hash() == b.lean_hash()),
                    (i == j, i == j || (i.min(j) >= 10)),
                    "{a} {b}"
                );
                let prefix = |i: usize, j: usize| {
                    i == 0 || i == j || i == 1 && j > 1 && ![3, 6].contains(&j) || i == 2 && j == 4
                };
                assert_eq!(a.is_prefix_of(b), prefix(i, j), "{a} {b}");
            }
            assert_eq!(a.parts().collect::<Name>(), *a);
            let back = a.last().map(|last| a.prefix().with(last));
            assert_eq!(back.unwrap_or_default(), *a);
            assert_eq!(a.is_anonymous(), i == 0);
        }
        let mut sorted = names.clone();
        sorted.sort();
        let sorted: Vec<String> = sorted.iter().map(Name::to_string).collect();
        let numbers = [big, &format!("{big}0"), &format!("9{big}")].map(|n| format!("a.{n}"));
        let order = [
            "[anonymous]",
            "a",
            "a.«1»",
            "a.b",
            "a.b.c",
            "a.1",
            "a.2",
            "a.10",
        ];
        let after = ["«a.b»", "b"];
        let order = order.iter().map(|s| s.to_string()).chain(numbers);
        let order: Vec<String> = order.chain(after.map(str::to_string)).collect();
        assert_eq!(sorted, order);
    }

    /// spec 002 FR45: `Name.hash` as Lean caches it in name objects (Lean v4.36.0: `` `Nat.hash `` is `mixHash 1723 "Nat".hash`,
    /// a number hashes as itself, and as 17 from 2^64 on).
    #[test]
    fn a_kept_name_has_the_hash_of_leans() {
        let of = |text| printed(text).collect::<Name>().lean_hash();
        let nat = mix_hash(1723, 7337748955408223552);
        assert_eq!(of(""), 1723);
        assert_eq!(of("Nat"), nat);
        assert_eq!(of("Nat.3"), mix_hash(nat, 3));
        assert_eq!(of("Nat.18446744073709551616"), mix_hash(nat, 17));
        // (one below zero, which no text says, is less than 2^64: what `UInt64.ofNat` makes of it)
        let below_zero = Name::from_iter([Part::Str("Nat"), Part::Big("-18446744073709551621")]);
        assert_eq!(below_zero.lean_hash(), mix_hash(nat, 5u64.wrapping_neg()));
        assert_eq!(below_zero.unquoted(), "Nat.5");
        assert_eq!(of("Nat.add"), mix_hash(nat, string_hash(b"add")));
        assert_eq!(
            Name::from(crate::name!("Nat.add")).lean_hash(),
            of("Nat.add")
        );
    }

    /// spec 002 FR45, spec 014 FR78: each object that a number can be is a part of its own, which says the object again, and the hash of a name with it is what official Lean's code gives: a C function
    /// made these objects, and Lean v4.36.0 said `(Name.num .anonymous n).hash` of each.
    #[test]
    fn each_object_of_a_number_is_a_part_of_its_own() {
        let m = u64::MAX;
        let zero = 2690785509599286214;
        let (five, half, high, last) = (
            3325771459931962717,
            2747578502850715503,
            18285805637128033222,
            5599302449031520111,
        );
        let (past, below_5, below_half, below_last, below_7) = (
            14196505973637522745,
            13019789613207950280,
            12584020701889082842,
            15435744648069887450,
            14856538256067448193,
        );
        // (the hash of the one that isn't below zero, and of the one that is)
        let all: [(&[u64], u64, u64); 16] = [
            (&[], zero, zero),
            (&[0], zero, zero),
            (&[5], five, below_5),
            (&[(1 << 63) - 1], half, below_half),
            (&[1 << 63], high, high),
            (&[m], last, below_last),
            (&[5, 0], five, below_5),
            (&[0, 0], zero, zero),
            (&[1 << 63, 0], high, high),
            (&[m, 0], last, below_last),
            (&[0, 1], past, zero),
            (&[5, 1], past, below_5),
            (&[0, 1, 0], past, zero),
            (&[5, 0, 0], past, below_5),
            (&[0, 0, 0], past, zero),
            (&[7, 0, 1], past, below_7),
        ];
        let objects = all.iter().flat_map(|(limbs, plain, below)| {
            [(false, *limbs, *plain), (true, *limbs, *below)].into_iter()
        });
        let objects: Vec<_> = objects.collect();
        let parts: Vec<Number> = (objects.iter())
            .map(|(below_zero, limbs, _)| Number::of_object(*below_zero, limbs))
            .collect();
        for (i, (below_zero, limbs, of_lean)) in objects.iter().enumerate() {
            let part = parts[i].part();
            match part {
                Part::Num(n) => assert_eq!((false, &[n][..]), (*below_zero, *limbs)),
                Part::Big(text) => assert_eq!(object_of(text), (*below_zero, limbs.to_vec())),
                other => panic!("{other:?}"),
            }
            let name = Name::ANONYMOUS.with(part);
            assert_eq!(name.lean_hash(), *of_lean, "{part:?}");
            assert_eq!(name.last(), Some(part));
            for (j, other) in parts.iter().enumerate() {
                assert_eq!(parts[i] == *other, i == j, "{part:?} {other:?}");
                let other = Name::ANONYMOUS.with(other.part());
                assert_eq!((name == other, name.cmp(&other).is_eq()), (i == j, i == j));
            }
        }
        // (somebody reads the digits)
        let read = |below_zero, limbs: &[u64]| {
            let part = Number::of_object(below_zero, limbs);
            (
                part.part().to_string(),
                part.part().repr().unwrap().into_owned(),
            )
        };
        let same = |s: &str| (s.to_string(), s.to_string());
        assert_eq!(read(false, &[5, 0]), same("5"));
        assert_eq!(read(false, &[]), same("0"));
        assert_eq!(read(false, &[0, 1, 0]), same("18446744073709551616"));
        assert_eq!(read(true, &[5, 1]).0, "-18446744073709551621");
        assert_eq!(read(true, &[5, 1]).1, "5");
    }

    /// spec 002 FR45: a name whose object holds another hash than its parts make is another name: than the one with these parts, and than one with a third hash. It has the same parts and the same text.
    #[test]
    fn a_name_with_another_hash_is_another_name() {
        let usual: Name = printed("Lean.exportedAxiomsExt").collect();
        let [odd, third] = [42, 43].map(|hash| usual.clone().holding(hash));
        assert_eq!((odd.lean_hash(), third.lean_hash()), (42, 43));
        assert!(usual != odd && odd != third && odd == usual.clone().holding(42));
        assert!(odd.cmp(&usual).is_ne() && odd.cmp(&third).is_lt());
        assert!(odd.parts().eq(usual.parts()));
        assert_eq!(odd.to_string(), usual.to_string());
        assert_eq!(odd.for_the_process(), odd);
        assert_eq!(odd.clone().holding(usual.lean_hash()), usual);
        assert_eq!(usual.clone().holding(usual.lean_hash()), usual);
        // (Lean goes by a name's own hash, and not by the one of what it begins with)
        assert_eq!(odd.prefix(), usual.prefix());
        assert_ne!(odd.with(Part::Str("x")), usual.with(Part::Str("x")));
        assert_eq!(Name::ANONYMOUS.holding(42), Name::ANONYMOUS);
        let lit = crate::name!("Lean.exportedAxiomsExt");
        assert_eq!(lit.lean_hash(), usual.lean_hash());
    }

    /// spec 002 FR45: `Name.toString` of Lean v4.36.0, with quotes and without, and what its C++ code prints.
    #[test]
    fn a_name_is_written_as_lean_writes_it() {
        use Part::{Num, Str};
        for (parts, text, unquoted) in [
            (&[][..], "[anonymous]", "[anonymous]"),
            (&[Str("Lean"), Str("IR")], "Lean.IR", "Lean.IR"),
            (&[Str("a"), Str("b c")], "a.«b c»", "a.b c"),
            (&[Str("a.b")], "«a.b»", "a.b"),
            (&[Str("Nat"), Num(3)], "Nat.3", "Nat.3"),
            (&[Num(3)], "3", "3"),
            (&[Str("x"), Str("")], "x.«»", "x."),
            (&[Str("x"), Str("1")], "x.«1»", "x.1"),
            (&[Str("α"), Str("β₁")], "α.β₁", "α.β₁"),
            (&[Str("a"), Str("x»y")], "a.x»y", "a.x»y"),
            (&[Str("a b"), Str("x✝")], "a b.x✝", "a b.x✝"),
            (&[Str("a b"), Str("x✝"), Num(2)], "a b.x✝.2", "a b.x✝.2"),
            (
                &[Str("a b"), Str("_inaccessible")],
                "a b._inaccessible",
                "a b._inaccessible",
            ),
            (
                &[Str("a b"), Str("_@"), Str("M"), Str("_hyg"), Num(7)],
                "a b._@.M._hyg.7",
                "a b._@.M._hyg.7",
            ),
            (
                &[Str("a b"), Str("_hyg"), Str("c")],
                "«a b»._hyg.c",
                "a b._hyg.c",
            ),
            (&[Str("_@"), Str("x")], "«_@».x", "_@.x"),
            (&[Str("_")], "_", "_"),
            (&[Str("#0")], "#0", "#0"),
            (&[Str("?u"), Str("a b")], "?u.a b", "?u.a b"),
            (&[Str("a"), Str("?u")], "a.«?u»", "a.?u"),
        ] {
            let name: Name = parts.iter().copied().collect();
            assert_eq!(name.to_string(), text);
            assert_eq!(name.unquoted().to_string(), unquoted);
            let in_cpp = if text == "x.«»" { text } else { unquoted };
            assert_eq!(text_in_cpp(parts.iter().copied()), in_cpp);
        }
    }

    /// spec 002 FR45, spec 010 FR84: a part that is no text is another than the one that it reads like, and than any other of
    /// its kind; the name's hash and Lean's string of it are made of its bytes. (Beside stock Lean:
    /// tests/lean/runtime/names_no_text.lean.)
    #[test]
    fn a_part_that_is_no_text_is_its_bytes() {
        let odd: [&[u8]; 4] = [b"\xffnd", b"\xfend", b"a\xff", b" \xff"];
        let names: Vec<Name> = (odd.iter().map(|b| Part::of_bytes(b)))
            .chain(["And", "aA", " A"].map(Part::Str))
            .map(|part| Name::ANONYMOUS.with(part))
            .collect();
        for (i, a) in names.iter().enumerate() {
            for (j, b) in names.iter().enumerate() {
                let same = (a == b, a.lean_hash() == b.lean_hash(), a.cmp(b).is_eq());
                assert_eq!(same, (i == j, i == j, i == j), "{a} {b}");
            }
            assert_eq!(a.parts().collect::<Name>(), *a);
            let below = a.with(Part::Str("x"));
            assert_eq!(below.prefix(), *a);
            assert!(a.is_prefix_of(&below));
        }
        assert_eq!(names[0].to_string(), "And");
        assert_eq!(names[3].to_string(), "« A»");
        assert_eq!(text_in_cpp(names[0].parts()), "\u{fffd}nd");
        assert_eq!(names[0].lean_hash(), mix_hash(1723, string_hash(b"\xffnd")));
        let string = |bytes, quote| {
            string(&[Part::Str("x"), Part::of_bytes(bytes)], quote, &mut |_| {
                false
            })
        };
        assert_eq!(string(b" \xff", true), b"x.\xc2\xab \xff\xc2\xbb");
        assert_eq!(string(b" \xff", false), b"x. \xff");
        assert_eq!(string(b"a\xff", true), b"x.a\xff");
        assert_eq!(Part::of_bytes("é".as_bytes()), Part::Str("é"));
    }

    /// spec 002 FR45: a part is quoted where it ends a word of the grammar (`Name.toStringWithToken`), and nothing before a number
    /// is asked for.
    #[test]
    fn a_word_of_the_grammar_is_quoted() {
        use Part::{Num, Str};
        let with = |parts: &[Part<'_>], quote, words: &[&str]| {
            let mut asked = Vec::new();
            let string = string(parts, quote, &mut |s| {
                let s = std::str::from_utf8(s).unwrap();
                asked.push(s.to_string());
                words.contains(&s)
            });
            (String::from_utf8(string).unwrap(), asked.join(" "))
        };
        let both = |a: &str, b: &str| (a.to_string(), b.to_string());
        let ab = [Str("a"), Str("b")];
        assert_eq!(with(&ab, true, &["a.b"]), both("a.«b»", "a a.b"));
        assert_eq!(with(&ab, true, &["a"]), both("«a».b", "a «a».b"));
        assert_eq!(with(&ab, true, &["b"]), both("a.b", "a a.b"));
        assert_eq!(with(&ab, false, &["a", "a.b"]), both("a.b", "a"));
        let numbered = [Str("a"), Num(1), Str("b")];
        assert_eq!(
            with(&numbered, true, &["a", "a.1.b"]),
            both("a.1.«b»", "a.1.b")
        );
        assert_eq!(with(&numbered[..2], true, &["a", "a.1"]), both("a.1", ""));
    }

    /// spec 002 FR44: a name with macro scopes, which Lean prints without quotes, and reads as none.
    #[test]
    fn a_printed_name_with_macro_scopes_is_read() {
        let text = "_private.M.0.initFn._@.M.12._hygCtx._hyg.2";
        let name = "[_private][M]#0[initFn][_@][M]#12[_hygCtx][_hyg]#2";
        assert_eq!(all(Some(printed(text).collect())), name);
        assert_eq!(all(read(text)), "none");
        assert_eq!(printed("").count(), 0);
    }

    /// spec 002 FR44: a name in slean's source is one that Lean reads, with these parts; its check and [`read`] agree
    /// about every text of up to four of these pieces.
    #[test]
    fn a_name_in_the_source_is_what_lean_reads() {
        let pieces = ["a", "_", "0", "12", ".", "«", "»", "'", "é", "+", "\0", " "];
        let mut texts = vec![String::new()];
        for from in [0, 1, 13, 157] {
            let longer = texts[from..].iter();
            let longer = longer.flat_map(|t| pieces.map(|p| [t.as_str(), p].concat()));
            let longer: Vec<String> = longer.collect();
            texts.extend(longer);
        }
        let mut names = 0;
        for text in &texts {
            let lit = NameLit::wrong(text).is_none();
            let plain = |p: &Part<'_>| match p {
                Part::Str(s) => {
                    !s.contains('.') && (s.is_ascii() || text.contains(&format!("«{s}»")))
                }
                _ => true,
            };
            let digits = |w: &str| w.bytes().all(|c| c.is_ascii_digit());
            let zeros = |w: &str| w.len() > 1 && w.starts_with('0') && digits(w);
            let lean = read(text).filter(|p| p.iter().all(plain) && !text.split('.').any(zeros));
            assert_eq!(lit, lean.is_some(), "{text:?}");
            if let Some(parts) = lean {
                names += 1;
                assert_eq!(printed(text).collect::<Vec<_>>(), parts, "{text:?}");
            }
        }
        assert_eq!(texts.len(), 1 + 12 + 144 + 1728 + 20736);
        assert_eq!(names, 559);
    }
}
