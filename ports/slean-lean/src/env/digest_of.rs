//! spec 011 FR32: a digest that stands for the values it was made of. Where a process, or its cache, takes
//! something back by a digest alone, two that are not the same must not have the same one, whoever chose them: a
//! package chooses the names of its modules and extensions, and a 64-bit hash of them is not enough.

use lean_obj::{Int, LArray, LString, Obj, Value as _};
use slean_base::names::{Name, Part};

/// The digest of a [`DigestOf`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Digest([u8; 32]);

/// The values written so far. Each is written so that where it ends is known, and no two lists of values
/// are the same bytes.
#[derive(Default)]
pub struct DigestOf {
    hasher: blake3::Hasher,
    /// What the hasher was not given yet: it takes many bytes at once faster.
    bytes: Vec<u8>,
}

impl DigestOf {
    pub fn number(&mut self, n: u64) {
        self.bytes.extend_from_slice(&n.to_le_bytes());
        if self.bytes.len() >= 1 << 16 {
            self.hasher.update(&self.bytes);
            self.bytes.clear();
        }
    }

    pub fn text(&mut self, s: impl AsRef<[u8]>) {
        let s = s.as_ref();
        self.number(s.len() as u64);
        self.bytes.extend_from_slice(s);
    }

    pub fn name(&mut self, n: &Name) {
        self.number(n.lean_hash());
        self.number(n.parts().len() as u64);
        for part in n.parts() {
            match part {
                Part::Str(_) | Part::NoText(_) => {
                    self.number(0);
                    self.text(part.as_bytes().unwrap_or_default());
                }
                Part::Num(n) => {
                    self.number(1);
                    self.number(n);
                }
                Part::Big(digits) => {
                    self.number(2);
                    self.text(digits);
                }
            }
        }
    }

    /// The value of `o`: scalars, constructors (their tag, fields and scalar bytes), strings, arrays and big
    /// numbers by what they hold. Anything else (a closure, a reference) is the same as nothing, itself
    /// included: its address could be another's by the time the digests are compared.
    pub fn value(&mut self, o: &Obj) {
        let mut todo = vec![o];
        while let Some(o) = todo.pop() {
            if let Some(n) = o.unbox() {
                self.number(0);
                self.number(n as u64);
            } else if let Some(c) = o.ctor() {
                self.number(1);
                self.number(c.tag().into());
                self.number(c.num_objs() as u64);
                self.number(c.scalar_size() as u64);
                self.bytes.extend((0..c.scalar_size()).map(|at| c.u8(at)));
                todo.extend((0..c.num_objs()).rev().map(|i| c.field(i)));
            } else if o.is_string() {
                self.number(2);
                self.text(LString::cast_ref(o).as_bytes());
            } else if o.is_array() {
                let a = LArray::<Obj>::cast_ref(o).as_slice();
                self.number(3);
                self.number(a.len() as u64);
                todo.extend(a.iter().rev());
            } else if let Some(BIG_NUMBER) = o.tag()
                && let Some((below_zero, digits)) = Int::cast_ref(o).parts()
            {
                self.number(4);
                self.number(below_zero.into());
                self.number(digits.len() as u64);
                digits.iter().for_each(|&digit| self.number(digit));
            } else {
                use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
                static OTHERS: AtomicU64 = AtomicU64::new(0);
                self.number(5);
                self.number(OTHERS.fetch_add(1, Relaxed));
            }
        }
    }

    pub fn digest(mut self) -> Digest {
        self.hasher.update(&self.bytes);
        Digest(*self.hasher.finalize().as_bytes())
    }
}

/// `LeanMPZ`, the tag of a number that is no scalar, a `Nat` or an `Int`.
const BIG_NUMBER: u8 = 250;
