//! Lean module `Lake.Build.Trace`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lake.BuildTrace")]
#[derive(LeanRepr)]
#[lean(reprfield = "caption", get = caption)]
#[lean(reprfield = "inputs", get = inputs)]
#[lean(reprfield = "hash", get = hash, via = crate::lake::build::trace::HashRepr)]
#[lean(reprfield = "mtime", get = mtime)]
pub struct BuildTrace {
    caption: lean_obj::LString,
    inputs: lean_obj::LArray<BuildTrace>,
    hash: u64,
    mtime: crate::init::system::io::SystemTime,
}

/// `Lake.Hash`, represented by its field `val`.
pub type Hash = u64;

/// `Lake.Hash`'s derived `Repr` (Lake/Build/Trace.lean: `{ val := n }`), its own rather than its
/// field's: other types' fields reach it through this wrapper (lean-derive's `via`).
pub struct HashRepr(pub u64);

impl crate::derive::Repr for HashRepr {
    fn repr_prec<R: crate::derive::ReprRt>(
        &self,
        _: u64,
    ) -> crate::init::data::format::basic::Format {
        crate::derive::repr_field1::<R, _>("val", &self.0)
    }
}

/// `Lake.Hash`'s JSON instances (Lake/Build/Trace.lean), its own rather than its field's: other
/// types' fields reach them through this wrapper (lean-derive's `via`).
pub struct HashJson(pub u64);

impl From<u64> for HashJson {
    fn from(v: u64) -> Self {
        Self(v)
    }
}

impl From<HashJson> for u64 {
    fn from(w: HashJson) -> Self {
        w.0
    }
}

/// `Hash.toJson`: `toJson self.hex`, its 16-digit lowercase hexadecimal string
/// (`lowerHexUInt64`).
impl crate::derive::ToJson for HashJson {
    fn to_json<R: crate::derive::JsonRt>(&self) -> crate::lean::data::json::basic::Json {
        crate::derive::ToJson::to_json::<R>(&lean_obj::LString::new(&format!("{:016x}", self.0)))
    }
}

/// `Hash.fromJson?`: a string that `isHex` accepts and is 16 bytes long, read by `ofHex`; or a
/// number through `ofJsonNumber?` (a natural below 2^64).
impl crate::derive::FromJson for HashJson {
    fn from_json<R: crate::derive::JsonRt>(
        j: &crate::lean::data::json::basic::Json,
    ) -> Result<Self, lean_obj::LString> {
        use crate::lean::data::json::basic::{JsonNumberApi, JsonView};
        let err = |m: &str| Err(lean_obj::LString::new(m));
        match j.view() {
            JsonView::Str { s } => {
                let b = s.as_str().as_bytes();
                if !is_hex(b) {
                    return err("invalid hash: expected hexadecimal string");
                }
                if b.len() != 16 {
                    return err("invalid hash: expected hexadecimal string of length 16");
                }
                Ok(Self(of_hex(b)))
            }
            JsonView::Num { n } => {
                let m = n.mantissa();
                if n.exponent().to_u64() != Some(0)
                    || m.cmp(&lean_obj::Int::from_i64(0)) == std::cmp::Ordering::Less
                {
                    return err("invalid hash: number is not a natural");
                }
                match m.to_nat().to_u64() {
                    Some(v) => Ok(Self(v)),
                    None => err("invalid hash: number too big"),
                }
            }
            _ => err("invalid hash: expected string or number"),
        }
    }
}

/// `isHex` (Lake/Util/String.lean), byte by byte as Lean's: a digit, or a byte from `a` to `f`.
/// Its branch for `A`..`F` is unreachable (`c ≤ 102` comes first), so uppercase is refused.
fn is_hex(b: &[u8]) -> bool {
    b.iter().all(|&c| {
        if c <= 57 {
            48 <= c
        } else if c <= 102 {
            97 <= c
        } else {
            false
        }
    })
}

/// `Hash.ofHex` (Lake/Build/Trace.lean): the hexadecimal digits' value, wrapping as `UInt64`.
fn of_hex(b: &[u8]) -> u64 {
    b.iter().fold(0u64, |n, &c| {
        let d = if c <= 57 {
            c.wrapping_sub(48)
        } else if 97 <= c {
            c.wrapping_sub(87)
        } else {
            c.wrapping_sub(55)
        };
        n.wrapping_mul(16).wrapping_add(u64::from(d))
    })
}

#[cfg(test)]
mod hash_json_tests {
    /// spec 016 FR69: `Lake.Hash`'s JSON is Lake's own: its 16-digit lowercase hex string out;
    /// in, a lowercase hex string of 16 bytes (uppercase refused, as `isHex` does) or a natural
    /// number below 2^64.
    #[test]
    fn a_lake_hash_s_json_is_lake_s() {
        assert!(super::is_hex(b"0123456789abcdef"));
        assert!(!super::is_hex(b"ABCDEF"));
        assert!(!super::is_hex(b"g"));
        assert_eq!(super::of_hex(b"00000000000006bb"), 1723);
        assert_eq!(super::of_hex(b"ffffffffffffffff"), u64::MAX);
        assert_eq!(format!("{:016x}", 1723u64), "00000000000006bb");
    }
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct BuildTrace;
}
