//! Lean's constructor object layout, as `setCtorLayout` computes it (Lean v4.36.0,
//! `src/Lean/Compiler/LCNF/ToImpureType.lean`; Copyright Lean FRO, LLC, Apache 2.0): the
//! constructor's object fields first, in their order, then its `USize` fields, then its other
//! scalars by size (the 8-byte ones, then 4, 2 and 1), each group in field order. Shared by
//! lean-obj-macros' `#[lean_struct]`/`#[lean_enum]`, which compute every getter's place from the
//! fields' types at compile time, and xtask, which checks the places against the generated views
//! (spec 016 FR68).
//!
//! Places are given as lean-obj's `Ctor` reads them: an object field by its index, the scalar
//! area counted from its start (right after the object fields), the `USize` fields first in it.

#![forbid(unsafe_code)]

/// How a field is stored: erased fields (types, proofs, `lcVoid`) are not listed at all.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FieldKind {
    /// An object pointer (or a boxed scalar): `object`, `tobject`, `tagged`.
    Object,
    /// A `USize`, in a pointer-sized slot after the object fields.
    USize,
    /// A scalar of 1, 2, 4 or 8 bytes (`UInt8`/`Bool`/an enumeration, `UInt16`, `UInt32`/`Float32`,
    /// `UInt64`/`Float`).
    Scalar(u8),
}

/// Where a field lives in its constructor object.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Place {
    /// Object field `i`.
    Object(usize),
    /// `USize` field `i` of the scalar area, at byte `8 * i` of it.
    USize { index: usize, byte: usize },
    /// A scalar of `size` bytes at byte `offset` of the scalar area (after the `USize` fields).
    Scalar { size: u8, offset: usize },
}

/// A constructor's layout: each field's place, in field order, and the object's shape.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Layout {
    pub places: Vec<Place>,
    /// The number of object fields.
    pub num_objs: usize,
    /// The number of `USize` fields.
    pub num_usize: usize,
    /// The scalar area's size in bytes, the `USize` fields' included (lean-obj's
    /// `Ctor::has_shape` and `Obj::new_ctor`'s `scalar_size`).
    pub scalar_size: usize,
}

/// The most object fields one constructor object holds (`LEAN_MAX_CTOR_FIELDS`); Lean spills the
/// rest into a chain of objects, which `#[lean_struct]` does not model.
pub const MAX_CTOR_OBJS: usize = 256;

/// The layout of a constructor whose stored fields have `kinds`, in order. `Err` for a
/// constructor Lean would spill (more than [`MAX_CTOR_OBJS`] - 1 object fields) or a scalar size
/// other than 1, 2, 4 or 8.
pub fn layout(kinds: &[FieldKind]) -> Result<Layout, String> {
    let mut places = vec![Place::Object(0); kinds.len()];
    let mut next = 0;
    for (k, p) in kinds.iter().zip(places.iter_mut()) {
        if *k == FieldKind::Object {
            *p = Place::Object(next);
            next += 1;
        }
    }
    let num_objs = next;
    if num_objs >= MAX_CTOR_OBJS {
        return Err(format!(
            "{num_objs} object fields: Lean spills a constructor of more than {} into a chain of objects",
            MAX_CTOR_OBJS - 1
        ));
    }
    let mut num_usize = 0;
    for (k, p) in kinds.iter().zip(places.iter_mut()) {
        if *k == FieldKind::USize {
            *p = Place::USize {
                index: num_usize,
                byte: 8 * num_usize,
            };
            num_usize += 1;
        }
    }
    let mut offset = 8 * num_usize;
    for size in [8u8, 4, 2, 1] {
        for (k, p) in kinds.iter().zip(places.iter_mut()) {
            match *k {
                FieldKind::Scalar(s) if ![1, 2, 4, 8].contains(&s) => {
                    return Err(format!("a scalar of {s} bytes"));
                }
                FieldKind::Scalar(s) if s == size => {
                    *p = Place::Scalar { size, offset };
                    offset += size as usize;
                }
                _ => {}
            }
        }
    }
    Ok(Layout {
        places,
        num_objs,
        num_usize,
        scalar_size: offset,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 016 FR68: objects in field order, then `USize` fields, then scalars from the largest,
    /// each size in field order, offsets counted from the scalar area's start (Lean's
    /// `setCtorLayout`).
    #[test]
    fn fields_take_lean_s_places() {
        use FieldKind::*;
        // `Lean.BaseMessage`: fileName pos endPos keepFullRange severity isSilent caption data.
        let l = layout(&[
            Object,
            Object,
            Object,
            Scalar(1),
            Scalar(1),
            Scalar(1),
            Object,
            Object,
        ])
        .unwrap();
        assert_eq!((l.num_objs, l.num_usize, l.scalar_size), (5, 0, 3));
        assert_eq!(l.places[6], Place::Object(3));
        assert_eq!(l.places[4], Place::Scalar { size: 1, offset: 1 });
        // A `USize`, a `UInt32`, a `Bool` and an enumeration after an object, and a `Float`.
        let l = layout(&[Object, USize, Scalar(4), Scalar(1), Scalar(1), Scalar(8)]).unwrap();
        assert_eq!(
            l.places,
            vec![
                Place::Object(0),
                Place::USize { index: 0, byte: 0 },
                Place::Scalar {
                    size: 4,
                    offset: 16
                },
                Place::Scalar {
                    size: 1,
                    offset: 20
                },
                Place::Scalar {
                    size: 1,
                    offset: 21
                },
                Place::Scalar { size: 8, offset: 8 },
            ]
        );
        assert_eq!((l.num_objs, l.num_usize, l.scalar_size), (1, 1, 22));
        assert!(layout(&[Scalar(3)]).is_err());
        assert!(layout(&vec![Object; MAX_CTOR_OBJS]).is_err());
    }
}
