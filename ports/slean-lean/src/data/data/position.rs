//! Lean/Data/Position.lean: positions and file maps (`FileMap.positions` holds the byte position
//! of each line's start, then the end of the file).

use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::PosRaw;
use lean_types::lean::data::position::{FileMap, FileMapApi, Position, PositionApi};
use std::cmp::Ordering;

fn nat(n: usize) -> Nat {
    Nat::from_u64(n as u64)
}

/// A raw position's byte index (`String.Pos.Raw` is its `byteIdx`): any natural number, since
/// nothing ties a position to a string (spec 002 FR35).
pub(crate) fn byte_idx(p: &PosRaw) -> &Nat {
    Nat::cast_ref(p.as_obj())
}

/// Where a walk over the text starts or stops: a byte index past every string is `usize::MAX`,
/// which is past every string too. Only for reading the text: positions are compared, subtracted
/// and returned as the numbers they are ([`byte_idx`]).
pub(crate) fn text_index(n: &Nat) -> usize {
    n.to_u64().map_or(usize::MAX, |n| n as usize)
}

fn pos(n: usize) -> PosRaw {
    PosRaw::from_obj(nat(n).into_obj())
}

/// The bytes and the UTF-16 units of the character at byte `i` of `s` (`i < s.len()`), as
/// `String.Pos.Raw.get` reads it: where none starts, the default character `'A'`, one of each.
///
/// ASCII is a branch of its own, which the processor predicts: with a width computed from the byte
/// each step of a walk waits for the one before, 6 times slower on ASCII text.
#[inline(always)]
pub(crate) fn char_widths(s: &[u8], i: usize) -> (usize, u64) {
    let c = s[i];
    if c.is_ascii() {
        return (1, 1);
    }
    match c {
        0xF0.. => (4, 2),
        0xE0.. => (3, 1),
        0xC0.. => (2, 1),
        _ => (1, 1),
    }
}

/// `String.Pos.Raw.next s i` before the end.
fn next(s: &[u8], i: usize) -> usize {
    i + char_widths(s, i).0
}

/// Whether a character starts at byte `i` of `s`, or `i` is its end.
pub(crate) fn is_boundary(s: &[u8], i: usize) -> bool {
    i == s.len() || (i < s.len() && (s[i] & 0xC0) != 0x80)
}

/// The characters of whole-character bytes `s`: the bytes that are not continuation bytes.
pub(crate) fn char_starts(s: &[u8]) -> u64 {
    s.iter().filter(|&&b| (b & 0xC0) != 0x80).count() as u64
}

/// `Position.lt a b`: lexicographic on line, then column.
#[lean_obj::lean_export("Lean.Position.lt", boxed)]
pub fn lt(a: Position, b: Position) -> bool {
    (a.line(), a.column()) < (b.line(), b.column())
}
/// `FileMap.getLastLine fmap`: `positions.size - 1`.
#[lean_obj::lean_export("Lean.FileMap.getLastLine", boxed)]
pub fn get_last_line_entry(fmap: &FileMap) -> Nat {
    crate::env::raw_fields::read_the_file();
    get_last_line(fmap)
}
pub fn get_last_line(fmap: &FileMap) -> Nat {
    nat(fmap.positions().len().saturating_sub(1))
}
/// `FileMap.getLine fmap x`: `min (x + 1) fmap.getLastLine`.
#[lean_obj::lean_export("Lean.FileMap.getLine", boxed)]
pub fn get_line_entry(fmap: &FileMap, x: &Nat) -> Nat {
    crate::env::raw_fields::read_the_file();
    get_line(fmap, x)
}
pub fn get_line(fmap: &FileMap, x: &Nat) -> Nat {
    let a = x.add(&nat(1));
    let b = get_last_line(fmap);
    if a <= b { a } else { b }
}
/// `FileMap.ofString s`: the start of each line, then the end.
#[lean_obj::lean_export("Lean.FileMap.ofString")]
pub fn of_string(s: LString) -> FileMap {
    of_string_loop(s, pos(0), LArray::from_vec(vec![pos(0)]))
}
/// `String.toFileMap s`.
#[lean_obj::lean_export("Lean.String.toFileMap")]
pub fn string_to_file_map(s: LString) -> FileMap {
    of_string(s)
}
/// `FileMap.toPosition fmap pos`: the line by binary search, the column in characters.
#[lean_obj::lean_export("Lean.FileMap.toPosition", boxed)]
pub fn to_position_entry(fmap: FileMap, p: &PosRaw) -> Position {
    crate::env::raw_fields::read_the_file();
    to_position(fmap, p)
}
pub fn to_position(fmap: FileMap, p: &PosRaw) -> Position {
    // The line starts are read in place: copying them was O(lines) per call.
    let ps = fmap.positions();
    let n = ps.len();
    let Some(last) = n.checked_sub(1).and_then(|i| ps.get(i)) else {
        return Position::mk(nat(0), nat(0));
    };
    if n >= 2 && byte_idx(p) <= byte_idx(last) {
        to_position_loop(&fmap, p, fmap.source(), ps, nat(0), nat(n - 1))
    } else {
        // `ps.back!.byteDistance pos`: the truncated difference of the byte indices.
        Position::mk(get_last_line(&fmap), byte_idx(p).sub(byte_idx(last)))
    }
}
/// `FileMap.lineStart map line`: the start of (1-based) line `line`, else the last position.
#[lean_obj::lean_export("Lean.FileMap.lineStart", boxed)]
pub fn line_start_entry(map: &FileMap, line: &Nat) -> PosRaw {
    crate::env::raw_fields::read_the_file();
    line_start(map, line)
}
pub fn line_start(map: &FileMap, line: &Nat) -> PosRaw {
    let ps = map.positions();
    let idx = line.sub(&nat(1));
    match idx.to_u64().and_then(|i| ps.get(i as usize)) {
        Some(p) => p.clone(),
        None => match ps.len() {
            0 => pos(0),
            n => ps.get(n - 1).unwrap().clone(),
        },
    }
}

/// `FileMap.ofPosition text pos`: the start of line `pos.line` (the last line start when past
/// the end, 0 for an empty map), advanced by `pos.column` characters, stopping at the end. A line
/// start that is not a character boundary of the source goes through Init's own
/// `String.Slice.pos!` (its panic) and `String.Slice.Pos.nextn`, as the compiled original does.
#[lean_obj::lean_export("Lean.FileMap.ofPosition", boxed)]
pub fn of_position_entry(text: &FileMap, p: Position) -> PosRaw {
    crate::env::raw_fields::read_the_file();
    of_position(text, p)
}
pub fn of_position(text: &FileMap, p: Position) -> PosRaw {
    let positions = text.positions();
    let line = p.line().to_u64().map_or(usize::MAX, |n| n as usize);
    let col_pos_raw = if line.saturating_sub(1) < positions.len() {
        positions
            .get(line.saturating_sub(1))
            .expect("in range")
            .clone()
    } else if positions.len() == 0 {
        pos(0)
    } else {
        positions
            .get(positions.len() - 1)
            .expect("nonempty")
            .clone()
    };
    let col_pos = text_index(byte_idx(&col_pos_raw));
    let src = text.source().as_str();
    if !src.is_char_boundary(col_pos.min(src.len())) || col_pos > src.len() {
        lean_obj::import! {
            fn slice_pos_bang(s: &Obj, off: &Obj) -> Obj = "l_String_Slice_pos_x21";
            fn slice_pos_nextn(s: &Obj, p: Obj, n: Obj) -> Obj = "l_String_Slice_Pos_nextn";
        }
        // `text.source.toSlice`: the whole string, `⟨source, 0, source.utf8ByteSize⟩`.
        let slice = Obj::new_ctor(
            0,
            [
                text.source().clone().into_obj(),
                Nat::small(0).into_obj(),
                Nat::small(src.len()).into_obj(),
            ],
            0,
        )
        .finish();
        let start = slice_pos_bang(&slice, col_pos_raw.as_obj());
        return PosRaw::from_obj(slice_pos_nextn(
            &slice,
            start,
            p.column().clone().into_obj(),
        ));
    }
    let mut i = col_pos;
    let mut n = p.column().to_u64().unwrap_or(u64::MAX);
    let bytes = src.as_bytes();
    while n > 0 && i < bytes.len() {
        i = next(bytes, i);
        n -= 1;
    }
    pos(i)
}

/// `FileMap.ofString.loop s i line` (private): the line starts from `i` on (a start after each
/// `'\n'`), then the end (`i` itself when it is past the text).
#[lean_obj::lean_export("_private.Lean.Data.Position.0.Lean.FileMap.ofString.loop")]
pub fn of_string_loop(s: LString, i: PosRaw, line: LArray<PosRaw>) -> FileMap {
    let bytes = s.as_str().as_bytes();
    let mut ps: Vec<PosRaw> = line.iter().cloned().collect();
    let mut at = text_index(byte_idx(&i));
    let mut end = i;
    while at < bytes.len() {
        let c = bytes[at];
        at = next(bytes, at);
        end = pos(at);
        if c == b'\n' {
            ps.push(end.clone());
        }
    }
    ps.push(end);
    FileMap::mk(s, LArray::from_vec(ps))
}

/// `FileMap.toPosition.toColumn splitPos str pos c` (private): `c` plus the characters from `pos`
/// to `splitPos` (or the end).
#[lean_obj::lean_export(
    "_private.Lean.Data.Position.0.Lean.FileMap.toPosition.toColumn",
    boxed
)]
pub fn to_position_to_column(split_pos: &PosRaw, s: &LString, p: PosRaw, c: Nat) -> Nat {
    let bytes = s.as_str().as_bytes();
    let (mut i, target) = (text_index(byte_idx(&p)), text_index(byte_idx(split_pos)));
    // From a character boundary to one, the steps of `next` are the characters between: count
    // their first bytes at once (a long line made each call walk it char by char).
    if i <= target && target <= bytes.len() && is_boundary(bytes, i) && is_boundary(bytes, target) {
        return c.add(&Nat::from_u64(char_starts(&bytes[i..target])));
    }
    let mut n = 0u64;
    while !(i == target || i >= bytes.len()) {
        i = next(bytes, i);
        n += 1;
    }
    c.add(&Nat::from_u64(n))
}

/// `FileMap.toPosition.loop fmap pos str ps b e` (private): the binary search for `pos`'s line
/// between `ps[b]` and `ps[e]`, positions and indices as the numbers they are.
#[lean_obj::lean_export("_private.Lean.Data.Position.0.Lean.FileMap.toPosition.loop", boxed)]
pub fn to_position_loop_entry(
    fmap: &FileMap,
    p: &PosRaw,
    s: &LString,
    ps: &LArray<PosRaw>,
    b: Nat,
    e: Nat,
) -> Position {
    crate::env::raw_fields::read_the_file();
    to_position_loop(fmap, p, s, ps, b, e)
}
pub fn to_position_loop(
    fmap: &FileMap,
    p: &PosRaw,
    s: &LString,
    ps: &LArray<PosRaw>,
    b: Nat,
    e: Nat,
) -> Position {
    use lean_types::init::prelude::{Inhabited, InhabitedApi};
    // `ps[i]!`: Lean's out-of-bounds panic and `0` past the end.
    let at = |i: &Nat| match i.to_u64().and_then(|i| ps.get(i as usize)) {
        Some(x) => x.clone(),
        None => lean_types::externs::init::prelude::panic_core(
            &Inhabited::mk(pos(0)),
            LString::new("Error: index out of bounds"),
        ),
    };
    let (mut b, mut e) = (b, e);
    loop {
        if e == b.add(&nat(1)) {
            return Position::mk(
                get_line(fmap, &b),
                to_position_to_column(p, s, at(&b), nat(0)),
            );
        }
        let m = b.add(&e).div(&nat(2));
        let pm = at(&m);
        match byte_idx(p).cmp(byte_idx(&pm)) {
            Ordering::Equal => return Position::mk(get_line(fmap, &m), nat(0)),
            Ordering::Greater => b = m,
            Ordering::Less => e = m,
        }
    }
}

/// `Position`'s instances: closed terms (spec 002 FR16), closures of their lambdas.
pub mod insts {
    use super::*;
    use lean_obj::closure::Closure;
    use lean_obj::{LeanLazy, Obj};
    use lean_types::init::data::format::basic::{Format, FormatApi};
    use lean_types::lean::expr::Expr;
    use lean_types::lean::to_expr::{ToExpr, ToExprApi};

    lean_obj::import! {
        pap fn to_expr_lam_0_pap() -> Closure = "l_Lean_Position_instToExpr___lam__0" / 1;
        pap fn to_format_lam_0_pap() -> Closure = "l_Lean_Position_instToFormat___lam__0" / 1;
        pap fn to_string_lam_0_pap() -> Closure = "l_Lean_Position_instToString___lam__0" / 1;
    }

    fn konst(s: &str) -> Expr {
        use lean_types::ListApi;
        crate::data::vocab::expr::mk_const(
            crate::data::vocab::closed::mk_name(s),
            lean_types::List::nil(),
        )
    }
    static POSITION_MK: LeanLazy<Expr> = LeanLazy::new(|| konst("Lean.Position.mk"));
    static T_POSITION: LeanLazy<Expr> = LeanLazy::new(|| konst("Lean.Position"));
    static TO_EXPR: LeanLazy<Obj> = LeanLazy::new(|| {
        ToExpr::<Obj>::mk(to_expr_lam_0_pap().into_obj(), T_POSITION.get().clone()).into_obj()
    });
    static TO_FORMAT: LeanLazy<Obj> = LeanLazy::new(|| to_format_lam_0_pap().into_obj());
    static TO_STRING: LeanLazy<Obj> = LeanLazy::new(|| to_string_lam_0_pap().into_obj());

    #[lean_obj::lean_export("Lean.Position.instToExpr", module = "Lean.Data.Position")]
    pub fn inst_to_expr() -> Obj {
        TO_EXPR.get().clone()
    }
    #[lean_obj::lean_export("Lean.Position.instToFormat", module = "Lean.Data.Position")]
    pub fn inst_to_format() -> Obj {
        TO_FORMAT.get().clone()
    }
    #[lean_obj::lean_export("Lean.Position.instToString", module = "Lean.Data.Position")]
    pub fn inst_to_string() -> Obj {
        TO_STRING.get().clone()
    }

    /// The instances' lambdas.
    pub mod lambdas {
        use super::*;

        /// `instToExpr._lam_0`: `mkAppN (.const ``Position.mk []) #[toExpr line, toExpr column]`.
        #[lean_obj::lean_export("Lean.Position.instToExpr._lam_0")]
        pub fn to_expr_lam_0(p: Obj) -> Obj {
            let p = Position::from_obj(p);
            let args = LArray::from_vec(vec![
                crate::data::vocab::expr::mk_nat_lit(p.line().clone()),
                crate::data::vocab::expr::mk_nat_lit(p.column().clone()),
            ]);
            crate::data::vocab::expr::mk_app_n(POSITION_MK.get().clone(), &args).into_obj()
        }
        /// `instToFormat._lam_0`: `"⟨" ++ line ++ ", " ++ column ++ "⟩"` as text pieces.
        #[lean_obj::lean_export("Lean.Position.instToFormat._lam_0")]
        pub fn to_format_lam_0(p: Obj) -> Obj {
            let p = Position::from_obj(p);
            let t = |s: &str| Format::text(LString::new(s));
            let line = Format::text(LString::new(&p.line().to_string()));
            let col = Format::text(LString::new(&p.column().to_string()));
            let f = Format::append(t("⟨"), line);
            let f = Format::append(f, t(", "));
            let f = Format::append(f, col);
            Format::append(f, t("⟩")).into_obj()
        }
        /// `instToString._lam_0`: `"⟨" ++ toString line ++ ", " ++ toString column ++ "⟩"`.
        #[lean_obj::lean_export("Lean.Position.instToString._lam_0")]
        pub fn to_string_lam_0(p: Obj) -> Obj {
            let p = Position::from_obj(p);
            LString::new(&format!("⟨{}, {}⟩", p.line(), p.column())).into_obj()
        }
    }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "position/derived.rs"]
pub mod derived;
