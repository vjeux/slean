//! Lean/Data/Position.lean: positions and file maps (`FileMap.positions` holds the byte position
//! of each line's start, then the end of the file).

use lean_obj::{LArray, LString, Nat, Value};
use lean_types::init::prelude::PosRaw;
use lean_types::lean::data::position::{FileMap, FileMapApi, Position, PositionApi};

fn nat(n: usize) -> Nat {
    Nat::from_u64(n as u64)
}

/// A raw position's byte index (`String.Pos.Raw` is its `byteIdx`).
fn byte(p: &PosRaw) -> usize {
    Nat::cast_ref(p.as_obj())
        .to_u64()
        .map_or(usize::MAX, |n| n as usize)
}

fn pos(n: usize) -> PosRaw {
    PosRaw::from_obj(nat(n).into_obj())
}

/// `String.Pos.Raw.next s i`: past the character starting at `i`; one byte when no character
/// starts there (`get` returns the default character, one byte).
fn next(s: &[u8], i: usize) -> usize {
    let at_boundary = i < s.len() && (s[i] & 0xC0) != 0x80;
    if !at_boundary {
        return i + 1;
    }
    let len = match s[i] {
        b if b < 0x80 => 1,
        b if b >= 0xF0 => 4,
        b if b >= 0xE0 => 3,
        _ => 2,
    };
    i + len
}

/// `Position.lt a b`: lexicographic on line, then column.
pub fn lt(a: Position, b: Position) -> bool {
    (a.line(), a.column()) < (b.line(), b.column())
}
/// `FileMap.getLastLine fmap`: `positions.size - 1`.
pub fn get_last_line(fmap: &FileMap) -> Nat {
    nat(fmap.positions().len().saturating_sub(1))
}
/// `FileMap.getLine fmap x`: `min (x + 1) fmap.getLastLine`.
pub fn get_line(fmap: &FileMap, x: &Nat) -> Nat {
    let a = x.add(&nat(1));
    let b = get_last_line(fmap);
    if a <= b { a } else { b }
}
/// `FileMap.ofString s`: the start of each line, then the end.
pub fn of_string(s: LString) -> FileMap {
    let bytes = s.as_str().as_bytes();
    let mut ps = vec![pos(0)];
    let mut i = 0;
    while i < bytes.len() {
        let c = bytes[i];
        i = next(bytes, i);
        if c == b'\n' {
            ps.push(pos(i));
        }
    }
    ps.push(pos(i));
    FileMap::mk(s, LArray::from_vec(ps))
}
/// `String.toFileMap s`.
pub fn string_to_file_map(s: LString) -> FileMap {
    of_string(s)
}
/// `FileMap.toPosition fmap pos`: the line by binary search, the column in characters.
pub fn to_position(fmap: FileMap, p: &PosRaw) -> Position {
    let src = fmap.source().as_str().as_bytes();
    // The line starts are read in place: copying them was O(lines) per call.
    let positions = fmap.positions();
    let n = positions.len();
    let at = |i: usize| byte(positions.get(i).expect("FileMap: a position index"));
    let target = byte(p);
    if n >= 2 && target <= at(n - 1) {
        let to_column = |mut i: usize| {
            let mut c = 0u64;
            while !(i == target || i >= src.len()) {
                i = next(src, i);
                c += 1;
            }
            Nat::from_u64(c)
        };
        let (mut b, mut e) = (0usize, n - 1);
        loop {
            if e == b + 1 {
                return Position::mk(get_line(&fmap, &nat(b)), to_column(at(b)));
            }
            let m = (b + e) / 2;
            if target == at(m) {
                return Position::mk(get_line(&fmap, &nat(m)), nat(0));
            } else if target > at(m) {
                b = m;
            } else {
                e = m;
            }
        }
    } else if n == 0 {
        Position::mk(nat(0), nat(0))
    } else {
        // `ps.back!.byteDistance pos`: the truncated difference of the byte indices.
        let last = at(n - 1);
        Position::mk(get_last_line(&fmap), nat(target.saturating_sub(last)))
    }
}
/// `FileMap.lineStart map line`: the start of (1-based) line `line`, else the last position.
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
/// the end, 0 for an empty map), advanced by `pos.column` characters, stopping at the end (an
/// invalid line start panics through the original's `String.pos!`).
pub fn of_position(text: &FileMap, p: Position) -> PosRaw {
    let positions = text.positions();
    let line = p.line().to_u64().map_or(usize::MAX, |n| n as usize);
    let col_pos = if line.saturating_sub(1) < positions.len() {
        byte(positions.get(line.saturating_sub(1)).expect("in range"))
    } else if positions.len() == 0 {
        0
    } else {
        byte(positions.get(positions.len() - 1).expect("nonempty"))
    };
    let src = text.source().as_str();
    if !src.is_char_boundary(col_pos.min(src.len())) || col_pos > src.len() {
        return crate::exports::lean_data_position::originals::of_position(text, p);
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
