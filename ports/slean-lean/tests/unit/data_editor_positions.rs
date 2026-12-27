//! spec 023 FR2: an editor's positions in a text, which `.ilean` files are made of, each found from the one that was asked for before it.

use lean_obj::{LArray, LByteArray, LString, Nat, Value};
use lean_types::init::prelude::PosRaw;
use lean_types::lean::data::lsp::basic_aux::{Position as LspPosition, PositionApi};
use lean_types::lean::data::position::{FileMap, FileMapApi};
use slean_lean::data::data::lsp_utf16::{Positions, lean_pos_to_lsp_pos, utf8_pos_to_lsp_pos};
use slean_lean::data::data::position::{of_string, to_position};

fn pos(n: usize) -> PosRaw {
    PosRaw::from_obj(Nat::from_u64(n as u64).into_obj())
}

fn shown(p: LspPosition) -> (Nat, Nat) {
    (p.line().clone(), p.character().clone())
}

/// `FileMap.utf8PosToLspPos text p` by its definition, which goes over the line twice.
fn by_definition(text: &FileMap, p: usize) -> (Nat, Nat) {
    shown(lean_pos_to_lsp_pos(
        text.clone(),
        to_position(text.clone(), &pos(p)),
    ))
}

/// spec 023 FR2: whichever position was asked for before, in a character's middle and past the end, too.
#[test]
fn a_position_found_from_another_one_is_the_same() {
    let of = |s: &str| of_string(LString::new(s));
    let mut texts: Vec<(FileMap, usize)> =
        ["", "a", "\n", "𝔸", "a𝔸é∀b\n\n𝔸𝔸c\r\n∀∀", "é\n", "aé𝔸\n\n"]
            .iter()
            .map(|s| (of(s), s.len()))
            .collect();
    // (lines that begin inside of characters, out of order, past the end, and none)
    let s = "é𝔸a∀";
    for starts in [
        &[][..],
        &[3],
        &[1, 4],
        &[0, 3, 5, 9],
        &[0, 6, 2, 9],
        &[2, 2, 2],
        &[0, 30],
        &[7, 0],
    ] {
        let starts = starts.iter().map(|&i| pos(i)).collect();
        texts.push((
            FileMap::mk(LString::new(s), LArray::from_vec(starts)),
            s.len(),
        ));
    }
    // (strings that are no texts, which `unsafe` code makes)
    let bytes = [
        &[0xf0, 0x9d, 0x80, 0xf0, 0x9d, 0x94, 0xb8, 0x78, 0x79, 0x7a][..],
        &[0x80, 0x61, 0xe2, 0x88, 0x0a, 0xf0, 0x9d, 0x62, 0xc3],
    ];
    for bytes in bytes {
        let s = slean_rt::string::from_utf8_unchecked(LByteArray::from_slice(bytes));
        texts.push((of_string(s), bytes.len()));
    }
    for (text, len) in &texts {
        let places = || 0..len + 3;
        for (a, b) in places().flat_map(|a| places().map(move |b| (a, b))) {
            let mut positions = Positions::of(text);
            for p in [a, b, a] {
                assert_eq!(
                    shown(positions.at(&pos(p))),
                    by_definition(text, p),
                    "{a} {b}"
                );
            }
        }
        for p in places() {
            assert_eq!(
                shown(utf8_pos_to_lsp_pos(text.clone(), &pos(p))),
                by_definition(text, p)
            );
        }
    }
}

/// spec 023 FR2: very many places in one very long line take time in proportion to the line, not to it once for each. (Going over the line for each of
/// these takes some minutes.)
#[test]
fn many_places_in_one_line_take_little() {
    let line = "x𝔸 ".repeat(500_000);
    let text = of_string(LString::new(&line));
    let start = std::time::Instant::now();
    let mut positions = Positions::of(&text);
    for i in 0..500_000 {
        // (a tree's node comes after those in it, which are behind where it begins)
        let (from, to) = (6 * i, 6 * (i + 3).min(500_000));
        assert_eq!(
            shown(positions.at(&pos(from))),
            (Nat::small(0), Nat::small(4 * i))
        );
        assert_eq!(
            shown(positions.at(&pos(to))),
            (Nat::small(0), Nat::small(to / 6 * 4))
        );
    }
    assert!(start.elapsed().as_secs() < 30, "{:?}", start.elapsed());
}
