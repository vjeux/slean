//! spec 015 FR113: where a function's loops lie in the program. A CPU takes instructions by pieces of 64 bytes, and one and the same loop
//! takes up to 40% longer where it lies across one border more between two of them. Where a function begins was the linker's doing alone,
//! so a program could get slower by a change of a function far from its loops, or by another version of the library. Now an object says of
//! a function with loops where it has to begin for these to cross as few borders as they can ([`of`]), and so it does in every program. A piece of
//! which a turn runs only the last few bytes counts like a border: where a jump lands there, or a call returns to there. (Some loops are slower in such
//! places, measured on one AMD CPU. That the piece brings it an instruction or two only is a guess at why.)
//!
//! No code can be wrong by this: a function's bytes stay as they are, and begin a few bytes further on.
#![forbid(unsafe_code)]

use cranelift_codegen::CompiledCode;
use cranelift_codegen::isa::TargetIsa;
use cranelift_module::{
    DataId, FuncId, ModuleDeclarations, ModuleReloc, ModuleRelocTarget, default_libcall_names,
};

/// The pieces by which a CPU takes instructions.
const PIECE: u32 = 64;

/// The longest loop that has a say: what a border costs a longer one is little beside its turn.
const LONGEST: u32 = 512;

/// So near the end of a piece it isn't worth its price where a jump lands or a call returns, if the loop goes on behind it.
const FEW: u32 = 16;

/// Where a function begins: `behind` a multiple of `align`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct Place {
    pub align: u32,
    pub behind: u32,
}

/// What `SLEAN_LOG=places` says of the function `func` of `all`, which is at `place`, as Cranelift made it: how long its `code` is, a hash of
/// that but for what the linker writes, and one of where the linker writes, of which symbol, and how far from there.
pub(super) fn line(
    all: &ModuleDeclarations,
    func: FuncId,
    place: Place,
    code: &CompiledCode,
    linked: &[ModuleReloc],
) -> String {
    let mut bytes = code.code_buffer().to_vec();
    let of = |to: &ModuleRelocTarget| match to {
        ModuleRelocTarget::User { .. } if ModuleDeclarations::is_function(to) => {
            let func = FuncId::from_name(to);
            all.get_function_decl(func).linkage_name(func).into_owned()
        }
        ModuleRelocTarget::User { .. } => {
            let data = DataId::from_name(to);
            all.get_data_decl(data).linkage_name(data).into_owned()
        }
        ModuleRelocTarget::LibCall(f) => default_libcall_names()(*f),
        _ => to.to_string(),
    };
    let mut to: Vec<(u32, String, i64)> = std::iter::zip(code.buffer.relocs(), linked)
        .map(|(r, linked)| (r.offset, of(&linked.name), linked.addend))
        .collect();
    to.sort_unstable();
    for (at, ..) in &to {
        bytes[*at as usize..][..4].fill(0);
    }
    let hash = |bytes: &[u8]| slean_base::hash::hex(&slean_base::hash::digest(bytes));
    let (len, code) = (bytes.len(), hash(&bytes));
    let linked = hash(format!("{to:?}").as_bytes());
    let (name, Place { align, behind }) = (all.get_function_decl(func).linkage_name(func), place);
    format!("{name} {align} {behind} {len} {code} {linked}\n")
}

/// What stands before a function: `int3`, which nobody runs.
pub(super) const NOTHING: u8 = 0xcc;

/// Whether code of `isa` says where it begins: x86-64's in objects for Linux and for Windows. (Code compiled just in time is compiled
/// again where it's hot. A Mac's linker drops the bytes before a function with the function that nobody needs before them.)
pub(super) fn matter(isa: &dyn TargetIsa) -> bool {
    let for_a_mac = isa.triple().binary_format.into_str() == "macho";
    isa.name() == "x64" && isa.flags().is_pic() && !for_a_mac
}

/// Where the function of the machine code `code` (x86-64), whose blocks begin at `starts` and whose calls return to `returns`, has to begin, a
/// multiple of `least` anyway. `None`: at any such one.
pub(super) fn of(code: &[u8], starts: &[u32], returns: &[u32], least: u32) -> Option<Place> {
    let mut loops = loops(code.len() as u32, starts, &ways(code, starts));
    loops.iter_mut().for_each(|l| l.land(returns));
    if loops.is_empty() {
        return None;
    }
    let cost = |begin: u32| loops.iter().map(|l| l.cost(begin)).sum::<u64>();
    let costs: Vec<u64> = (0..PIECE).map(cost).collect();
    // (the first of the best ones: it takes the least room)
    let aligns = [8, 16, 32, PIECE].into_iter().filter(|a| *a >= least);
    let places = aligns.flat_map(|align| {
        let behind = (0..align).step_by(least as usize);
        behind.map(move |behind| Place { align, behind })
    });
    places.min_by_key(|p| {
        let begins = (p.behind..PIECE).step_by(p.align as usize);
        begins.map(|b| costs[b as usize]).max()
    })
}

/// A way from one block to another, by where they begin.
type Way = (u32, u32);

/// A loop with no other one in it.
struct Loop {
    from: u32,
    to: u32,
    blocks: Vec<Block>,
    /// Where a turn goes on from somewhere else: where a jump lands or a call returns, and how often on [`ONCE`] turns.
    lands: Vec<(u32, u64)>,
}

/// A block of a loop, how often it's run on [`ONCE`] turns, and how often that is by going on from the block before it.
struct Block {
    from: u32,
    to: u32,
    runs: u64,
    goes_on: u64,
}

/// One turn. (Each way that a turn may take is as frequent as the others.)
const ONCE: u64 = 1 << 16;

impl Loop {
    /// Finds out where a turn lands. `returns`: where the function's calls return to.
    fn land(&mut self, returns: &[u32]) {
        for b in &self.blocks {
            // (what isn't gone on to from the block before it)
            let jumped = b.runs.saturating_sub(b.goes_on);
            let its = returns.iter().filter(|r| (b.from..b.to).contains(r));
            self.lands.push((b.from, jumped));
            self.lands.extend(its.map(|r| (*r, b.runs)));
        }
        self.lands.retain(|l| l.1 > 0);
    }

    /// What the borders cost that it crosses on a turn where the function begins at `begin`: one of them as much as the loop is short.
    fn cost(&self, begin: u32) -> u64 {
        let piece = |at: u32| (begin + at) / PIECE;
        let crossed = |b: &Block| {
            let is_new = (begin + b.from).is_multiple_of(PIECE);
            b.runs * u64::from(piece(b.to - 1) - piece(b.from)) + u64::from(is_new) * b.goes_on
        };
        // (of a piece that the loop goes on from into the next one)
        let few = |(at, _): &&(u32, u64)| {
            let left = PIECE - (begin + at) % PIECE;
            left < FEW && at + left < self.to
        };
        let landed = self.lands.iter().filter(few).map(|l| l.1).sum::<u64>();
        let crossed = self.blocks.iter().map(crossed).sum::<u64>() + landed;
        crossed * u64::from(LONGEST) / u64::from(self.to - self.from)
    }
}

/// The loops that have no other one in them of a function of `size` bytes with these blocks and ways.
fn loops(size: u32, starts: &[u32], ways: &[Way]) -> Vec<Loop> {
    let next = |from: u32| starts[starts.partition_point(|s| *s <= from)..].first();
    let end = |from: u32| next(from).copied().unwrap_or(size);
    let back = ways.iter().filter(|(from, to)| to <= from);
    let mut back: Vec<Way> = back.map(|&(from, to)| (to, end(from))).collect();
    // (the last head first, so that a loop comes before those that it's in; and of the ways back to a head the nearest)
    back.sort_unstable_by_key(|&(head, end)| (std::cmp::Reverse(head), end));
    back.dedup_by_key(|way| way.0);
    let mut found: Vec<Loop> = Vec::new();
    for (head, to) in back {
        if to - head > LONGEST || found.iter().any(|l| l.to <= to) {
            continue;
        }
        let its =
            &starts[starts.partition_point(|s| *s < head)..starts.partition_point(|s| *s < to)];
        let block = |&from: &u32| Block {
            from,
            to: end(from),
            runs: 0,
            goes_on: 0,
        };
        let mut blocks: Vec<Block> = its.iter().map(block).collect();
        blocks[0].runs = ONCE;
        let mut turns = 0;
        for i in 0..blocks.len() {
            let (from, runs) = (blocks[i].from, blocks[i].runs);
            // (a way out of the loop is a seldom one)
            let stays =
                |&&(_, to): &&Way| to == head || to > from && its.binary_search(&to).is_ok();
            let its_ways = ways[ways.partition_point(|w| w.0 < from)..].iter();
            let stay: Vec<&Way> = its_ways.take_while(|w| w.0 == from).filter(stays).collect();
            for &&(_, to) in &stay {
                let runs = runs / stay.len() as u64;
                if to == head {
                    turns += runs;
                    continue;
                }
                let at = its.partition_point(|s| *s < to);
                blocks[at].runs += runs;
                if at == i + 1 {
                    blocks[at].goes_on += runs;
                }
            }
        }
        // (none comes back: a cold block stands behind the others and jumps back to where it's gone on, which is no loop)
        if turns > 0 {
            found.push(Loop {
                from: head,
                to,
                blocks,
                lands: Vec::new(),
            });
        }
    }
    found
}

/// The ways between the blocks that begin at `starts`, by the jumps at their ends, in order. (Cranelift's own list of them is wrong where a
/// function has cold blocks.) What is no jump of Cranelift's is taken to go on to the next block.
fn ways(code: &[u8], starts: &[u32]) -> Vec<Way> {
    let mut all = Vec::new();
    for (k, &from) in starts.iter().enumerate() {
        let next = starts.get(k + 1).copied();
        let its = &code[from as usize..next.map_or(code.len(), |n| n as usize)];
        // to where the number at `at` says, counted from `base`. (None out of the function: 0 stands where the linker writes one)
        let way = |base: usize, at: usize| {
            let by = i32::from_le_bytes(its[at..at + 4].try_into().ok()?);
            let to = u32::try_from(i64::from(from) + base as i64 + i64::from(by)).ok()?;
            (by != 0 && starts.binary_search(&to).is_ok()).then_some((from, to))
        };
        let (mut end, mut goes_on) = (its.len(), true);
        // `jmp`, before it `jcc`
        if let [.., 0xe9, _, _, _, _] = its {
            all.extend(way(end, end - 4));
            (end, goes_on) = (end - 5, false);
        }
        while let [.., 0x0f, 0x80..=0x8f, _, _, _, _] = its[..end]
            && let Some(way) = way(end, end - 4)
        {
            all.push(way);
            end -= 6;
        }
        // `jmp *%r`: by the table behind it, of numbers counted from its beginning
        let is_jump = |at: &usize| its[at - 2] == 0xff && its[at - 1] & 0xf8 == 0xe0;
        if goes_on && let Some(table) = (2..=end).rev().step_by(4).find(is_jump) {
            goes_on = false;
            all.extend((table..end).step_by(4).filter_map(|at| way(table, at)));
        }
        // `pop %rbp; ret`, and `ud2`
        if goes_on && !matches!(its, [.., 0x5d, 0xc3] | [.., 0x0f, 0x0b]) {
            all.extend(next.map(|next| (from, next)));
        }
    }
    all.sort_unstable();
    all.dedup();
    all
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A function's code of blocks, each of so many bytes and with a jump at its end.
    enum End {
        /// Goes on to the next block.
        Next,
        /// `jmp` there.
        Jump(usize),
        /// `jcc` there, or on to the next block.
        Or(usize),
        /// `jcc` there, else `jmp` there.
        Either(usize, usize),
        /// `jmp *%rax` by a table of these.
        Table(&'static [usize]),
        Return,
    }
    use End::*;

    fn code(blocks: &[(usize, End)]) -> (Vec<u8>, Vec<u32>) {
        let long = |end: &End| match end {
            Next => 0,
            Jump(_) => 5,
            Or(_) => 6,
            Either(..) => 11,
            Table(to) => 2 + 4 * to.len(),
            Return => 2,
        };
        let mut starts = vec![0u32];
        for (len, _) in blocks {
            starts.push(starts.last().unwrap() + *len as u32);
        }
        let mut code: Vec<u8> = Vec::new();
        for (k, (len, end)) in blocks.iter().enumerate() {
            code.resize(starts[k] as usize + len - long(end), 0x90);
            let to = |code: &Vec<u8>, block: usize, from: usize| {
                (starts[block] as i32 - (code.len() + from) as i32).to_le_bytes()
            };
            match end {
                Next => {}
                Jump(b) => {
                    code.push(0xe9);
                    code.extend(to(&code, *b, 4));
                }
                Or(b) => {
                    code.extend([0x0f, 0x84]);
                    code.extend(to(&code, *b, 4));
                }
                Either(b, or) => {
                    code.extend([0x0f, 0x8c]);
                    code.extend(to(&code, *b, 4));
                    code.push(0xe9);
                    code.extend(to(&code, *or, 4));
                }
                Table(all) => {
                    code.extend([0xff, 0xe0]);
                    let table = code.len() as i32;
                    all.iter()
                        .for_each(|b| code.extend((starts[*b] as i32 - table).to_le_bytes()));
                }
                Return => code.extend([0x5d, 0xc3]),
            }
        }
        starts.pop();
        (code, starts)
    }

    fn found(blocks: &[(usize, End)]) -> Vec<(u32, u32)> {
        let (code, starts) = code(blocks);
        let all = loops(code.len() as u32, &starts, &ways(&code, &starts));
        all.iter().map(|l| (l.from, l.to)).collect()
    }

    /// spec 015 FR113: where a block goes on to is read off the jumps at its end.
    #[test]
    fn a_blocks_ways_are_its_jumps() {
        let (code, starts) = code(&[
            (20, Or(3)),
            (16, Table(&[2, 0, 4])),
            (10, Next),
            (30, Either(1, 0)),
            (9, Return),
            (9, Jump(2)),
        ]);
        let at = |k: usize| starts[k];
        let mut all = vec![
            (at(0), at(1)),
            (at(0), at(3)),
            (at(1), at(2)),
            (at(1), at(0)),
            (at(1), at(4)),
            (at(2), at(3)),
            (at(3), at(1)),
            (at(3), at(0)),
            (at(5), at(2)),
        ];
        all.sort_unstable();
        assert_eq!(ways(&code, &starts), all);
    }

    /// The loops that count: with no other one in them, short enough, and run by a way back to their head.
    #[test]
    fn a_loop_is_run_again_and_has_no_other_in_it() {
        // one, and one in another
        assert_eq!(found(&[(20, Next), (30, Or(1)), (9, Return)]), [(20, 50)]);
        let two = [
            (20, Next),
            (10, Next),
            (30, Or(2)),
            (12, Or(1)),
            (9, Return),
        ];
        assert_eq!(found(&two), [(30, 60)]);
        // a cold block behind the others that jumps back to where it's gone on: no turn of anything
        let cold = [(20, Or(3)), (30, Next), (9, Return), (15, Jump(1))];
        assert_eq!(found(&cold), []);
        // with a cold block of its own that goes on in the loop: up to the way back that's nearest
        let own = [
            (20, Next),
            (30, Or(4)),
            (12, Or(1)),
            (9, Return),
            (15, Jump(2)),
        ];
        assert_eq!(found(&own), [(20, 62)]);
        assert_eq!(found(&[(20, Next), (513, Or(1)), (9, Return)]), []);
        assert_eq!(found(&[(20, Next), (512, Or(1)), (9, Return)]), [(20, 532)]);
        assert_eq!(found(&[(20, Or(1)), (9, Return)]), []);
    }

    /// Where the function begins its loop crosses the fewest borders, for the least room.
    #[test]
    fn a_function_begins_where_its_loop_lies_well() {
        let place = |blocks: &[(usize, End)], least: u32| {
            let (code, starts) = code(blocks);
            of(&code, &starts, &[], least).map(|p| (p.align, p.behind))
        };
        let crossed = |from: u32, len: u32, (align, behind): (u32, u32)| {
            let begins = (behind..PIECE).step_by(align as usize);
            let pieces = begins.map(|b| (b + from + len - 1) / PIECE - (b + from) / PIECE);
            pieces.max().unwrap()
        };
        assert_eq!(place(&[(20, Next), (9, Return)], 1), None);
        // of every length, at every distance from the function's beginning, whatever the function needs itself
        for least in [1, 8, 16] {
            for len in [12, 33, 60, 64, 65, 100, 200] {
                for from in 1..130 {
                    let blocks = [(from, Next), (len, Or(1)), (9, Return)];
                    let (from, len) = (from as u32, len as u32);
                    let at = place(&blocks, least).unwrap();
                    assert!(at.0 >= least && at.1 % least == 0 && at.1 < at.0);
                    // (as few as at any place that this function may have)
                    let places = (0..PIECE).step_by(least as usize);
                    let few = places
                        .map(|b| crossed(from, len, (PIECE, b)))
                        .min()
                        .unwrap();
                    assert_eq!(crossed(from, len, at), few, "{from} {len} {least}: {at:?}");
                }
            }
        }
        // a multiple of 8 is enough for a loop of 12 bytes that begins on one: no room is given away
        assert_eq!(
            place(&[(8, Next), (8, Or(1)), (9, Return)], 1),
            Some((8, 0))
        );
    }

    /// spec 015 FR113: of the places where a loop crosses as few borders one is taken where no jump lands and no call returns right before a
    /// border.
    #[test]
    fn a_turn_begins_nothing_right_before_a_border() {
        for (from, len) in [(20, 100), (41, 113), (54, 100), (7, 70)] {
            // a loop with a call in it that returns to any place
            let blocks = [(from as usize, Next), (len as usize, Or(1)), (9, Return)];
            let (code, starts) = code(&blocks);
            let begins = |p: Place| (p.behind..PIECE).step_by(p.align as usize);
            let borders = |begin: u32| (begin + from + len - 1) / PIECE - (begin + from) / PIECE;
            let few = (0..PIECE).map(borders).min();
            for back in from + 1..from + len - 6 {
                let p = of(&code, &starts, &[back], 1).unwrap();
                for begin in begins(p) {
                    assert_eq!(Some(borders(begin)), few, "{from} {len} {back}: {p:?}");
                    for at in [from, back] {
                        let left = PIECE - (begin + at) % PIECE;
                        let is_last = at + left >= from + len;
                        assert!(left >= FEW || is_last, "{from} {len} {back}: {p:?}");
                    }
                }
            }
        }
    }

    /// Of a loop's blocks one that every turn runs counts for more than one that every other does.
    #[test]
    fn what_runs_more_often_counts_for_more() {
        // head 30, then 20 or 20, then 10 and back
        let blocks = [
            (3, Next),
            (30, Or(3)),
            (20, Jump(4)),
            (20, Next),
            (10, Or(1)),
            (9, Return),
        ];
        let (code, starts) = code(&blocks);
        let all = loops(code.len() as u32, &starts, &ways(&code, &starts));
        let runs: Vec<u64> = all[0].blocks.iter().map(|b| b.runs).collect();
        assert_eq!(runs, [ONCE, ONCE / 2, ONCE / 2, ONCE]);
        let goes_on: Vec<u64> = all[0].blocks.iter().map(|b| b.goes_on).collect();
        assert_eq!(goes_on, [0, ONCE / 2, 0, ONCE / 2]);
        // 80 bytes in two pieces: the border lies where only half the turns come by
        let place = of(&code, &starts, &[], 1).unwrap();
        let border = PIECE - (place.behind + 3) % PIECE;
        assert_eq!(place.align, PIECE);
        assert!((30..=70).contains(&border), "{place:?}: {border}");
    }
}
