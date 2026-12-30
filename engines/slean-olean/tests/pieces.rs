//! spec 017 FR85: a module's file written in pieces, on several threads, beside official Lean's own files and beside bytes that are worked out
//! here by hand. In a process of its own, with four threads: every array is cut, thousands of times.

use slean_olean::Image;
use slean_olean::writer::{Child, Compactor, Cut, Node, ObjGraph, Shared, recompact_cut};
use std::collections::HashSet;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

/// spec 017 FR85: official Lean's own files come out byte for byte where every array of theirs is written in pieces, in however many. (Equal big
/// numbers are one in what's written so: these modules have none twice.)
#[test]
fn a_file_in_pieces_is_leans() {
    slean_base::concurrency::set_budget(4);
    let stock = slean_test_env::stock_toolchain().unwrap_or_else(|e| panic!("{e}"));
    let lib = stock.join("lib/lean");
    for m in ["Init/Core", "Init/Data/Nat/Basic", "Init/Omega/Int"] {
        let img = Image::open_module(&lib.join(m).with_extension("olean")).unwrap();
        for (pieces, room) in [(2, NO_END), (7, NO_END), (1000, NO_END), (5, 1 << 14)] {
            let out = recompact_cut(&img, true, Cut::Always(pieces, room)).unwrap();
            for (part, new) in img.parts().iter().zip(&out) {
                let same = part.bytes() == new.as_slice();
                assert!(same, "{} in {pieces} pieces", part.path().display());
            }
        }
    }
}

/// As many bytes as pieces like.
const NO_END: usize = 1 << 40;

/// Objects of every kind that a file can have, as they are in memory: many of them equal, and held by many.
struct Many {
    nodes: Vec<(u8, Vec<Child<usize>>, Vec<u8>)>,
    /// Which are left to the one thread.
    alone: HashSet<usize>,
    held: Vec<usize>,
    /// How many were read as several threads read them.
    by_many: AtomicUsize,
    /// How often somebody asked what one is: a walk without an end is found by that.
    asked: AtomicUsize,
}

impl Many {
    /// `n` objects by the numbers that come after `seed`, the last one an array that holds the most of them.
    fn new(n: usize, seed: u64, alone: bool) -> Many {
        let mut x = seed;
        let mut next = move |below: usize| {
            x = x
                .wrapping_mul(0x5851_F42D_4C95_7F2D)
                .wrapping_add(0x1405_7B7E_F767_814F);
            (x >> 33) as usize % below
        };
        let mut nodes = Vec::new();
        let mut left = HashSet::new();
        for i in 0..n {
            let kind = if i < 8 { 3 } else { next(9) as u8 };
            // (few numbers, so that equal ones come often, by other ways)
            let mut child = |below: usize| match next(5) {
                0 => Child::Scalar(next(4) as u64 * 2 + 1),
                1 => Child::Obj(next(below.min(8))),
                _ => Child::Obj(below - 1 - next(below.min(30))),
            };
            let holds: Vec<_> = match kind {
                0 | 1 => (0..2).map(|_| child(i)).collect(),
                2 => (0..i % 6).map(|_| child(i)).collect(),
                7 | 8 => vec![child(i)],
                _ => vec![],
            };
            let bytes = vec![next(3) as u8; 1 + next(3)];
            if alone && next(400) == 0 {
                left.insert(i);
            }
            nodes.push((kind, holds, bytes));
        }
        let all = (0..n).filter(|i| i % 3 != 1).map(Child::Obj).collect();
        nodes.push((2, all, vec![]));
        Many::of(nodes, left)
    }

    fn of(nodes: Vec<(u8, Vec<Child<usize>>, Vec<u8>)>, alone: HashSet<usize>) -> Many {
        let mut held = vec![0; nodes.len()];
        for c in nodes.iter().flat_map(|n| &n.1) {
            if let Child::Obj(i) = c {
                held[*i] += 1;
            }
        }
        Many {
            nodes,
            alone,
            held,
            by_many: Default::default(),
            asked: Default::default(),
        }
    }

    /// The file by one walk or in pieces, its root's word first, and how many bytes the pieces held at most.
    fn file(&self, cut: Cut) -> (Vec<u8>, usize) {
        self.file_if_any(cut).unwrap()
    }

    fn file_if_any(&self, cut: Cut) -> slean_olean::Result<(Vec<u8>, usize)> {
        let mut c = Compactor::new(BASE);
        c.share_mpz = true;
        c.cut = cut;
        c.alloc(8);
        let root = c.compact(self, Child::Obj(self.nodes.len() - 1))?;
        let mut file = c.data().to_vec();
        file[..8].copy_from_slice(&root.to_le_bytes());
        Ok((file, c.held_by_pieces))
    }
}

impl ObjGraph for Many {
    type Id = usize;
    fn node(&self, i: usize) -> slean_olean::Result<Node<'_, usize>> {
        let asked = self.asked.fetch_add(1, Relaxed);
        assert!(asked < 1_000_000, "a walk without an end");
        let (kind, holds, bytes) = &self.nodes[i];
        let limbs = || bytes.iter().map(|b| u64::from(*b)).collect();
        Ok(match kind {
            0 | 1 => Node::Ctor {
                tag: *kind,
                fields: holds.clone(),
                scalars: if *kind == 0 {
                    &[]
                } else {
                    &[0, 0, 0, 0, 0, 0, 7, 0]
                },
            },
            2 => Node::Array(holds.clone()),
            3 => Node::String(bytes, bytes.len() as u64),
            4 => Node::Mpz(bytes[0] == 1, limbs()),
            5 => Node::ScalarArray(1, bytes),
            6 => Node::Mpz(false, vec![9; bytes.len()]),
            7 => Node::Thunk(holds[0]),
            8 => Node::Task(holds[0]),
            _ => Node::Ref(holds[0]),
        })
    }
    fn held_once(&self, i: usize) -> bool {
        self.held[i] == 1
    }
    fn shared(&self) -> Option<&dyn Shared<Id = usize>> {
        Some(self)
    }
}

impl Shared for Many {
    type Id = usize;
    fn plain(&self, i: usize) -> slean_olean::Result<Option<Node<'_, usize>>> {
        self.by_many.fetch_add(1, Relaxed);
        Ok((!self.alone.contains(&i) && self.nodes[i].0 != 9)
            .then(|| self.node(i))
            .transpose()?)
    }
    fn held_once(&self, i: usize) -> bool {
        self.held[i] == 1
    }
    fn size(&self, i: usize) -> usize {
        let (_, holds, bytes) = &self.nodes[i];
        32 + 8 * holds.len() + bytes.len()
    }
}

const BASE: u64 = 0x1000_0000;

/// What Lean's compactor writes for `graph`, worked out here from what it does (`src/runtime/compact.cpp`), with equal big numbers once: each
/// object after all that it holds, unless its bytes are there. No table, and nothing of the writer's.
fn as_one_walk_writes(graph: &Many, base: u64) -> Vec<u8> {
    fn visit(
        g: &Many,
        i: usize,
        base: u64,
        buf: &mut Vec<u8>,
        at: &mut Vec<(usize, usize)>,
        done: &mut [u64],
    ) {
        if done[i] != 0 {
            return;
        }
        let mut held = Vec::new();
        for c in &g.nodes[i].1 {
            if let Child::Obj(c) = c {
                visit(g, *c, base, buf, at, done);
            }
        }
        for c in &g.nodes[i].1 {
            held.push(match c {
                Child::Scalar(w) => *w,
                Child::Obj(c) => done[*c],
            });
        }
        let mut o: Vec<u8> = Vec::new();
        let mut words = |ws: &[u64]| ws.iter().for_each(|w| o.extend(w.to_le_bytes()));
        let head = |size: usize, other: u8, tag: u8| {
            u64::from_le_bytes([0, 0, 0, 0, size as u8, (size >> 8) as u8, other, tag])
        };
        let here = base + buf.len() as u64;
        match g.node(i).unwrap() {
            Node::Ctor {
                tag,
                fields,
                scalars,
            } => {
                words(&[head(
                    8 + 8 * fields.len() + scalars.len(),
                    fields.len() as u8,
                    tag,
                )]);
                words(&held);
                o.extend(scalars);
            }
            Node::Array(v) => {
                words(&[head(1, 0, 246), v.len() as u64, v.len() as u64]);
                words(&held);
            }
            Node::ScalarArray(e, d) => {
                words(&[head(1, e, 248), d.len() as u64, d.len() as u64]);
                o.extend(d);
            }
            Node::String(b, n) => {
                words(&[head(1, 0, 249), b.len() as u64 + 1, b.len() as u64 + 1, n]);
                o.extend(b);
                o.push(0);
            }
            Node::Mpz(neg, l) => {
                let (n, sign) = (l.len() as i32, if neg { -1 } else { 1 });
                let counts = (n as u32 as u64) | ((sign * n) as u32 as u64) << 32;
                // (what tells two apart: the file has the address of its own limbs in between)
                words(&[head(24 + 8 * l.len(), 0, 250), counts, 0]);
                words(&l);
            }
            Node::Thunk(_) => {
                words(&[head(24, 0, 251)]);
                words(&[held[0], 0]);
            }
            Node::Task(_) => {
                words(&[head(24, 0, 252)]);
                words(&[held[0], 0]);
            }
            _ => unreachable!(),
        }
        o.resize(o.len().next_multiple_of(8), 0);
        let big = o[7] == 250;
        let same = |&&(a, n): &&(usize, usize)| {
            let mut there = buf[a..a + n].to_vec();
            if there[7] == 250 {
                there[16..24].fill(0);
            }
            there == o
        };
        let there = at.iter().find(same).map(|f| f.0);
        done[i] = base
            + there.unwrap_or_else(|| {
                let a = buf.len();
                if big {
                    o[16..24].copy_from_slice(&(here + 24).to_le_bytes());
                }
                at.push((a, o.len()));
                buf.extend(&o);
                a
            }) as u64;
    }
    let (mut buf, root) = (vec![0; 8], graph.nodes.len() - 1);
    let mut done = vec![0; root + 1];
    visit(graph, root, base, &mut buf, &mut Vec::new(), &mut done);
    buf[..8].copy_from_slice(&done[root].to_le_bytes());
    buf
}

/// spec 017 FR85: whatever is held by whom, whatever is left to the one thread, and however little the pieces may hold, a file in pieces has the
/// bytes of the one that one walk writes, which are worked out here by hand. And the pieces hold what they may, but for the last object of each.
#[test]
fn a_file_in_pieces_has_the_bytes_of_one_walk() {
    let (mut in_pieces, mut left) = (0, 0);
    for seed in 0..120 {
        // (which thread has which piece is another matter: every eighth graph tries that, the others start none)
        slean_base::concurrency::set_budget(if seed % 8 == 0 { 4 } else { 1 });
        let graph = Many::new(8 + seed as usize * 9, seed, seed % 3 == 0);
        let want = as_one_walk_writes(&graph, BASE);
        assert!(graph.file(Cut::Never) == (want.clone(), 0), "seed {seed}");
        for pieces in [1, 2, 5, 64] {
            for room in [NO_END, 20_000, 2_000, 300, 0] {
                graph.by_many.store(0, Relaxed);
                let (file, held) = graph.file(Cut::Always(pieces, room));
                assert!(file == want, "seed {seed}, {pieces} pieces, {room} bytes");
                assert!(
                    held <= room + pieces * 2_000,
                    "{held} of {room} bytes, {pieces} pieces"
                );
                in_pieces += graph.by_many.load(Relaxed);
                left += graph.alone.len();
            }
        }
    }
    assert!(in_pieces > 100_000 && left > 100, "{in_pieces} {left}");
}

/// spec 017 FR1: whoever writes a file finds an object that holds itself, and says so: a thunk, a task or a cell, by itself or by way of another one, at once or
/// at the end of a long list, on one thread and in pieces. A list as long that ends otherwise is written. (Dec 29, 2026: the walk went on until the memory was full.)
#[test]
fn an_object_that_holds_itself_is_no_file_s() {
    slean_base::concurrency::set_budget(4);
    for (kind, deep) in [7, 8, 9]
        .map(|k| [0, 1, 62, 63, 64, 5000].map(|n| (k, n)))
        .as_flattened()
    {
        for (first, holds_itself) in [(0, true), (1, true), (2, false)] {
            let end = |of: usize| (*kind, vec![Child::Obj(of)], vec![]);
            // (the first holds itself, the second, which holds it, or a text)
            let mut nodes = vec![end(first), end(0), (3, vec![], vec![b'a'])];
            nodes.extend((0..*deep).map(|i| {
                let below = if i == 0 { 0 } else { 2 + i };
                (0, vec![Child::Scalar(1), Child::Obj(below)], vec![])
            }));
            // (an array with it among others)
            let it = if *deep == 0 { 0 } else { nodes.len() - 1 };
            let others = nodes.len();
            nodes.extend((0..40).map(|i| (3, vec![], vec![b'b', i])));
            let all = (0..40).map(|i| Child::Obj(if i == 25 { it } else { others + i }));
            nodes.push((2, all.collect(), vec![]));
            let graph = Many::of(nodes, HashSet::new());
            for cut in [Cut::Never, Cut::Always(5, NO_END), Cut::Always(5, 300)] {
                graph.asked.store(0, Relaxed);
                let what = format!("kind {kind}, {deep} deep, holds {first}");
                match graph.file_if_any(cut) {
                    Err(e) if holds_itself => {
                        let said = e.to_string();
                        let is_it =
                            said.starts_with("an object that holds itself cannot be compacted.");
                        assert!(is_it, "{what}: {said}");
                    }
                    file => assert!(!holds_itself && file.is_ok(), "{what}"),
                }
            }
        }
    }
}
