//! spec 017 FR85: how much memory a module's file takes that's written in pieces, by an allocator that counts, beside one walk's. In a process
//! of its own: nobody else takes its threads or its memory.

use slean_olean::Result;
use slean_olean::writer::{Child, Compactor, Cut, Node, ObjGraph, Shared};
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

struct Counted;

static NOW: AtomicUsize = AtomicUsize::new(0);
static MOST: AtomicUsize = AtomicUsize::new(0);

// SAFETY: the system's allocator, asked for what it's asked for.
unsafe impl GlobalAlloc for Counted {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        MOST.fetch_max(NOW.fetch_add(l.size(), Relaxed) + l.size(), Relaxed);
        // SAFETY: as this one's caller says.
        unsafe { System.alloc(l) }
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        NOW.fetch_sub(l.size(), Relaxed);
        // SAFETY: as this one's caller says.
        unsafe { System.dealloc(p, l) }
    }
}

#[global_allocator]
static ALLOCATOR: Counted = Counted;

/// Objects by number: a text, or a pair of two, or, last, the array.
#[derive(Default)]
struct Objects {
    texts: Vec<String>,
    all: Vec<(u32, Vec<Child<usize>>)>,
    held: Vec<u32>,
    /// From which text on they're left to the one thread.
    alone: u32,
}

const PAIR: u32 = u32::MAX;
const ARRAY: u32 = u32::MAX - 1;

impl Objects {
    fn add(&mut self, kind: u32, holds: &[usize]) -> usize {
        for &i in holds {
            self.held[i] += 1;
        }
        self.held.push(0);
        let holds = holds.iter().copied().map(Child::Obj).collect();
        self.all.push((kind, holds));
        self.all.len() - 1
    }
    fn text(&mut self) -> usize {
        self.texts.push(format!("text {}", self.texts.len()));
        self.add(self.texts.len() as u32 - 1, &[])
    }
    /// `n` objects that nobody has yet, below one.
    fn term(&mut self, n: usize) -> usize {
        let mut last = self.text();
        for _ in 0..n / 2 {
            let text = self.text();
            last = self.add(PAIR, &[text, last]);
        }
        last
    }
    /// The file, seconds aside: its bytes, and the most memory that was taken for it.
    fn file(&self, cut: Cut) -> (Vec<u8>, usize) {
        let before = NOW.load(Relaxed);
        MOST.store(before, Relaxed);
        let mut c = Compactor::new(0x1000_0000);
        c.share_mpz = true;
        c.cut = cut;
        let root = Child::Obj(self.all.len() - 1);
        c.compact_root(self, root).unwrap();
        let most = MOST.load(Relaxed) - before;
        (c.data().to_vec(), most)
    }
}

impl ObjGraph for Objects {
    type Id = usize;
    fn node(&self, i: usize) -> Result<Node<'_, usize>> {
        let (kind, holds) = &self.all[i];
        Ok(match *kind {
            PAIR => Node::Ctor {
                tag: 0,
                fields: holds.clone(),
                scalars: &[],
            },
            ARRAY => Node::Array(holds.clone()),
            text => {
                let text = self.texts[text as usize].as_bytes();
                Node::String(text, text.len() as u64)
            }
        })
    }
    fn held_once(&self, i: usize) -> bool {
        self.held[i] == 1
    }
    fn shared(&self) -> Option<&dyn Shared<Id = usize>> {
        Some(self)
    }
}

impl Shared for Objects {
    type Id = usize;
    fn plain(&self, i: usize) -> Result<Option<Node<'_, usize>>> {
        let text = self.all[i].0;
        let alone = text < ARRAY && text >= self.alone;
        (!alone).then(|| self.node(i)).transpose()
    }
    fn held_once(&self, i: usize) -> bool {
        self.held[i] == 1
    }
    fn size(&self, _: usize) -> usize {
        48
    }
}

/// A large term that each of many elements holds, behind small ones that make the writer cut the array: each piece comes to all of it (177 GB for
/// 2.5, kernel-perf, Dec 26). Several large ones, one after the other. And elements each of which holds something that only the one thread may read.
#[test]
fn pieces_that_all_come_to_one_large_term_hold_no_copy_each() {
    slean_base::concurrency::set_budget(8);
    for (terms, size) in [(1, 400_000), (20, 20_000)] {
        let mut o = Objects::default();
        let mut all: Vec<_> = (0..100).map(|_| o.term(1_200)).collect();
        for _ in 0..terms {
            let large = o.term(size);
            for _ in 0..20_000 / terms {
                let own = o.text();
                all.push(o.add(PAIR, &[own, large]));
            }
        }
        o.alone = o.texts.len() as u32;
        all.extend((0..5_000).map(|_| o.term(60)));
        o.add(ARRAY, &all);
        let (one, by_one) = o.file(Cut::Never);
        let (file, in_pieces) = o.file(Cut::ByWork);
        assert!(file == one);
        println!("{terms} large terms: {by_one} bytes for one walk, {in_pieces} in pieces");
        assert!(in_pieces < 3 * by_one, "{in_pieces} for {by_one}");
    }
}
