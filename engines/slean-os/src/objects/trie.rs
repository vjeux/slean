//! spec 015 FR65: the names that others find in an image of macOS', as the image says them and dyld reads them: a tree, each node of which stands for the letters
//! that lead to it from the root. A node says first whether a name ends there, with what that leads to, and then with which letters it goes on, each time with the
//! node that these lead to. So a name is found by its own letters, or surely isn't there, however many others there are. (`proofs/SurelyNoSuchName.lean`: what's
//! made of all names misses none that is found.)

/// The tree of an image: its nodes are addressed from its begin, where the root is.
#[derive(Clone, Copy)]
pub(super) struct Trie<'a>(pub &'a [u8]);

/// What a name leads to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Export {
    /// What's so far behind the image's begin.
    At(u64),
    /// Only the loader knows it: it's another image's, or one of the image's functions says it, or each thread has its own.
    OnlyTheLoaderKnows,
}

/// What a node says.
struct Node {
    /// What the name leads to that ends there, if one does.
    ends: Option<Export>,
    /// Where it says what it goes on with.
    goes_on: usize,
}

impl<'a> Trie<'a> {
    /// The number at `at`, which has as many bytes as it takes, each but the last with its highest bit. `at` goes on behind it.
    fn number(self, at: &mut usize) -> Option<u64> {
        let (mut number, mut shift) = (0, 0);
        loop {
            let byte = *self.0.get(*at)?;
            *at += 1;
            number |= u64::from(byte & 0x7f).checked_shl(shift)?;
            shift += 7;
            if byte & 0x80 == 0 {
                return Some(number);
            }
        }
    }

    /// The node at `at`; `None` where it isn't whole.
    fn node(self, mut at: usize) -> Option<Node> {
        /// The one flag that changes nothing of what the place says: others may have a weak one, too. Every other one does, or may one day: which of four kinds it is, whether it's another image's,
        /// whether a function says it.
        const WEAK: u64 = 0x4;
        let long = usize::try_from(self.number(&mut at)?).ok()?;
        let goes_on = at.checked_add(long)?;
        let ends = match long {
            0 => None,
            _ => Some(match self.number(&mut at)? & !WEAK {
                0 => Export::At(self.number(&mut at)?),
                _ => Export::OnlyTheLoaderKnows,
            }),
        };
        (goes_on < self.0.len()).then_some(Node { ends, goes_on })
    }

    /// What a node goes on with, which says so at `at`: each time the letters, and the node that they lead to. `None` for one that isn't whole, and for all behind it.
    fn goes_on(self, at: usize) -> impl Iterator<Item = Option<(&'a [u8], usize)>> {
        let (mut left, mut at) = (self.0[at], Some(at + 1));
        core::iter::from_fn(move || {
            left = left.checked_sub(1)?;
            let mut one = |mut from: usize| {
                let rest = self.0.get(from..)?;
                let letters = &rest[..rest.iter().position(|b| *b == 0)?];
                from += letters.len() + 1;
                let node = usize::try_from(self.number(&mut from)?).ok()?;
                // (without a letter it would be this node again)
                (!letters.is_empty()).then_some((letters, node, from))
            };
            let next = at.and_then(&mut one);
            at = next.map(|(.., behind)| behind);
            Some(next.map(|(letters, node, _)| (letters, node)))
        })
    }

    /// What `name` leads to, a name as C has it; `None` where the image has none of that name.
    pub(super) fn find(self, name: &[u8]) -> Option<Export> {
        // (the linker has a line before it)
        let letter = |i: usize| match i {
            0 => Some(&b'_'),
            _ => name.get(i - 1),
        };
        let (mut at, mut read) = (0, 0);
        loop {
            let node = self.node(at)?;
            if read == name.len() + 1 {
                return node.ends;
            }
            let is_next = |letters: &[u8]| (read..).zip(letters).all(|(i, b)| letter(i) == Some(b));
            let mut all = self.goes_on(node.goes_on).map_while(|next| next);
            let (letters, next) = all.find(|(letters, _)| is_next(letters))?;
            (at, read) = (next, read + letters.len());
        }
    }

    /// For each name that the image has, with the linker's line before it, what `on` makes of its letters one after the other, which begins with `from`. `None` where
    /// the tree isn't whole.
    pub(super) fn each<T>(self, from: T, on: impl Fn(&T, &[u8]) -> T) -> Option<Vec<T>> {
        let mut all = Vec::new();
        // (the nodes that are still to come, each with what was made of the letters that lead there)
        let mut to_come = vec![(0, from)];
        // (each has a byte of its own at the least)
        for _ in 0..=self.0.len() {
            let Some((at, made)) = to_come.pop() else {
                return Some(all);
            };
            let node = self.node(at)?;
            for next in self.goes_on(node.goes_on) {
                let (letters, next) = next?;
                to_come.push((next, on(&made, letters)));
            }
            if node.ends.is_some() {
                all.push(made);
            }
        }
        None
    }
}

#[cfg(test)]
pub(super) mod tests {
    use super::*;
    use std::collections::BTreeMap;

    /// The tree of `names`, as a linker writes it: what several names begin with stands there once.
    pub(in super::super) fn tree(names: &[(&str, Export)]) -> Vec<u8> {
        fn number(mut n: u64, out: &mut Vec<u8>) {
            while n > 0x7f {
                out.push(n as u8 | 0x80);
                n >>= 7;
            }
            out.push(n as u8);
        }
        /// The node of these names without what leads to it. What it goes on with comes behind it, and where that is has five bytes, whatever the number is.
        fn node(names: &[(&[u8], Export)], out: &mut Vec<u8>) {
            let mut ends = Vec::new();
            if let Some((_, leads)) = names.iter().find(|n| n.0.is_empty()) {
                match leads {
                    Export::At(at) => {
                        number(0, &mut ends);
                        number(*at, &mut ends);
                    }
                    // (another image's first: its number, and what it's called there)
                    Export::OnlyTheLoaderKnows => ends.extend(b"\x08\x01_other\0"),
                }
            }
            number(ends.len() as u64, out);
            out.extend(ends);
            let mut by_letter: BTreeMap<u8, Vec<(&[u8], Export)>> = BTreeMap::new();
            for n in names.iter().filter(|n| !n.0.is_empty()) {
                by_letter.entry(n.0[0]).or_default().push(*n);
            }
            out.push(by_letter.len() as u8);
            let mut places = Vec::new();
            for all in by_letter.values_mut() {
                let first = all[0].0;
                let same =
                    |n: &(&[u8], Export)| n.0.iter().zip(first).take_while(|(a, b)| a == b).count();
                let same = all.iter().map(same).min().unwrap();
                out.extend(&first[..same]);
                out.push(0);
                places.push(out.len());
                out.extend([0; 5]);
                all.iter_mut().for_each(|n| n.0 = &n.0[same..]);
            }
            for (place, all) in places.into_iter().zip(by_letter.values()) {
                let at = out.len() as u64;
                for i in 0..5 {
                    let more = if i < 4 { 0x80 } else { 0 };
                    out[place + i] = (at >> (7 * i)) as u8 & 0x7f | more;
                }
                node(all, out);
            }
        }
        let names: Vec<_> = names
            .iter()
            .map(|(n, leads)| (n.as_bytes(), *leads))
            .collect();
        let mut out = Vec::new();
        node(&names, &mut out);
        out
    }

    /// All names that an image has, with the linker's line before each. `None` where the tree isn't whole.
    pub(in super::super) fn names(tree: Trie<'_>) -> Option<Vec<Vec<u8>>> {
        tree.each(Vec::new(), |name, letters| [&**name, letters].concat())
    }

    /// spec 015 FR65: a name is found where the tree has it, with its place, and nowhere else: not what others begin with, nor what goes on behind one.
    #[test]
    fn a_name_is_found_by_its_letters() {
        use Export::*;
        let all = [
            ("_lean_mk_string", At(0x1_2345_6789)),
            ("_lean_mk_string_from_bytes", At(0)),
            ("_lean_mk", At(127)),
            ("_l_Lean_Name", At(128)),
            ("_main", At(3)),
            ("_malloc", OnlyTheLoaderKnows),
            ("_", At(5)),
            ("no_line_before", At(4)),
            ("_\u{e9}t\u{e9}", At(6)),
        ];
        let bytes = tree(&all);
        let it = Trie(&bytes);
        let has = |name: &[u8]| {
            let is = |n: &&(&str, Export)| n.0.as_bytes().strip_prefix(b"_") == Some(name);
            all.iter().find(is).map(|n| n.1)
        };
        for (name, _) in all {
            let name = name.trim_start_matches('_').as_bytes();
            for end in 0..=name.len() {
                let (begins, longer) = (&name[..end], [&name[..end], b"x"].concat());
                assert_eq!(it.find(begins), has(begins), "{begins:?}");
                assert_eq!(it.find(&longer), None, "{longer:?}");
            }
        }
        for name in [
            "o_line_before",
            "no_line_before",
            "_lean_mk",
            "\0",
            "main\0",
        ] {
            assert_eq!(it.find(name.as_bytes()), None, "{name}");
        }
        let mut names = names(it).unwrap();
        names.sort();
        let mut want = all.map(|n| n.0.as_bytes().to_vec());
        want.sort();
        assert_eq!(names, want);
    }

    /// spec 015 FR65: what's made of an image's names lets each of these pass, however many they are, and few others.
    #[test]
    fn a_filter_lets_each_name_pass_that_it_was_made_of() {
        use super::super::Filter;
        for count in [0, 1, 3, 4, 100, 5000] {
            let names: Vec<String> = (0..count).map(|i| format!("_lean_name_{i}")).collect();
            let all: Vec<(&str, Export)> =
                names.iter().map(|name| (&**name, Export::At(7))).collect();
            let filter = Filter::of_an_image(Trie(&tree(&all))).unwrap();
            for name in &names {
                assert!(filter.lets(&name.as_bytes()[1..]), "{name} of {count}");
            }
            let lets = |i: &u32| filter.lets(format!("nobody_s_{i}").as_bytes());
            let passes = (0..10_000).filter(lets).count();
            // (two bits of 16 or more for each, so 1.5% of them where the words are as full as they get)
            assert!(passes < 300, "{passes} of 10,000 pass one of {count}");
        }
        let all = tree(&[("_one", Export::At(1))]);
        assert!(Filter::of_an_image(Trie(&all[..all.len() - 1])).is_none());
    }

    /// Of a tree that's cut nobody says that it has no other names, and one that leads back to itself comes to an end.
    #[test]
    fn a_tree_that_is_not_whole_has_no_list() {
        use Export::At;
        let bytes = tree(&[("_one", At(1)), ("_other", At(2)), ("_two", At(300))]);
        assert_eq!(names(Trie(&bytes)).unwrap().len(), 3);
        for cut in 0..bytes.len() {
            assert_eq!(names(Trie(&bytes[..cut])), None, "at {cut}");
            Trie(&bytes[..cut]).find(b"other");
        }
        // (its one letter leads to the root)
        let back = [0, 1, b'_', 0, 0];
        assert_eq!((names(Trie(&back)), Trie(&back).find(b"___")), (None, None));
        // (and here none does)
        let same = [0, 1, 0, 0];
        assert_eq!((names(Trie(&same)), Trie(&same).find(b"")), (None, None));
    }
}
