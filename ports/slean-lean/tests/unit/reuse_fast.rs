//! Unit tests of `slean_lean::reuse::fast`, moved from `src/reuse/fast.rs` (the crate's library has no unit-test
//! target: spec 004 FR34).

#![allow(unused_imports)]

use slean_base::name;
use slean_base::names::{Name, NameLit};
use slean_lean::reuse::fast::*;
use slean_record::{ConstPart, Fp, Read, Recording};
use std::collections::{HashMap, HashSet};

mod tests {
    use super::*;

    /// spec 031 FR99: the edit is the differing middle of the two texts, its suffix never
    /// overlapping its prefix (an insertion of text that repeats its neighbor).
    #[test]
    fn edits_are_the_differing_middle() {
        assert_eq!(edit("abc", "abc"), None);
        assert_eq!(
            edit("theorem a := x\n", "theorem a := yz\n"),
            Some(Edit {
                start: 13,
                old_end: 14,
                new_end: 15
            })
        );
        // Inserting "aa" into "aaaa": the suffix stops where the prefix ends.
        assert_eq!(
            edit("aaaa", "aaaaaa"),
            Some(Edit {
                start: 4,
                old_end: 4,
                new_end: 6
            })
        );
        assert_eq!(
            edit("ab", "b"),
            Some(Edit {
                start: 0,
                old_end: 1,
                new_end: 0
            })
        );
        let e = edit("a\nb\nc", "a\nB\nc").unwrap();
        assert_eq!(line_shift("a\nb\nc", "a\nB\nc", &e), 0);
        let e = edit("a\nb\nc", "a\nb\n\nc").unwrap();
        assert_eq!(line_shift("a\nb\nc", "a\nb\n\nc", &e), 1);
        let e = edit("a\nb\nc\nd", "a\nd").unwrap();
        assert_eq!(line_shift("a\nb\nc\nd", "a\nd", &e), -2);
    }

    /// spec 031 FR99: an edit replaces the commands from the one holding its start up to the first
    /// starting at or after its end, across commands too, and takes the fast path only with a
    /// command after those.
    #[test]
    fn the_edited_commands_hold_the_whole_edit() {
        // Four commands, then the end of the input.
        let spans = [(0, 10), (10, 25), (25, 40), (40, 55), (55, 56)];
        let at = |start, old_end| Edit {
            start,
            old_end,
            new_end: old_end,
        };
        assert_eq!(edited_commands(&spans, &at(12, 20)), Some((1, 2)));
        assert_eq!(edited_commands(&spans, &at(10, 25)), Some((1, 2)));
        // Across two commands, and text inserted where a command starts.
        assert_eq!(edited_commands(&spans, &at(20, 30)), Some((1, 3)));
        assert_eq!(edited_commands(&spans, &at(10, 40)), Some((1, 3)));
        assert_eq!(edited_commands(&spans, &at(10, 10)), Some((1, 2)));
        assert_eq!(edited_commands(&spans, &at(9, 9)), Some((0, 1)));
        // Nothing but the end of the input after the edit.
        assert_eq!(edited_commands(&spans, &at(45, 50)), None);
        assert_eq!(edited_commands(&spans, &at(30, 50)), None);
        assert_eq!(edited_commands(&spans, &at(56, 56)), None);
    }

    /// The recording of a command of this process that read `r` alone.
    fn read(r: Read) -> Recording {
        Recording {
            reads: vec![(r, 0)],
            frame: 1,
            ..Recording::default()
        }
    }

    /// spec 031 FR99: a later command mentions a declaration when its text holds the name's last
    /// component as a whole identifier.
    #[test]
    fn mentions_find_whole_identifiers() {
        let text =
            "protected alias \u{27e8}A.mp, B.mpr\u{27e9} := sortedGE_map_toDual\n#check foo.mp\n";
        let mentions = |text: &str, name: NameLit| mentions(text, &name.into());
        assert!(mentions(text, name!("List.sortedGE_map_toDual")));
        assert!(mentions(text, name!("_private.M.0.foo")));
        assert!(mentions(text, name!("foo")));
        assert!(!mentions(text, name!("fo")));
        assert!(!mentions(text, name!("sortedGE_map")));
        assert!(!mentions("theorem foo' : True", name!("foo")));
        assert!(mentions("example := \u{ab}my thm\u{bb}", name!("«my thm»")));
        assert!(!mentions("", name!("foo")));
    }

    /// spec 031 FR99: a later command conflicts with the edited command's changes exactly when it
    /// read a changed part of a constant (or a later part), the set of constants after a
    /// constant came or went, a changed extension (a changed key of a keyed one), or something
    /// the recordings do not track.
    #[test]
    fn later_commands_conflict_only_on_what_changed() {
        let mut changed = Changed::default();
        changed.constant(1, ConstPart::Body);
        changed.extension(10, Some([100].into_iter().collect()));
        changed.extension(11, None);
        let c = |name, part| Read::Const { name, part };
        assert_eq!(conflict(&read(c(1, ConstPart::Interface)), &changed), None);
        assert!(conflict(&read(c(1, ConstPart::Body)), &changed).is_some());
        assert_eq!(conflict(&read(c(2, ConstPart::Body)), &changed), None);
        // Every constant read: up to a part no constant's change reaches, or past it.
        let all = |part| read(Read::Consts { part });
        assert_eq!(conflict(&all(ConstPart::Interface), &changed), None);
        assert!(conflict(&all(ConstPart::Body), &changed).is_some());
        assert_eq!(
            conflict(&read(Read::ExtKey { ext: 10, key: 101 }), &changed),
            None
        );
        assert!(conflict(&read(Read::ExtKey { ext: 10, key: 100 }), &changed).is_some());
        assert!(conflict(&read(Read::ExtKey { ext: 11, key: 5 }), &changed).is_some());
        assert!(conflict(&read(Read::Ext { ext: 10 }), &changed).is_some());
        assert_eq!(conflict(&read(Read::Ext { ext: 12 }), &changed), None);
        assert!(conflict(&read(Read::Volatile), &changed).is_some());
        assert_eq!(conflict(&read(Read::Option { name: 3 }), &changed), None);
        // A constant that came or went: its existence, and every iteration over constants.
        changed.constant(2, ConstPart::Exists);
        assert!(conflict(&read(c(2, ConstPart::Exists)), &changed).is_some());
        assert!(conflict(&all(ConstPart::Exists), &changed).is_some());
        // The earliest changed part wins; a whole-extension change covers every key.
        changed.constant(1, ConstPart::Kind);
        assert!(conflict(&read(c(1, ConstPart::Interface)), &changed).is_some());
        changed.extension(10, None);
        assert!(conflict(&read(Read::ExtKey { ext: 10, key: 101 }), &changed).is_some());
    }

    /// spec 043 FR19: a command that wrote a global reference stands after no edit.
    #[test]
    fn a_command_that_wrote_a_global_reference_never_stands() {
        let mut rec = read(Read::Option { name: 3 });
        assert_eq!(conflict(&rec, &Changed::default()), None);
        rec.writes.push(Read::Global { ref_id: 8 });
        assert!(conflict(&rec, &Changed::default()).is_some());
    }

    /// spec 043 FR20: once a package's native code is loaded, no command stands.
    #[test]
    fn no_command_stands_beside_foreign_code() {
        let changed = Changed {
            foreign: true,
            ..Changed::default()
        };
        assert!(conflict(&read(Read::Option { name: 3 }), &changed).is_some());
    }

    /// spec 043 FR24, FR30: a command that wrote its line into what it declares, or whose code asked for a line, stands while
    /// its lines do; one whose code read a byte's place while its bytes do, which an edit on one line moves, too.
    #[test]
    fn a_command_with_its_line_in_it_stands_on_its_line_only() {
        let stands = |r: Read, lines: bool, bytes: bool| {
            let moved = Moved { lines, bytes };
            let changed = Changed {
                moved,
                ..Changed::default()
            };
            conflict(&read(r), &changed).is_none()
        };
        let of = |r| [(false, false), (false, true), (true, true)].map(|(l, b)| stands(r, l, b));
        assert_eq!(of(Read::Position), [true, true, false]);
        assert_eq!(of(Read::Byte), [true, false, false]);
        // A labeled `sorry` is in what the command leaves, and its messages stand.
        assert_eq!(of(Read::Label), [true, true, true]);
        let changed = Changed {
            moved: Moved {
                lines: true,
                bytes: true,
            },
            given_back: true,
            ..Changed::default()
        };
        assert!(conflict(&read(Read::Label), &changed).is_some());
    }

    /// spec 043 FR36: what an edited proof makes on a branch of its own, one of the two runs alone, is another answer for who asks the kernel, or all branches;
    /// not for who asks his own branch, which has it if he made it himself. What's otherwise on the file's branch is for both.
    #[test]
    fn what_a_proof_made_is_seen_by_who_asks_the_kernel() {
        let (nested, own, part) = (1, 2, ConstPart::Kind);
        let mut changed = Changed::default();
        changed.constant(nested, ConstPart::Exists);
        changed.constant(own, ConstPart::Exists);
        changed.nested.insert(nested);
        // two extensions, of which one is otherwise in what the kernel has alone, and the other also by one key on the file's branch
        let keys = |keys: &[Fp]| Some(keys.iter().copied().collect::<HashSet<Fp>>());
        changed.extension(5, keys(&[7]));
        changed.extension(6, keys(&[7, 8]));
        changed.own_exts.insert(6, keys(&[8]));
        let sees = |r: Read| conflict(&read(r), &changed).is_some();
        for name in [nested, own] {
            assert!(sees(Read::Const { name, part }) && sees(Read::Checked { name, part }));
        }
        assert!(!sees(Read::OwnConst { name: nested, part }));
        assert!(sees(Read::OwnConst { name: own, part }));
        let on_its_branch = |of| Read::OwnBranch { ext: 5, of };
        assert!(!sees(on_its_branch(nested)) && sees(on_its_branch(own)));
        assert!(sees(Read::Ext { ext: 5 }) && !sees(Read::OwnExt { ext: 5 }));
        assert!(sees(Read::Ext { ext: 6 }) && sees(Read::OwnExt { ext: 6 }));
        let of_keys = |key: Fp| {
            let all = [
                Read::ExtKey { ext: 6, key },
                Read::OwnExtKey { ext: 6, key },
            ];
            all.map(sees)
        };
        assert_eq!(
            [7, 8, 9].map(of_keys),
            [[true, false], [true, true], [false, false]]
        );
        // a command in between gave the same answer in either run
        let asks = read(Read::ExtKey { ext: 5, key: 7 });
        assert!(conflict_of_part(&asks, &changed, |_| false).is_some());
        assert!(conflict_of_part(&asks, &changed, |_| true).is_none());
    }

    /// spec 031 FR99: a later command keeps its quotation context unless its text's hash is a
    /// context the edit traded, or its search could run into one (the context below is taken).
    #[test]
    fn quotation_contexts_move_only_through_collisions() {
        let m = |i| (Name::from(name!("M")), i);
        let taken: HashSet<(Name, u64)> = [m(10), m(20), m(21)].into_iter().collect();
        assert!(quot_contexts_kept(&[m(50), m(70)], &taken, &[10, 20]));
        // A later command whose text hashes to a traded context.
        assert!(!quot_contexts_kept(&[m(50)], &taken, &[50]));
        // A search from 20 runs through 21 into 22.
        assert!(!quot_contexts_kept(&[m(22)], &taken, &[]));
        assert!(quot_contexts_kept(&[], &taken, &[1]));
    }

    /// spec 043 FR31: who asks what a constant left on its own branch sees a change of that extension there, and that the constant is gone
    /// or of another kind; not what another left, and not another proof that left the same.
    #[test]
    fn a_constants_branch_is_read_by_itself() {
        let mut changed = Changed::default();
        changed.constant(1, ConstPart::Body);
        changed.branches.insert((10, 1));
        let conflicts = |ext, of, changed: &Changed| {
            conflict(&read(Read::Branch { ext, of }), changed).is_some()
        };
        assert!(conflicts(10, 1, &changed));
        assert!(!conflicts(11, 1, &changed));
        assert!(!conflicts(10, 2, &changed));
        changed.constant(2, ConstPart::Exists);
        assert!(conflicts(10, 2, &changed));
    }

    /// spec 043 FR31: who has something worked out of a constant sees that something else is kept with it for that, and that the constant is
    /// gone or of another kind; not another constant's, and not another proof with the same kept.
    #[test]
    fn who_works_something_out_reads_what_is_kept_for_it() {
        let mut changed = Changed::default();
        changed.constant(1, ConstPart::Body);
        changed.realized.insert(2);
        let conflicts = |for_const, changed: &Changed| {
            conflict(&read(Read::Realized { for_const }), changed).is_some()
        };
        assert!(!conflicts(1, &changed));
        assert!(conflicts(2, &changed));
        changed.constant(3, ConstPart::Exists);
        assert!(conflicts(3, &changed));
    }

    /// spec 043 FR31: who reads a whole extension sees a change of any of its keys; who asks for one key, a change of that key, or of
    /// what no key tells.
    #[test]
    fn a_whole_read_sees_every_key() {
        let mut changed = Changed::default();
        changed.extension(10, Some([100].into_iter().collect()));
        let conflicts = |r: Read| conflict(&read(r), &changed).is_some();
        assert!(conflicts(Read::Ext { ext: 10 }));
        assert!(conflicts(Read::ExtKey { ext: 10, key: 100 }));
        assert!(!conflicts(Read::ExtKey { ext: 10, key: 101 }));
        assert!(!conflicts(Read::Ext { ext: 11 }));
        changed.extension(10, None);
        assert!(conflict(&read(Read::ExtKey { ext: 10, key: 101 }), &changed).is_some());
    }
}
