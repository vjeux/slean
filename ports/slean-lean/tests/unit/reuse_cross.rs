//! Unit tests of `slean_lean::reuse::cross` (spec 043 FR14, FR15): the import delta and the
//! cross-file conflict (the crate's library has no unit-test target: spec 004 FR34).

use slean_lean::reuse::cross::*;
use slean_lean::reuse::fast::Changed;
use slean_record::import_reads::ReadsList;
use slean_record::{ConstPart, Fp, Read};

mod tests {
    use super::*;

    fn digest(consts: &[(Fp, Fp, Fp, Fp)], exts: &[(Fp, &[(Fp, Fp)])]) -> ExportDigest {
        ExportDigest {
            imports: 1,
            parse: 2,
            consts: consts.to_vec(),
            exts: exts.iter().map(|(e, v)| (*e, v.to_vec())).collect(),
            ext_names: exts.iter().map(|(e, _)| (*e, format!("ext{e}"))).collect(),
        }
    }

    /// spec 043 FR14: an import's delta lists each constant at the first part that changed, a
    /// keyed extension's changed keys, and an unkeyed one whole; a change of its imports gives
    /// none to rely on.
    #[test]
    fn delta_lists_what_changed() {
        let old = digest(
            &[(10, 1, 2, 3), (11, 1, 2, 3), (12, 1, 2, 3), (13, 1, 2, 3)],
            &[(100, &[(10, 7), (11, 8)]), (101, &[(0, 9)])],
        );
        let new = digest(
            &[(10, 1, 2, 4), (11, 1, 5, 6), (12, 2, 2, 3), (14, 1, 2, 3)],
            &[(100, &[(10, 7), (11, 9)]), (101, &[(0, 10)])],
        );
        let c = delta(&old, &new).unwrap();
        assert_eq!(c.consts.get(&10), Some(&ConstPart::Body));
        assert_eq!(c.consts.get(&11), Some(&ConstPart::Interface));
        assert_eq!(c.consts.get(&12), Some(&ConstPart::Kind));
        assert_eq!(c.consts.get(&13), Some(&ConstPart::Exists));
        assert_eq!(c.consts.get(&14), Some(&ConstPart::Exists));
        assert!(c.const_set);
        assert_eq!(c.exts.get(&100), Some(&Some([11].into_iter().collect())));
        assert_eq!(c.exts.get(&101), Some(&None));
        let mut moved = new.clone();
        moved.imports = 2;
        assert!(delta(&new, &moved).is_err());
        let mut parsed = new.clone();
        parsed.parse = 3;
        assert!(
            delta(&new, &parsed).is_err(),
            "a syntax change fails closed"
        );
        assert_eq!(
            ExportDigest::decode(&new.encode()),
            Some(new.clone()),
            "the digest round-trips"
        );
    }

    /// spec 043 FR15: across files a read of a constant conflicts with a change at or before the
    /// part it read, a keyed read only with its key, and a poisoned run's reads always.
    #[test]
    fn cross_file_conflicts() {
        let old = digest(
            &[(10, 1, 2, 3), (11, 1, 2, 3)],
            &[(100, &[(10, 7), (11, 8)])],
        );
        let new = digest(
            &[(10, 1, 2, 4), (11, 1, 2, 3)],
            &[(100, &[(10, 7), (11, 9)])],
        );
        let c = delta(&old, &new).unwrap();
        // as a check reads them: what a reads file keeps of them, written and read back
        let reads = |rs: &[Read]| {
            let l = ReadsList::of(rs.iter().copied(), None, vec![]);
            ReadsList::decode(&l.encode()).expect("decodes")
        };
        let iface = Read::Const {
            name: 10,
            part: ConstPart::Interface,
        };
        let body = Read::Const {
            name: 10,
            part: ConstPart::Body,
        };
        assert_eq!(conflict(&reads(&[iface, Read::Source]), &c), None);
        assert_eq!(conflict(&reads(&[body]), &c), Some(body));
        let k10 = Read::ExtKey { ext: 100, key: 10 };
        let k11 = Read::ExtKey { ext: 100, key: 11 };
        assert_eq!(conflict(&reads(&[k10]), &c), None);
        assert_eq!(conflict(&reads(&[k11]), &c), Some(k11));
        assert!(conflict(&reads(&[Read::Ext { ext: 100 }]), &c).is_some());
        assert!(conflict(&reads(&[Read::Ext { ext: 101 }]), &c).is_none());
        let index = Read::IndexAll {
            index: 100,
            path: 5,
        };
        assert!(conflict(&reads(&[index]), &c).is_some());
        let realized = Read::Realized {
            for_const: 10,
            name: 12,
        };
        assert!(conflict(&reads(&[realized]), &c).is_some());
        // Every constant read, up to a part: 10's value changed, no constant came or went.
        let all = |part| conflict(&reads(&[Read::Consts { part }]), &c);
        assert_eq!(all(ConstPart::Interface), None);
        assert!(all(ConstPart::Body).is_some());
        let mut p = reads(&[iface, Read::Volatile]);
        p.poisoned = Some("it spawned a process or read the clock".into());
        assert_eq!(conflict(&p, &Changed::default()), Some(Read::Volatile));
    }
}
