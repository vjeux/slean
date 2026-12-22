//! spec 017 FR52, spec 035 FR22: the objects the CDN published decode with this slean.

/// `compact.rs`'s test pack `sample()` (names of both kinds, levels, level lists, every expression
/// view, a big natural, a string literal, values with references in every space, a list, a
/// constant, a module), compact-encoded at level 19 by the encoder of the channel `v4.36.0-pk2.1`,
/// as of b40fccf71, before spec 017 DEC-11 split the expression rows (its rows are 24 bytes): the
/// channel's objects are such packs.
const PK2_1: &[u8] = include_bytes!("data/pk2.1-sample.slean");

/// spec 017 FR52, spec 035 FR22: a pk2.1 object decodes to its pack, which holds its content id,
/// every section's rows and terms that read. No format change may leave an object the CDN
/// published, or a workspace installed, unreadable (d75afe6cd did: every pk2.1 object failed to
/// decode, and a CDN install built Mathlib from source instead).
#[test]
fn a_pk2_1_object_decodes() {
    use slean_pack::format::SectionKind as K;
    let raw = slean_pack::compact::decode(PK2_1).expect("a pk2.1 object decodes");
    let pack = slean_pack::raw::Pack::open(std::sync::Arc::new(raw)).expect("to its pack");
    let hex: String = pack.content_id.iter().map(|b| format!("{b:02x}")).collect();
    assert_eq!(
        hex,
        "cdc3ed17d1cca1cd51109a0a9d63c522296a54bc819e747812bc898ab7ab742a"
    );
    let rows = |k: K| pack.sections.iter().find(|s| s.kind == k).map(|s| s.rows);
    for (k, n) in [
        (K::Name, 7),
        (K::Level, 5),
        (K::Expr, 17),
        (K::Str, 7),
        (K::Levels, 2),
        (K::Nat, 1),
        (K::Value, 4),
        (K::List, 1),
        (K::Const, 1),
        (K::Module, 1),
        (K::Index, 2),
    ] {
        assert_eq!(rows(k), Some(n), "{k:?}");
    }
    slean_pack::terms::TermTables::of(&pack).expect("its terms read");
}
