//! spec 017 DEC-15: files of the one form that somebody damaged or made up, all their checksums right: whoever reads them gets rows or an error. Nothing panics, reads
//! past an end, or takes much longer or more memory than the file is large.
use slean_olean::image::Image;
use slean_pack::entries::Named;
use slean_pack::form::layout;
use slean_pack::raw::Pack;
use slean_pack::terms::TermTables;
use slean_pack::{adapter, merge};

fn module_file(name: &str) -> Vec<u8> {
    let stock = slean_test_env::stock_toolchain().unwrap_or_else(|e| panic!("{e}"));
    let module = slean_base::names::printed(name).collect();
    let olean = slean_base::modname::path(
        &stock.join("lib/lean"),
        &module,
        slean_base::part::Part::Olean,
    );
    let image = Image::open_module(&olean).unwrap();
    let code =
        Image::open_chain(&[olean.with_extension("ir.sig"), olean.with_extension("ir")]).unwrap();
    let ilean = std::fs::read(olean.with_extension("ilean")).unwrap();
    let ilean = slean_pack::ilean::section(&ilean);
    adapter::module_pack(&module, &image, Some(&code), vec![ilean]).unwrap()
}
fn module_pack(name: &str) -> Pack {
    Pack::of_bytes(module_file(name)).unwrap()
}
fn library() -> Vec<u8> {
    let packs: Vec<Pack> = ["Init.Prelude", "Init.Core"].map(module_pack).into();
    merge::package_of(packs).unwrap()
}
fn word(b: &[u8], at: usize) -> usize {
    u32::from_le_bytes(b[at..at + 4].try_into().unwrap()) as usize
}
/// Where the array `what` of `table` begins in the file, and how many entries it has.
fn array(b: &[u8], what: layout::Array, table: layout::Table) -> (usize, usize) {
    let f = layout::HEAD;
    (0..word(b, f))
        .map(|i| f + 4 + i * layout::ARRAY_ROW)
        .find(|&r| b[r] == what as u8 && b[r + 1] == table as u8)
        .map(|r| (f + word(b, r + 8), word(b, r + 4)))
        .unwrap()
}
/// The head says what the front is now.
fn seal(b: &mut [u8]) {
    let n = word(b, layout::FRONT_LENGTH_AT);
    let all: Vec<u8> = [
        &b[..layout::IDENTITY_AT],
        &b[layout::HEAD..layout::HEAD + n],
    ]
    .concat();
    let front_alone = slean_base::hash::digest(&all);
    let _ = all;
    b[layout::IDENTITY_AT..layout::HEAD].copy_from_slice(&front_alone[..]);
}
/// How long this thread has worked since then: whoever else keeps the machine busy makes that no longer, as they do what a clock says. (Where the system doesn't tell, it's the clock.)
struct Took(Option<u64>, std::time::Instant);
impl Took {
    /// In nanoseconds.
    fn worked() -> Option<u64> {
        let said = std::fs::read_to_string("/proc/thread-self/schedstat").ok()?;
        said.split_whitespace().next()?.parse().ok()
    }
    fn now() -> Took {
        Took(Took::worked(), std::time::Instant::now())
    }
    fn elapsed(&self) -> std::time::Duration {
        let worked = self.0.zip(Took::worked());
        worked.map_or_else(
            || self.1.elapsed(),
            |(from, to)| std::time::Duration::from_nanos(to - from),
        )
    }
}
fn open(tag: &str, b: &[u8]) -> Result<std::sync::Arc<Pack>, String> {
    let p = std::env::temp_dir().join(format!("made-up-{tag}-{}.slean", std::process::id()));
    std::fs::write(&p, b).unwrap();
    slean_pack::install::open(&p).map_err(|e| e.to_string())
}
/// Reads all rows of the tables of terms and values: how many, and how many errors.
fn all(pack: &Pack) -> (usize, usize) {
    let t = TermTables::of(pack).unwrap();
    let (names, strs, exprs) = t.rows();
    let (mut n, mut bad) = (0, 0);
    let mut one = |ok: bool| {
        n += 1;
        bad += usize::from(!ok)
    };
    for i in 0..strs {
        one(t.str(i).is_ok());
    }
    for i in 0..names {
        one(t.name(i).is_ok());
    }
    for i in 0..t.n_levels {
        one(t.level(i).is_ok());
    }
    for i in 0..t.side_counts()[1] {
        one(t.levels(i).is_ok());
    }
    for i in 0..exprs {
        one(t.expr(i).is_ok());
    }
    let v = pack.values().unwrap();
    for i in 0..v.len() {
        one(v.get(i).is_ok_and(|v| v.fields().all(|f| f.is_ok())));
    }
    (n, bad)
}
/// What the front says of a piece whose bytes in the file are `b`.
fn sum(b: &[u8]) -> [u8; 16] {
    let mut all = b.to_vec();
    all.resize(layout::padded(b.len()), 0);
    slean_base::hash::digest(&all)[..16].try_into().unwrap()
}
/// A file with these arrays in its front (what, table, how many entries, bytes) and these pieces, each as it is.
fn small(arrays: &[(u8, u8, u32, Vec<u8>)], pieces: &[Vec<u8>]) -> Vec<u8> {
    let rows: Vec<u8> = pieces
        .iter()
        .flat_map(|p| {
            [
                &(p.len() as u32).to_le_bytes()[..],
                &(p.len() as u32).to_le_bytes(),
                &sum(p),
            ]
            .concat()
        })
        .collect();
    let mut arrays = arrays.to_vec();
    arrays.push((layout::Array::Pieces as u8, 0, pieces.len() as u32, rows));
    arrays.sort_by_key(|a| (a.0, a.1));
    let mut front = (arrays.len() as u32).to_le_bytes().to_vec();
    let mut at = 4 + layout::ARRAY_ROW * arrays.len();
    for (what, table, n, b) in &arrays {
        front.extend([*what, *table, 0, 0]);
        front.extend(n.to_le_bytes());
        front.extend((at as u32).to_le_bytes());
        at += b.len().next_multiple_of(4);
    }
    for (.., b) in &arrays {
        front.extend(b);
        front.resize(front.len().next_multiple_of(4), 0);
    }
    let mut file = layout::MAGIC.to_vec();
    file.extend([1, 0, 0, 0]);
    file.extend((front.len() as u32).to_le_bytes());
    file.extend(slean_base::made::number());
    file.extend([0; 32]);
    file.extend(&front);
    seal(&mut file);
    pieces.iter().for_each(|p| file.extend(p));
    file
}
fn run(row: u32, piece: u32, shift: u8) -> Vec<u8> {
    [
        &row.to_le_bytes()[..],
        &piece.to_le_bytes(),
        &[shift, 0, 0, 0],
    ]
    .concat()
}

/// spec 017 FR53, FR74: a module's file that somebody has changed can have a value with parts that no value of its kind has, or of a kind that there isn't. Whoever makes a library of it and
/// of others gets an error, or a library in which the others say what they did. (Until Dec 29, 2026 the library was made, and the values of other modules that lay in one piece with that
/// one were damaged, too.)
///
/// spec 017 FR72: a value of another kind has an object of another size. Where the front says what it said before, all values of the piece are errors: an object would lie on another one's place.
#[test]
fn a_value_with_parts_that_its_kind_has_none_of() {
    use slean_pack::form::changed::Apart;
    use slean_pack::format::value_kind::{ARRAY, CTOR, NAT, SARRAY};
    let (its, other) = (module_file("Init.Coe"), module_pack("Init.Data.Cast"));
    let files = |pack: &Pack, module| {
        let all = adapter::module_files_of(pack, module).map_err(|e| e.to_string());
        all.map(|all| all.into_iter().map(|(_, bytes)| bytes).collect::<Vec<_>>())
    };
    let right = files(&other, 0).unwrap();
    let mut its = Apart::of(&its).unwrap();
    let whole = its.clone();
    its.values_begin_again().unwrap();
    assert!(its == whole, "what was written");
    let n = its.shapes().unwrap().len() / layout::value::SHAPE_ROW;
    let (mut made, mut refused, mut overlap) = (0, 0, 0);
    for i in 0..n {
        let at = i * layout::value::SHAPE_ROW;
        let shape = &its.shapes().unwrap()[at..];
        let was = shape[0];
        // (its references are the row's third and fourth byte)
        let has_parts = shape[2..4] != [0, 0];
        for kind in [CTOR, ARRAY, SARRAY, NAT, 77]
            .into_iter()
            .filter(|kind| *kind != was && has_parts)
        {
            let mut changed = its.clone();
            changed.shapes().unwrap()[at] = kind;
            if (kind == CTOR) != (was == CTOR) {
                let pack = Pack::of_bytes(changed.file()).unwrap();
                let values = pack.values().unwrap();
                assert!((0..values.len()).any(|v| values.get(v).is_err()));
                assert!(merge::package(&[&pack, &other]).is_err());
                overlap += 1;
            }
            changed.values_begin_again().unwrap();
            let changed = Pack::of_bytes(changed.file()).unwrap();
            if kind == NAT {
                let values = changed.values().unwrap();
                let wrong = (0..values.len()).any(|v| values.get(v).is_err());
                assert!(wrong, "a number that refers to something");
            }
            match merge::package(&[&changed, &other]) {
                Err(_) => refused += 1,
                Ok(library) => {
                    let library = Pack::of_bytes(library).unwrap();
                    assert!(
                        files(&library, 1).as_ref() == Ok(&right),
                        "shape {i}, kind {was} as {kind}"
                    );
                    assert_eq!(
                        files(&library, 0),
                        files(&changed, 0),
                        "shape {i}, kind {was} as {kind}"
                    );
                    made += 1;
                }
            }
        }
    }
    let what = format!("{made} made, {refused} refused, {overlap} with objects that overlap");
    assert!(made > 5 && refused > 50 && overlap > 50, "{what}");
}

/// What a file says once it's opened, or the error; a panic says so.
fn says<T: std::fmt::Debug>(
    tag: &str,
    b: &[u8],
    f: impl FnOnce(&Pack) -> T + std::panic::UnwindSafe,
) -> Result<T, String> {
    let r = std::panic::catch_unwind(|| open(tag, b).map(|pack| f(&pack)));
    r.unwrap_or_else(|e| {
        let text = e
            .downcast_ref::<String>()
            .cloned()
            .or_else(|| e.downcast_ref::<&str>().map(|s| s.to_string()));
        panic!("{tag}: PANIC: {}", text.unwrap_or_default())
    })
}
/// How much memory this process has, in MB. (Only for a test that [`is_alone`].)
fn mb() -> usize {
    std::fs::read_to_string("/proc/self/statm")
        .unwrap()
        .split(' ')
        .nth(1)
        .unwrap()
        .parse::<usize>()
        .unwrap()
        / 256
}
/// Runs the test `name` of this file, the caller, in a process that runs no other one, and says whether this is that process: what a process has in memory is also what the tests beside it have.
fn is_alone(name: &str) -> bool {
    const ALONE: &str = "SLEAN_TEST_MADE_UP_ALONE";
    if std::env::var_os(ALONE).is_some() {
        return true;
    }
    let mut me = std::process::Command::new(std::env::current_exe().unwrap());
    let out = me.args([name, "--exact"]).env(ALONE, "1").output().unwrap();
    let said = String::from_utf8_lossy(&out.stdout);
    let is_right = out.status.success() && said.contains("1 passed");
    assert!(is_right, "{said}{}", String::from_utf8_lossy(&out.stderr));
    false
}
#[test]
fn as_it_was_written() {
    let mut b = library();
    seal(&mut b);
    let (n, bad) = all(&open("good", &b).unwrap());
    assert!(n > 100_000 && bad == 0, "{n} rows, {bad} errors");
}
/// A piece is one table's: here a run of one table names a piece of another one's.
#[test]
fn two_tables_share_a_piece() {
    use layout::{Array, Table};
    let good = library();
    for (one, other) in [
        (Table::Level, Table::Name),
        (Table::Name, Table::Expr),
        (Table::Expr, Table::Value),
        (Table::Value, Table::Expr),
    ] {
        let mut b = good.clone();
        let (at, _) = array(&b, Array::Runs, one);
        let (theirs, _) = array(&b, Array::Runs, other);
        let piece = word(&b, theirs + 4) as u32;
        b[at + 4..at + 8].copy_from_slice(&piece.to_le_bytes());
        seal(&mut b);
        assert!(
            says("shared", &b, |p| all(p)).is_err(),
            "{one:?} with a piece of {other:?}"
        );
    }
}
/// 21 numbers are seven levels, or three heads of files.
#[test]
fn a_piece_that_two_tables_can_read() {
    use layout::{Array, Table};
    let runs = |t: Table, rows: u32| {
        (
            Array::Runs as u8,
            t as u8,
            2,
            [run(0, 0, 5), run(rows, 1, 0)].concat(),
        )
    };
    let file = small(
        &[
            runs(Table::Level, 7),
            runs(Table::Part, 3),
            (Array::Makers as u8, 0, 1, vec![0; 8]),
        ],
        &[vec![0; 3 * layout::part::COLUMNS]],
    );
    assert!(
        says("both", &file, |pack| {
            let _ = TermTables::of(pack).unwrap().level(0);
            adapter::part_infos(pack)
                .map(|p| p.len())
                .map_err(|e| e.to_string())
        })
        .is_err()
    );
}
fn text(n: usize) -> Vec<u8> {
    [vec![n as u8], vec![b'a'; n]].concat()
}
/// spec 014 FR90: an import goes by what the front says of a module, and whoever checks the module by its official files. A file that says two things there is
/// refused, all checksums right: other imports, other extra names, another answer to whether it's of the module system, entries of an official file that isn't
/// there. (Its constants, and the entries of each official file, are said once.)
#[test]
fn a_module_s_official_files_say_what_the_front_does() {
    use layout::module;
    let of = apart(&module_file("Init.Coe"));
    let (row, _) = array(
        &together(&of, None, None, false),
        layout::Array::Modules,
        layout::Table::Name,
    );
    let row = row - layout::HEAD;
    let said = |place: usize, change: &dyn Fn(u32) -> u32| {
        let (mut front, at) = (of.front.clone(), row + 4 * place);
        let was = u32::from_le_bytes(front[at..at + 4].try_into().unwrap());
        front[at..at + 4].copy_from_slice(&change(was).to_le_bytes());
        says(
            "said-twice",
            &together(&of, None, Some(front), true),
            |pack| {
                adapter::part_infos(pack)
                    .map(|p| p.len())
                    .map_err(|e| e.to_string())
            },
        )
    };
    let parts = adapter::part_infos(&module_pack("Init.Coe")).unwrap();
    assert_eq!(
        said(module::IMPORTS, &|was| was).unwrap(),
        Ok(parts.len()),
        "as it is"
    );
    let refused =
        |place: usize, change: &dyn Fn(u32) -> u32| !matches!(said(place, change), Ok(Ok(_)));
    assert!(refused(module::IMPORTS, &|was| was + 1), "its imports");
    assert!(refused(module::EXTRA, &|was| was + 1), "its extra names");
    assert!(
        refused(module::FLAGS, &|was| was ^ module::IS_MODULE),
        "whether it's of the module system"
    );
    // (a module outside of the module system has its `.olean` alone)
    let one = apart(&adapter::empty_module(
        &slean_base::name!("M").into(),
        Vec::new(),
    ));
    let (row, _) = array(
        &together(&one, None, None, false),
        layout::Array::Modules,
        layout::Table::Name,
    );
    for place in [
        module::ENTRIES + 1,
        module::ENTRIES + 2,
        module::CODE,
        module::CODE + 1,
    ] {
        let (mut front, at) = (one.front.clone(), row - layout::HEAD + 4 * place);
        assert_eq!(front[at..at + 4], [255; 4], "none at {place}");
        front[at..at + 4].copy_from_slice(&[0; 4]);
        let r = says(
            "said-twice",
            &together(&one, None, Some(front), true),
            |pack| {
                adapter::part_infos(pack)
                    .map(|p| p.len())
                    .map_err(|e| e.to_string())
            },
        );
        assert!(!matches!(r, Ok(Ok(_))), "entries at {place}: {r:?}");
    }
}
/// The front says of each piece of texts where it begins among all texts, and the pieces have other lengths: where an object lies goes by that.
#[test]
fn texts_that_begin_elsewhere_than_the_front_says() {
    use layout::{Array, Table};
    let begins = |all: [u32; 3]| {
        (
            Array::Begins as u8,
            Table::Str as u8,
            3,
            all.iter().flat_map(|x| x.to_le_bytes()).collect(),
        )
    };
    let runs = (
        Array::Runs as u8,
        Table::Str as u8,
        2,
        [run(0, 0, 0), run(2, 2, 0)].concat(),
    );
    for (all, is_right) in [
        ([0, 100, 200], true),
        ([0, 8, 16], false),
        ([0, 100, 108], false),
        ([0, 200, 200], false),
    ] {
        let file = small(&[runs.clone(), begins(all)], &[text(100), text(100)]);
        let both = says("texts", &file, |pack| {
            let t = TermTables::of(pack).unwrap();
            (0..2).all(|i| t.str(i).is_ok())
        });
        assert_eq!(both, Ok(is_right), "{all:?}");
    }
}
/// A table of texts that has no rows, and where they begin: nobody makes room for these.
#[test]
fn where_the_texts_begin_that_are_not_there() {
    use layout::{Array, Table};
    for table in [Table::Str, Table::Levels] {
        let file = small(
            &[(
                Array::Begins as u8,
                table as u8,
                1,
                u32::MAX.to_le_bytes().to_vec(),
            )],
            &[],
        );
        let long = says("none", &file, |pack| {
            let t = TermTables::of(pack).unwrap();
            (
                t.strings().map(|s| s.1).unwrap_or(0),
                t.level_lists().map(|s| s.1).unwrap_or(0),
            )
        });
        assert!(matches!(long, Err(_) | Ok((0, 0))), "{table:?}: {long:?}");
    }
}
/// A small file that says of its piece that it's 255 MB, unpacked: that's what the packed bytes could be, and they aren't.
#[test]
fn a_small_file_that_says_it_is_large() {
    if !is_alone("a_small_file_that_says_it_is_large") {
        return;
    }
    use layout::{Array, Table};
    let mut file = small(
        &[
            (
                Array::Runs as u8,
                Table::Str as u8,
                2,
                [run(0, 0, 0), run(1, 1, 0)].concat(),
            ),
            (Array::Begins as u8, Table::Str as u8, 2, vec![0; 8]),
        ],
        &[vec![0u8; 1 << 20]],
    );
    let (at, _) = array(&file, Array::Pieces, Table::Name);
    file[at + 4..at + 8].copy_from_slice(&(255u32 << 20).to_le_bytes());
    seal(&mut file);
    let before = mb();
    says("large", &file, |pack| {
        let t = TermTables::of(pack).unwrap();
        assert!((0..20).all(|_| t.str(0).is_err()))
    })
    .unwrap();
    assert!(mb() < before + 50, "{} MB more", mb() - before);
}
/// A piece that unpacks to 200 MB and whose checksum is wrong: nobody unpacks it, however often its row is asked for.
#[test]
fn a_damaged_piece_that_is_asked_for_again() {
    if !is_alone("a_damaged_piece_that_is_asked_for_again") {
        return;
    }
    use layout::{Array, Table};
    let n = 200usize << 20;
    let mut packed = vec![0x1F, 7, 1, 0];
    let mut more = n - 1 - 4 - 15 - 5;
    while more >= 255 {
        packed.push(255);
        more -= 255;
    }
    packed.push(more as u8);
    packed.extend([0x50, 1, 2, 3, 4, 5]);
    let mut file = small(
        &[
            (
                Array::Runs as u8,
                Table::Str as u8,
                2,
                [run(0, 0, 0), run(1, 1, 0)].concat(),
            ),
            (Array::Begins as u8, Table::Str as u8, 2, vec![0; 8]),
        ],
        &[packed],
    );
    let (at, _) = array(&file, Array::Pieces, Table::Name);
    file[at + 4..at + 8].copy_from_slice(&(n as u32).to_le_bytes());
    file[at + 8] ^= 1;
    seal(&mut file);
    let before = mb();
    says("again", &file, |pack| {
        let t = TermTables::of(pack).unwrap();
        assert!((0..6).all(|_| t.str(0).is_err()))
    })
    .unwrap();
    assert!(mb() < before + 50, "{} MB more", mb() - before);
}
/// Two names of one piece have one number, above 2^32: Lean's own `Name.mkNum` makes such ones, and no file is damaged.
#[test]
fn two_names_with_one_large_number() {
    use layout::{Array, Table};
    // (the anonymous one, `a`, `b`, and `a.n` and `b.n`, whose number is the only far one)
    let control = [
        0u8,
        1 | 0 << 2 | 0 << 4,
        1 | 0 << 2 | 0 << 4,
        2 | 1 << 2 | 3 << 4,
        2 | 1 << 2 | 3 << 4,
    ];
    // (one far number, whose length is the last one of `layout::far::LONG`)
    let mut piece = vec![1u8, 3];
    piece.extend(5_000_000_000u64.to_le_bytes());
    piece.extend(control);
    piece.extend([2, 0, 2, 0]);
    let strings = [vec![0u8, 1, 1], b"ab".to_vec()].concat();
    let runs = |t: Table, rows: u32, piece: u32| {
        (
            Array::Runs as u8,
            t as u8,
            2,
            [run(0, piece, 3), run(rows, piece + 1, 0)].concat(),
        )
    };
    let begins = (
        Array::Begins as u8,
        Table::Str as u8,
        2,
        [0u32, 2].iter().flat_map(|x| x.to_le_bytes()).collect(),
    );
    let file = small(
        &[runs(Table::Name, 5, 0), runs(Table::Str, 3, 1), begins],
        &[piece, strings],
    );
    let names = says("large-number", &file, |pack| {
        let t = TermTables::of(pack).unwrap();
        (0..5)
            .map(|i| {
                t.kept_name(i)
                    .map(|n| n.to_string())
                    .map_err(|e| e.to_string())
            })
            .collect::<Vec<_>>()
    });
    println!("{names:?}");
    let names = names.unwrap();
    assert!(
        names.iter().all(|n| n.is_ok())
            && names[3..]
                .iter()
                .all(|n| n.as_ref().unwrap().ends_with("5000000000")),
        "{names:?}"
    );
}
/// The anonymous name is the first row of a file's names alone (spec 017 FR83): another row that says it's that one is an error, however it's asked for. (An import went by what the
/// row says, and gave a scalar; a page goes by the row's number, and had an object of zeros there.)
#[test]
fn the_anonymous_name_is_the_first_row_alone() {
    use layout::{Array, Table};
    // (no far number; the anonymous one, `a`, whose string's number is the byte at the end, and what says it's the anonymous one)
    let piece = vec![0u8, 0, 1 | 1 << 4, 0, 1];
    let strings = [vec![0u8, 1, 1], b"a".to_vec()].concat();
    let runs = |rows, piece, shift| [run(0, piece, shift), run(rows, piece + 1, 0)].concat();
    let begins = [0u32, 1].map(u32::to_le_bytes).concat();
    let file = small(
        &[
            (Array::Runs as u8, Table::Name as u8, 2, runs(3, 0, 2)),
            (Array::Runs as u8, Table::Str as u8, 2, runs(2, 1, 1)),
            (Array::Begins as u8, Table::Str as u8, 2, begins),
        ],
        &[piece, strings],
    );
    says("anonymous", &file, |pack| {
        let t = TermTables::of(pack).unwrap();
        assert_eq!(t.name(0).unwrap(), slean_term::NameView::Anonymous);
        assert!(
            t.name(1)
                .is_ok_and(|n| matches!(n, slean_term::NameView::Str(..)))
        );
        assert!(t.name(2).is_err() && t.kept_name(2).is_err() && t.name_hash(2).is_err());
    })
    .unwrap();
}
/// A library's file without a module has no `.ilean`.
#[test]
fn a_file_without_modules() {
    let file = small(&[], &[]);
    let has = says("nothing", &file, |pack| slean_pack::ilean::is_in(pack));
    assert_eq!(has, Ok(false));
}
/// A control byte of a name whose upper two bits aren't 0 is none.
#[test]
fn a_name_s_control_byte_that_says_more() {
    use layout::{Array, Table};
    for more in 1..4u8 {
        let piece = [vec![0u8], vec![0, 1 | more << 6]].concat();
        let runs = |t: Table, rows: u32, piece: u32| {
            (
                Array::Runs as u8,
                t as u8,
                2,
                [run(0, piece, 3), run(rows, piece + 1, 0)].concat(),
            )
        };
        let begins = (
            Array::Begins as u8,
            Table::Str as u8,
            2,
            [0u32, 1].iter().flat_map(|x| x.to_le_bytes()).collect(),
        );
        let file = small(
            &[runs(Table::Name, 2, 0), runs(Table::Str, 2, 1), begins],
            &[piece, [vec![0u8, 1], b"a".to_vec()].concat()],
        );
        let name = says("control", &file, |pack| {
            TermTables::of(pack)
                .unwrap()
                .name(1)
                .map_err(|e| e.to_string())
        });
        assert!(name.clone().and_then(|n| n).is_err(), "{more}: {name:?}");
    }
}
/// A value that says it has more references than the piece has bytes left, but no more than there are behind it.
#[test]
fn references_that_end_behind_their_piece() {
    use layout::{Array, Table};
    let shape = [
        vec![slean_pack::format::value_kind::ARRAY, 0],
        u16::MAX.to_le_bytes().to_vec(),
        vec![0, 0, layout::value::ALL, 0],
        vec![0; 16],
    ]
    .concat();
    for many in 1..40u8 {
        for there in 0..=many.min(20) {
            let piece = [vec![0u8; 8], vec![0, many], vec![0; there.into()]].concat();
            // (an array's object: three words, and one for each reference)
            let begins = [0u32, 3 + u32::from(many)].map(u32::to_le_bytes).concat();
            let file = small(
                &[
                    (
                        Array::Runs as u8,
                        Table::Value as u8,
                        2,
                        [run(0, 0, 0), run(1, 1, 0)].concat(),
                    ),
                    (Array::Shapes as u8, Table::Value as u8, 1, shape.clone()),
                    (Array::Begins as u8, Table::Value as u8, 2, begins),
                ],
                &[piece],
            );
            let is = says(&format!("refs-{many}-{there}"), &file, |pack| {
                let v = pack.values().unwrap();
                v.get(0)
                    .map_err(|e| e.to_string())?
                    .fields()
                    .collect::<Result<Vec<_>, _>>()
                    .map(|f| f.len())
                    .map_err(|e| e.to_string())
            });
            let is = is.and_then(|n| n);
            assert_eq!(
                is.is_ok(),
                many == there,
                "{many} references, {there} bytes for them: {is:?}"
            );
        }
    }
}
/// spec 017 FR83: whoever makes a page asks for a value's references from the first one on that lies there, and where its scalars alone do, for those behind the last one. Each time they're the
/// same ones, however many the piece has before them and whether any come behind them.
#[test]
fn references_from_any_one_on() {
    use slean_pack::format::{Ref, value_kind};
    // (a number of each length among them: none, a byte, two, far)
    let refs = |n: u32, row: u32| {
        (0..n).map(move |k| Ref::Scalar([u64::from(row), 5, 300, 1 << 40][k as usize % 4]))
    };
    let mut asked = 0;
    for rows in 1..=49u32 {
        let value = |row: u32| {
            let scalars = [row.to_le_bytes(), [7; 4]].concat();
            (value_kind::CTOR, 0, refs(row % 37, row).collect(), scalars)
        };
        let by_hand = slean_pack::form::changed::ByHand {
            values: (0..rows).map(value).collect(),
            ..Default::default()
        };
        let (file, ()) = by_hand.file(|_| ()).unwrap();
        let pack = Pack::of_bytes(file).unwrap();
        let values = pack.values().unwrap();
        for row in 0..rows {
            let value = values.get(row).unwrap();
            let all: Vec<Ref> = value.fields().map(Result::unwrap).collect();
            assert!(all.iter().copied().eq(refs(row % 37, row)));
            for from in 0..=all.len() {
                let its = value.fields_from(from).map(Result::unwrap);
                assert!(
                    its.eq(all[from..].iter().copied()),
                    "{row} of {rows}, from {from} on"
                );
                asked += 1;
            }
        }
    }
    assert!(asked > 10_000, "{asked}");
}
/// Whoever seals a file again whose value says that it has 2^64 - 1 references, or that it has one of 2^64 - 1 shapes, makes no room for them: the front is sealed as it is.
#[test]
fn a_file_sealed_again_that_says_large_counts() {
    use layout::{Array, Table};
    let shape = |refs: u16| {
        let its = [
            vec![slean_pack::format::value_kind::ARRAY, 0],
            refs.to_le_bytes().to_vec(),
        ];
        [its.concat(), vec![0, 0, layout::value::ALL, 0], vec![0; 16]].concat()
    };
    let most = [vec![0xFF; 9], vec![1]].concat();
    let pieces = [
        // (no far number; the first shape; how many references: given)
        (
            shape(u16::MAX),
            [vec![0u8; 8], vec![0], most.clone()].concat(),
        ),
        // (a shape that's said behind the rows)
        (
            shape(1),
            [vec![0u8; 8], vec![layout::value::RARE], most.clone()].concat(),
        ),
        // (so many far numbers of the first kind)
        (shape(1), [most, vec![0; 20]].concat()),
    ];
    for (shape, piece) in pieces {
        let file = small(
            &[
                (
                    Array::Runs as u8,
                    Table::Value as u8,
                    2,
                    [run(0, 0, 0), run(1, 1, 0)].concat(),
                ),
                (Array::Shapes as u8, Table::Value as u8, 1, shape),
                (
                    Array::Begins as u8,
                    Table::Value as u8,
                    2,
                    [0u32, 3].map(u32::to_le_bytes).concat(),
                ),
            ],
            &[piece],
        );
        assert!(
            slean_pack::form::changed::sealed_again(file.clone()) == file,
            "nothing is another there"
        );
        let is = says("counts", &file, |pack| {
            pack.values()
                .unwrap()
                .get(0)
                .map(|_| ())
                .map_err(|e| e.to_string())
        });
        assert!(is.clone().and_then(|is| is).is_err(), "{is:?}");
    }
}
/// Runs that all name the same pieces: the file is refused about as fast as it's read.
#[test]
fn runs_that_name_the_same_pieces_again_and_again() {
    use layout::{Array, Table};
    let (pieces, runs) = (40_000u32, 80_000u32);
    let mut its: Vec<u8> = (0..runs).flat_map(|i| run(i * pieces, 0, 0)).collect();
    its.extend(run(runs * pieces, pieces, 0));
    let file = small(
        &[(Array::Runs as u8, Table::Name as u8, runs + 1, its)],
        &vec![vec![0u8]; pieces as usize],
    );
    let since = Took::now();
    let r = open("runs", &file).map(|_| ());
    let took = since.elapsed();
    println!("a file of {} kB: {r:?} after {took:?}", file.len() / 1024);
    assert!(r.is_err() && took.as_millis() < 500, "{took:?}");
}
/// The library's file as it was written, for whoever asks what two files have both.
fn good() -> &'static std::sync::Arc<Pack> {
    static GOOD: std::sync::OnceLock<std::sync::Arc<Pack>> = std::sync::OnceLock::new();
    GOOD.get_or_init(|| std::sync::Arc::new(Pack::of_bytes(library()).unwrap()))
}
/// What an import by names asks of a file, alone and beside another one.
fn by_names(pack: &std::sync::Arc<Pack>, hashes: &[u64], one: &mut impl FnMut(bool)) {
    use slean_pack::together::{File, Functions, Place, Scope, Together};
    let file = |pack: &std::sync::Arc<Pack>, from: u32, one: &mut dyn FnMut(bool)| {
        let mut file = File::new(pack, from)?;
        let modules = pack.modules().map_or(0, |m| m.len());
        for row in 0..=modules {
            let functions = match row % 3 {
                0 => Functions::All,
                1 => Functions::Others(row),
                _ => Functions::Listed(row),
            };
            let place = Place {
                module: from + row,
                levels: [Some((row % 3) as u8), Some(0)],
                functions,
            };
            one(file.add(row, place).is_some());
        }
        Some(file)
    };
    let modules = pack.modules().map_or(0, |m| m.len());
    let values = pack.values().map_or(0, |v| v.len());
    for i in 0..=values.min(3000) {
        one(adapter::each_import(pack, i, |name, how| Ok((name, how))).is_ok());
        let hash = hashes
            .get(i as usize % hashes.len().max(1))
            .copied()
            .unwrap_or(7);
        let is = |name: u32| Ok(TermTables::of(pack)?.name(name).is_ok());
        for module in 0..=modules.min(4) {
            one(slean_pack::index::function_among(pack, (module, i), hash, is).is_ok());
        }
        // (whatever the row is, an entry has a name there or it's an error; and there's none behind the last)
        let Ok(its) = Named::of(pack, i) else {
            one(false);
            continue;
        };
        let last = (0..100).position(|at| its.entry(at).is_err());
        for at in 0..=last.unwrap_or(99) {
            one(its.row(at).is_ok());
            one(its.name(at).is_ok());
            one(its.hash(at).is_ok());
        }
    }
    for module in 0..=modules {
        slean_pack::index::is_in_order(pack, module);
    }
    let Some(its) = file(pack, 0, one) else {
        return one(false);
    };
    let all: Vec<File> = [Some(its), file(good(), 1000, one)]
        .into_iter()
        .flatten()
        .collect();
    let Ok(all) = Together::of(all) else {
        return one(false);
    };
    one(all.of_two().is_ok());
    one(all.of_several().is_ok());
    one(all.in_two().is_ok());
    for h in hashes.iter().take(1500) {
        for scope in [Scope::Private, Scope::Public] {
            for is_function in [false, true] {
                let none = all.any(scope, is_function, *h, |at| all.name(at).map(|_| false));
                one(none.is_ok());
            }
        }
    }
}
/// Everything that somebody can ask of a pack's tables, once: how many rows, and how many errors.
fn everything(pack: &std::sync::Arc<Pack>) -> (usize, usize) {
    use slean_pack::index::{Index, IrIndex};
    let (mut n, mut bad) = (0, 0);
    let mut one = |ok: bool| {
        n += 1;
        bad += usize::from(!ok)
    };
    let mut hashes = Vec::new();
    let Ok(t) = TermTables::of(pack) else {
        return (0, 1);
    };
    let (names, strs, exprs) = t.rows();
    let [_, lists, nats, mdatas, syntaxes] = t.side_counts();
    for i in 0..=strs {
        one(t.string_begins(i).is_ok());
        one(t.str(i).is_ok());
    }
    for i in (0..=names).rev() {
        one(t.name(i).is_ok());
        let h = t.name_hash(i);
        one(h.is_ok());
        hashes.extend(h.ok());
        one(t.kept_name(i).is_ok());
    }
    for i in 0..=t.n_levels {
        one(t.level(i).is_ok());
    }
    for i in 0..=lists {
        one(t.level_list_begins(i).is_ok());
        one(t.levels(i).is_ok());
    }
    let listed = t.level_lists().map_or(0, |l| l.1);
    for k in (0..listed.min(5000)).chain(listed..listed + 2) {
        one(t.listed_level(k).is_ok());
    }
    for i in 0..=nats {
        one(t.nat(i).is_ok());
    }
    for i in 0..=mdatas {
        one(t.mdata(i).is_ok());
    }
    for i in 0..=syntaxes {
        one(t.syntax(i).is_ok());
    }
    for i in 0..=exprs {
        one(t.expr(i).is_ok());
    }
    if let Ok(v) = pack.values() {
        for i in 0..=v.len() {
            let Ok(v) = v.get(i) else {
                one(false);
                continue;
            };
            let all: Vec<_> = v.fields().map(|f| f.map_err(|e| e.to_string())).collect();
            for (k, f) in all.iter().enumerate().take(100) {
                assert_eq!(f, &v.field(k).map_err(|e| e.to_string()));
                one(f.is_ok());
            }
            one(v.field(all.len()).is_err());
            // (from any one on they're the same ones, and from behind the last one none)
            for from in [all.len() / 2, all.len() / 16 * 16, all.len()] {
                let its = v.fields_from(from).map(|f| f.map_err(|e| e.to_string()));
                assert!(its.eq(all[from..].iter().cloned()), "from {from} on");
            }
        }
    }
    // (what's below each value, for the numbers that some names there have: each row is gone through once)
    let values = pack.values().map_or(0, |v| v.len() as usize);
    for (prefix, rows) in [(names / 2, values + 1), (0, 100)] {
        let Ok(prefix) = t.kept_name(prefix) else {
            one(false);
            continue;
        };
        let (mut below, mut left) = (slean_pack::below::Below::default(), usize::MAX);
        let mut numbers = std::collections::BTreeSet::new();
        for row in (0..).take(rows) {
            one(below
                .numbers(pack, row, &prefix, &mut left, &mut numbers)
                .is_ok());
        }
        assert!(numbers.len() <= usize::MAX - left);
    }
    assert!(t.exprs_of_the_first_group() <= exprs);
    if let Ok(l) = pack.lists() {
        for i in 0..=l.len() {
            one(l.get(i).map(|l| l.count()).is_ok());
        }
    }
    let mut consts = 0;
    if let Ok(c) = pack.consts() {
        consts = c.len();
        for i in 0..=c.len() {
            one(c.get(i).is_ok());
        }
    }
    by_names(pack, &hashes, &mut one);
    if let Ok(m) = pack.modules() {
        for i in 0..=m.len() {
            one(m.get(i).is_ok());
            if i < m.len() {
                one(adapter::imports_in(pack, i).is_ok());
                let _ = slean_pack::ilean::of_row(pack, i);
                one(pack.package_of(i).is_ok());
            }
        }
        one(adapter::module_names(pack).is_ok());
    }
    let parts = adapter::part_infos(pack);
    one(parts.is_ok());
    for part in parts.iter().flatten() {
        one(adapter::is_module_data(pack, part).is_ok());
    }
    one(slean_pack::ilean::is_in(pack));
    let _ = adapter::part_hashes(pack);
    hashes.extend([0, u64::MAX, 1 << 32]);
    if let Ok(index) = Index::of(pack) {
        for h in &hashes {
            index.modules(*h).for_each(|m| one(m < 1 << 20));
            one(index
                .consts(*h)
                .map(|c| c.filter(|c| *c < consts).count())
                .is_ok());
        }
    }
    if let Ok(index) = IrIndex::of(pack) {
        for h in &hashes {
            one(index.decls(*h).map(|c| c.count()).is_ok());
        }
    }
    one(pack.is_what_it_says());
    // (the module's official files, of a small one)
    if exprs < 5000 {
        one(adapter::module_files(pack).is_ok());
    }
    (n, bad)
}
struct Parts {
    head: Vec<u8>,
    front: Vec<u8>,
    pieces: Vec<Vec<u8>>,
    rows_at: usize,
}
/// The file apart: its front, and its pieces, unpacked.
fn apart(b: &[u8]) -> Parts {
    let long = word(b, layout::FRONT_LENGTH_AT);
    let (rows_at, n) = array(b, layout::Array::Pieces, layout::Table::Name);
    let mut at = layout::HEAD + long;
    let pieces = (0..n)
        .map(|i| {
            let (packed, unpacked) = (
                word(b, rows_at + i * layout::PIECE_ROW),
                word(b, rows_at + i * layout::PIECE_ROW + 4),
            );
            let its = &b[at..at + packed];
            at += packed;
            if packed == unpacked {
                return its.to_vec();
            }
            let mut room = vec![0; unpacked + slean_pack::form::lz4::margin(packed)];
            let from = room.len() - packed;
            room[from..].copy_from_slice(its);
            assert!(slean_pack::form::lz4::unpack(&mut room, packed, unpacked));
            room.truncate(unpacked);
            room
        })
        .collect();
    Parts {
        head: b[..layout::HEAD].to_vec(),
        front: b[layout::HEAD..layout::HEAD + long].to_vec(),
        pieces,
        rows_at: rows_at - layout::HEAD,
    }
}
/// One file of them, its pieces as they are, all checksums right.
fn together(
    of: &Parts,
    changed: Option<(usize, &[u8])>,
    front: Option<Vec<u8>>,
    lengths_too: bool,
) -> Vec<u8> {
    let mut b = [&of.head[..], front.as_ref().unwrap_or(&of.front)].concat();
    for (i, p) in of.pieces.iter().enumerate() {
        let p = match changed {
            Some((k, p)) if k == i => p,
            _ => p,
        };
        let at = layout::HEAD + of.rows_at + i * layout::PIECE_ROW;
        if lengths_too {
            b[at..at + 4].copy_from_slice(&(p.len() as u32).to_le_bytes());
            b[at + 4..at + 8].copy_from_slice(&(p.len() as u32).to_le_bytes());
            b[at + 8..at + 24].copy_from_slice(&sum(p));
        }
        b.extend(p);
    }
    seal(&mut b);
    b
}
/// The case `i` of `seed`: the file, and what was changed.
fn case(of: &Parts, seed: u64, i: u64) -> (Vec<u8>, String) {
    let mut r = slean_base::random::Random::of_case(seed, i);
    let odd = |r: &mut slean_base::random::Random| match r.below(8) {
        0 => 0u32,
        1 => u32::MAX,
        2 => 1 << 31,
        3 => 1,
        4 => 1 << r.below(32),
        5 => r.below(20),
        _ => r.bits() as u32,
    };
    if r.chance(1, 4) {
        // the front: a word or some, its pieces' lengths and sums as they were
        let mut front = of.front.clone();
        let mut said = String::from("front");
        for _ in 0..1 + r.below(3) {
            let at = loop {
                let at = 4 * r.below(front.len() / 4);
                let in_pieces =
                    at >= of.rows_at && at < of.rows_at + of.pieces.len() * layout::PIECE_ROW;
                if !in_pieces || r.chance(1, 50) {
                    break at;
                }
            };
            let was = u32::from_le_bytes(front[at..at + 4].try_into().unwrap());
            let new = match r.below(4) {
                0 => was.wrapping_add(1),
                1 => was.wrapping_sub(1),
                2 => {
                    let other = 4 * r.below(front.len() / 4);
                    u32::from_le_bytes(front[other..other + 4].try_into().unwrap())
                }
                _ => odd(&mut r),
            };
            front[at..at + 4].copy_from_slice(&new.to_le_bytes());
            said += &format!(" {at}: {was} -> {new}");
        }
        let mut whole = together(of, None, None, true);
        let rows = layout::HEAD + of.rows_at
            ..layout::HEAD + of.rows_at + of.pieces.len() * layout::PIECE_ROW;
        let its = whole[rows].to_vec();
        for (k, b) in its.iter().enumerate() {
            if front[of.rows_at + k] == of.front[of.rows_at + k] {
                front[of.rows_at + k] = *b
            }
        }
        whole[layout::HEAD..layout::HEAD + front.len()].copy_from_slice(&front);
        seal(&mut whole);
        return (whole, said);
    }
    let k = r.below(of.pieces.len());
    let mut p = of.pieces[k].clone();
    let mut said = format!("piece {k} of {} bytes", p.len());
    for _ in 0..1 + r.below(4) {
        let at = if r.chance(1, 3) {
            r.below(p.len().min(24))
        } else {
            r.below(p.len())
        };
        match r.below(10) {
            0..5 => {
                let v = match r.below(6) {
                    0 => 0,
                    1 => 255,
                    2 => p[at].wrapping_add(1),
                    3 => p[at].wrapping_sub(1),
                    4 => p[at] ^ 1 << r.below(8u32),
                    _ => r.bits() as u8,
                };
                said += &format!(" [{at}] {} -> {v}", p[at]);
                p[at] = v
            }
            5 => {
                let n = 1 + r.below(20usize);
                let v = r.bits() as u8;
                p.splice(at..at, vec![v; n]);
                said += &format!(" {n} of {v} at {at}")
            }
            6 => {
                let to = (at + 1 + r.below(20usize)).min(p.len());
                p.drain(at..to);
                said += &format!(" without {at}..{to}")
            }
            7 => {
                p.truncate(at.max(1));
                said += &format!(" cut at {at}")
            }
            8 => {
                let n = 1 + r.below(20usize);
                p.extend((0..n).map(|_| r.bits() as u8));
                said += &format!(" {n} more")
            }
            _ => {
                let to = r.below(p.len());
                p.swap(at, to);
                said += &format!(" {at} and {to} changed over")
            }
        }
        if p.is_empty() {
            p.push(0)
        }
    }
    (together(of, Some((k, &p)), None, true), said)
}
/// Files of a library and of a module, each changed somewhere, all checksums right: whatever is asked of them is a row or an error.
#[test]
fn whatever_a_file_says() {
    let cases: u64 = std::env::var("CASES")
        .ok()
        .and_then(|n| n.parse().ok())
        .unwrap_or(2000);
    let seed: u64 = std::env::var("SEED")
        .ok()
        .and_then(|n| n.parse().ok())
        .unwrap_or(1);
    let modules = [
        "Init.Coe",
        "Init.Data.Cast",
        "Init.Grind.Tactics",
        "Lean.Widget.UserWidget",
    ];
    let own = modules.map(module_file);
    let packs = own.iter().map(|b| Pack::of_bytes(b.clone()).unwrap());
    let library = merge::package_of(packs).unwrap();
    let files = [apart(&library), apart(&own[2]), apart(&own[3])];
    thread_local! { static AT: std::cell::RefCell<String> = const { std::cell::RefCell::new(String::new()) } }
    std::panic::set_hook(Box::new(|why| {
        // (who called it says more than the slice's own words)
        let trace = std::backtrace::Backtrace::force_capture().to_string();
        let ours = trace
            .lines()
            .filter(|l| l.contains("slean_pack::"))
            .take(3)
            .map(|l| l.trim().split(": ").last().unwrap_or(""))
            .collect::<Vec<_>>()
            .join(" < ");
        AT.with(|at| {
            *at.borrow_mut() = format!(
                "{} {ours}",
                why.location()
                    .map(|l| format!("{}:{}", l.file(), l.line()))
                    .unwrap_or_default()
            )
        });
    }));
    for f in &files {
        let whole = std::sync::Arc::new(Pack::of_bytes(together(f, None, None, true)).unwrap());
        println!(
            "{} pieces, a front of {} bytes: {:?} rows, errors",
            f.pieces.len(),
            f.front.len(),
            everything(&whole)
        );
    }
    let next = std::sync::atomic::AtomicU64::new(0);
    let bad = std::sync::Mutex::new(std::collections::BTreeMap::<String, (u64, String)>::new());
    let slow = std::sync::Mutex::new(Vec::new());
    let outcomes = std::sync::Mutex::new([0u64; 3]);
    std::thread::scope(|s| {
        for _ in 0..std::thread::available_parallelism()
            .map_or(8, |n| n.get())
            .min(100)
        {
            s.spawn(|| {
                loop {
                    let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if i >= cases {
                        return;
                    }
                    let (file, said) = case(&files[(i % 3) as usize], seed, i);
                    let since = Took::now();
                    let r = std::panic::catch_unwind(|| {
                        Pack::of_bytes(file).map(|p| everything(&std::sync::Arc::new(p)))
                    });
                    let took = since.elapsed().as_millis();
                    let which = match &r {
                        Ok(Err(_)) => 0,
                        Ok(Ok(_)) => 1,
                        Err(_) => 2,
                    };
                    outcomes.lock().unwrap()[which] += 1;
                    if took > 3000 {
                        slow.lock().unwrap().push((took, i, said.clone()))
                    }
                    if let Err(e) = r {
                        let text = e
                            .downcast_ref::<String>()
                            .cloned()
                            .or_else(|| e.downcast_ref::<&str>().map(|s| s.to_string()))
                            .unwrap_or_default();
                        let kind: String = text
                            .chars()
                            .map(|c| if c.is_ascii_digit() { '#' } else { c })
                            .collect::<String>()
                            .split('#')
                            .filter(|p| !p.is_empty())
                            .collect::<Vec<_>>()
                            .join("#")
                            .chars()
                            .take(160)
                            .collect();
                        let at = AT.with(|at| at.borrow().clone());
                        let mut bad = bad.lock().unwrap();
                        let e = bad
                            .entry(format!("{at}: {kind}"))
                            .or_insert((0, format!("case {i} of the seed {seed}: {said}: {text}")));
                        e.0 += 1;
                    }
                }
            });
        }
    });
    let _ = std::panic::take_hook();
    let (bad, slow) = (bad.into_inner().unwrap(), slow.into_inner().unwrap());
    println!(
        "{cases} files: refused, read, PANICS: {:?}; slow: {slow:?}; {} MB",
        outcomes.into_inner().unwrap(),
        mb()
    );
    for (kind, (n, first)) in &bad {
        println!(
            "{n} times {kind}\n      {}",
            first.chars().take(400).collect::<String>()
        )
    }
    assert!(bad.is_empty() && slow.is_empty());
}
/// A module's own file whose `.ilean` is a tree a million deep, in some KB: whoever reads it gets nothing, and doesn't run out of the stack. (That ends a process, so a second one
/// asks.)
#[test]
fn a_deep_ilean() {
    if std::env::var_os("DEEP").is_none() {
        let me = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "a_deep_ilean", "--nocapture"])
            .env("DEEP", "1")
            .output()
            .unwrap();
        assert!(
            me.status.success(),
            "{}: {}",
            me.status,
            String::from_utf8_lossy(&me.stderr)
                .lines()
                .filter(|l| !l.contains("jemalloc"))
                .take(3)
                .collect::<Vec<_>>()
                .join(" ")
        );
        return;
    }
    let of = apart(&module_file("Init.Coe"));
    let whole = together(&of, None, None, true);
    let (at, _) = array(&whole, layout::Array::Runs, layout::Table::Ilean);
    let k = word(&whole, at + 4);
    let mut tree = vec![1u8];
    tree.extend([6u8, 1].repeat(1 << 20));
    tree.push(0);
    let mut piece = Vec::new();
    layout::put_number(&mut piece, tree.len() as u64);
    piece.extend(tree);
    // (one row a piece: so it may be longer than 64 KB)
    let mut front = of.front.clone();
    front[at - layout::HEAD + 8] = 0;
    let file = together(&of, Some((k, &piece)), Some(front), true);
    println!("a file of {} KB", file.len() / 1024);
    let pack = std::sync::Arc::new(Pack::of_bytes(file).unwrap());
    assert!(slean_pack::ilean::is_in(&pack));
    println!("{:?}", slean_pack::ilean::of_row(&pack, 0).map(|b| b.len()));
}
/// How long the front is may be any number. Here a small file of each length.
#[test]
fn a_front_of_any_length() {
    use layout::{Array, Table};
    let runs = |rows: u32| {
        (
            Array::Runs as u8,
            Table::Name as u8,
            rows + 1,
            (0..=rows).flat_map(|i| run(i, i, 0)).collect::<Vec<u8>>(),
        )
    };
    let mut refused = Vec::new();
    for rows in 1..60u32 {
        // (each a piece of its own: the anonymous name, and names with the number 0 below it)
        let piece = |i: u32| {
            if i == 0 {
                vec![0u8, 0]
            } else {
                vec![0u8, 2 | 1 << 2, 1]
            }
        };
        let file = small(&[runs(rows)], &(0..rows).map(piece).collect::<Vec<_>>());
        let long = word(&file, layout::FRONT_LENGTH_AT);
        if let Err(e) = open("length", &file) {
            refused.push((long, e))
        }
    }
    let refused: Vec<_> = refused
        .iter()
        .map(|(long, e)| (long, e.rsplit(": ").next().unwrap_or("")))
        .collect();
    assert!(refused.is_empty(), "{refused:?}");
}

/// Names of which each is the prefix of the next one: all their hashes, from the last one on, in about the time that it takes for as many names without a prefix.
#[test]
fn hashes_of_a_name_with_many_parts() {
    use layout::{Array, Table};
    let (shift, deep) = (10, 20_000u32);
    let piece = |from: u32| {
        let rows = (deep - from).min(1 << shift);
        let is_first = |i: u32| from + i == 0;
        let control = (0..rows).map(|i| if is_first(i) { 0 } else { 1 | 1 << 2 | 1 << 4 });
        let numbers = (0..rows).filter(|i| !is_first(*i)).flat_map(|_| [1u8, 1]);
        [0u8]
            .into_iter()
            .chain(control)
            .chain(numbers)
            .collect::<Vec<u8>>()
    };
    let mut pieces: Vec<Vec<u8>> = (0..deep).step_by(1 << shift).map(piece).collect();
    let n = pieces.len() as u32;
    pieces.push(vec![0, 1, b'a']);
    let runs = |t: Table, rows: u32, piece: u32, end: u32| {
        (
            Array::Runs as u8,
            t as u8,
            2,
            [run(0, piece, shift), run(rows, end, 0)].concat(),
        )
    };
    let begins = [0u32, 1].iter().flat_map(|x| x.to_le_bytes()).collect();
    let file = small(
        &[
            runs(Table::Name, deep, 0, n),
            runs(Table::Str, 2, n, n + 1),
            (Array::Begins as u8, Table::Str as u8, 2, begins),
        ],
        &pieces,
    );
    let since = Took::now();
    let fine = says("deep", &file, |pack| {
        let t = TermTables::of(pack).unwrap();
        (0..deep).rev().all(|i| t.name_hash(i).is_ok())
    });
    assert_eq!(fine, Ok(true));
    assert!(
        since.elapsed().as_millis() < 300,
        "a file of {} KB: {:?}",
        file.len() / 1024,
        since.elapsed()
    );
}

/// Many rows that have a run each, before one long run: whoever asks for them finds each about as fast as in any other table.
#[test]
fn a_run_for_each_row() {
    use layout::{Array, Table};
    let (many, long) = (100_000u32, 1u32 << 14);
    let rows = many + (long << 16);
    // (65,536 zeros: as many empty texts)
    let mut zeros = vec![0x1Fu8, 0, 1, 0];
    let mut more = (1usize << 16) - 1 - 4 - 15 - 5;
    while more >= 255 {
        zeros.push(255);
        more -= 255;
    }
    zeros.push(more as u8);
    zeros.extend([0x50, 0, 0, 0, 0, 0]);
    let mut runs: Vec<u8> = (0..many).flat_map(|i| run(i, i, 0)).collect();
    runs.extend(run(many, many, 16));
    runs.extend(run(rows, many + long, 0));
    let pieces: Vec<Vec<u8>> = (0..many)
        .map(|_| vec![0u8])
        .chain((0..long).map(|_| zeros.clone()))
        .collect();
    let begins = vec![0u8; 4 * (many + long + 1) as usize];
    let mut file = small(
        &[
            (Array::Runs as u8, Table::Str as u8, many + 2, runs),
            (
                Array::Begins as u8,
                Table::Str as u8,
                many + long + 1,
                begins,
            ),
        ],
        &pieces,
    );
    let (at, _) = array(&file, Array::Pieces, Table::Name);
    for i in many as usize..(many + long) as usize {
        let at = at + i * layout::PIECE_ROW + 4;
        file[at..at + 4].copy_from_slice(&(1u32 << 16).to_le_bytes());
    }
    seal(&mut file);
    let since = Took::now();
    let fine = says("run-each", &file, |pack| {
        let t = TermTables::of(pack).unwrap();
        (0..many).chain([rows - 1]).all(|i| t.str(i) == Ok(""))
    });
    assert_eq!(fine, Ok(true));
    assert!(
        since.elapsed().as_millis() < 500,
        "a file of {} KB: {:?}",
        file.len() / 1024,
        since.elapsed()
    );
}
/// Modules that a text of a megabyte says who made: nobody has it once for each of their files.
#[test]
fn many_modules_with_one_long_maker() {
    if !is_alone("many_modules_with_one_long_maker") {
        return;
    }
    use layout::{Array, Table};
    let (modules, long) = (300u32, 1usize << 20);
    let text = [
        &(long as u32).to_le_bytes()[..],
        &vec![b'4'; long],
        &0u32.to_le_bytes(),
    ]
    .concat();
    // (the module `i` is called `a.i`; a head of a file for each, of the level 0)
    let names = {
        let rows = modules + 2;
        let control = (0..rows).map(|i| match i {
            0 => 0u8,
            1 => 1,
            _ if i - 2 < 256 => 2 | 2 << 2 | 1 << 4,
            _ => 2 | 2 << 2 | 2 << 4,
        });
        let numbers = (2..rows).flat_map(|i| {
            let n = i - 2;
            let mut b = ((i - 1) as u16).to_le_bytes().to_vec();
            b.push(n as u8);
            if n > 255 {
                b.push((n >> 8) as u8)
            }
            b
        });
        [0u8]
            .into_iter()
            .chain(control)
            .chain(numbers)
            .collect::<Vec<u8>>()
    };
    let module = |i: u32| {
        let mut row = [0u32; layout::module::ROW / 4];
        row[layout::module::NAME] = i + 2;
        row.iter()
            .flat_map(|w| w.to_le_bytes())
            .collect::<Vec<u8>>()
    };
    let hash = |i: u32| {
        let a = slean_base::names::hash(
            slean_base::names::ANONYMOUS_HASH,
            slean_base::names::Part::Str("a"),
        );
        (slean_base::names::hash(a, slean_base::names::Part::Num(i.into())) >> 32) as u32
    };
    let mut by_name: Vec<(u32, u32)> = (0..modules).map(|i| (hash(i), i)).collect();
    by_name.sort();
    // (columns: the module's number goes up by one, all others are 0)
    let mut heads = vec![0u8];
    heads.extend(vec![2u8; modules as usize - 1]);
    heads.extend(vec![0u8; (layout::part::COLUMNS - 1) * modules as usize]);
    let shift = |n: u32| n.next_power_of_two().ilog2() as u8;
    let runs = |t: Table, rows: u32, piece: u32| {
        (
            Array::Runs as u8,
            t as u8,
            2,
            [run(0, piece, shift(rows)), run(rows, piece + 1, 0)].concat(),
        )
    };
    let file = small(
        &[
            runs(Table::Name, modules + 2, 0),
            runs(Table::Str, 2, 1),
            runs(Table::Part, modules, 2),
            (
                Array::Begins as u8,
                Table::Str as u8,
                2,
                [0u32, 1].iter().flat_map(|x| x.to_le_bytes()).collect(),
            ),
            (
                Array::Modules as u8,
                0,
                modules,
                (0..modules).flat_map(module).collect(),
            ),
            (
                Array::ModulesByName as u8,
                0,
                modules,
                by_name
                    .iter()
                    .flat_map(|(h, i)| [h.to_le_bytes(), i.to_le_bytes()].concat())
                    .collect(),
            ),
            (Array::Makers as u8, 0, 1, text),
        ],
        &[names, vec![0, 1, b'a'], heads],
    );
    let before = mb();
    let r = says("long-maker", &file, |pack| {
        let parts = adapter::part_infos(pack)
            .map(|p| (p.len(), p[0].lean_version.len()))
            .map_err(|e| e.to_string());
        parts.map(|p| (p, mb().saturating_sub(before)))
    });
    println!("a file of {} KB: {r:?}", file.len() / 1024);
    let r = std::panic::catch_unwind(|| {
        let pack = open("long-maker", &file).ok()?;
        let parts = adapter::part_infos(&pack).ok()?;
        Some((parts.len(), mb().saturating_sub(before)))
    });
    assert!(
        !matches!(r, Ok(Some((_, more))) if more > 100),
        "{} KB: {r:?} (heads, MB)",
        file.len() / 1024
    );
}

/// Names of which each piece has a long one and another below the long one of the piece before: whoever wants the last one's hash doesn't go through all pieces one inside the other. (Running out
/// of the stack ends a process, so a second one asks, on a thread with 2 MB.)
#[test]
fn hashes_of_long_names_in_many_pieces() {
    use layout::{Array, Table};
    const EACH: u32 = 128;
    if let Some(pieces) = std::env::var("LONG_NAMES")
        .ok()
        .and_then(|n| n.parse::<u32>().ok())
    {
        let piece = |k: u32| {
            // (one far number, 0: the anonymous name)
            let mut b = vec![1u8, 0, 0];
            let how = |i: u32| match (k, i) {
                (0, 0) => 0,
                (0, _) => 1 | 1 << 2 | 1 << 4,
                (_, 1) => 1 | 3 << 2 | 1 << 4,
                _ => 1 | 1 << 2 | 1 << 4,
            };
            b.extend((0..EACH).map(how));
            let numbers = (0..EACH).flat_map(|i| match (k, i) {
                (0, 0) => vec![],
                (0, _) => vec![1u8, 1],
                (_, 1) => vec![0, 1],
                _ => vec![1, 1],
            });
            b.extend(numbers);
            b
        };
        let mut all: Vec<Vec<u8>> = (0..pieces).map(piece).collect();
        all.push(vec![0, 1, b'a']);
        let runs = |t: Table, rows: u32, piece: u32, end: u32, shift: u8| {
            let its = [run(0, piece, shift), run(rows, end, 0)].concat();
            (Array::Runs as u8, t as u8, 2, its)
        };
        let begins = [0u32, 1].iter().flat_map(|x| x.to_le_bytes()).collect();
        let file = small(
            &[
                runs(Table::Name, EACH * pieces, 0, pieces, 7),
                runs(Table::Str, 2, pieces, pieces + 1, 1),
                (Array::Begins as u8, Table::Str as u8, 2, begins),
            ],
            &all,
        );
        println!("a file of {} KB", file.len() / 1024);
        let last = EACH * pieces - 1;
        let hash = says("long-names", &file, |pack| {
            TermTables::of(pack)
                .unwrap()
                .name_hash(last)
                .map_err(|e| e.to_string())
        });
        println!("{hash:?}");
        assert!(matches!(hash, Ok(Ok(_))));
        return;
    }
    for pieces in [100u32, 1_000, 10_000] {
        let mut me = std::process::Command::new(std::env::current_exe().unwrap());
        let me = me.args([
            "--exact",
            "hashes_of_long_names_in_many_pieces",
            "--nocapture",
        ]);
        let me = me.env("LONG_NAMES", pieces.to_string()).output().unwrap();
        let said = String::from_utf8_lossy(&me.stdout)
            .lines()
            .filter(|l| l.starts_with("a file") || l.starts_with("Ok") || l.starts_with("Err"))
            .collect::<Vec<_>>()
            .join(", ");
        println!("{pieces} pieces: {}: {said}", me.status);
        assert!(
            me.status.success(),
            "{pieces} pieces: {}: {said}",
            me.status
        );
    }
}
/// Modules with a name of their own each, and the front says that all of these have one hash: the file is refused, or opened about as fast as it's read.
#[test]
fn many_modules_that_are_said_to_have_one_hash() {
    use layout::{Array, Table};
    let modules = 10_000u32;
    let numbers = |i: u32| {
        // (the module `i` is `a.i`: how far before it `a` is, and the number)
        let (back, n) = ((i + 1) as u16, i as u16);
        [back.to_le_bytes(), n.to_le_bytes()].concat()
    };
    let rows = modules + 2;
    let control = (0..rows).map(|i| match i {
        0 => 0u8,
        1 => 1 | 1 << 2 | 1 << 4,
        _ => 2 | 2 << 2 | 2 << 4,
    });
    let names: Vec<u8> = [0u8]
        .into_iter()
        .chain(control)
        .chain([1, 1])
        .chain((0..modules).flat_map(numbers))
        .collect();
    let module = |i: u32| {
        let mut row = [0u32; layout::module::ROW / 4];
        row[layout::module::NAME] = i + 2;
        row.iter()
            .flat_map(|w| w.to_le_bytes())
            .collect::<Vec<u8>>()
    };
    let shift = |n: u32| n.next_power_of_two().ilog2() as u8;
    let runs = |t: Table, rows: u32, piece: u32| {
        let its = [run(0, piece, shift(rows)), run(rows, piece + 1, 0)].concat();
        (Array::Runs as u8, t as u8, 2, its)
    };
    let begins = [0u32, 1].iter().flat_map(|x| x.to_le_bytes()).collect();
    let by_name = (0..modules)
        .flat_map(|i| [7u32, i])
        .flat_map(u32::to_le_bytes)
        .collect();
    let file = small(
        &[
            runs(Table::Name, rows, 0),
            runs(Table::Str, 2, 1),
            (Array::Begins as u8, Table::Str as u8, 2, begins),
            (
                Array::Modules as u8,
                0,
                modules,
                (0..modules).flat_map(module).collect(),
            ),
            (Array::ModulesByName as u8, 0, modules, by_name),
        ],
        &[names, vec![0, 1, b'a']],
    );
    let since = Took::now();
    let r = open("one-hash", &file).map(|pack| adapter::module_names(&pack).map(|n| n.len()).ok());
    let took = since.elapsed();
    println!("a file of {} KB: {r:?} after {took:?}", file.len() / 1024);
    assert!(
        took.as_millis() < 300,
        "a file of {} KB: {r:?} after {took:?}",
        file.len() / 1024
    );
}

/// One expression alone in its piece, as at the end of a group: `f a`, where `a` is a row far before it with a small number, as `Nat` is one of the first in each library, and `f` is the row
/// right before it. No file is damaged.
#[test]
fn a_piece_of_one_expression() {
    use layout::{Array, Table};
    const EACH: u32 = 1 << 14;
    let bvars = [
        vec![0u8],
        vec![layout::expr::OTHER << 4; EACH as usize],
        vec![layout::expr::BVAR; EACH as usize],
    ]
    .concat();
    let many = 5 * EACH;
    for far_away in [0u32, 5, 255, 256, 300, 5000] {
        for is_function in [true, false] {
            let long = 4 - far_away.leading_zeros() as usize / 8;
            let long = long.max(1);
            let (first, second) = if is_function { (3u8, 0u8) } else { (0, 3) };
            let last = [
                vec![1u8, long as u8 - 1],
                far_away.to_le_bytes()[..long].to_vec(),
                vec![layout::expr::APP << 4 | first << 2 | second, 0],
            ]
            .concat();
            let runs = [run(0, 0, 14), run(many, 5, 0), run(many + 1, 6, 0)].concat();
            let mut pieces = vec![bvars.clone(); 5];
            pieces.push(last);
            let file = small(&[(Array::Runs as u8, Table::Expr as u8, 3, runs)], &pieces);
            let is = says("one-expression", &file, |pack| {
                TermTables::of(pack)
                    .unwrap()
                    .expr(many)
                    .map(|e| format!("{e:?}"))
                    .map_err(|e| e.to_string())
            });
            let want = match is_function {
                true => format!("App(ExprId({far_away}), ExprId({}))", many - 1),
                false => format!("App(ExprId({}), ExprId({far_away}))", many - 1),
            };
            assert_eq!(is, Ok(Ok(want)));
        }
    }
}

/// Modules whose names are the last ones of one long chain, and the front says that all of these have one hash: whoever compares them doesn't write each of them out.
#[test]
fn many_modules_with_long_names_that_are_said_to_have_one_hash() {
    use layout::{Array, Table};
    let (modules, chain) = (10_000u32, 30_000u32);
    // (`a.a.a. …`: each name is the one before it, and `a`)
    let rows = chain + 1;
    let piece = |from: u32, to: u32| {
        let mut b = vec![0u8];
        b.extend((from..to).map(|i| if i == 0 { 0u8 } else { 1 | 1 << 2 | 1 << 4 }));
        b.extend((from..to).filter(|i| *i > 0).flat_map(|_| [1u8, 1]));
        b
    };
    let each = 1u32 << 11;
    let all: Vec<Vec<u8>> = (0..rows.div_ceil(each))
        .map(|k| piece(k * each, ((k + 1) * each).min(rows)))
        .collect();
    let n = all.len() as u32;
    let module = |i: u32| {
        let mut row = [0u32; layout::module::ROW / 4];
        row[layout::module::NAME] = rows - modules + i;
        row.iter()
            .flat_map(|w| w.to_le_bytes())
            .collect::<Vec<u8>>()
    };
    let begins = [0u32, 1].iter().flat_map(|x| x.to_le_bytes()).collect();
    let by_name = (0..modules)
        .flat_map(|i| [7u32, i])
        .flat_map(u32::to_le_bytes)
        .collect();
    let file = small(
        &[
            (
                Array::Runs as u8,
                Table::Name as u8,
                2,
                [run(0, 0, 11), run(rows, n, 0)].concat(),
            ),
            (
                Array::Runs as u8,
                Table::Str as u8,
                2,
                [run(0, n, 1), run(2, n + 1, 0)].concat(),
            ),
            (Array::Begins as u8, Table::Str as u8, 2, begins),
            (
                Array::Modules as u8,
                0,
                modules,
                (0..modules).flat_map(module).collect(),
            ),
            (Array::ModulesByName as u8, 0, modules, by_name),
        ],
        &[all, vec![vec![0, 1, b'a']]].concat(),
    );
    let last = says("long-modules", &file, |pack| {
        TermTables::of(pack)
            .unwrap()
            .name_hash(rows - 1)
            .map_err(|e| e.to_string())
    });
    println!("the last name's hash: {last:?}");
    let memory = || {
        std::fs::read_to_string("/proc/self/status")
            .unwrap()
            .lines()
            .find(|l| l.starts_with("VmHWM"))
            .unwrap()
            .to_string()
    };
    let (since, before) = (Took::now(), memory());
    let r = open("long-modules", &file).map(|_| ());
    let took = since.elapsed();
    println!(
        "a file of {} KB: opened: {r:?} after {took:?}; {before}, then {}",
        file.len() / 1024,
        memory()
    );
    assert!(
        took.as_millis() < 300,
        "a file of {} KB: {r:?} after {took:?}",
        file.len() / 1024
    );
}

/// Modules with names of their own that all end in one long text, and the front says that all of these have one hash: whoever compares them goes through that text once, not for each of them.
#[test]
fn many_modules_whose_names_end_in_one_long_text() {
    names_that_end_in(layout::name::STR, b'b');
    // (or in one large number)
    names_that_end_in(layout::name::BIG_NUM, b'7');
}

/// `kind`: what the last part of the names is; `letter`: what its text has a million times.
fn names_that_end_in(kind: u8, letter: u8) {
    use layout::{Array, Table};
    let (modules, long) = (10_000u32, 1usize << 20);
    // (row 0 is the anonymous name, 1 is `a`, then come `a.0`, `a.1`, …, and behind them each of these with the long text)
    let rows = 2 + 2 * modules;
    let of = |i: u32| -> (u8, Vec<u8>) {
        match i {
            0 => (0, vec![]),
            1 => (1 | 1 << 2 | 1 << 4, vec![1, 1]),
            i if i < 2 + modules => {
                // (a number: how far before it `a` is, and which one)
                let its = [
                    ((i - 1) as u16).to_le_bytes(),
                    ((i - 2) as u16).to_le_bytes(),
                ];
                (2 | 2 << 2 | 2 << 4, its.concat())
            }
            // (a text: how far before it the name with the number is, and string 2)
            _ => (
                kind | 2 << 2 | 1 << 4,
                [&(modules as u16).to_le_bytes()[..], &[2]].concat(),
            ),
        }
    };
    let each = 1u32 << 11;
    let piece = |k: u32| {
        let its: Vec<_> = (k * each..((k + 1) * each).min(rows)).map(of).collect();
        let control = its.iter().map(|of| of.0);
        [0u8]
            .into_iter()
            .chain(control)
            .chain(its.iter().flat_map(|of| of.1.clone()))
            .collect::<Vec<u8>>()
    };
    let mut pieces: Vec<Vec<u8>> = (0..rows.div_ceil(each)).map(piece).collect();
    let n = pieces.len() as u32;
    // (the strings: "", "a", and the long one in a piece of its own)
    pieces.push(vec![0, 1, b'a']);
    let mut text = Vec::new();
    let mut l = long;
    while l > 127 {
        text.push((l & 127) as u8 | 128);
        l >>= 7;
    }
    text.push(l as u8);
    // (packed by hand: the length and one `b`, that one again and again, and five of them as they are)
    let (first, last) = (text.len() + 1, 5);
    let again = long - 1 - last;
    let mut packed = vec![(first as u8) << 4 | 15];
    packed.extend(&text);
    packed.extend([letter, 1, 0]);
    let mut more = again - 4 - 15;
    while more >= 255 {
        packed.push(255);
        more -= 255;
    }
    packed.push(more as u8);
    packed.push((last as u8) << 4);
    packed.extend([letter; 5]);
    let unpacked = text.len() + long;
    pieces.push(packed);
    let module = |i: u32| {
        let mut row = [0u32; layout::module::ROW / 4];
        row[layout::module::NAME] = 2 + modules + i;
        row.iter()
            .flat_map(|w| w.to_le_bytes())
            .collect::<Vec<u8>>()
    };
    let begins = [0u32, 1, 1 + long as u32]
        .iter()
        .flat_map(|x| x.to_le_bytes())
        .collect();
    let by_name = (0..modules)
        .flat_map(|i| [7u32, i])
        .flat_map(u32::to_le_bytes)
        .collect();
    let mut file = small(
        &[
            (
                Array::Runs as u8,
                Table::Name as u8,
                2,
                [run(0, 0, 11), run(rows, n, 0)].concat(),
            ),
            (
                Array::Runs as u8,
                Table::Str as u8,
                3,
                [run(0, n, 1), run(2, n + 1, 0), run(3, n + 2, 0)].concat(),
            ),
            (Array::Begins as u8, Table::Str as u8, 3, begins),
            (
                Array::Modules as u8,
                0,
                modules,
                (0..modules).flat_map(module).collect(),
            ),
            (Array::ModulesByName as u8, 0, modules, by_name),
        ],
        &pieces,
    );
    // (the last piece is longer once it's unpacked)
    let first = (0..word(&file, layout::HEAD))
        .map(|i| layout::HEAD + 4 + i * layout::ARRAY_ROW)
        .find(|&r| file[r] == Array::Pieces as u8)
        .unwrap();
    let row = layout::HEAD + word(&file, first + 8) + (pieces.len() - 1) * layout::PIECE_ROW;
    file[row + 4..row + 8].copy_from_slice(&(unpacked as u32).to_le_bytes());
    seal(&mut file);
    let last = says("one-text", &file, |pack| {
        TermTables::of(pack)
            .unwrap()
            .kept_name(rows - 1)
            .map(|n| n.to_string().len())
            .map_err(|e| e.to_string())
    });
    println!("the last name's length: {last:?}");
    let since = Took::now();
    let r = open("one-text", &file).map(|_| ());
    let took = since.elapsed();
    println!(
        "a file of {} KB: opened: {r:?} after {took:?}",
        file.len() / 1024
    );
    assert!(
        took.as_millis() < 300,
        "a file of {} KB: {r:?} after {took:?}",
        file.len() / 1024
    );
}

/// Modules with names of their own, chosen so that a table in memory has one place for all of them, and the front says that they have one hash: whoever compares them doesn't
/// compare each with each.
#[test]
fn many_modules_whose_names_have_one_place_in_a_table() {
    use layout::{Array, Table};
    use slean_base::hash::table::FxBuildHasher;
    use std::hash::{BuildHasher, Hasher};
    const FIRST: u64 = 0x8bb8_4b93_962e_acc9;
    let modules = 40_000u32;
    // (a name's place goes by the number of what it begins with, by what it is, and by its text. Which text of 8 bytes makes nothing of the 8 that come behind it?)
    let same = |k: u32| {
        let mut h = FxBuildHasher.build_hasher();
        h.write_u32(k);
        h.write_isize(0);
        String::from_utf8((h.finish() ^ FIRST).to_le_bytes().to_vec()).ok()
    };
    let (deep, begins_with) = (1..5000).find_map(|k| Some((k, same(k)?))).unwrap();
    let text = |i: u32| format!("{begins_with}{i:08}");
    // (rows: the anonymous name, `a`, `a.a`, … up to `deep` parts, then the modules' names)
    let rows = 1 + deep + modules;
    let long = |n: u32| {
        let mut b = Vec::new();
        layout::put_number(&mut b, n.into());
        b
    };
    let texts: Vec<Vec<u8>> = [Vec::new(), b"a".to_vec()]
        .into_iter()
        .chain((0..modules).map(|i| text(i).into_bytes()))
        .collect();
    let (name_shift, str_shift) = (10u8, 10u8);
    let names = |from: u32| {
        let its = from..(from + (1 << name_shift)).min(rows);
        let of = |i: u32| match i {
            0 => (0u8, vec![]),
            i if i <= deep => (1 | 1 << 2 | 1 << 4, vec![1u8, 1]),
            // (how far before it the longest `a.a. …` is, and which string)
            i => {
                let (back, text) = ((i - deep) as u16, (i - deep + 1) as u16);
                (
                    1 | 2 << 2 | 2 << 4,
                    [back.to_le_bytes(), text.to_le_bytes()].concat(),
                )
            }
        };
        let its: Vec<_> = its.map(of).collect();
        [0u8]
            .into_iter()
            .chain(its.iter().map(|of| of.0))
            .chain(its.iter().flat_map(|of| of.1.clone()))
            .collect::<Vec<u8>>()
    };
    let strs = |from: usize| {
        let its = &texts[from..(from + (1 << str_shift)).min(texts.len())];
        its.iter()
            .flat_map(|t| long(t.len() as u32))
            .chain(its.iter().flatten().copied())
            .collect::<Vec<u8>>()
    };
    let mut pieces: Vec<Vec<u8>> = (0..rows).step_by(1 << name_shift).map(names).collect();
    let n = pieces.len() as u32;
    pieces.extend((0..texts.len()).step_by(1 << str_shift).map(strs));
    let end = pieces.len() as u32;
    let mut begins = vec![0u32];
    for its in texts.chunks(1 << str_shift) {
        begins.push(begins.last().unwrap() + its.iter().map(|t| t.len() as u32).sum::<u32>());
    }
    let module = |i: u32| {
        let mut row = [0u32; layout::module::ROW / 4];
        row[layout::module::NAME] = 1 + deep + i;
        row.iter()
            .flat_map(|w| w.to_le_bytes())
            .collect::<Vec<u8>>()
    };
    let by_name = (0..modules)
        .flat_map(|i| [7u32, i])
        .flat_map(u32::to_le_bytes)
        .collect();
    let file = small(
        &[
            (
                Array::Runs as u8,
                Table::Name as u8,
                2,
                [run(0, 0, name_shift), run(rows, n, 0)].concat(),
            ),
            (
                Array::Runs as u8,
                Table::Str as u8,
                2,
                [run(0, n, str_shift), run(texts.len() as u32, end, 0)].concat(),
            ),
            (
                Array::Begins as u8,
                Table::Str as u8,
                begins.len() as u32,
                begins.iter().flat_map(|x| x.to_le_bytes()).collect(),
            ),
            (
                Array::Modules as u8,
                0,
                modules,
                (0..modules).flat_map(module).collect(),
            ),
            (Array::ModulesByName as u8, 0, modules, by_name),
        ],
        &pieces,
    );
    let last = says("one-place", &file, |pack| {
        TermTables::of(pack)
            .unwrap()
            .kept_name(rows - 1)
            .map(|n| n.to_string().len())
            .map_err(|e| e.to_string())
    });
    println!("{deep} parts before the last one; the last name's length: {last:?}");
    let since = Took::now();
    let r = open("one-place", &file).map(|_| ());
    let took = since.elapsed();
    println!(
        "a file of {} KB: opened: {r:?} after {took:?}",
        file.len() / 1024
    );
    assert!(
        took.as_millis() < 300,
        "a file of {} KB: {r:?} after {took:?}",
        file.len() / 1024
    );
}

/// Names of one chain, each in a piece of its own, whose hashes somebody asks for from the first one on: the pieces before one aren't gone through again for each of them.
#[test]
fn hashes_of_a_chain_with_a_piece_for_each_name() {
    use layout::{Array, Table};
    let deep = 100_000u32;
    let piece = |i: u32| match i {
        0 => vec![0u8, 0],
        _ => vec![0u8, 1 | 1 << 2 | 1 << 4, 1, 1],
    };
    let mut pieces: Vec<Vec<u8>> = (0..deep).map(piece).collect();
    pieces.push(vec![0, 1, b'a']);
    let runs = |t: Table, rows: u32, piece: u32, end: u32, shift: u8| {
        (
            Array::Runs as u8,
            t as u8,
            2,
            [run(0, piece, shift), run(rows, end, 0)].concat(),
        )
    };
    let begins = [0u32, 1].iter().flat_map(|x| x.to_le_bytes()).collect();
    let file = small(
        &[
            runs(Table::Name, deep, 0, deep, 0),
            runs(Table::Str, 2, deep, deep + 1, 1),
            (Array::Begins as u8, Table::Str as u8, 2, begins),
        ],
        &pieces,
    );
    let hashes = says("chain", &file, |pack| {
        let t = TermTables::of(pack).unwrap();
        let since = Took::now();
        let all: Option<Vec<u64>> = (0..deep).map(|i| t.name_hash(i).ok()).collect();
        (all, since.elapsed())
    });
    let (all, took) = hashes.unwrap();
    // (what Lean has: each name's hash is that of the one before it and of "a")
    let a = slean_base::names::Part::Str("a");
    let mut want = vec![slean_base::names::ANONYMOUS_HASH];
    (1..deep as usize).for_each(|i| want.push(slean_base::names::hash(want[i - 1], a)));
    assert_eq!(all, Some(want));
    assert!(
        took.as_millis() < 700,
        "{deep} names of {} KB: {took:?}",
        file.len() / 1024
    );
}

/// Two files whose indexes say that all of their constants' names have one hash: whoever looks for the names that both have doesn't compare each with each.
#[test]
fn two_files_whose_constants_are_said_to_have_one_hash() {
    use layout::{Array, Table};
    use slean_pack::together::{File, Functions, Place, Together};
    let many = 30_000u32;
    let file = |letter: u8| {
        // (rows: the anonymous name, a letter, and that one with a number for each constant)
        let rows = 2 + many;
        let of = |i: u32| match i {
            0 => (0u8, vec![]),
            1 => (1 | 1 << 2 | 1 << 4, vec![1u8, 1]),
            i => (
                2 | 2 << 2 | 2 << 4,
                [
                    ((i - 1) as u16).to_le_bytes(),
                    ((i - 2) as u16).to_le_bytes(),
                ]
                .concat(),
            ),
        };
        let names = |from: u32| {
            let its: Vec<_> = (from..(from + 1024).min(rows)).map(of).collect();
            let bytes = its.iter().flat_map(|of| of.1.clone());
            [0u8]
                .into_iter()
                .chain(its.iter().map(|of| of.0))
                .chain(bytes)
                .collect::<Vec<u8>>()
        };
        let mut pieces: Vec<Vec<u8>> = (0..rows).step_by(1024).map(names).collect();
        let n_names = pieces.len() as u32;
        pieces.push(vec![0, 1, letter]);
        // (constants: six columns, each number how much it's above the one before; all are axioms of type 0)
        let consts = |from: u32| {
            let n = (many - from).min(1024);
            let mut b = Vec::new();
            layout::put_number(&mut b, layout::folded(i64::from(from + 2)));
            (1..n).for_each(|_| layout::put_number(&mut b, layout::folded(1)));
            b.extend(vec![0u8; 5 * n as usize]);
            b
        };
        let first_const = pieces.len() as u32;
        pieces.extend((0..many).step_by(1024).map(consts));
        let first_index = pieces.len() as u32;
        // (an index: how much each hash is above the one before, 0, then each row, how much it's above the one before)
        let index = |from: u32| {
            let n = (many - from).min(1024);
            let mut b = vec![0u8; n as usize];
            layout::put_number(&mut b, from.into());
            b.extend(vec![1u8; n as usize - 1]);
            b
        };
        pieces.extend((0..many).step_by(1024).map(index));
        let end = pieces.len() as u32;
        let runs = |t: Table, rows: u32, piece: u32, end: u32, shift: u8| {
            (
                Array::Runs as u8,
                t as u8,
                2,
                [run(0, piece, shift), run(rows, end, 0)].concat(),
            )
        };
        let begins = [0u32, 1].iter().flat_map(|x| x.to_le_bytes()).collect();
        let mut module = [0u32; layout::module::ROW / 4];
        module[layout::module::NAME] = 1;
        module[layout::module::COUNTS] = many;
        let module: Vec<u8> = module.iter().flat_map(|w| w.to_le_bytes()).collect();
        let firsts = vec![0u8; 4 * (end - first_index) as usize];
        let bytes = small(
            &[
                runs(Table::Name, rows, 0, n_names, 10),
                runs(Table::Str, 2, n_names, n_names + 1, 1),
                runs(Table::Const, many, first_const, first_index, 10),
                runs(Table::ConstIndex, many, first_index, end, 10),
                (Array::Begins as u8, Table::Str as u8, 2, begins),
                (
                    Array::Firsts as u8,
                    Table::ConstIndex as u8,
                    end - first_index,
                    firsts,
                ),
                (Array::Modules as u8, 0, 1, module),
                (
                    Array::ModulesByName as u8,
                    0,
                    1,
                    [7u32, 0].iter().flat_map(|x| x.to_le_bytes()).collect(),
                ),
            ],
            &pieces,
        );
        let pack = open(&format!("one-hash-{letter}"), &bytes).unwrap();
        let mut its = File::new(&pack, letter.into()).expect("it has an index");
        let place = Place {
            module: letter.into(),
            levels: [Some(0), Some(0)],
            functions: Functions::All,
        };
        assert_eq!(its.add(0, place), Some([many; 2]));
        its
    };
    let all = Together::of(vec![file(b'a'), file(b'b')]).expect("files with indexes");
    let since = Took::now();
    let two = all.of_two().map(|two| two.len());
    assert!(all.of_several().is_ok_and(|its| its.is_empty()));
    let took = since.elapsed();
    println!("two files of {many} constants each: {two:?} after {took:?}");
    assert!(took.as_millis() < 1000, "{two:?} after {took:?}");
}

/// spec 014 FR90: what a file says by names is what its tables say, or whoever checks it says that it isn't. An import goes by the indexes alone: a constant that they
/// leave out isn't there for it, and can be declared again.
#[test]
fn what_a_file_says_by_names() {
    use layout::{Array, Table};
    let b = library();
    let says = |b: &[u8]| {
        let pack = open("by-names", b)?;
        pack.has_each_function_once().map_err(|e| e.to_string())?;
        let parts = adapter::part_infos(&pack).map_err(|e| e.to_string())?;
        for (m, its) in (0..).zip(parts.chunk_by(|a, b| a.module == b.module)) {
            let its: Vec<_> = its.iter().collect();
            pack.agrees_by_names(m, &its).map_err(|e| e.to_string())?;
        }
        Ok::<_, String>(())
    };
    assert_eq!(says(&b), Ok(()));
    let of = apart(&b);
    // (the pieces of a table: they follow each other)
    let pieces = |table: Table| {
        let (runs, n) = array(&b, Array::Runs, table);
        let run = |i: usize| {
            (
                word(&b, runs + 12 * i),
                word(&b, runs + 12 * i + 4),
                b[runs + 12 * i + 8],
            )
        };
        let its = (0..n - 1).flat_map(move |i| {
            let ((row, piece, shift), (next, ..)) = (run(i), run(i + 1));
            (0..(next - row).div_ceil(1 << shift))
                .map(move |k| (piece + k, (next - row - (k << shift)).min(1 << shift)))
        });
        its.collect::<Vec<_>>()
    };
    // Each piece of an index, its numbers changed by `change`: the hashes, then the rows, then a function's name's row.
    let changed = |table: Table, what: &str, change: &dyn Fn(&mut Vec<u64>, usize) -> bool| {
        for (piece, rows) in pieces(table) {
            let mut all = numbers(&of.pieces[piece]);
            if !change(&mut all, rows) {
                continue;
            }
            let mut p = Vec::new();
            all.iter().for_each(|n| layout::put_number(&mut p, *n));
            let said = says(&together(&of, Some((piece, &p)), None, true));
            assert!(said.is_err(), "{table:?}, {what}, piece {piece}: {said:?}");
        }
    };
    for table in [Table::ConstIndex, Table::CodeIndex] {
        changed(table, "a row instead of another one", &|all, rows| {
            all[rows + 1] = all[rows];
            true
        });
        changed(table, "another hash", &|all, rows| {
            let at = (2..rows).find(|i| all[*i] > 1);
            at.is_some_and(|at| {
                all[at] -= 1;
                all[at - 1] += 1;
                true
            })
        });
    }
    changed(Table::CodeIndex, "another name", &|all, rows| {
        all[2 * rows] += 1;
        true
    });
    // What the front says: a row's number, a place in it, and what's there instead.
    let front = |what: Array, table: Table, at: usize, to: u32| {
        let (from, _) = array(&b, what, table);
        let mut front = of.front.clone();
        let at = from - layout::HEAD + 4 * at;
        front[at..at + 4].copy_from_slice(&to.to_le_bytes());
        says(&together(&of, None, Some(front), true))
    };
    let module = |row: usize, at: usize| {
        let (from, _) = array(&b, Array::Modules, Table::Name);
        word(&b, from + row * layout::module::ROW + 4 * at) as u32
    };
    let words = layout::module::ROW / 4;
    let flags = module(1, layout::module::FLAGS);
    for flag in [layout::module::OUT_OF_ORDER, layout::module::OTHER_NAMES] {
        let said = front(
            Array::Modules,
            Table::Name,
            words + layout::module::FLAGS,
            flags ^ flag,
        );
        assert!(said.is_err(), "flag {flag}: {said:?}");
    }
    let functions = module(1, layout::module::FUNCTIONS);
    let said = front(
        Array::Modules,
        Table::Name,
        words + layout::module::FUNCTIONS,
        functions + 1,
    );
    assert!(said.is_err(), "{said:?}");
    let (at, _) = array(&b, Array::ModulesByName, Table::Name);
    let [one, other] = [4, 12].map(|k| word(&b, at + k) as u32);
    let said = front(Array::ModulesByName, Table::Name, 1, other);
    assert!(said.is_err() && one != other, "a module twice: {said:?}");
    // (whoever looks for a hash goes by the first ones of the pieces)
    let (at, n) = array(&b, Array::Firsts, Table::ConstIndex);
    let second = word(&b, at + 4) as u32;
    let said = front(Array::Firsts, Table::ConstIndex, 1, second + (1 << 24));
    assert!(n > 1, "{n} pieces");
    assert!(said.is_err(), "a first hash: {said:?}");
}

/// The numbers of a piece of an index ([`layout::put_number`]).
fn numbers(mut b: &[u8]) -> Vec<u64> {
    let mut all = Vec::new();
    while !b.is_empty() {
        let n = b.iter().position(|b| *b < 0x80).unwrap() + 1;
        let its = b[..n].iter().rev();
        all.push(its.fold(0, |v, b| v << 7 | u64::from(b & 0x7F)));
        b = &b[n..];
    }
    all
}

/// A text of `long` letters `letter`, packed by hand: its piece as it's in the file, and how long it is once it's unpacked.
fn packed_text(letter: u8, long: usize) -> (Vec<u8>, usize) {
    let mut text = Vec::new();
    let mut l = long;
    while l > 127 {
        text.push((l & 127) as u8 | 128);
        l >>= 7;
    }
    text.push(l as u8);
    let unpacked = text.len() + long;
    // (the length and one letter, that one again and again, and five of them as they are)
    let (first, last) = (text.len() + 1, 5);
    let mut packed = vec![(first as u8) << 4 | 15];
    packed.extend(&text);
    packed.extend([letter, 1, 0]);
    let mut more = long - 1 - last - 4 - 15;
    while more >= 255 {
        packed.push(255);
        more -= 255;
    }
    packed.push(more as u8);
    packed.push((last as u8) << 4);
    packed.extend([letter; 5]);
    (packed, unpacked)
}

/// Many names behind one that is a long text, each in a piece of its own: whoever asks for their hashes goes through the text once, not for each of them.
#[test]
fn hashes_of_names_with_one_long_text() {
    use layout::{Array, Table};
    use slean_base::names;
    let (names, long) = (20_000u32, 1usize << 20);
    // (row 0 is the anonymous name, 1 is the text, and then come that one's numbers)
    let of = |i: u32| -> (u8, Vec<u8>) {
        match i {
            0 => (0, vec![]),
            1 => (1 | 1 << 2 | 1 << 4, vec![1, 1]),
            _ => (
                2 | 2 << 2 | 2 << 4,
                [((i - 1) as u16).to_le_bytes(), (i as u16).to_le_bytes()].concat(),
            ),
        }
    };
    let rows = 2 + names;
    let piece = |i: u32| {
        let (control, its) = of(i);
        [vec![0, control], its].concat()
    };
    let mut pieces: Vec<Vec<u8>> = (0..rows).map(piece).collect();
    pieces.push(vec![0]);
    let (packed, unpacked) = packed_text(b'b', long);
    pieces.push(packed);
    let begins = [0u32, 0, long as u32]
        .iter()
        .flat_map(|x| x.to_le_bytes())
        .collect();
    let mut file = small(
        &[
            (
                Array::Runs as u8,
                Table::Name as u8,
                2,
                [run(0, 0, 0), run(rows, rows, 0)].concat(),
            ),
            (
                Array::Runs as u8,
                Table::Str as u8,
                2,
                [run(0, rows, 0), run(2, rows + 2, 0)].concat(),
            ),
            (Array::Begins as u8, Table::Str as u8, 3, begins),
        ],
        &pieces,
    );
    let first = (0..word(&file, layout::HEAD))
        .map(|i| layout::HEAD + 4 + i * layout::ARRAY_ROW)
        .find(|&r| file[r] == Array::Pieces as u8)
        .unwrap();
    let row = layout::HEAD + word(&file, first + 8) + (pieces.len() - 1) * layout::PIECE_ROW;
    file[row + 4..row + 8].copy_from_slice(&(unpacked as u32).to_le_bytes());
    seal(&mut file);
    let since = Took::now();
    let hashes = says("one-text-many-names", &file, |pack| {
        let t = TermTables::of(pack).unwrap();
        (0..rows)
            .map(|i| t.name_hash(i))
            .collect::<Result<Vec<_>, _>>()
            .map_err(|e| e.to_string())
    });
    let took = since.elapsed();
    println!(
        "{names} names behind a text of {long} letters, a file of {} KB: {took:?}",
        file.len() / 1024
    );
    let text = slean_base::hash::string_hash(&vec![b'b'; long]);
    let first = names::hash(names::ANONYMOUS_HASH, names::Part::Num(text));
    let right = |i: u32| names::hash(first, names::Part::Num(i.into()));
    let right: Vec<u64> = [names::ANONYMOUS_HASH, first]
        .into_iter()
        .chain((2..rows).map(right))
        .collect();
    assert!(hashes == Ok(Ok(right)));
    assert!(took.as_millis() < 300);
}
