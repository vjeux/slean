//! spec 014 FR16: rows of a pack put into a store as they're asked for (`slean_pack::asked`, `proofs/RowsAsked.lean`).

use slean_base::name;
use slean_base::random::Random;
use slean_olean::decode::Decoder;
use slean_olean::image::Image;
use slean_olean::module::ModuleData;
use slean_olean::term::TermsSink;
use slean_pack::asked::{Asked, Ids, InStore};
use slean_pack::format::{Profile, SectionKind};
use slean_pack::raw::{Error, Pack};
use slean_pack::tables::Most;
use slean_pack::terms::TermTables;
use slean_pack::{adapter, write};
use slean_term::{ExprId, Local, NameId, Store, Terms, TermsMut};

/// Each constant's name, type and value (or proof) by their rows in the pack, of the module's last part, which has all of them, in its order.
fn terms_of(pack: &Pack) -> Vec<(NameId, ExprId, Option<ExprId>)> {
    let parts = adapter::part_infos(pack).unwrap();
    let (start, end) = parts.last().unwrap().consts;
    let consts = pack.consts().unwrap();
    let rows = (start..end).map(|c| consts.get(c).unwrap());
    let some = |v: u32| (v != slean_pack::format::NONE).then_some(ExprId(v));
    rows.map(|c| (NameId(c.name), ExprId(c.ty), some(c.value)))
        .collect()
}

/// Each constant's name, type and value as `asked` puts them into its store, asked for in the order `order`.
fn ask<T: TermsMut, I: Ids>(
    mut asked: Asked<'_, '_, T, I>,
    all: &[(NameId, ExprId, Option<ExprId>)],
    order: &[usize],
) -> Vec<(NameId, ExprId, Option<ExprId>)> {
    let of = |&i: &usize| {
        let (name, ty, value) = all[i];
        // (the value first: its type's rows are among those that it needs, or aren't)
        let value = value.map(|v| asked.expr(v).unwrap());
        (asked.name(name).unwrap(), asked.expr(ty).unwrap(), value)
    };
    order.iter().map(of).collect()
}

/// spec 014 FR16: whatever is asked for first, and by however many threads at once, a constant's name, its type, its value and its proof are the ones
/// that official Lean's file of the module has: a store has each term once, so the same term has the same id there. So too in an overlay for one
/// check, which finds what the store has already, and in which nothing else changes the store.
#[test]
fn what_is_asked_for_is_what_leans_file_has() {
    let lib = slean_test_env::stock_toolchain().unwrap_or_else(|e| panic!("{e}"));
    let lib = lib.join("lib/lean");
    for module in [
        name!("Init.Core"),
        name!("Init.Data.List.Lemmas"),
        name!("Lean.Expr"),
    ] {
        let module = module.into();
        let olean = slean_base::modname::path(&lib, &module, slean_base::part::Part::Olean);
        let img = Image::open_module(&olean).unwrap();
        let pack = adapter::module_pack(&module, &img, None, Vec::new()).unwrap();
        let pack = Pack::of_bytes(pack).unwrap();
        let rows = TermTables::of(&pack).unwrap();
        let all = terms_of(&pack);
        let n = all.len();
        assert!(n > 100, "{module}: {n}");

        let store = Store::new();
        let in_store = InStore::of(&rows);
        // Eight threads, each in an order of its own.
        let got: Vec<_> = std::thread::scope(|s| {
            let ask = |seed| {
                let (store, in_store, rows, all) = (&store, &in_store, &rows, &all);
                s.spawn(move || {
                    let mut order: Vec<usize> = (0..n).collect();
                    Random::new(seed).shuffle(&mut order);
                    let mut b = store.builder();
                    let got = ask(Asked::into_store(rows, &mut b, in_store), all, &order);
                    let mut by: Vec<_> = order.into_iter().zip(got).collect();
                    by.sort_by_key(|(i, _)| *i);
                    by.into_iter().map(|(_, got)| got).collect::<Vec<_>>()
                })
            };
            let threads: Vec<_> = (0..8).map(ask).collect();
            threads.into_iter().map(|t| t.join().unwrap()).collect()
        });
        let data = ModuleData::read(&img, img.root()).unwrap();
        let mut builder = store.builder();
        let mut sink = TermsSink(&mut builder);
        let mut dec = Decoder::new(&img, &mut sink);
        let lean: Vec<_> = data
            .constants
            .iter()
            .map(|&c| {
                let c = dec.constant(c).unwrap();
                (c.name(), c.cval().ty, c.value())
            })
            .collect();
        for got in &got {
            assert_eq!(got.len(), lean.len());
            for (got, lean) in got.iter().zip(&lean) {
                assert!(got == lean, "{}", builder.name_to_string(lean.0));
            }
        }

        // An overlay on a store that has the first half: the same terms, by the same ids where the store has them.
        let half = Store::new();
        let in_half = InStore::of(&rows);
        let first: Vec<usize> = (0..n / 2).collect();
        let there = {
            let mut b = half.builder();
            ask(Asked::into_store(&rows, &mut b, &in_half), &all, &first)
        };
        let half = half.freeze();
        let before = half.counts();
        let mut order: Vec<usize> = (0..n).collect();
        Random::new(9).shuffle(&mut order);
        for some in order.chunks(100) {
            let mut local = Local::new(&half);
            let got = ask(Asked::into_overlay(&rows, &mut local, &in_half), &all, some);
            let mut sink = TermsSink(&mut local);
            let mut dec = Decoder::new(&img, &mut sink);
            for (&i, got) in some.iter().zip(&got) {
                let c = dec.constant(data.constants[i]).unwrap();
                assert!(*got == (c.name(), c.cval().ty, c.value()));
                assert!(there.get(i).is_none_or(|there| there == got));
            }
        }
        assert_eq!(format!("{before:?}"), format!("{:?}", half.counts()));
    }
}

/// A pack of the terms in `store` alone.
fn pack_of(store: Store) -> Vec<u8> {
    let store = store.freeze();
    let sections = slean_pack::terms::sections(&store, store.counts(), &Most::PACK).unwrap();
    write::to_bytes(Profile::Module, "", &sections).0
}

/// spec 014 FR16: a term is as deep as it is: a million arrows need no more of the thread's stack than two.
#[test]
fn a_deep_term_is_asked_for_on_a_small_stack() {
    let deep = |b: &mut slean_term::Builder<'_>| {
        let prop = b.mk_sort(slean_term::LevelId::ZERO);
        let name = b.mk_name_str(NameId::ANONYMOUS, "x");
        let bi = slean_term::BinderInfo::Default;
        (0..1_000_000).fold(prop, |e, _| b.mk_pi(name, prop, e, bi))
    };
    let made = Store::new();
    let last = {
        let mut b = made.builder();
        let last = deep(&mut b);
        b.give_back();
        last
    };
    let pack = Pack::of_bytes(pack_of(made)).unwrap();
    let small = slean_base::thread::Builder::new().stack_size(256 << 10);
    let asked = small.spawn(move || {
        let rows = TermTables::of(&pack).unwrap();
        let (store, in_store) = (Store::new(), InStore::of(&rows));
        let mut b = store.builder();
        let got = Asked::into_store(&rows, &mut b, &in_store)
            .expr(last)
            .unwrap();
        (got, deep(&mut b))
    });
    let (got, want) = asked.unwrap().join().unwrap();
    assert_eq!(got, want);
}

/// spec 014 FR16, FR90: a row that's damaged is an error for whoever asks for something that needs it, and again when it's asked for once more. What
/// doesn't need it is read as ever.
#[test]
fn a_damaged_row_is_an_error_where_it_is_needed() {
    let made = Store::new();
    let (good, bad, y) = {
        let mut b = made.builder();
        let [x, y] = ["x", "y"].map(|n| b.mk_name_str(NameId::ANONYMOUS, n));
        let none = b.intern_levels(&[]);
        let [x, y] = [x, y].map(|n| b.mk_const(n, none));
        let both = (b.mk_app(x, x), b.mk_app(y, y), y);
        b.give_back();
        both
    };
    let mut bytes = pack_of(made);
    let at = {
        let pack = Pack::of_bytes(bytes.clone()).unwrap();
        let (rows, _) = pack.section(SectionKind::Expr).unwrap();
        rows.as_ptr() as usize - pack.bytes().as_ptr() as usize
    };
    // (the row says that it refers to itself)
    let row = at + bad.0 as usize * slean_term::rows::ROW;
    let refers = u32::from_le_bytes(bytes[row + 4..row + 8].try_into().unwrap());
    assert_eq!(refers, y.0, "the function of the application");
    bytes[row + 4..row + 8].copy_from_slice(&bad.0.to_le_bytes());
    let pack = Pack::of_bytes(bytes).unwrap();
    let rows = TermTables::of(&pack).unwrap();
    let (store, in_store) = (Store::new(), InStore::of(&rows));
    let mut b = store.builder();
    let mut asked = Asked::into_store(&rows, &mut b, &in_store);
    for _ in 0..2 {
        let table = SectionKind::Expr;
        assert!(matches!(asked.expr(bad), Err(Error::Ref { table: t, .. }) if t == table));
        asked.expr(good).unwrap();
    }
    assert!(
        asked.expr(ExprId(rows.n_exprs)).is_err(),
        "a row past the last"
    );
}
