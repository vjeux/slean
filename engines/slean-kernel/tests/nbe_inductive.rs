//! The evaluation-based checker type-checks an inductive block's own terms for the reference
//! port, in the environment Lean's kernel checks each in (spec 014 FR9).
//!
//! The exports are lean4export's for `inductive T | a : T | b (x : T) (h : (fun _ : T => Nat) x)
//! : T` (Lean v4.36.0), with the type of `h` written out unreduced (Lean's elaborator had
//! reduced it to `Nat`) in the constructor's type, the recursor's minor premise and the rule:
//! - `ctor-type-names-a-field.ndjson`: `h : (fun _ : T => Nat) x`, a valid block;
//! - `ctor-type-names-own-ctor.ndjson`: `h : (fun _ : T => Nat) T.a`, which names the block's
//!   own constructor `T.a`. Lean's kernel checks constructor types before it declares the
//!   constructors, so it rejects the block (`unknown constant`). Every other check of the
//!   block passes: the field's type reduces to `Nat` (positive, small enough), and the
//!   export's recursor is the one the kernel generates for this constructor type.
//! - `nested-twice.ndjson`: `inductive TT (α : Type) | text : TT α | append : Array (TT α) → TT α`
//!   and `inductive M | w : TT M → M | t : Array (TT M) → M`, whose nested occurrence
//!   `Array (TT M)` the block checker meets twice: written in `M.t`, and made when it
//!   instantiates `TT.append` for the auxiliary type of `TT M`.
//! - `nested-by-binder-names.ndjson`: `inductive T2 : Type | mk (a : List (∀ _x : Nat, T2)) (b : List (∀ _y : Nat, T2))` as Lean v4.38.0-rc1
//!   makes it, with a term for each of the two arguments' types. (`leanexport` writes one for both, and Lean refuses that file: the
//!   recursor is made for two nested types.) `nested-by-binder-infos.ndjson`: the same with `∀ {_x : Nat}, T3` as the second one.
//! - `nested-after-a-later-block.ndjson`: `inductive G.H.L (α : Type u) | nil | cons (a : α) (t :
//!   L α)`, `inductive G.H.Q (α : Type u) | some (a : α)`, the nested `inductive C.D.T | leaf |
//!   node (xs : G.H.L (G.H.Q T))` and `inductive G.H.Uses : Prop | mk (h : C.D.T.node L.nil =
//!   C.D.T.leaf)` (with `Eq`, the closure of `G.H.Uses`). The check groups declarations by
//!   namespace: on one thread `G.H.Uses`, after `C.D.T` in the file but in the namespace of
//!   the file's first declarations, is checked before `C.D.T`.
//! - `many-fields.ndjson.zst` (zstd): `inductive Tree | leaf | node …` whose `node` has 32
//!   fields, the recursive ones (`t : Tree`, `g : Nat → Tree`) between others and fields whose
//!   types name earlier ones (`v : Fin (a + 1)`), and `structure Wide` of 40 fields each naming
//!   the first (`w_i : Fin (w0 + i + 1)`), with their recursors.

use slean_kernel::nbe::check_export_nbe;
use slean_kernel::{CheckOptions, Failure};

const NAMES_OWN_CTOR: &str = include_str!("data/ctor-type-names-own-ctor.ndjson");
const NAMES_A_FIELD: &str = include_str!("data/ctor-type-names-a-field.ndjson");
const NESTED_AFTER_LATER: &str = include_str!("data/nested-after-a-later-block.ndjson");
const MANY_FIELDS: &[u8] = include_bytes!("data/many-fields.ndjson.zst");
const NESTED: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/tests/data/nested-twice.ndjson"
);

fn check(text: &str, threads: usize) -> Result<(), slean_kernel::CheckError> {
    let ex = slean_olean::ndjson::read_bytes(text.as_bytes(), threads).expect("read the export");
    let opts = CheckOptions {
        threads,
        ..CheckOptions::default()
    };
    check_export_nbe(&ex.store, &ex.decls, &opts).result
}

/// spec 014 FR9: a constructor's type is checked with the block's inductive types visible
/// but not its constructors: one that names a constructor of its own block is rejected (a
/// checker that saw the constructors there would accept it), and the same block with a
/// variable in that place is accepted, at any number of threads.
#[test]
fn nbe_rejects_a_constructor_type_naming_its_own_constructor() {
    for threads in [1, 2, 4] {
        let err = check(NAMES_OWN_CTOR, threads).expect_err("the block must be rejected");
        assert_eq!(err.error.failure(), Failure::Reject, "{err}");
        assert_eq!(err.to_string(), "T: unknownConstant");
        check(NAMES_A_FIELD, threads).expect("the valid block must be accepted");
    }
}

/// spec 014 FR9, DEC-15: read as an export's check reads (the deferred index, which holds only the
/// store's leaves), a block with a nested occurrence is accepted: the block checker finds its
/// auxiliary types by comparing terms structurally, as Lean's `==` does, since an overlay's
/// compound terms keep their own ids where the store has the same term.
#[test]
fn a_nested_block_is_accepted_over_the_deferred_index() {
    for threads in [1, 3] {
        let opts = slean_olean::ndjson::ReadOptions {
            defer_index: true,
            ..Default::default()
        };
        let ex = slean_olean::ndjson::ExportFile::open(std::path::Path::new(NESTED))
            .expect("the export's file")
            .read(threads, opts)
            .expect("read the export");
        let check = CheckOptions {
            threads,
            ..CheckOptions::default()
        };
        let r = check_export_nbe(&ex.store, &ex.decls, &check).result;
        assert!(
            r.is_ok(),
            "{threads} threads: {:?}",
            r.err().map(|e| e.to_string())
        );
    }
}

/// spec 014 FR9: a nested block's auxiliary block declares the block's types and constructors
/// again, with the nested occurrences replaced, and what the block checker knows about those
/// names from the export is not about them: the block is accepted, on one thread as on several.
/// When a run still went by namespace, a later declaration that names a constructor was checked
/// first, and the block checker used the type it had learnt (`G.H.L (G.H.Q C.D.T) → C.D.T`) for
/// the auxiliary constructor, whose field has the auxiliary type ("application type mismatch").
#[test]
fn a_nested_block_after_a_later_declaration_naming_its_constructor_is_accepted() {
    for threads in [1, 2, 4] {
        let r = check(NESTED_AFTER_LATER, threads);
        assert!(
            r.is_ok(),
            "{threads} threads: {:?}",
            r.err().map(|e| e.to_string())
        );
    }
}

/// spec 014 FR9: a constructor or recursor of an export that is not the one the kernel makes is rejected
/// in the words of Lean's replay and in its order: the constructors first, each kind by the names' hashes
/// (stock Lean v4.36.0's `leanchecker` says each line here). What the export says otherwise of the type, or
/// leaves out, stock Lean works out itself: there the export is malformed, and nothing in it rejected.
#[test]
fn an_export_s_block_is_what_its_constructors_make() {
    let (before, block) = NAMES_A_FIELD.trim_end().rsplit_once('\n').expect("lines");
    let recs = {
        let from = block.find("\"recs\":[").expect("recursors");
        &block[from..block.find("],\"types\"").expect("types")]
    };
    // `T.b` called `T.mk`, whose hash is before `T.a`'s.
    let mk = before.replace(
        "\"in\":14,\"str\":{\"pre\":12,\"str\":\"b\"}",
        "\"in\":14,\"str\":{\"pre\":12,\"str\":\"mk\"}",
    );
    let says = |before: &str, changes: &[(&str, &str)]| {
        let mut block = block.to_string();
        for (from, to) in changes {
            assert_eq!(block.matches(from).count(), 1, "{from}");
            block = block.replace(from, to);
        }
        let e = [1, 4].map(|n| check(&format!("{before}\n{block}\n"), n).expect_err("refused"));
        assert_eq!(e[0].error.to_string(), e[1].error.to_string());
        (e[0].error.failure(), e[0].error.to_string())
    };
    let ctor = ("\"numFields\":2", "\"numFields\":1");
    let ctors = [("\"cidx\":0", "\"cidx\":2"), ("\"cidx\":1", "\"cidx\":3")];
    let rec = ("\"numMinors\":2", "\"numMinors\":3");
    let is_rec = ("\"isRec\":true", "\"isRec\":false");
    for (before, changes, msg) in [
        (
            before,
            &[ctor][..],
            "the export's constructor 'T.b' is not the one the kernel makes",
        ),
        (
            before,
            &[rec, is_rec],
            "the export's recursor 'T.rec' is not the one the kernel makes",
        ),
        (
            before,
            &[rec, ctor],
            "the export's constructor 'T.b' is not the one the kernel makes",
        ),
        (
            before,
            &ctors,
            "the export's constructor 'T.a' is not the one the kernel makes",
        ),
        (
            &mk,
            &ctors,
            "the export's constructor 'T.mk' is not the one the kernel makes",
        ),
    ] {
        assert_eq!(says(before, changes), (Failure::Reject, msg.into()));
    }
    for (from, to) in [
        is_rec,
        (
            "\"numIndices\":0,\"numNested\":0",
            "\"numIndices\":1,\"numNested\":0",
        ),
        ("\"numNested\":0", "\"numNested\":1"),
        (recs, "\"recs\":["),
    ] {
        let (failure, msg) = says(before, &[(from, to)]);
        assert_eq!(failure, Failure::Malformed, "{to}: {msg}");
    }
}

/// spec 014 FR9: two nested occurrences are one auxiliary type if they're equal with their binders' names and infos, and two else
/// (`elim_nested_inductive_fn`, v4.38.0): the export's recursors are made that way. Stock Lean v4.38.0-rc1's `leanchecker` accepts both files.
#[test]
fn nested_occurrences_are_told_apart_by_their_binders() {
    let data = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data");
    for file in [
        "nested-by-binder-names.ndjson",
        "nested-by-binder-infos.ndjson",
    ] {
        for threads in [1, 4] {
            // (as `slean-kcheck` reads it)
            let run = slean_kernel::kcheck::Run {
                threads,
                ..Default::default()
            };
            let file = slean_olean::ndjson::ExportFile::open(&data.join(file)).expect(file);
            let ex = slean_kernel::kcheck::read_export(&file, &run).expect("read the export");
            let checked = slean_kernel::kcheck::check_export(&ex, &run, None);
            assert!(checked.is_ok(), "{checked:?}");
        }
    }
}

/// spec 014 FR9: an inductive type's flags are checked, each in Lean's words (stock Lean v4.38.0-rc1's `leanchecker` says each line here).
#[test]
fn an_export_s_flags_are_checked() {
    for (flag, was, msg) in [
        (
            "isImpredicative",
            false,
            "inductive datatype marked as impredicative must always live in Prop",
        ),
        (
            "isK",
            false,
            "type is incorrectly marked as K-like: It doesn't always live in Prop",
        ),
        (
            "hasProjections",
            false,
            "type cannot have projections: it doesn't have exactly one constructor",
        ),
        ("hasEta", false, "type cannot have eta with no projections"),
        (
            "hasLargeElim",
            true,
            "the export's recursor 'T.rec' is not the one the kernel makes",
        ),
    ] {
        let of = |is: bool| format!("\"{flag}\":{is}");
        let (before, block) = NAMES_A_FIELD.trim_end().rsplit_once('\n').expect("lines");
        assert_eq!(block.matches(&of(was)).count(), 1, "{flag}");
        let text = format!("{before}\n{}\n", block.replace(&of(was), &of(!was)));
        for threads in [1, 4] {
            let e = check(&text, threads).expect_err(flag).error;
            assert_eq!((e.failure(), e.to_string()), (Failure::Reject, msg.into()));
        }
    }
}

/// spec 014 FR50: constructors of many fields, recursive ones among others and fields whose
/// types name earlier fields, get the recursors Lean's kernel generates (the export's), at any
/// number of threads: their fields are opened each with its domain instantiated once, and
/// which are recursive is found once per constructor.
#[test]
fn constructors_of_many_fields_get_lean_s_recursors() {
    let text = String::from_utf8(zstd::decode_all(MANY_FIELDS).expect("decompress the export"))
        .expect("an export is UTF-8");
    for threads in [1, 2, 4] {
        let r = check(&text, threads);
        assert!(r.is_ok(), "{threads} threads: {r:?}");
    }
}

/// spec 014 FR54: the recursive fields of a block are found by reducing only the fields' types
/// that name one of its types (`many-fields`: `t : Tree` and `g : Nat → Tree` among fields of
/// other types; `ctor-type-names-a-field`: `h : (fun _ : T => Nat) x`, which names `T` and
/// reduces to `Nat`, no recursive field), and the constructors' fields are opened with each
/// domain instantiated once: the export's recursors, nested blocks included, at 1 and 4 threads.
#[test]
fn recursive_fields_are_found_reducing_only_types_that_name_the_block() {
    let many = String::from_utf8(zstd::decode_all(MANY_FIELDS).expect("decompress the export"))
        .expect("an export is UTF-8");
    let nested = std::fs::read_to_string(NESTED).expect("read the nested export");
    for threads in [1, 4] {
        for (name, text) in [
            ("many-fields", many.as_str()),
            ("ctor-type-names-a-field", NAMES_A_FIELD),
            ("nested-twice", nested.as_str()),
        ] {
            let r = check(text, threads);
            assert!(r.is_ok(), "{name}, {threads} threads: {r:?}");
        }
    }
}
