//! spec 044 FR3: a session's registries are its own. The registries that tag each entry with the
//! module whose initializers registered it (`ListTags`, `KeyedTags`, the environment extensions'
//! indices in `REGISTRANTS`, the linter registries) record nothing while a session is bound, and
//! a session reads none of their tags: what an earlier session or an import outside any session tagged at an index is
//! another closure's there, and made a later session's own entry at that index "outside its
//! closure" (Dec 20: the lean-4.33.1, 4.34.1 and 4.35.0 branches had lost these guards in a merge
//! from main; a session's `normNumExt` kept its empty initial state and `ring`, `linarith` and
//! `abel_nf` failed in modules built after other sessions of the same `lake build`). The guards are
//! read in the sources, so that a merge that drops one fails this test.

/// The block of the item whose signature is `sig` in `src`: from the signature to the brace that
/// closes its body.
fn body<'a>(src: &'a str, sig: &str) -> &'a str {
    let start = src
        .find(sig)
        .unwrap_or_else(|| panic!("`{sig}` is missing"));
    let open = start + src[start..].find('{').expect("a body");
    let mut depth = 0usize;
    for (i, c) in src[open..].char_indices() {
        match c {
            '{' => depth += 1,
            '}' => {
                depth -= 1;
                if depth == 0 {
                    return &src[start..open + i + 1];
                }
            }
            _ => {}
        }
    }
    panic!("`{sig}`: its body does not end")
}

/// The offset of `needle` in `hay`, which must hold it.
fn at(hay: &str, needle: &str, what: &str) -> usize {
    hay.find(needle)
        .unwrap_or_else(|| panic!("{what}: `{needle}` is missing"))
}

/// spec 044 FR3: process scope holds in a session; `ListTags` and `KeyedTags` note nothing there
/// and `ListTags::visible` sees the registry whole; `REGISTRANTS` is written only outside sessions
/// and read only through `registrants`, which knows no module in process scope. Positive control: the
/// lean-4.34.1 branch's environment.rs (v4.34.1-slean.1.7.0) fails each check.
#[test]
fn sessions_neither_tag_nor_read_the_registries_tags() {
    let src = include_str!("../../src/env/environment.rs");
    let scope = body(src, "fn process_scope() -> bool");
    at(scope, "lean_obj::session::bound()", "process_scope");
    for sig in [
        "pub fn note(&self, idx: usize)",
        "pub fn note(&self, key: &Name)",
    ] {
        let b = body(src, sig);
        let guard = at(b, "if lean_obj::session::bound() {", sig);
        let first_write = b.find(".lock()").or(b.find(".write()")).expect("a write");
        assert!(guard < first_write, "{sig}: tags before the session guard");
    }
    at(
        body(
            src,
            "pub fn visible(&self, env: &LeanEnvironment, len: usize)",
        ),
        "if process_scope() {",
        "ListTags::visible",
    );
    let note = body(src, "fn note_registrant(idx: usize)");
    let guard = at(note, "if lean_obj::session::bound() {", "note_registrant");
    let write = at(note, "REGISTRANTS.lock()", "note_registrant");
    assert!(guard < write, "a registration is noted in a session");
    let read = body(src, "fn registrants() -> impl Fn(");
    let guard = at(read, "if lean_obj::session::bound() {", "registrants");
    let lock = at(read, "REGISTRANTS.lock()", "registrants");
    assert!(guard < lock, "registrants reads in a session");
    at(read, "process_scope()", "registrants");
    let gives = body(src, "fn give_name(");
    let guard = at(gives, "if lean_obj::session::bound() {", "give_name");
    let write = at(gives, "REGISTRANTS.lock()", "give_name");
    assert!(guard < write, "a name is given in a session");
    let owns = body(src, "fn is_leans_own(idx: usize) -> bool");
    let guard = at(owns, "if lean_obj::session::bound() {", "is_leans_own");
    let read = at(owns, "REGISTRANTS.lock()", "is_leans_own");
    assert!(guard < read, "whose an extension is, is read in a session");
    assert_eq!(
        src.matches("REGISTRANTS.lock()").count(),
        4,
        "nothing else writes or reads REGISTRANTS"
    );
}

/// spec 044 FR3: a linter registry (`Registry`) tags nothing in a session, and a session sees its
/// whole registry in the order it registered it. Positive control: the lean-4.33.1 branch's
/// linter_registries.rs (v4.33.1-slean.1.7.0) fails.
#[test]
fn sessions_neither_tag_nor_read_the_linter_registries_tags() {
    let src = include_str!("../../src/elab/linter_registries.rs");
    let push = body(
        src,
        "pub fn push_with(self, f: impl FnOnce(usize) -> Obj) -> usize",
    );
    let guard = at(
        push,
        "if !lean_obj::session::bound() {",
        "Registry::push_with",
    );
    let tag = at(push, "self.tags().lock()", "Registry::push_with");
    assert!(guard < tag, "Registry::push_with tags in a session");
    let view = body(src, "fn view(self, env: &LeanEnvironment)");
    let guard = at(view, "if lean_obj::session::bound() {", "Registry::view");
    let read = at(view, "self.tags().lock()", "Registry::view");
    assert!(guard < read, "Registry::view reads the tags in a session");
}
