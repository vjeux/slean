# Chapter 7 — corrected final sign-off: in-memory allocation versus compacted bytes

Author B caught a genuine error that the first sign-off also accepted: the `closed!` doc comment and slean's older compiler specification cannot override stock `compact.cpp`. The stock v4.36.0 compactor uses a source-address map for already seen objects **and** shares matching compacted representations by byte size/hash and byte comparison. `insert_constructor` and `insert_array` first resolve the children, then use `save_max_sharing`; scalar arrays, strings and evaluated thunks also call it. This is equality of compacted bytes under those rules, not Lean definitional equality for all objects. In the generated stock `stage0/stdlib/Lean/Compiler/LCNF/Basic.c`, `Arg_toLetValue___redArg___closed__0_value` is an empty static `lean_array_object` with zero reference count. `toLetValue` loads it rather than allocating an array per call; it may still allocate the surrounding result constructor.

I independently ran a positive and negative control on stock `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, using only ordinary process-created typed values. `book-tools/.build/referee/CompactEquality.lean` first checked three different-capacity empty arrays were pairwise different pointers but equal values. Saving `[a,a,a]` and `[a,b,c]` under the same key produced byte-identical **168-byte** files; an unequal array control changed the bytes. Reading the three equal children at the original type yielded **one shared pointer**. Two equal Name values with different input pointers also shared one constructor on read (208-byte file). Thus Fig 7.12 must show **0 vs 3 new live arrays over three calls, and 1 vs 1 arrays in the files**. I replaced the diagram and its independent visible-state test; the wrong version was never deployed. The author-owned manuscript was not edited by the reviewer.

All prior verified checks in `07-execution-unified-PASS-289106f5.md` stand apart from the explicitly corrected identity claim. The working baseline remains slean `51656a2522f9b296d463147f7927536ad4e64415`. `07-execution-final-links-4d5212a5.json` independently verifies all 91 occurrences, all 66 distinct URLs, and both newly cited stock sources at their exact release Git objects. `07-execution-listings-4d5212a5.json`: 18 listing groups; no unexplained mismatch. Checked revised prose, headings, cost qualification, bibliography and figure, and searched other current manuscripts for this specific error; no occurrence requiring correction in 0–6. Literal headings, timelessness, paragraphs, endings and technical prose pass. Separate visual/browser release gate still applies.

- index `4d5212a585dab1e4b2b8d0dd5052dac96686598b9323dbd864fa36961b8281fd`
- 01-interpreter `41c56d2b997b176acd6ed749f31801586f1cb9febf2337cd72a222ce4306ea77`
- 02-cranelift-jit `289106f585bc196b21b04fe20b5e9c874ca3f4931bf02775d64f2c1e417a8d80`
- 03-aot-libraries `24c7312c8908b177f69dd7a2bd881df6e2776a7f16c7c971535db7027be32063`
- 04-native-plugins `93d5e96bc9aca3a275cc31cfd5584e1d952f1a6ed2233e160c9eef330778e000`
- 05-exact-compiler `5742b3fbdb5ed97bd2a12b6c38f59c99dc02bdf0132764e85a8dbde883aaf16c`

**Verdict: PASS**
