# Chapter 1 — publication manuscript sign-off

Independently accepted for the unified compiler book, not a restatement of the earlier preview PASS. The author adopted the exact proposed final quotation patch; a directory comparison found no difference between the five submitted files and the reviewer-checked copy. Each digest also matches the author's handoff.

| Page | SHA-256 |
|---|---|
| index | 42b18e6a67a8a66f583384f8850fadbf71a0069f6acb70011a115612c773242b |
| 01-rustalloc | 9fab4d58bf7c8f24e7229e096e63bb7f145d90610b4d767f981ed70c06abe014 |
| 02-freeze-shared | 72b715eab0a599e4eb8f9dccd4613f1875cd2d1a205429fadbcb9b53be978afb |
| 03-rc-exclusivity-bugs | 624910a1510ecba5ce6e6f6cc412ecaabd8376d21249422686f94d78822c31a7 |
| 04-aba-ptrmap | b9ee33f9eeaa9ec66c4e27e1b1e15df43ea2c12ceea3e9c962dbfd8dc90789fe |

- Ground truth: stock Lean v4.36.0 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, slean `2eeb24446a0d3c615e3f5a52de9c7bfd017ff85b`; measured historical cases are attributed, not purported new runs. All factual/quantitative findings from `01-objects-review.md`, preview reviews, `01-objects-unified-review.md` and `01-objects-unified-r2.md` are closed on these bytes. Allocation vs retention, one vs repeated aliasing, exact declaration identity, the sticky-count intervals, cross-bin free notifications and the non-allocating substitution case remain explicit.
- Literal technical titles, timeless prose, short paragraphs, concrete endings and technical-prose gates: PASS. Longest visible paragraph per page in reading order: 84, 87, 77, 82 and 72 words. The ownership branch is illustrated by the actual stock trace; the layout reconstruction is now identified as such. `01-objects-listings-final-42b18e6a.json`: 59 listing groups, no unexplained divergence in credited source excerpts.
- `01-objects-final-links-42b18e6a.json`: 103 external occurrences, 85 unique destinations, all passed their public GET and identity checks. Previously refused sources in other chapters have no bearing on this chapter. The separately reviewed author's glossary has 84 individually bound entries; additional unreviewed terms from any source are not part of this decision.
- All 11 plates were checked for concept and arithmetic under the unified design contract. Five use static diagrams; six have one direct manipulation or, for array growth, two coupled inputs. Native/opaque browser fidelity, responsive captures, personal visual inspection and comparison with the uploaded bytes are distinct, subsequent gates. This sign-off does not report those as complete.

**Verdict: PASS**
