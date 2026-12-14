# Chapter 6 — final manuscript and citation sign-off

The seven pages below are the exact technical and editorial R3 submission, with only the explicitly reported bibliography change in the backbone. I checked stock `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and slean `51656a2522f9b296d463147f7927536ad4e64415`. The immutable technical baseline is not the public `main` returned by the citation checks (`faf4ed862386633399d4b0dec28daf7509d04852`). `06-kernel-review.md`, `06-kernel-r2.md` and `06-kernel-r3.md` record the concrete objections and their resolution; none is outstanding. The reported v4.36.0 kernel diagnostics for `two` and `small_squares`, and the explicit `List.map` application, were checked with the stock compiler. The source comparison covers the three checkers, observable counters, compact-node layout, exact/term-store eta order, work ordering, closure support, canonical declaration identity, scoped speculation, fresh and nonfresh bulk replay. Benchmark numbers are attributed historical measurements, not rerun here. The four inspect diagnostics out of 40 listing groups omit explanatory comments, not unmarked operations. The inline layouts and illustrative reconstructions are source-labelled.

- index `60f819fbe8a6679c62b27e8569a26bcc929df2b50046a3e370565c898c5bdc75`
- 01-expr-node `b67c4801d2a5ff08b6f0651a8ae2935c2b1d42e6bce16d1cdd8096bf9d9d2cc3`
- 02-nbe-support-masks `5f0c2f919ec046baba67d3b44022bea8a9e77e9dff417d80fb663936d6bc6829`
- 03-parallel-sessions `274f7b91cd0ed13035af980dde37c04447e708d55aa5970612b9868220ba50a6`
- 04-idtable-ndjson `5908982e7be20c2ae2eaa7aaa53ed3546929e7765feb09af933de38eff95095b`
- 05-speculative-checks `43db70efb3c42384196f31f8db5c461b2fdd5193a74ab61498ed242c68350dfa`
- 06-leanchecker `654690ca65ba0abfec5f3797318f1fc9b673efaab59ae7ee3189f2294c30faa2`

`06-kernel-final-links-60f819fb.json`: 120 occurrences, 79 distinct destinations, all independently verified; no structural, network, citation-identity or Git-proof issues. I compared the actual public Crossref titles, author lists, venue, year, DOI and pagination. The `work` records identify Krivine, *A call-by-name lambda-calculus machine*, HOSC 20(3), 199–207, and Boespflug, Dénès and Grégoire, *Full Reduction at Full Throttle*, LNCS, 362–377. They are records, not access to the Springer full text. The two old Springer authentication redirects remain unverified and are not the new citations. Both author PDFs identify the works in their first pages. The DOI/issue/verifier suite passes 18 tests; Clippy clean.

Literal headings, timeless prose, concrete decision boundaries and paragraph lengths (maximum 84 words): PASS. There are 21 reviewed teaching briefs, six interactive. Manuscript approval is not browser, visual or publication approval.

**Verdict: PASS**
