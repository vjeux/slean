# How this book is written

This file is the editorial standard for every page of the slean compiler book: the chapter backbones, the deep-dive articles and the figures. A page that breaks a rule here is not finished.

## The model

Write the way Bartosz Ciechanowski explains things. Start from the smallest piece of ground truth the reader can hold in their head: one 64-bit word, one reference count, one 64 KiB page. Add one layer at a time, and let the reader see each layer before you build on it. Define each term in the sentence that introduces it.

Around that core, the tradition is *Crafting Interpreters*, *ACM Queue* and Dan Luu: direct, concrete, rigorous systems writing. The reader is a capable programmer who knows neither Lean nor compiler theory. They will follow any argument you actually make, and they will notice every step you skip.

## A timeless textbook

This is a hard rule. The book describes enduring problems and the designs that solve them, not the history of a project.

- **Present the current design directly.** Explain the problem, why the naive approaches fail, the design space, and how the chosen mechanism works. A purge delay of 5 s is a trade-off between refaulting pages and holding memory while idle; it is not the third entry in a list of things that were tried.
- **No development dates and no play-by-play.** Never write "on Dec 13", "that day", "earlier the same evening", "was later changed from 1 s to 5 s", "before the fix" or "the first version". The only years in the book are publication years of papers and PEPs in citations (Ullrich and de Moura, 2019).
- **Failure patterns, not bug diaries.** A real case illustrates a pattern: "a closure that outlives its application keeps its captured state shared", shown with the case that exhibits it. Compare the failing design with the working one in the present tense.
- **Dead ends belong in the design space.** "Why the obvious alternative fails" is some of the most useful material in the book: purging free pages immediately, resident build workers for 131 of 133 distinct import closures, a layout that keeps proofs apart and loses 1.7% to post-order compaction, reusing kernel application prefixes at a 21% hit rate. Present each as a design with its measured cost, never as an episode.

## Tone

Write with calm engineering authority. Be accurate and honest, and say plainly what a measurement shows.

- **No defensive disclaimers.** Do not write "whose core count the record does not give", "the record contains no per-transfer latencies", "that is evidence about aggregates, not a proof", or "what follows is a model, not a measurement". If a model is a model, call it a model once, in passing ("In the usual model of a cache…"), and get on with the explanation. If a detail is unknown, leave it out.
- **No forensic-audit voice.** The book is not a referee report. Qualify a claim only where the qualification changes what the reader would predict, and then do it in one clean sentence.

## Sentences and paragraphs

Write clear, natural English prose. Use the active voice when a component acts ("The allocator pops the first free block"), and the passive voice only when the actor does not matter. Keep sentences uncluttered: no 35-word sentences with nested clauses and parentheticals stuffed inside.

- **Paragraphs are short.** This is a hard rule. Aim for 2–4 sentences, about 40–90 words, with one step or idea each. Never write a paragraph of 130 words or more.
- **Teach the clean model first.** Explain the 95% case until it clicks. Move edge cases and subtleties into a short follow-up paragraph or a callout after it, never into parentheses in the middle of the main idea.
- **Turn cascades into numbered steps.** A causal chain (a capture shares the state record, the copy shares the stack record, the stack copy shares the array) is a numbered list or a small diagram, not one long sentence. An enumeration of four or more items is a bulleted list.
- **Use callouts for invariants and trade-offs**, sparingly, so the page has a visible rhythm:

  > **Core invariant:** a table that compares addresses owns every key it holds, or relies on a named owner that outlives it.

Never chop a fluent explanation into a row of disconnected fragments either. This passage is the failure the book must never repeat:

> The digit 1 at the end of the first line occupies one byte in the file. A parser groups source characters into a structure called a syntax tree. The tree records the digit.

It talks about a code block the reader has not seen yet, breaks one idea into three sentences that do not connect, and defines nothing. Show first, then explain in one connected thought:

> ```lean
> def two := 1 + 1
> ```
>
> These sixteen bytes are all the parser receives. It groups them into a syntax tree: a `def` command with a name, `two`, and a body, a `+` node whose two children are numeric literals. Each node remembers where its text came from, so the final `1` knows that it sits at byte offset 15.

Avoid these:

- **Metaphors that stand in for mechanism** ("the allocator's beating heart", "a garbage-collection tax"). Name the operation and its cost.
- **Cute openings and rhetorical questions** ("Ever wondered why…?", "Picture this.").
- **Hype and superlatives**: "blazingly", "dramatically", "massive", "game-changing", "revolutionary", "crushes", "magic".
- **Essay filler**: "Let's dive in", "In this article we will", "It's worth noting that", "Crucially,", "Interestingly,", "In a nutshell". A sentence that only announces the next sentence should be deleted.
- **"Simply" and "just"** where they hide work.

## One term per concept, and the glossary

Pick one name for each concept and keep it everywhere. When the code has a name, use the code's name (`segment`, `page`, `size class`, `heap`, `sticky count`). The first time a term appears, put it in italics and define it in the same sentence.

Every Lean-specific term (*elaborator*, *metavariable*, *tactic*, *compacted region*, *join point*, *proof irrelevance*, *weak head normal form*, *definitional equality*, *universe level*, *recursor*, …) also gets a one- or two-sentence entry in `GLOSSARY.md`, which the site uses for hover definitions and a glossary page. Add the entry when the term first appears in a chapter, and keep the chapter's inline definition consistent with it.

## Show, then explain

- **Motivate before the mechanism.** Before you describe how something works, show what goes wrong without it, with a concrete example.
- **Put the code, layout or diagram first**, then discuss it by the names visible in it.
- **Order within a stage:** stock Lean first, then the alternatives and their dead ends, then slean's choice.
- **Do not repeat the backbone inside a deep dive.** Link back in one line ("the three cases of `lean_array_push` from the backbone") instead of restating a definition.

## Code, layouts and diagrams

- **Every code fence starts with a source label** in its first comment line: `Lean 4 (stock)`, `slean (Rust)`, `Compiled IR`, `Lean source` or `Illustrative`, followed by the repository-relative path when there is one (`// slean (Rust): crates/slean-rt-core/src/alloc.rs, abridged`).
- **Keep excerpts focused: 4–10 lines** around the line that carries the mechanism or the ownership decision. Drop FFI boilerplate, safety comments and logging. Mark every omission with `…`, label anything shortened as *abridged*, and never paraphrase a source comment inside a fence that claims to quote it.
- **State the build a layout assumes** (64-bit, little-endian, Lean v4.36.0's `lean.h`) next to the first layout of a page.
- **Draw byte layouts as monospace tables** with offsets in the first column, with the real constants.
- **Check every field, offset, constant, tag and function name** against the code before the page ships.

## Numbers

A number in this book is a measurement with context, not a decoration.

- **Say what produced it:** the workload, the comparison and the machine, in one short clause or a one-line note under a table.
- **Quote measured ranges as measured** ("8.21–8.95 s against stock Lean's 3.93–4.69 s"). When a ratio helps, compute it in the text and show the operands. A ratio of two differences is named for what it is.
- **Keep the memory quantities apart:** live objects, slots moved or copied, allocation traffic (and heartbeats), mapped bytes, and resident set size. Say which one a number measures.
- **Real workloads, not test harnesses.** Quote the measurements that show the cost of a design on real work. Do not describe how a regression test is built, how many rounds it runs or how many tests pass; a test may appear as a link in the Sources list.
- **Keep numbers calm**: inside sentences and captions, never in banners or bold. Use binary units for sizes the code defines (KiB, MiB) and the source's units for measurements (MB, GB).

## Truthfulness and scope

- **Write only what the code and its documentation show.** If something is specified but not built, or built but off by default, say which. Where a specification defers a property (heartbeat parity, for example), do not claim it.
- **Keep stock Lean and slean apart.** Credit Lean's designers with Lean's design. Present slean's changes as engineering decisions, each with its trade-off.
- **The book describes the Lean pipeline and slean's genuine architecture.** It never mentions transitional machinery: `lean_calls`/`lean-calls`, `SLEAN_RUST`, "hybrid" builds, glue crossings between Rust and compiled Lean, generated views, port percentages, "the port", "all-Rust", ports lists, check modes, landing queues, agent names or work tracks.
- **No bare requirement numbers** (`FR17`, `DEC-4`) and no commit hashes in prose or headings; commits appear only as links in Sources.
- **No hostnames, internal tools, internal links or people's handles.** Name the open-source projects that serve as test cases (`emberian/graphplay`, `verse-lab/veil`).
- **Mention an environment variable only when the reader needs that switch.**

## The shape of a chapter

The introduction draws the canonical nine-stage pipeline. Each chapter opens grounded in its stage: what enters it, what leaves it, and which later stage consumes the result.

Each chapter is a directory:

- `index.md`, the backbone (2,500–3,500 words): the problem with a concrete example, how stock Lean 4 solves it (exact layouts, algorithms, invariants), the design space with its alternatives and dead ends, and how slean's mechanisms fit together. It ends with a short list of the chapter's deep dives.
- `NN-<topic>.md`, one deep dive per major mechanism (1,500–3,000 words): the symptom on a real workload, the mechanism that causes it, the alternatives and why the obvious ones fail, the design slean uses, why it is correct (invariants and races), its limits, the measurements, and a Sources list.

A deep dive stands on its own after the backbone; it may link back to the backbone's definitions, but it should not need the other deep dives.

**Endings.** Never end an article with a generic recap ("What to take from it", "Summary", "Conclusion", "The common thread"). End on a concrete decision rule or checklist the engineer can apply (for example, when to key a cache by an owning `PtrMap`, when bare addresses are safe, and when structural equality is required), or stop right after the last technical point lands.

## Figures

Figures are numbered per chapter (`Figure 2.1`, …) and sit next to the paragraph they serve.

- **Static by default.** Most ideas are clearest as a static diagram: an exact byte or bit layout, a pointer graph, a side-by-side comparison of two states.
- **Interactive only when it truly helps.** Use as many interactive figures as genuinely help, and no more. An interactive figure has one direct control (a single slider, a single toggle, or clicking on the diagram itself), and moving it changes the picture unmistakably: a flat staircase of moved slots becomes a quadratic pile of copies when the toggle flips from `rc = 1` to `rc = 2`; a freed block changes color as a new object lands in it while the reader scrubs through five steps. Never a panel of buttons.
- **Plain literal title and one short caption.** The reader sees the figure, its title and at most one caption sentence. No readout walls, no "By hand", no specification text under the figure.
- **The specification is an internal note.** Write it as an HTML comment right after the caption, for the people who build and check the figure:

  ```
  **Figure 2.1 — Token stream of a `def` command**

  Each token records the byte range it was read from.

  <!-- figure-spec
  kind: static | interactive (control: one slider "step 1..5")
  shows: …
  data: the exact values, from the text
  check: one number computable by hand, which the figure must show
  -->
  ```

Visual rules for every figure:

- **Palette.** Warm paper background (`#faf8f5`), ink (`#1c1b18`), muted rules (`#e4dfd7`), one accent (slate blue `#284b63`), and a second accent (rust `#8c3b2b`) only for the highlighted or failing state.
- **Text.** Monospace for bytes, addresses and code; the book's serif for labels.
- **No decoration.** No spinning counters, badges, glow or scoreboards.
- **Data.** Real values from the chapter; a figure never shows a number the text does not support.

## Mechanics

- **Headings** use sentence case, with no numbers and no hashes. Chapter titles carry the chapter number.
- **Titles and headings are literal technical names.** This is a hard rule. Every page title (`#`), section heading (`##`, `###`) and figure title names its subject plainly, the way an engineer would label it in an index: the mechanism, the data structure, the function or the failure pattern. Never a teaser, a metaphor, a question or a narrative phrase. Write "Address-keyed caches and ABA reuse", not "When a freed address comes back"; "Heap abandonment on thread exit", not "A heap outlives its thread"; "Collecting cross-thread frees", not "Frees that nobody collects"; "Missed terms in `fun_cases` collection", not "A search that loses a call"; "Low IPC under concurrent reference counting", not "Cycles without instructions".
- **Every source is a clickable link.** In every Sources section, each Lean file links to the v4.36.0 tag (`[src/include/lean/lean.h](https://github.com/leanprover/lean4/blob/v4.36.0/src/include/lean/lean.h)`), each slean file to `main` (`[crates/slean-rt-core/src/alloc.rs](https://github.com/vjeux/slean/blob/main/crates/slean-rt-core/src/alloc.rs)`), each commit to its page (`[e50a9a397](https://github.com/vjeux/slean/commit/e50a9a397)`), and each paper, PEP or external project to a stable public URL: arXiv, the publisher's or the authors' page, peps.python.org, the project's repository. The link text is the full repository-relative path, the commit hash or the paper's title. Check every URL before the page ships (`curl -sIL` must end in 200); when a bot wall blocks a publisher's page, link another stable copy, such as the authors' PDF.
- **Identifiers** go in code font. Lean declarations keep their Lean names (`BuildTrace.mix`) and Rust items their Rust names (`freeze_shared`).
- **Cross-references** name the chapter and the concept ("the sticky band from the backbone of Chapter 1"), not just a link.
