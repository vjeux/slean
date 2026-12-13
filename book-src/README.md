# Lean 4 compiler architecture

Open `website/index.html` or any other chapter in `website/`. The published book requires no installation, local server, external fonts, or network requests. Each HTML file contains the chapter text and the first frame of each figure. With JavaScript disabled, the chapter links open the other HTML files. With JavaScript enabled, an embedded reader can open the other chapters without resolving URLs against the host page.

## Source and build

- `00.html` through `09.html` contain the chapters. Chapter 9 includes `project-implementation.html`. The `h2` and `h3` headings supply the chapter section lists. The implementation index links directly to the implementation subsections. Every chapter distinguishes stock Lean, design alternatives, and the slean implementation.
- `plate-core.js` supplies SVG drawing functions. `front-plates.js`, `back-plates.js`, and `project-plates.js` define the figure states. `pipeline.html` contains the compiler stage diagram. These figures explain algorithms. They do not execute Lean or measure elapsed time.
- `layout.html`, `book.css`, `sections.css`, and `reader.js` implement the reader. `astryx/` contains the Astryx Core and Neutral components, styles, integrity lock, and license. It uses Astryx 0.7.24. Readers do not need the build dependencies.
- From the repository root, run `cargo xtask compiler-book` to generate all ten HTML files. The build uses Node to render static first frames and check all figure states. Run `cargo xtask compiler-book --check` to check that the committed HTML matches the source files.

## Editorial scope

Use ASD-STE100 Simplified Technical English for reader-facing text. Use a consistent technical term, an explicit subject, and one idea per sentence. Keep instructions within 20 words and descriptions within 25 words. State the input, procedure, result, invariant, and limitation of each optimization. Identify measured results and their conditions. Do not describe a specification requirement or a development revision as default release behavior.

The reference version is Lean 4.36.0. The Introduction lists the slean baseline and other source revisions under **Source revision**. The text identifies the scope of upstream version comparisons separately. Source notes name files and symbols so readers can check the descriptions offline against the corresponding checkout.
