# Inside the Lean compiler

Open `website/index.html`, or open any chapter directly from the `website/` directory. No server, installation, browser storage, external font, network request or JavaScript framework is required at runtime. Each folio has a readable chapter and real links before JavaScript runs. With JavaScript, the figures step and compare, and navigation moves between the included chapters without leaving the document. This is deliberate: an opaque-origin embedded reader cannot count on relative URLs resolving against the book. On a normal static host, links keep their real multi-page URLs and browser history; each chapter can also be printed on its own.

## Editing

- `00.html` through `09.html` are the manuscripts. `<!--figure:name-->` places a numbered illustration; each chapter closes with its source notes. The source snapshot for the implementation is `7d4b8482a` with Lean 4.36.0 as the baseline.
- `plate-core.js` provides drawing primitives. `front-plates.js`, `back-plates.js` and `project-plates.js` define the alternative traces and draw real, different states. `pipeline.html` is the stage inspector. These are explanatory models, not timing benchmarks or a Lean runtime in the browser.
- `layout.html`, `book.css` and `reader.js` are the reading shell. `astryx/` contains the pinned, MIT-licensed Astryx Core and Neutral integration: real server-rendered SideNavItem, Button, Card, Text and Stack components, plus local tokens and styles. See its README for regeneration. All necessary outputs are checked in; a new reader does not install any of the authoring dependencies.
- From the repository root, `cargo xtask compiler-book` typesets all ten physical entry points. The build uses Node to exercise every figure state and render the first frame ahead of time. `cargo xtask compiler-book --check` runs those checks and verifies the edition byte-for-byte without writing.

The ten HTML files are the complete publishable tree. Author one chapter once; the typesetter embeds the other leaves so every entry works even when it is opened alone. Changing the reader or one manuscript changes the generated folios together. Store no measurements or generated timestamps in them.
