# Static Astryx components for the book

`nav-item.html`, `controls.html`, `callout.html` and `tokens.css` are generated files. `render.mjs` imports **published** `@astryxdesign/core@0.7.24` components from their public entry points, and React DOM renders them to static markup. It reads the precompiled StyleX CSS shipped in Core and `@astryxdesign/theme-neutral@0.7.24` through their public CSS exports. No React, Astryx JS, font or network request is needed in the reader.

**Integration.** Include `tokens.css` once; set `data-astryx-theme="neutral"` on `html`. The default uses the reader's system color scheme; `data-theme="light"` or `"dark"` on the same element forces a mode. Set the book's serif on the article. Interface elements use Neutral's published `--font-family-body` stack, with its supported local system fallback. The color, size and spacing variables are also available for the surrounding layout: `--color-text-primary`, `--color-text-secondary`, `--color-background-surface`, `--color-background-body`, `--color-border`, `--color-accent`, `--spacing-2`.

| Template | Components and slots |
|---|---|
| `nav-item.html` | `SideNavItem` with a leading chapter number; use in both desktop and mobile contents. Fill `BOOK_HREF` and `BOOK_SLUG` as escaped attributes and `BOOK_NUM`, `BOOK_LABEL` as escaped text. Add `aria-current="page"` to the active anchor only; update it when navigation happens in place. Place each fragment inside `li` if the parent is a list. |
| `controls.html` | `HStack` and two `Button`s (`data-act="step"`, `"reset"`). Compare uses a native `select[data-act="compare"]` inside a visible label with Astryx `Text`; it intentionally does not use the JS-driven Astryx `Selector`. Replace `BOOK_OPTIONS` with complete `option` elements made from escaped values and labels. No IDs are needed. Handle `click` on the button (or delegate with `closest`), and `change` on the select. |
| `callout.html` | A muted `Card` (`role="note"`) with Astryx `Text`. Fill `BOOK_NOTE` with escaped text. |

**Rebuild.** From this directory, run `npm ci --ignore-scripts` and `npm run build`. The integrity lock pins every package without hard-coding a registry. Update it with `npm install --omit-lockfile-registry-resolved --ignore-scripts` when changing dependencies. Generated HTML/CSS is checked in so integration does not have to reinstall these UI packages when building the book. Do not distribute `node_modules/` or inline build scripts.

The CSS projection retains matching compiled class rules, theme variables, their media queries and cascade layers. It excludes the theme's document reset to leave editorial typography to the book. `book-ui.css` supplies the few book-specific rules (wrapping long titles, the current link, the native select and the interface font). The upstream components are not hand-recreated. No third-party icons or font files are embedded.

**Provenance.** [Astryx](https://github.com/meta/astryx) is MIT-licensed. See `LICENSE-Astryx.txt`; the same notice travels in `tokens.css` for the standalone reader. Package names, versions, licenses and integrity digests are recorded in `package-lock.json`.
