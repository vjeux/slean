import assert from 'node:assert/strict';
import {readFileSync, writeFileSync} from 'node:fs';
import {createElement as h} from 'react';
import {renderToStaticMarkup as render} from 'react-dom/server';
import postcss from 'postcss';
import {Button} from '@astryxdesign/core/Button';
import {Card} from '@astryxdesign/core/Card';
import {HStack} from '@astryxdesign/core/HStack';
import {SideNavItem} from '@astryxdesign/core/SideNav';
import {Text} from '@astryxdesign/core/Text';

// All markup is server-rendered. The book substitutes escaped text/attribute
// slots; only BOOK_OPTIONS is markup, constructed from native option elements.
const nav = render(h(SideNavItem, {
  href: 'BOOK_HREF', label: 'BOOK_LABEL', 'data-chapter': 'BOOK_SLUG',
  className: 'book-ax-link', icon: h('span', {className: 'book-ax-number'}, 'BOOK_NUM'),
}));
const controls = render(h(HStack, {
  gap: 2, align: 'center', wrap: 'wrap', className: 'book-ax-controls',
},
  h(Button, {label: 'Step', variant: 'primary', 'data-act': 'step'}),
  h(Button, {label: 'Reset', variant: 'secondary', 'data-act': 'reset'}),
  h('label', {className: 'book-ax-compare'},
    h(Text, {type: 'label'}, 'Compare approach'),
    h('select', {'data-act': 'compare'}, h('option', null, 'BOOK_OPTIONS'))),
)).replace('<option>BOOK_OPTIONS</option>', 'BOOK_OPTIONS');
const note = render(h(Card, {
  variant: 'muted', padding: 3, className: 'book-ax-note', role: 'note',
}, h(Text, {type: 'body'}, 'BOOK_NOTE')));
const fragments = {'nav-item.html': nav, 'controls.html': controls, 'callout.html': note};

// Keep static output usable without hydration; fail on an upstream DOM change
// rather than emitting an inert selector trigger or tab-inaccessible buttons.
assert.match(nav, /<a\b(?=[^>]* href="BOOK_HREF")(?=[^>]* data-chapter="BOOK_SLUG")[^>]*>/);
for (const action of ['step', 'reset']) {
  assert.match(controls, new RegExp(`<button\\b(?=[^>]* type="button")(?=[^>]* data-act="${action}")[^>]*>`));
}
assert.match(controls, /<select data-act="compare">BOOK_OPTIONS<\/select><\/label>/);
for (const html of Object.values(fragments)) {
  assert.doesNotMatch(html, /\b(?:aria-hidden="true"|aria-disabled="true"|tabindex="-1"|inert|disabled|id="|role="combobox")/i);
}

// The two packages publish compiled CSS. Select conservative subsets of
// those stylesheets, not a reimplementation of StyleX's property/cascade rules.
const classes = new Set(Object.values(fragments).flatMap(html =>
  Array.from(html.matchAll(/ class="([^"]+)"/g), m => m[1].split(/\s+/)).flat()));
function packagedCSS(id) {
  return postcss.parse(readFileSync(new URL(import.meta.resolve(id)), 'utf8'));
}
function trimUnused(css) {
  css.walkComments(c => c.remove());
  css.walkRules(rule => {
    const names = Array.from(rule.selector.matchAll(/\.([-_a-zA-Z][\w-]*)/g), m => m[1]);
    // :root declarations supply the theme's public variables, including those
    // the book uses in its own layout. Preserve non-class and state rules.
    if (!rule.selector.includes(':root') && names.length && !names.some(n => classes.has(n))) rule.remove();
  });
  // Children before parents: an empty @media inside an @scope must not keep
  // an otherwise unused scope. Preserve layer-order statements without bodies.
  function prune(n) {
    for (const child of [...(n.nodes ?? [])]) prune(child);
    if (n.type === 'atrule' && n.nodes?.length === 0) n.remove();
  }
  prune(css);
  return css.toString();
}
const base = packagedCSS('@astryxdesign/core/astryx.css');
const neutral = packagedCSS('@astryxdesign/theme-neutral/theme.css');
// Neutral's optional document typography reset changes bare p/h1/code tags;
// the book supplies those (including its editorial serif). Component rules,
// the theme's public tokens and its media adaptations stay intact.
neutral.walkAtRules('layer', layer => { if (layer.params === 'reset') layer.remove(); });
const local = name => new URL(name, import.meta.url);
const license = readFileSync(local('LICENSE-Astryx.txt'), 'utf8').trimEnd();
const css = [
  `/*! Generated with @astryxdesign/core and @astryxdesign/theme-neutral.\n${license}\n*/`,
  trimUnused(base), trimUnused(neutral), readFileSync(local('book-ui.css'), 'utf8'),
].join('\n');
assert.doesNotMatch(css, /@import\b|url\(/i);
for (const [name, text] of Object.entries({...fragments, 'tokens.css': css})) {
  writeFileSync(local(name), text.trimEnd() + '\n');
  console.log(`${name}: ${Buffer.byteLength(text.trimEnd() + '\n')} bytes`);
}
