{
  // A cell's text is always passed through the plate renderer, including Lean notation.
  const cell = (p, x, y, w, h, value, face = 'shape', ink = 'mono') =>
    p.rect(x, y, w, h, face) + p.text(x + w / 2, y + h / 2 + 5, String(value), ink, 'middle');
  const note = (p, text) => p.text(18, 23, text, 'small');

  bookPlate('owners', {
    height: 195,
    modes: [
      {name: 'Exclusive trace · rc=1', steps: [
        ['One edge into the array', 'Lake has already mixed in the leaf with hash 2. The trace owns the inputs array, and the array has room for the next leaf.'],
        ['Move the edge', 'Taking field 1 moves the array into a local handle and leaves a tagged zero in the field. Unlike cloning, the move adds no owner.'],
        ['Put the same array back', 'The push writes the leaf with hash 3 into the next slot. Lake restores the array to the record without changing its address.'],
      ]},
      {name: 'Kept trace · rc=2', steps: [
        ['Keep the old trace', 'After two mixes, keep a handle to the trace and pass another to mix. They point to one record; only its inputs field points to the array.'],
        ['Copy the record first', 'The record is shared, so making it mutable copies its fields. Now two records own the old array, even before the new record takes its field.'],
        ['Preserve the old length', 'Pushing the leaf with hash 4 must copy the array of references. The kept trace still has two inputs; the returned trace has three.'],
      ]},
      {name: 'Parser stack', steps: [
        ['A position keeps a state alive', 'The context-building closure for withPosition captures the parser state to read its position. It shares the state, not every child separately.'],
        ['Keep the position, drop the closure', 'slean builds the new context and releases the closure before calling the inner parser. In this example the parser is now the only owner of the state.'],
        ['Push through two fields', 'The parser takes stxStack from the state and raw from the stack, then puts both back after the push. With exclusive storage and room for a token, the raw array stays in place.'],
      ]},
    ],
    draw(p, s, m) {
      if (m === 2) {
        let g = note(p, 'ParserState.stxStack  →  SyntaxStack.raw');
        g += cell(p, 18, 43, 108, 31, 'parser');
        g += cell(p, 18, 109, 108, 31, s === 0 ? 'closure' : 'position', s === 0 ? 'on' : 'ghost');
        g += p.arrow(127, 58, 157, 86, 'wire');
        if (s === 0) g += p.arrow(127, 124, 157, 95, 'accent');
        g += cell(p, 160, 72, 75, 37, 'state', s === 1 ? 'on' : 'shape');
        g += p.arrow(235, 91, 268, 91) + cell(p, 270, 72, 68, 37, 'stack');
        g += p.arrow(338, 91, 366, 91) + cell(p, 368, 72, 92, 37, s === 2 ? '[a, b]' : '[a]', s === 2 ? 'on' : 'shape');
        g += p.text(252, 127, 'field 0', 'hint', 'middle') + p.text(353, 127, 'field 0', 'hint', 'middle');
        return g + p.text(18, 171, ['Two handles, one state; the array still has one edge in.', 'The saved position no longer owns the parser state.', 'Same raw array; b is the new syntax node.'][s], 'small');
      }
      const shared = m === 1;
      const array = (y, id, values, hot) => {
        let g = p.text(332, y - 8, `array ${id}`, 'hint');
        for (let i = 0; i < 3; ++i) {
          const v = values[i];
          g += cell(p, 332 + i * 34, y, 34, 30, v ?? '·', v === undefined ? 'ghost' : hot === i ? 'on' : 'shape');
        }
        return g + p.text(442, y + 20, '…', 'hint');
      };
      let g = note(p, 'BuildTrace.inputs  ·  array entries shown by leaf hash');
      if (!shared) {
        g += cell(p, 20, 62, 82, 32, 'mix');
        g += p.arrow(102, 78, 136, 78) + cell(p, 138, 62, 125, 32, s === 1 ? 'inputs = 0' : 'inputs');
        if (s === 1) {
          g += cell(p, 138, 118, 125, 32, 'local handle', 'on');
          g += p.arrow(263, 132, 329, 86, 'accent');
        } else g += p.arrow(263, 78, 329, 78, s === 2 ? 'accent' : 'wire');
        g += array(63, 'A', s === 2 ? [2, 3] : [2], s === 2 ? 1 : -1);
        return g + p.text(18, 177, ['One occupied slot out of eight.', 'Field 1 is empty; the local handle owns A.', 'Two occupied slots out of eight.'][s], 'small');
      }
      const split = s > 0;
      g += cell(p, 18, 56, 75, 29, 'kept') + cell(p, 18, 126, 75, 29, 'mix');
      const oldY = split ? 56 : 90;
      g += p.arrow(93, 70, 141, oldY + 13) + p.arrow(93, 140, 141, split ? 140 : 106);
      g += cell(p, 143, oldY, 120, 30, 'inputs');
      if (split) g += cell(p, 143, 126, 120, 30, 'inputs', 'on');
      const ay = s === 2 ? 56 : 90;
      g += p.arrow(263, oldY + 15, 329, ay + 15);
      if (split) g += p.arrow(263, 141, 329, s === 2 ? 141 : 109, 'accent');
      g += array(ay, 'A', [2, 3], -1);
      if (s === 2) g += array(126, 'B', [2, 3, 4], 2);
      return g + p.text(18, 181, ['Two owners of the record; one owner of array A.', 'Two records now point to A.', 'A and B share the first two leaves, not their array storage.'][s], 'small');
    },
  });

  bookPlate('parse', {
    height: 215,
    modes: [
      {name: '1 + 2 * 3', steps: [
        ['Start the left operand', 'A numeral can start a term. The leading parser consumes 1 and hands that leaf to the trailing parser.'],
        ['Give + a right operand', 'The trailing parser for + keeps 1 on the left and starts a term on the right with 2. That term admits trailing operators of precedence at least 66.'],
        ['Let * extend the right side', 'Multiplication has precedence 70, so it passes the threshold of 66. It takes 2 as its left operand and reads 3 on its right.'],
        ['Close the sum last', 'At end of input the product is complete. Returning it to the waiting + makes addition the root, without evaluating any arithmetic.'],
      ]},
      {name: '(1 + 2) * 3', steps: [
        ['Open a term inside the parentheses', 'The opening parenthesis starts a fresh term. Its leading parser reads 1 before any operator outside the parentheses can take part.'],
        ['Give + a right operand', 'The plus parser again reads 2 with a threshold of 66. The next token is a closing parenthesis, not an operator that can extend 2.'],
        ['Finish the group', 'The inner parse returns the sum and the parenthesis parser consumes the closing delimiter. The outer trailing loop now has the entire group on its left.'],
        ['Attach * to the group', 'The outer loop accepts multiplication and reads 3. This time multiplication sits at the root, with the whole sum as its left child.'],
      ]},
    ],
    draw(p, s, m) {
      const group = m === 1;
      const tokens = group ? ['(', '1', '+', '2', ')', '*', '3'] : ['1', '+', '2', '*', '3'];
      const last = (group ? [1, 3, 4, 6] : [0, 2, 4, 4])[s];
      let g = p.text(18, 32, 'Tokens', 'small');
      tokens.forEach((token, i) => { g += cell(p, 85 + 41 * i, 10, 35, 32, token, i === last ? 'on' : i > last ? 'ghost' : 'shape'); });
      g += p.line(18, 56, 462, 56);
      g += p.text(18, 82, 'Parser frame', 'hint');
      g += p.text(18, 110, (group ? ['inside ( )', 'right of +', 'outside ( )', 'outer term'] : ['outer term', 'right of +', 'right of +', 'outer term'])[s], 'mono');
      g += p.text(18, 138, (group ? ['next: +', 'next: )', 'next: *', 'end of input'] : ['next: +', 'next: *', '70 ≥ 66', 'end of input'])[s], 'mono');
      g += p.text(18, 191, 'Operator tree', 'small') + p.text(18, 208, 'punctuation omitted', 'hint');
      const node = (x, y, t, active) => p.circle(x, y, 16, active ? 'on' : 'shape') + p.text(x, y + 5, t, 'mono', 'middle');
      const fork = (x, y, a, b, yy) => p.line(x, y, a, yy) + p.line(x, y, b, yy);
      if (s === 0) return g + node(324, 118, '1', true);
      if (s === 1 || s === 2) {
        const product = !group && s === 2;
        g += p.line(324, 99, 277, 160) + p.line(324, 99, 371, 160, s === 1 ? 'dash' : 'wire');
        g += node(324, 99, product ? '*' : '+', s === 2) + node(277, 160, product ? '2' : '1') + node(371, 160, product ? '3' : '2', s === 1);
        return g + p.text(324, 199, product ? 'right subtree for +' : group && s === 2 ? 'completed group' : 'right operand still open', 'hint', 'middle');
      }
      const inner = group ? 268 : 372, leaf = group ? 372 : 268;
      g += fork(320, 83, inner, leaf, 132) + fork(inner, 132, inner - 31, inner + 31, 188);
      return g + node(320, 83, group ? '*' : '+', true) + node(inner, 132, group ? '+' : '*') + node(leaf, 132, group ? '3' : '1') + node(inner - 31, 188, group ? '1' : '2') + node(inner + 31, 188, group ? '2' : '3');
    },
  });

  bookPlate('hygiene', {
    height: 201,
    modes: [
      {name: 'Syntax quotation', steps: [
        ['Call plusOne n with n = 4', 'The caller passes the identifier n as syntax. In the macro template, $e marks the place to insert it.'],
        ['Give the template a fresh scope', 'The let binder and the n written in the template get the same fresh scope, marked here with a prime. The spliced n keeps its caller’s scope.'],
        ['Follow each use to its binder', 'The left operand refers to the parameter, while the right operand refers to the new let binder. The two uses can print alike without denoting the same value.'],
        ['Read the result', 'Calling the function with 4 supplies 4 on the left. The macro supplies 1 on the right, so the sum is 5.'],
      ]},
      {name: 'Text substitution', steps: [
        ['Start with the same call', 'The caller still passes n, and the template still introduces a local n. This comparison replaces text rather than splicing a syntax tree.'],
        ['Paste the spelling', 'Putting the letters n in place of $e yields let n := 1; n + n. The pasted use carries no record of where it came from.'],
        ['Bind both names locally', 'The closest binder named n is now the let binder. It captures the caller’s use as well as the use written by the macro.'],
        ['Observe the wrong sum', 'Both operands read the local 1, so the result is 2. Changing the caller’s argument would not repair the capture.'],
      ]},
    ],
    draw(p, s, m) {
      const scoped = m === 0;
      const name = scoped && s > 0 ? 'n′' : 'n';
      let g = note(p, 'plusOne n     expands the template:   let n := 1; $e + n');
      g += p.text(100, 52, 'Caller’s parameter', 'hint', 'middle') + p.text(365, 52, 'Template’s binder', 'hint', 'middle');
      g += cell(p, 37, 62, 126, 31, 'n = 4', !scoped && s >= 2 ? 'ghost' : 'shape');
      g += cell(p, 302, 62, 126, 31, `${name} = 1`, s === 1 ? 'on' : 'shape');
      if (s >= 2) {
        g += p.arrow(scoped ? 100 : 342, 94, 160, 130, 'accent');
        g += p.arrow(365, 94, 312, 130, 'accent');
      }
      g += cell(p, 113, 132, 94, 30, s === 0 ? '$e' : s === 3 ? scoped ? '4' : '1' : 'n', s === 1 || s === 3 ? 'on' : 'shape');
      g += p.text(236, 152, '+', 'label', 'middle');
      g += cell(p, 265, 132, 94, 30, s === 3 ? '1' : name, s === 1 || s === 3 ? 'on' : 'shape');
      if (s === 3) g += p.text(379, 153, scoped ? '= 5' : '= 2', 'bright');
      if (s === 0) return g + p.text(160, 189, 'insertion site', 'hint', 'middle') + p.text(312, 189, 'literal identifier', 'hint', 'middle');
      return g + p.text(236, 189, s === 1 ? scoped ? 'Prime = fresh scope, not a change in spelling.' : 'No scopes: both operands are spelled n.' : scoped ? 'Two binders supply two different operands.' : 'One binder supplies both operands.', 'small', 'middle');
    },
  });

  bookPlate('names', {
    height: 202,
    modes: [
      {name: '4.36 · SMap', steps: [
        ['Ask for Counter.bump_zero', 'Suppose the two Counter declarations come from an import. Ordinary stage-two lookup first checks the current file’s persistent map for the full name Counter.bump_zero.'],
        ['Miss in the current file', 'The current file has added no constants. The same full key continues to the imported hash table.'],
        ['Use the hash, then check the name', 'The cached hash of Counter.bump_zero selects a bucket. Comparing full names in that bucket finds the theorem; a matching hash alone would not do.'],
      ]},
      {name: 'Stock 4.37-rc2 · ConstTrie', steps: [
        ['Start with the same miss', 'Stock Lean 4.37.0-rc2 still uses a persistent hash map for local declarations. On a local miss and an import-cache miss, follow the name through the imported tree.'],
        ['Visit the Counter prefix', 'The first component leads from the anonymous root to Counter. The next component is the whole string bump_zero, not bump followed by zero.'],
        ['Choose between siblings', 'Binary search among Counter’s children uses each full child key’s cached hash. Checking the last component in the equal-hash run selects bump_zero rather than bump.'],
      ]},
    ],
    draw(p, s, m) {
      let g = note(p, 'find?  Counter.bump_zero');
      if (m === 0) {
        g += cell(p, 20, 56, 156, 37, 'local · map₂', s === 0 ? 'on' : 'shape');
        g += p.text(98, 117, 'empty', 'hint', 'middle');
        g += p.arrow(177, 75, 263, 75, s > 0 ? 'accent' : 'dash') + p.text(220, 62, s > 0 ? 'miss' : 'if absent', 'hint', 'middle');
        g += cell(p, 265, 56, 193, 37, 'imports · map₁', s === 1 ? 'on' : 'shape');
        g += p.arrow(361, 94, 361, 125, s === 2 ? 'accent' : 'dash');
        g += cell(p, 267, 127, 189, 31, 'Counter.bump_zero', s === 2 ? 'on' : 'shape');
        g += p.text(20, 156, 'Whole-name hash lookup', 'small');
        return g + p.text(20, 187, ['Did this file declare it?', 'Same key, different table.', 'Found the theorem Counter.bump_zero.'][s], 'mono');
      }
      g += p.text(18, 49, 'Imported name prefixes', 'hint');
      g += p.arrow(91, 102, 135, 102, s >= 1 ? 'accent' : 'wire');
      g += p.arrow(229, 100, 286, 75, s === 2 ? 'accent' : 'wire') + p.line(229, 105, 288, 138);
      g += cell(p, 18, 86, 73, 32, 'root', s === 0 ? 'on' : 'shape');
      g += cell(p, 137, 86, 92, 32, 'Counter', s === 1 ? 'on' : 'shape');
      g += cell(p, 288, 56, 172, 34, 'Counter.bump_zero', s === 2 ? 'on' : 'shape') + cell(p, 288, 123, 172, 32, 'Counter.bump');
      return g + p.text(18, 187, ['Two components: Counter and bump_zero.', 'Sibling keys are ordered by hash, not spelling.', 'Found the theorem Counter.bump_zero.'][s], 'mono');
    },
  });

  bookPlate('imports', {
    height: 202,
    modes: [
      {name: 'Lazy field', steps: [
        ['Import a module with an alias', 'Suppose a library exports bump as an alias of Counter.bump. Its declarations and alias entry are loaded; only constructing the alias index can wait.'],
        ['Store the recipe', 'The alias extension is pure: its imported state depends only on its entries. The environment slot can hold a thunk with those entries and the function that folds them.'],
        ['Ask what bump names', 'Reading the alias state forces the thunk and builds the index. The forcer restores its heartbeat counter so this delayed import work is not charged to the command.'],
        ['Read the same state again', 'The thunk now holds its result. A second lookup sees Counter.bump without folding the imported entries again.'],
      ]},
      {name: 'Eager field', steps: [
        ['Load the same alias entry', 'The module contributes the same declaration and alias pair. Changing when an index is built does not change the module that was loaded.'],
        ['Fold at import time', 'Eager finalization folds the alias entries in module order. It puts the finished alias state in the slot before any command asks for it.'],
        ['Look up bump', 'The first lookup can read the existing index immediately. It gets the same target that the lazy fold would have produced.'],
        ['Keep the result', 'A second lookup reads the same immutable imported state. Even a file that never asked about aliases paid for the eager fold.'],
      ]},
      {name: 'Import image', steps: [
        ['Save a finished import', 'An eligible save records the imported environment, before any commands in the current file. It forces the Rust-backed alias thunk rather than trying to serialize its code.'],
        ['Match a later import', 'Another process resolves the modules and maps their regions before looking for an image. The import key must match, including options and region identities.'],
        ['Map the saved graph', 'A validated hit maps the saved environment against those regions and runs the required initializers. It avoids finalizing the environment again, not loading the modules.'],
        ['Ask for the alias', 'The restored state gives the same target for bump. If the image is missing or rejected, ordinary import finalization must give that answer instead.'],
      ]},
    ],
    draw(p, s, m) {
      const image = m === 2;
      let g = note(p, image ? 'Reusing an imported environment across processes' : 'One module entry:   bump  ↦  Counter.bump');
      if (image) {
        g += p.text(22, 51, 'Saved at import boundary', 'hint') + p.text(269, 51, 'Next process', 'hint');
        g += cell(p, 20, 63, 167, 35, 'import image', s === 0 ? 'on' : 'shape');
        g += cell(p, 268, 63, 189, 35, 'module regions', s === 1 ? 'on' : 'shape');
        g += p.text(103, 123, 'alias index saved', 'small', 'middle');
        g += cell(p, 268, 125, 189, 31, s >= 2 ? 'restored env' : 'import key', s === 2 ? 'on' : 'shape');
        g += p.arrow(362, 99, 362, 123, s === 1 ? 'accent' : 'wire');
        if (s >= 2) g += p.arrow(187, 83, 265, 134, 'accent');
        return g + p.text(18, 187, ['No later command results are saved.', 'Same inputs? Only an exact key may hit.', 'Mapped state; required initializers still run.', 'bump  ↦  Counter.bump'][s], s === 3 ? 'mono' : 'small');
      }
      const ready = m === 0 ? s >= 2 : s >= 1;
      g += p.text(20, 57, 'Module data', 'hint') + p.text(248, 57, 'Environment · alias slot', 'hint');
      g += cell(p, 20, 71, 146, 37, 'alias entry', s === 0 ? 'on' : 'shape');
      g += p.arrow(167, 89, 244, 89, s === 1 ? 'accent' : 'wire');
      g += cell(p, 246, 71, 213, 37, ready ? 'alias index' : s === 0 ? 'not built' : 'thunk(entries)', s === 1 || (m === 0 && s === 2) ? 'on' : s === 0 ? 'ghost' : 'shape');
      if (s >= 2) {
        g += p.arrow(351, 109, 351, 132, 'accent');
        g += cell(p, 246, 135, 213, 30, 'Counter.bump', 'on');
        g += p.text(20, 155, s === 2 ? 'First lookup: bump' : 'Second lookup: bump', 'mono');
      } else g += p.text(20, 152, ready ? 'Index ready before the first query.' : s === 0 ? 'The module is already present.' : 'Alias entries loaded; index not evaluated.', 'small');
      return g + p.text(20, 189, ready ? 'Imported declaration: Counter.bump' : 'The delay belongs to a field, not to a module.', 'hint');
    },
  });

  bookPlate('unify', {
    height: 191,
    modes: [
      {name: 'Solve a hole', steps: [
        ['Expose the implicit argument', 'In (id 0 : Nat), the identity function uses one type for both its argument and its result. Write ?A for that unknown type.'],
        ['Compare result types', 'The application returns ?A and the annotation asks for Nat. A closed type such as Nat introduces neither a local variable nor a cycle.'],
        ['Record one assignment', 'Assigning ?A := Nat solves both occurrences of the hole. The numeral can be checked at Nat and the application is @id Nat 0.'],
      ]},
      {name: 'Escaping local', steps: [
        ['Create the hole outside', 'Create ?v of type Nat in an empty local context. Its solution must still make sense at that point.'],
        ['Enter a new binder', 'Inside a binder n : Nat, comparing ?v with n suggests ?v := n. Their types agree, but n was not available when the hole was created.'],
        ['Reject the escape', 'Leaving the binder would erase the meaning of n. The scope check refuses that assignment and ?v stays unassigned.'],
      ]},
      {name: 'Occurs check', steps: [
        ['Keep an existing dependency', 'Suppose the type hole ?B is already assigned List ?A. The type hole ?A itself is still open.'],
        ['Try to link back', 'Now try assigning ?A := ?B. Looking through the old assignment reveals List ?A on the right.'],
        ['Reject the cycle', 'Expanding the proposed solution would keep wrapping ?A in List. The occurs check follows assignments and refuses the new edge.'],
      ]},
    ],
    draw(p, s, m) {
      if (m === 0) {
        let g = note(p, '(id 0 : Nat)');
        g += p.text(20, 58, 'Instantiate id', 'hint') + p.text(305, 58, 'Expected result', 'hint');
        g += cell(p, 20, 70, 78, 36, s < 2 ? '?A' : 'Nat', s === 2 ? 'on' : 'shape') + p.text(112, 93, '→', 'label');
        g += cell(p, 142, 70, 78, 36, s < 2 ? '?A' : 'Nat', s > 0 ? 'on' : 'shape');
        if (s > 0) g += p.text(260, 93, s === 1 ? '≟' : '=', 'label', 'middle');
        g += cell(p, 305, 70, 120, 36, 'Nat', s === 1 ? 'on' : 'shape');
        g += p.text(59, 129, 'type of 0', 'hint', 'middle') + p.text(181, 129, 'result', 'hint', 'middle');
        return g + p.text(20, 167, ['One type hole appears twice.', 'Constraint: ?A ≟ Nat', '?A := Nat       term: @id Nat 0'][s], 'mono');
      }
      if (m === 1) {
        let g = note(p, 'Can ?v be assigned the term n?');
        g += p.rect(18, 41, 442, 100, 'shape') + p.text(31, 65, 'Where ?v was created', 'small');
        g += cell(p, 33, 82, 125, 34, '?v : Nat', s === 0 ? 'on' : 'shape');
        if (s > 0) {
          g += p.rect(237, 51, 210, 79, 'ghost') + p.text(250, 73, 'Inside a later binder', 'small');
          g += cell(p, 250, 83, 139, 34, 'n : Nat', s === 1 ? 'on' : 'shape');
          if (s === 1) g += p.arrow(248, 100, 161, 100, 'dash');
          else g += p.line(161, 100, 248, 100, 'dash') + p.line(196, 91, 212, 109, 'accent') + p.line(196, 109, 212, 91, 'accent');
        }
        return g + p.text(20, 173, ['Allowed locals: none', 'Proposed: ?v := n', 'Out of scope: ?v remains open.'][s], 'mono');
      }
      let g = note(p, 'An assignment may not depend on itself');
      g += cell(p, 40, 69, 93, 38, '?B') + cell(p, 337, 69, 93, 38, '?A', s === 0 ? 'shape' : 'on');
      g += p.arrow(134, 88, 335, 88) + p.text(234, 76, 'List needs', 'small', 'middle');
      if (s > 0) {
        g += p.path('M384 108 V132 H87', 'dash');
        if (s === 1) g += p.arrow(87, 132, 87, 109, 'dash');
        else g += p.line(76, 123, 96, 140, 'accent') + p.line(76, 140, 96, 123, 'accent');
      }
      return g + p.text(20, 174, ['?B := List ?A', 'Proposed: ?A := ?B', 'Rejected: ?A would contain List ?A.'][s], 'mono');
    },
  });

  bookPlate('whnf', {
    height: 200,
    modes: [
      {name: 'Substitute', steps: [
        ['Ask only for the head', 'The outermost term is an application. To find its weak head normal form, inspect the function position, not the expression under y.'],
        ['Open the outer lambda', 'The function accepts x first. Its body is another lambda, whose body mentions x.'],
        ['Substitute the argument', 'Beta reduction replaces the bound occurrences of x with 7, avoiding capture under y. The resulting expression starts with a lambda.'],
        ['Stop before id', 'A lambda is already a weak head normal form. Unfolding id under y could simplify the body, but would answer a stronger question.'],
      ]},
      {name: 'Evaluate a closure', steps: [
        ['Start from the same application', 'The evaluation-based checker represents a function with its term and the environment for its free variables. The outer lambda here is closed.'],
        ['Pair code with an environment', 'Evaluating the function gives a lambda closure with an empty environment. Its body still says id x underneath the binder for y.'],
        ['Bind x in the environment', 'Applying the closure extends the environment with the value 7 and evaluates the body there. It does not rewrite x into the stored syntax.'],
        ['See the same lambda head', 'Evaluating the inner lambda returns a closure that retains x = 7. It represents fun y : Nat => id 7 without evaluating id under y.'],
      ]},
    ],
    draw(p, s, m) {
      let g = note(p, '(fun (x y : Nat) => id x) 7');
      g += p.line(18, 37, 462, 37);
      if (m === 0) {
        g += p.text(20, 61, s === 0 ? 'Function position' : 'Expression', 'hint');
        if (s === 0) {
          g += cell(p, 20, 74, 300, 40, 'fun (x y : Nat) => id x', 'on') + cell(p, 349, 74, 82, 40, '7');
        } else {
          g += cell(p, 20, 74, 176, 40, 'fun y : Nat =>', s === 3 ? 'on' : 'shape');
          g += cell(p, 196, 74, 123, 40, s === 1 ? 'id x' : 'id 7', s === 2 ? 'on' : s === 3 ? 'ghost' : 'shape');
          g += p.text(108, 145, 'lambda head', 'hint', 'middle') + p.text(257, 145, 'body', 'hint', 'middle');
          if (s === 1) g += p.text(346, 99, '[x := 7]', 'mono');
        }
        return g + p.text(20, 183, ['Question: application, constructor, or binder?', 'Body of the outer lambda; substitution is pending.', 'x is gone from the expression.', 'The body still contains id 7.'][s], 'small');
      }
      g += p.text(20, 60, 'Code', 'hint') + p.text(326, 60, 'Environment', 'hint');
      g += cell(p, 20, 73, 281, 42, s < 2 ? 'fun (x y : Nat) => id x' : 'fun y : Nat => id x', s === 1 || s === 3 ? 'on' : 'shape');
      g += cell(p, 326, 73, 132, 42, s < 2 ? 'empty' : 'x ↦ 7', s === 2 ? 'on' : 'shape');
      if (s >= 1) g += p.path('M30 122 V134 H448 V122', s === 3 ? 'accent' : 'wire');
      return g + p.text(239, 171, ['Argument waiting: 7', 'Outer closure', 'Evaluate the inner lambda in this environment.', 'Head: lambda     •     y has not been applied.'][s], s === 3 ? 'label' : 'small', 'middle');
    },
  });

  bookPlate('search', {
    height: 209,
    modes: [
      {name: 'Lean order', steps: [
        ['Collect the matching instances', 'Shape Nat has three global candidates in this example and no local candidate. A Bool instance does not match the requested type.'],
        ['Break the priority tie', 'The two default-priority candidates outrank lowShape. Of the tied candidates, Lean tries the most recently declared, secondShape, first.'],
        ['Read the selected field', 'secondShape supplies Shape Nat without any subgoals. Reading its name field gives the string “second”.'],
      ]},
      {name: 'Wrong tie-break', steps: [
        ['Keep the declarations fixed', 'Use the same three matching globals and the same priorities. Only the rule for breaking a tie will change.'],
        ['Try the older equal first', 'Suppose search wrongly tries the earlier declaration first at equal priority. firstShape now gets a chance before secondShape, although lowShape still comes last.'],
        ['See the observable difference', 'firstShape also type-checks, but its name field says “first”. Returning any well-typed instance is not enough to reproduce Lean’s answer.'],
      ]},
      {name: 'Work limit', steps: [
        ['Ask for a nested instance', 'The same example also requests Shape (List (Nat × Bool)). A list candidate matches, but first needs an instance for its element type.'],
        ['Expose the remaining work', 'The pair candidate needs shapes for Nat and Bool. Concrete candidates exist for both, but matching the list and pair heads was not a complete answer.'],
        ['Distinguish a cutoff from failure', 'synthInstance.maxHeartbeats limits search work, not elapsed time. If its budget runs out before an answer, that is a resource limit, not evidence that either leaf lacks an instance.'],
      ]},
    ],
    draw(p, s, m) {
      if (m === 2) {
        let g = note(p, 'Goal: Shape (List (Nat × Bool))');
        g += cell(p, 147, 38, 186, 30, 'list instance');
        g += p.arrow(240, 69, 240, 87) + cell(p, 165, 89, 150, 29, 'Shape (Nat × Bool)', s === 0 ? 'on' : 'shape', 'small');
        if (s > 0) {
          g += p.arrow(214, 119, 136, 142) + p.arrow(267, 119, 344, 142);
          g += cell(p, 63, 144, 140, 29, 'Shape Nat', s === 1 ? 'on' : 'shape') + cell(p, 277, 144, 140, 29, 'Shape Bool', s === 1 ? 'on' : 'shape');
        }
        return g + p.text(240, 198, ['A matching rule can create a subgoal.', 'Two leaves still need answers.', 'Budget exhausted ≠ no instance.'][s], s === 2 ? 'bright' : 'small', 'middle');
      }
      const wrong = m === 1;
      const decls = ['lowShape', 'firstShape', 'secondShape'];
      const ordered = s === 0 ? decls : [decls[wrong ? 1 : 2], decls[wrong ? 2 : 1], decls[0]];
      let g = note(p, 'Goal: Shape Nat');
      g += p.text(20, 49, s === 0 ? 'Declaration order · oldest first' : 'Trial order · next candidate first', 'hint');
      ordered.forEach((name, i) => {
        const y = 60 + 39 * i;
        g += p.text(28, y + 21, String(i + 1), 'small', 'middle');
        g += cell(p, 49, y, 151, 30, name, i === 0 && s > 0 ? 'on' : 'shape');
        g += p.text(219, y + 21, name === 'lowShape' ? 'low' : 'default', 'small');
      });
      if (s === 2) {
        g += p.arrow(278, 75, 307, 75, 'accent') + cell(p, 309, 60, 146, 30, wrong ? '"first"' : '"second"', 'on');
        g += p.text(382, 115, 'Shape.name', 'hint', 'middle');
      }
      return g + p.text(20, 193, s === 0 ? 'firstShape and secondShape have equal priority.' : s === 1 ? wrong ? 'Counterexample: older wins the tie.' : 'Newest wins the tie; low priority stays last.' : wrong ? 'Wrong value, despite the right type.' : 'The test observes the chosen dictionary’s field.', 'small');
    },
  });
}
