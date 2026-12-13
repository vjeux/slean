{
  const cell = (p, x, y, w, h, value, face = 'shape', ink = 'mono') =>
    p.rect(x, y, w, h, face) + p.text(x + w / 2, y + h / 2 + 5, String(value), ink, 'middle');
  const note = (p, text) => p.text(18, 23, text, 'small');

  bookPlate('owners', {
    height: 195,
    modes: [
      {name: 'Exclusive trace · rc=1', steps: [
        ['Identify the array owner', 'The trace has a reference count of one. Its inputs field owns an array with one entry and seven empty slots.'],
        ['Move the array reference', 'Lake moves the reference from field 1 to a local handle and puts a tagged zero in the field. The reference count stays the same.'],
        ['Restore the inputs field', 'Lake adds the leaf with hash 3 to the same array. Lake puts the array reference back in the inputs field.'],
      ]},
      {name: 'Kept trace · rc=2', steps: [
        ['Keep a second handle', 'Two handles refer to the same trace after two mix operations. The trace has a reference count of two, and its inputs field owns the array.'],
        ['Copy the trace record', 'Lake copies the shared record before it changes the inputs field. The inputs fields of both records now refer to the same array.'],
        ['Copy the array', 'Lake copies the array references and adds the leaf with hash 4 to the new array. The original array keeps its two entries.'],
      ]},
      {name: 'Parser reference counts', steps: [
        ['Read the parser position', 'The withPosition closure holds a reference to the parser state to read the position. Only the reference count of the state increases.'],
        ['Release the closure', 'slean stores the position in the new context and releases the closure. The inner parser now has the only reference to the state.'],
        ['Add a syntax node', 'The parser takes stxStack from the state and raw from the stack. It adds a node to the exclusive array and restores both fields.'],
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
        return g + p.text(18, 171, ['Reference counts: state = 2, array = 1', 'Reference counts: state = 1, array = 1', 'Same array address. New syntax node: b'][s], 'small');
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
      let g = note(p, 'BuildTrace.inputs  ·  Leaf hashes');
      if (!shared) {
        g += cell(p, 20, 62, 82, 32, 'mix');
        g += p.arrow(102, 78, 136, 78) + cell(p, 138, 62, 125, 32, s === 1 ? 'inputs = 0' : 'inputs');
        if (s === 1) {
          g += cell(p, 138, 118, 125, 32, 'local handle', 'on');
          g += p.arrow(263, 132, 329, 86, 'accent');
        } else g += p.arrow(263, 78, 329, 78, s === 2 ? 'accent' : 'wire');
        g += array(63, 'A', s === 2 ? [2, 3] : [2], s === 2 ? 1 : -1);
        return g + p.text(18, 177, ['Array A: 1 of 8 slots in use', 'Owner of array A: local handle', 'Array A: 2 of 8 slots in use'][s], 'small');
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
      return g + p.text(18, 181, ['Reference counts: trace = 2, array A = 1', 'Reference count of array A: 2', 'Separate arrays. Shared leaves: 2 and 3'][s], 'small');
    },
  });

  bookPlate('parse', {
    height: 215,
    modes: [
      {name: '1 + 2 * 3', steps: [
        ['Read the first numeral', 'The leading parser reads 1. This numeral forms the first leaf of the syntax tree.'],
        ['Read the right operand of +', 'The parser keeps 1 as the left operand of + and reads 2 on the right. The right operand accepts operators with precedence 66 or higher.'],
        ['Compare the precedence of *', 'Multiplication has precedence 70, which exceeds 66. The parser extends the right operand to include 2 * 3.'],
        ['Complete the syntax tree', 'At the end of the input, the parser returns the product as the right operand of +. Addition is the root of the syntax tree.'],
      ]},
      {name: '(1 + 2) * 3', steps: [
        ['Start the inner term', 'The opening parenthesis starts a separate term. The leading parser reads 1 inside the parentheses.'],
        ['Read the right operand of +', 'The parser reads 2 as the right operand of + with a minimum precedence of 66. The closing parenthesis ends this operand.'],
        ['Close the parentheses', 'The inner parser returns the sum. After the closing parenthesis, the outer parser uses the complete group as its left operand.'],
        ['Attach the multiplication', 'The outer parser reads * and then 3. Multiplication is the root of the syntax tree, with the sum on the left.'],
      ]},
    ],
    draw(p, s, m) {
      const group = m === 1;
      const tokens = group ? ['(', '1', '+', '2', ')', '*', '3'] : ['1', '+', '2', '*', '3'];
      const last = (group ? [1, 3, 4, 6] : [0, 2, 4, 4])[s];
      let g = p.text(18, 32, 'Tokens', 'small');
      tokens.forEach((token, i) => { g += cell(p, 85 + 41 * i, 10, 35, 32, token, i === last ? 'on' : i > last ? 'ghost' : 'shape'); });
      g += p.line(18, 56, 462, 56);
      g += p.text(18, 82, 'Current term', 'hint');
      g += p.text(18, 110, (group ? ['inner term', '+ right operand', 'outer term', 'outer term'] : ['outer term', '+ right operand', '+ right operand', 'outer term'])[s], 'mono');
      g += p.text(18, 138, (group ? ['next token: +', 'next token: )', 'next token: *', 'end of input'] : ['next token: +', 'next token: *', '70 ≥ 66', 'end of input'])[s], 'mono');
      g += p.text(18, 191, 'Syntax tree', 'small') + p.text(18, 208, 'operators and operands', 'hint');
      const node = (x, y, t, active) => p.circle(x, y, 16, active ? 'on' : 'shape') + p.text(x, y + 5, t, 'mono', 'middle');
      const fork = (x, y, a, b, yy) => p.line(x, y, a, yy) + p.line(x, y, b, yy);
      if (s === 0) return g + node(324, 118, '1', true);
      if (s === 1 || s === 2) {
        const product = !group && s === 2;
        g += p.line(324, 99, 277, 160) + p.line(324, 99, 371, 160, s === 1 ? 'dash' : 'wire');
        g += node(324, 99, product ? '*' : '+', s === 2) + node(277, 160, product ? '2' : '1') + node(371, 160, product ? '3' : '2', s === 1);
        return g + p.text(324, 199, product ? 'right operand of +' : group && s === 2 ? 'complete inner term' : 'right operand in progress', 'hint', 'middle');
      }
      const inner = group ? 268 : 372, leaf = group ? 372 : 268;
      g += fork(320, 83, inner, leaf, 132) + fork(inner, 132, inner - 31, inner + 31, 188);
      return g + node(320, 83, group ? '*' : '+', true) + node(inner, 132, group ? '+' : '*') + node(leaf, 132, group ? '3' : '1') + node(inner - 31, 188, group ? '1' : '2') + node(inner + 31, 188, group ? '2' : '3');
    },
  });

  bookPlate('hygiene', {
    height: 201,
    modes: [
      {name: 'Syntax tree insertion', steps: [
        ['Call plusOne', 'The caller supplies the identifier n, which has the value 4. The template uses $e to mark the insertion point for its syntax tree.'],
        ['Assign the macro scope', 'The macro gives its binder and its literal identifier n the same new scope. The inserted identifier keeps the scope of the caller.'],
        ['Identify the two binders', 'The left operand refers to the caller parameter. The right operand refers to the let binder in the template.'],
        ['Calculate the sum', 'The caller parameter supplies 4 and the let binder supplies 1. The sum is 5.'],
      ]},
      {name: 'Text substitution', steps: [
        ['Use the same argument', 'The caller supplies the same identifier n. This method inserts its spelling into the template as text.'],
        ['Insert the identifier text', 'The substitution replaces $e with the text n. Both operands now have the same spelling and no separate scope information.'],
        ['Identify the common binder', 'The nearest binder with the name n is the let binder. It binds both occurrences of n in the sum.'],
        ['Calculate the sum', 'Each operand now has the value 1. The sum is 2 for every value of the caller parameter.'],
      ]},
    ],
    draw(p, s, m) {
      const scoped = m === 0;
      const name = scoped && s > 0 ? 'n′' : 'n';
      let g = note(p, 'Template binder: let n := 1     Template body: $e + n');
      g += p.text(100, 52, 'Caller parameter', 'hint', 'middle') + p.text(365, 52, 'Template binder', 'hint', 'middle');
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
      if (s === 0) return g + p.text(160, 189, 'insertion point', 'hint', 'middle') + p.text(312, 189, 'template identifier', 'hint', 'middle');
      return g + p.text(236, 189, s === 1 ? scoped ? 'Diagram key: n′ = n with the new macro scope' : 'Identical text in both operands' : scoped ? 'Left: caller parameter. Right: template binder' : 'Both operands: template binder', 'small', 'middle');
    },
  });

  bookPlate('names', {
    height: 202,
    modes: [
      {name: 'slean 4.36: SMap', steps: [
        ['Check the local map', 'A module supplies the declarations Counter.bump and Counter.bump_zero. In stage two, find? first checks the local persistent map for Counter.bump_zero.'],
        ['Check the imported table', 'The current file has no local declaration for this name. The lookup continues in the imported hash table with the same full name.'],
        ['Compare the full names', 'The cached name hash selects a bucket. The lookup compares full names in that bucket to find the theorem Counter.bump_zero.'],
      ]},
      {name: 'Stock Lean 4.37.0-rc2: ConstTrie', steps: [
        ['Start the tree lookup', 'Stock Lean first checks the local persistent map. If the local map and the import cache have no entry, Lean searches the imported tree.'],
        ['Find the prefix', 'The first component, Counter, identifies a child of the anonymous root. The second component is the complete string bump_zero.'],
        ['Check the final component', 'A binary search uses the cached hashes of full child names. Among children with the same hash, Lean compares final components to select bump_zero.'],
      ]},
    ],
    draw(p, s, m) {
      let g = note(p, 'find?  Counter.bump_zero');
      if (m === 0) {
        g += cell(p, 20, 56, 156, 37, 'local map₂', s === 0 ? 'on' : 'shape');
        g += p.text(98, 117, 'no entries', 'hint', 'middle');
        g += p.arrow(177, 75, 263, 75, s > 0 ? 'accent' : 'dash') + p.text(220, 62, s > 0 ? 'no entry' : 'on miss', 'hint', 'middle');
        g += cell(p, 265, 56, 193, 37, 'imported map₁', s === 1 ? 'on' : 'shape');
        g += p.arrow(361, 94, 361, 125, s === 2 ? 'accent' : 'dash');
        g += cell(p, 267, 127, 189, 31, 'Counter.bump_zero', s === 2 ? 'on' : 'shape');
        g += p.text(20, 156, 'Hash of full name', 'small');
        return g + p.text(20, 187, ['First table: local declarations', 'Second table: imported declarations', 'Result: theorem Counter.bump_zero'][s], 'mono');
      }
      g += p.text(18, 49, 'Imported name prefixes', 'hint');
      g += p.arrow(91, 102, 135, 102, s >= 1 ? 'accent' : 'wire');
      g += p.arrow(229, 100, 286, 75, s === 2 ? 'accent' : 'wire') + p.line(229, 105, 288, 138);
      g += cell(p, 18, 86, 73, 32, 'root', s === 0 ? 'on' : 'shape');
      g += cell(p, 137, 86, 92, 32, 'Counter', s === 1 ? 'on' : 'shape');
      g += cell(p, 288, 56, 172, 34, 'Counter.bump_zero', s === 2 ? 'on' : 'shape') + cell(p, 288, 123, 172, 32, 'Counter.bump');
      return g + p.text(18, 187, ['Components: Counter and bump_zero', 'Child order: hash of full name', 'Result: theorem Counter.bump_zero'][s], 'mono');
    },
  });

  bookPlate('imports', {
    height: 202,
    modes: [
      {name: 'Deferred index', steps: [
        ['Load the alias entry', 'The module exports bump as an alias for Counter.bump. slean loads the declaration and the alias entry before it builds the alias index.'],
        ['Store the thunk', 'Only the imported entries determine the alias index. The environment slot stores a thunk with the entries and the function that builds the index.'],
        ['Build the index', 'The first lookup evaluates the thunk to build the index. The runtime restores the heartbeat counter to exclude this import work from the command budget.'],
        ['Reuse the index', 'The thunk keeps the index. A second lookup of bump returns Counter.bump without processing the imported entries again.'],
      ]},
      {name: 'Eager index', steps: [
        ['Load the alias entry', 'The module supplies the same declaration and alias entry. The import reads both before any command uses the alias.'],
        ['Build the index at import', 'slean processes the alias entries in module order. It stores the complete index in the environment slot during import.'],
        ['Read the index', 'The first lookup reads the index directly. The alias bump has the same target, Counter.bump.'],
        ['Reuse the index', 'The second lookup reads the same index. Import builds this index even if no command uses an alias.'],
      ]},
      {name: 'Import image', steps: [
        ['Save the import state', 'The image writer saves the environment before the first command in the current file. It evaluates the alias thunk because the thunk contains Rust code.'],
        ['Compare the import keys', 'A later process resolves the modules and maps their regions. The image key must match the import key, including the options and region identities.'],
        ['Map the environment', 'The loader validates the image, maps the saved graph, and runs the necessary initializers. The loader does not build the environment again.'],
        ['Read the alias', 'The restored index maps bump to Counter.bump. If the loader cannot use an image, ordinary import constructs the same index.'],
      ]},
    ],
    draw(p, s, m) {
      const image = m === 2;
      let g = note(p, image ? 'Import state in two processes' : 'Module alias entry: bump ↦ Counter.bump');
      if (image) {
        g += p.text(22, 51, 'First process', 'hint') + p.text(269, 51, 'Second process', 'hint');
        g += cell(p, 20, 63, 167, 35, 'import image', s === 0 ? 'on' : 'shape');
        g += cell(p, 268, 63, 189, 35, 'module regions', s === 1 ? 'on' : 'shape');
        g += p.text(103, 123, 'saved alias index', 'small', 'middle');
        g += cell(p, 268, 125, 189, 31, s >= 2 ? 'saved environment' : 'import key', s === 2 ? 'on' : 'shape');
        g += p.arrow(362, 99, 362, 123, s === 1 ? 'accent' : 'wire');
        if (s >= 2) g += p.arrow(187, 83, 265, 134, 'accent');
        return g + p.text(18, 187, ['Image contents: import state only', 'Image lookup: exact key match', 'Image load: graph mapping and initialization', 'Alias: bump ↦ Counter.bump'][s], s === 3 ? 'mono' : 'small');
      }
      const ready = m === 0 ? s >= 2 : s >= 1;
      g += p.text(20, 57, 'Module data', 'hint') + p.text(248, 57, 'Alias slot in environment', 'hint');
      g += cell(p, 20, 71, 146, 37, 'alias entry', s === 0 ? 'on' : 'shape');
      g += p.arrow(167, 89, 244, 89, s === 1 ? 'accent' : 'wire');
      g += cell(p, 246, 71, 213, 37, ready ? 'alias index' : s === 0 ? 'no index' : 'thunk(entries)', s === 1 || (m === 0 && s === 2) ? 'on' : s === 0 ? 'ghost' : 'shape');
      if (s >= 2) {
        g += p.arrow(351, 109, 351, 132, 'accent');
        g += cell(p, 246, 135, 213, 30, 'Counter.bump', 'on');
        g += p.text(20, 155, s === 2 ? 'Lookup 1: bump' : 'Lookup 2: bump', 'mono');
      } else g += p.text(20, 152, ready ? 'Complete index before first lookup' : s === 0 ? 'Module data in memory' : 'Imported entries without an index', 'small');
      return g + p.text(20, 189, ready ? 'Alias target: Counter.bump' : 'Index location: environment field', 'hint');
    },
  });

  bookPlate('unify', {
    height: 191,
    modes: [
      {name: 'Type assignment', steps: [
        ['Identify the metavariable', 'In (id 0 : Nat), the argument and result of id have the same type. The elaborator uses one metavariable, ?A, for that type.'],
        ['Compare the result types', 'The annotation specifies Nat as the result type. The elaborator compares ?A with Nat, a closed type with no metavariable.'],
        ['Assign the type', 'The elaborator assigns Nat to ?A in both positions. It can now check 0 at type Nat and construct @id Nat 0.'],
      ]},
      {name: 'Local scope check', steps: [
        ['Create the metavariable', 'The elaborator creates ?v of type Nat in an empty local context. Any assignment to ?v must be valid in that context.'],
        ['Compare the local variable', 'A later binder introduces n of type Nat. The comparison of ?v with n proposes the assignment ?v := n.'],
        ['Reject the assignment', 'The original context of ?v does not include n. The elaborator rejects the assignment even though the types match.'],
      ]},
      {name: 'Occurs check', steps: [
        ['Read the first assignment', 'The metavariable ?B has the assignment List ?A. The metavariable ?A has no assignment.'],
        ['Check the proposed assignment', 'The next comparison proposes ?A := ?B. The elaborator follows the assignment of ?B and finds ?A inside List ?A.'],
        ['Reject the cycle', 'The proposed assignment makes ?A depend on itself. The occurs check rejects this assignment to prevent an infinite expansion.'],
      ]},
    ],
    draw(p, s, m) {
      if (m === 0) {
        let g = note(p, '(id 0 : Nat)');
        g += p.text(20, 58, 'Type of id', 'hint') + p.text(305, 58, 'Expected result type', 'hint');
        g += cell(p, 20, 70, 78, 36, s < 2 ? '?A' : 'Nat', s === 2 ? 'on' : 'shape') + p.text(112, 93, '→', 'label');
        g += cell(p, 142, 70, 78, 36, s < 2 ? '?A' : 'Nat', s > 0 ? 'on' : 'shape');
        if (s > 0) g += p.text(260, 93, s === 1 ? '≟' : '=', 'label', 'middle');
        g += cell(p, 305, 70, 120, 36, 'Nat', s === 1 ? 'on' : 'shape');
        g += p.text(59, 129, 'argument type', 'hint', 'middle') + p.text(181, 129, 'result type', 'hint', 'middle');
        return g + p.text(20, 167, ['Metavariable for both types: ?A', 'Type constraint: ?A ≟ Nat', 'Assignment: ?A := Nat    Term: @id Nat 0'][s], 'mono');
      }
      if (m === 1) {
        let g = note(p, 'Scope check for ?v := n');
        g += p.rect(18, 41, 442, 100, 'shape') + p.text(31, 65, 'Original context of ?v', 'small');
        g += cell(p, 33, 82, 125, 34, '?v : Nat', s === 0 ? 'on' : 'shape');
        if (s > 0) {
          g += p.rect(237, 51, 210, 79, 'ghost') + p.text(250, 73, 'New binder', 'small');
          g += cell(p, 250, 83, 139, 34, 'n : Nat', s === 1 ? 'on' : 'shape');
          if (s === 1) g += p.arrow(248, 100, 161, 100, 'dash');
          else g += p.line(161, 100, 248, 100, 'dash') + p.line(196, 91, 212, 109, 'accent') + p.line(196, 109, 212, 91, 'accent');
        }
        return g + p.text(20, 173, ['Original local variables: none', 'Proposed assignment: ?v := n', 'Result: no assignment to ?v'][s], 'mono');
      }
      let g = note(p, 'Dependencies between metavariables');
      g += cell(p, 40, 69, 93, 38, '?B') + cell(p, 337, 69, 93, 38, '?A', s === 0 ? 'shape' : 'on');
      g += p.arrow(134, 88, 335, 88) + p.text(234, 76, 'element type of List', 'small', 'middle');
      if (s > 0) {
        g += p.path('M384 108 V132 H87', 'dash');
        if (s === 1) g += p.arrow(87, 132, 87, 109, 'dash');
        else g += p.line(76, 123, 96, 140, 'accent') + p.line(76, 140, 96, 123, 'accent');
      }
      return g + p.text(20, 174, ['Assignment: ?B := List ?A', 'Proposed assignment: ?A := ?B', 'Cycle: ?A → ?B → ?A'][s], 'mono');
    },
  });

  bookPlate('whnf', {
    height: 200,
    modes: [
      {name: 'Expression substitution', steps: [
        ['Inspect the application', 'The outer expression applies a function to 7. To find weak head normal form, the kernel inspects the function in this application.'],
        ['Identify the function body', 'The outer lambda binds x. Its body is a second lambda that binds y and contains the expression id x.'],
        ['Substitute the argument', 'The kernel substitutes 7 for x under the binder for y. The result is a lambda with body id 7.'],
        ['Stop at the lambda', 'A lambda is in weak head normal form. The kernel can stop without reducing id 7 in its body.'],
      ]},
      {name: 'Closure evaluation', steps: [
        ['Inspect the application', 'The evaluation-based kernel evaluates the function and the argument 7. The function has no free variables.'],
        ['Create the outer closure', 'The kernel stores the outer lambda and its empty environment in a closure. The function body contains the inner lambda.'],
        ['Extend the environment', 'To apply the closure, the kernel adds the value 7 for x to the environment. It evaluates the inner lambda in this environment.'],
        ['Return the inner closure', 'The inner closure keeps the binding x = 7. It represents the same lambda without evaluating id under y.'],
      ]},
    ],
    draw(p, s, m) {
      let g = note(p, '(fun (x y : Nat) => id x) 7');
      g += p.line(18, 37, 462, 37);
      if (m === 0) {
        g += p.text(20, 61, s === 0 ? 'Function and argument' : 'Inner lambda', 'hint');
        if (s === 0) {
          g += cell(p, 20, 74, 300, 40, 'fun (x y : Nat) => id x', 'on') + cell(p, 349, 74, 82, 40, '7');
        } else {
          g += cell(p, 20, 74, 176, 40, 'fun y : Nat =>', s === 3 ? 'on' : 'shape');
          g += cell(p, 196, 74, 123, 40, s === 1 ? 'id x' : 'id 7', s === 2 ? 'on' : s === 3 ? 'ghost' : 'shape');
          g += p.text(108, 145, 'lambda binder', 'hint', 'middle') + p.text(257, 145, 'lambda body', 'hint', 'middle');
          if (s === 1) g += p.text(346, 99, '[x := 7]', 'mono');
        }
        return g + p.text(20, 183, ['Outer expression: function application', 'Pending substitution: 7 for x', 'Body after substitution: id 7', 'Weak head normal form: lambda'][s], 'small');
      }
      g += p.text(20, 60, 'Lambda expression', 'hint') + p.text(326, 60, 'Environment', 'hint');
      g += cell(p, 20, 73, 281, 42, s < 2 ? 'fun (x y : Nat) => id x' : 'fun y : Nat => id x', s === 1 || s === 3 ? 'on' : 'shape');
      g += cell(p, 326, 73, 132, 42, s < 2 ? 'empty' : 'x ↦ 7', s === 2 ? 'on' : 'shape');
      if (s >= 1) g += p.path('M30 122 V134 H448 V122', s === 3 ? 'accent' : 'wire');
      return g + p.text(239, 171, ['Argument: 7', 'Closure for the outer lambda', 'New binding for x', 'Result: lambda with binding x = 7'][s], s === 3 ? 'label' : 'small', 'middle');
    },
  });

  bookPlate('search', {
    height: 209,
    modes: [
      {name: 'Lean search order', steps: [
        ['Collect the candidates', 'The search finds three global candidates for Shape Nat and no local candidate. It excludes instances for Shape Bool.'],
        ['Compare the priorities', 'The two candidates with default priority come before lowShape. The later declaration, secondShape, comes first at equal priority.'],
        ['Read the name field', 'The instance secondShape supplies Shape Nat without a subgoal. Its name field contains the string “second”.'],
      ]},
      {name: 'Incorrect search order', steps: [
        ['Keep the same declarations', 'This comparison uses the same three candidates and the same priorities. Only the order for equal priorities changes.'],
        ['Select the earlier declaration', 'The incorrect search order selects firstShape before secondShape because firstShape has the earlier declaration. The lower priority of lowShape keeps it last.'],
        ['Compare the field values', 'The instance firstShape also has type Shape Nat. Its name field contains “first”, so this search returns a different value.'],
      ]},
      {name: 'Heartbeat limit', steps: [
        ['Request the list instance', 'The example also requests Shape (List (Nat × Bool)). The instance for a list requires an instance for its element type.'],
        ['Identify the subgoals', 'The instance for a pair requires Shape Nat and Shape Bool. The search must supply both instances to complete the answer.'],
        ['Check the work limit', 'The option synthInstance.maxHeartbeats limits search work. If the search exceeds this limit before it returns an answer, an instance can still exist.'],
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
        return g + p.text(240, 198, ['Subgoal: instance for the element type', 'Subgoals: instances for both components', 'Possible stop: heartbeat limit'][s], s === 2 ? 'bright' : 'small', 'middle');
      }
      const wrong = m === 1;
      const decls = ['lowShape', 'firstShape', 'secondShape'];
      const ordered = s === 0 ? decls : [decls[wrong ? 1 : 2], decls[wrong ? 2 : 1], decls[0]];
      let g = note(p, 'Goal: Shape Nat');
      g += p.text(20, 49, s === 0 ? 'Declaration order: earliest first' : 'Search order: first candidate at top', 'hint');
      ordered.forEach((name, i) => {
        const y = 60 + 39 * i;
        g += p.text(28, y + 21, String(i + 1), 'small', 'middle');
        g += cell(p, 49, y, 151, 30, name, i === 0 && s > 0 ? 'on' : 'shape');
      });
      if (s === 2) {
        g += p.arrow(278, 75, 307, 75, 'accent') + cell(p, 309, 60, 146, 30, wrong ? '"first"' : '"second"', 'on');
        g += p.text(382, 115, 'Shape.name', 'hint', 'middle');
      }
      return g + p.text(20, 193, s === 0 ? 'Equal priority: firstShape and secondShape' : s === 1 ? wrong ? 'Incorrect order at equal priority: earliest first' : 'Lean order at equal priority: latest first' : wrong ? 'Incorrect result: “first”' : 'Expected result: “second”', 'small');
    },
  });
}
