-- spec 040 FR133: a file that changes which tokens and categories of syntax Lean has by itself. What it changes is its own: whoever runs
-- beside it in one process and after it finds nothing of it.
-- ends: 0 changed
import Lean
run_cmd
  Lean.Parser.builtinTokenTable.set {}
  Lean.Parser.builtinParserCategoriesRef.set {}
  Lean.logInfo "changed"
