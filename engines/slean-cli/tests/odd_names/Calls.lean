import Names
open Lean
-- (code that calls them: nobody asks who has them)
run_cmd for (n, f) in callers.zip called do modifyEnv (IR.declMapExt.addEntry · (call n f))
