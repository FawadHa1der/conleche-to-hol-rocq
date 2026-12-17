# Integrate the ROM scan with the joint worker proofs

Start with the [4,012-module plan](../agua-worker-joint-params-v12/README.md).
The [fixed-graph planner](retry-plan.json) checks every source hash and
the imports of all three changed reader modules. Expand [delta.json](delta.json)
as for [the first diagnostic](../agua-ordered-effects-v1/README.md).
Verify the complete, ordered 21-target plan using compiler receipts
from the [focused 765-module selection](../x64-rom-reader-v4/README.md)
and the full previous trial. The reader sources and dependency hashes
must agree in both contexts.

## Successful compiler diagnostic

The driver exited zero with 4,012 verified reuses and 0 new
compiles. No failures or blocked modules remain in this selection.
The [driver check](verify-driver.log) matched the terminal return.
The [archive](verify.json) matched all 8,065 files. The
[origin check](check-origins.log) verified 4,012 compiler results
across 52,011 files.

Both dependency passes agree on the 21-target selection. The driver
validated all 4,012 existing compiles without a compiler invocation.
The proof of the joint parameter condition still takes readiness,
visit, graph, table, sort, name, memo and root-read hypotheses. The
numeric driver still takes ReaderInputs and installation hypotheses.
Neither result closes the worker or whole-program correspondence.

This is compiler evidence. Recursive kernel checking is pending.
`proof_acceptance=false`, `full_port_complete=false`.
