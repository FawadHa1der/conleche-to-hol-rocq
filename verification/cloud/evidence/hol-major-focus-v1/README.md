# Cache proof diagnostics for row 119

Use the [batch driver](diagnose_batch.py) next to the restored
`hol-beyond-110` tree, in `/workspace/.proof-native/hol-batch-next`.
The earlier trials and source staging remain unchanged. The
[static tests](batch-static.log) cover dependency changes, exact statements,
selection and failure handling. The [preflight](batch-preflight.log)
checks nine selected exports with 112 prerequisite proofs and 1,639
inputs before writing generated modules.

The independent mode continues checking unrelated exports if a tactic
raises `Failure`. Failed exports are absent and any proof that uses one
is marked blocked. A missing theorem forces a failed diagnostic. The
mode checks conclusions against their original quotations. It supplies
no substitute theorems. A single command can reveal multiple errors
without repeating the common prerequisites.

The optional fused diagnostic for rows 111–119 shares 132 prerequisites
across 68 of the 69 exports. It omits row 114's final memo proof, which
needs the full preceding structural frame results. Only the full replay
and independent review can extend the registered prefix. The pins stage
expects that replay through row 166. No registration credit is claimed.
