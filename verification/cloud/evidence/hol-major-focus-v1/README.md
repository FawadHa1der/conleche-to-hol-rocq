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

The first [row 119 trial](major-119-a.log) passed exports 1, 2, 4,
5 and 8. The third failed in `MATCH_MP_TAC`. Exports 6, 7 and 9 were
blocked by their dependencies. The [review](review.json) checks the
observed success, failure and blocking events as well as both receipts
and input hashes. The registered prefix is unchanged.

The [second trial](major-119-b.log) corrected the substitution direction
in the third export and passed seven out of nine. Export 7 exceeded the
proof search depth and export 9 was blocked. The two receipts and target
event sequence are preserved with the trial.

The [third trial](major-119-c.log) passed all **nine** selected row
119 exports using explicit typed-call and fuel-bind witnesses. The
review matched all 526 events and the end marker. It checked 1,713
distinct files across the three attempts, including all 1,653 inputs
of each execution. The successful attempt took 27.807 seconds. The
[archive](trial-major-119-c.tar.gz) preserves the candidate, generated
modules, command logs, receipts and exact prerequisite selection.
No full extension replay or registration follows from this diagnostic.

The [extension tests](../../test_hol_knot_extension.py) compare the
clean row 119 proofs against the successful archived trial after removal
of tracing. All 25 tests passed with the [pinned replacements](../../hol_major_tactics.py).
The clean version still requires the full replay.

The [extension snapshot](hol_knot_extension.py.gz) contains the exact
Python input from `ca72423a3`. The review checks the uncompressed
bytes against the original receipt. After staging later proofs, the
review reproduced the saved JSON report byte for byte.
