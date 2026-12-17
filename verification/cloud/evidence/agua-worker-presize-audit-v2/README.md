# Combined recursive verification of 180 targets

The first proposal used a build with a timeout. This selection
uses the [successful retry](../agua-worker-presize-build-v2/README.md).
The [full traversal](comparison.json), targeted replan and ordered
union agree on all source pins, 7,664 modules and 109,840 imports.
The 167 earlier roots and their dependency order are preserved.
The 174-target extension is a prefix with identical modules and
edges. One recursive invocation requests all 180 targets.

The [origin specification](origins.json) has SHA-256
`3075e42c85b2b875b5ca90db94394030010dbd39f65d0dc2489011d3e6ae5022`.
The [selection review](origin-plans.log) assigns each module to
one of four origins. All [84 tests](tests.log) passed. Run the
pinned Python with `-B verification/cloud/rocq_joint_review.py`
followed by the phase, `agua-worker-presize-audit-v2` and that digest.
Use `--origins` to check the selection, `--start` to verify the live
request and `--finish` to check the final result. The selection
requires 15,336 kernel inputs. A forecast or progress trace gives
no kernel result. `proof_acceptance=false`, `full_port_complete=false`.
