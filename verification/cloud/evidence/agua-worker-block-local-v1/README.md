# Header and metadata writes

[The joint retry](../agua-ordered-workers-v2/README.md) timed out
closing the proof that the first record field survives 18 later stores.
The new proof treats one field at a time by induction over slots 1
through 18. The metadata proof uses a separate predicate on the
generated statements to preserve local 10 through the thirteen writes
and nine calls. The block count proof uses the simplified equality
after the length read. [Static comparison](inspect_revision.log) found
unchanged original declarations and matched the generated record and
metadata code. The check uses the second joint build as its source
snapshot.

[This plan](delta.json) selects 3,215 modules with 37,287 imports and
both the final count and group pairing targets. Twelve of the original
146 fresh modules occur here outside the [six worker targets](../agua-worker-core-local-v2/README.md).
The [base](../agua-elf-request-rows-v1/plan.json) is unchanged. The
drafts still require compilation and recursive checking.
`full_port_complete=false`.

## Diagnostic result

The [archive comparison](verify.json) confirmed 3,196 reuses, ten new
compiles and seven blocked dependents. BlockRecord compiled in 2.484
seconds after the previous timeout. All local block proofs except
BlockFinal compiled. Its prerequisites include the same two failures
in BasisPin and MachineStep as the [worker diagnostic](../agua-worker-core-local-v2/README.md).
[Review](check-origins.log) checked 38,524 files for all 3,206
successes. No kernel ran. `full_port_complete=false`.
