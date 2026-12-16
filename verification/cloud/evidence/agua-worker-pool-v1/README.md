# Pool entry at failed workers and name promotion

The [previous diagnostic selection](../agua-interner-reports-v1/README.md)
is extended by fourteen proofs, two reports and twelve existing dependencies.
The union has 6,839 modules and 89,897 direct imports. The two deliberate
source revisions are LocalCalls and FailedSite, joining these results at
the first source failure. The fresh 694 origin has ten additional matching
source entries. Check all object and import receipts at use.

* Infer and whnf start from the pool state reached by the actual reset
  and the first inference. The worker reduction retains child reads,
  high-tier literal and universe-list payloads, memo misses, and the
  source computations and traversal conditions.
* Promotion of anonymous, numeric and string names uses the flag
  brackets around the persistent insertions. The copy branch of
  string promotion still needs bounds for the earlier live slices.
  Pool size at these calls comes from the resource invariant.
  Level, expression and list wrappers, immediate checks and later
  named guard resources remain open.

The two grouped queries cover the new worker path and 23 named
results from the promotion modules.

Expand the shared [delta](delta.json) before the diagnostic. The
[selection](selection.log) and [tests](plan-tests.log) concern plan
integrity only. No compiler or recursive result for the new work.
`full_port_complete=false`.

```sh
p=verification/cloud/evidence
python3 -B verification/cloud/rocq_plan_delta.py unpack \
  "$p/agua-elf-request-rows-v1/plan.json" \
  "$p/agua-worker-pool-v1/inputs" "$p/agua-worker-pool-v1/delta.json" \
  --via "$p/agua-output-report-v1/delta.json"
```
