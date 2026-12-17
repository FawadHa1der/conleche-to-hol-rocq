# Joint draft for recursor rule reads and the first string interner

These twelve files are **uncompiled drafts**. None belongs to the
[active kernel request](../agua-worker-call-audit-v1/README.md).

The [worker](../../../../rocq/AguaLPendingTempRuleOrdered.v) aims to
derive array 136 reads along the recursor path for infer and whnf
from a table at the initial worker state. The [lookup](../../../../rocq/AguaLPendingTempRuleLookup.v)
uses the eleven-word stride. The [table](../../../../rocq/AguaLPendingTempRuleRows.v)
is limited to in-range rules of live tag-5 recursors with nonzero
mode and count. The draft uses qualified references throughout to
avoid the [nested alias cost](../agua-worker-copy-loop-v7/README.md).
It still needs actual slice decoding at installation, replacement
vectors and bounds on stored level lists.

The [reader](../../../../rocq/X64DriverRomStringExit.v) aims to compose
the 240-step trace with the first call to intern_nstr on arguments
0, 0 and 2. The [specialization](../../../../rocq/X64InternalNstr.v)
uses the exact entry counter, stack and return word. The [internal
compiler step](../../../../rocq/X64InternalCompiler.v) is shared with
other register-argument calls. Return, error, abort and exhaustion
are distinct exits. Exhaustion does not imply a source result. A
successful call, the remaining pin installation and the end-to-end
correspondence are still open.

The [two dependency planners](compare.py) selected 4,037 modules
and 52,817 direct imports. All 4,025 prior entries were unchanged.
The [comparison](comparison.json) matched all source pins and the
exact graph. The incremental plan took 0.534 seconds and the full
parse took 6.996 seconds in one comparison. Both coqdep reports,
compilation, origin checks and kernel review are pending.

Reconstruct the prospective compiler inputs in a fresh directory.

```sh
e=verification/cloud/evidence
d="$e/agua-worker-rule-nstr-selection-v1"
python3 -B verification/cloud/rocq_plan_delta.py unpack \
  "$e/agua-elf-request-rows-v1/plan.json" "$d/inputs" "$d/delta.json" \
  --via "$e/agua-output-report-v1/delta.json"
```

`recursive_kernel_checked=false`, `proof_acceptance=false`,
`full_port_complete=false`.
