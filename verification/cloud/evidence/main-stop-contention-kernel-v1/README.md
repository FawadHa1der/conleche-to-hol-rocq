# Recursive shutdown contention audit

Use the [compiled selection](../main-stop-contention-v1/README.md) as
the single origin. Recover its plan and pins in a fresh input folder
with the original delta and the acquired shutdown plan.

```sh
d=verification/cloud/evidence/main-stop-contention-kernel-v1
python3 -B verification/cloud/rocq_plan_delta.py unpack verification/cloud/evidence/main-stop-acquired-v4/plan.json "$d/inputs" verification/cloud/evidence/main-stop-contention-v1/delta.json
python3 -B "$d/test_review.py" -v
```

The [read-only forecast](profile-forecast.json) found all 1,747
compiler results selectable for the 28 targets. The [seven tests](tests.log)
include changed inputs, policies, process observations and summaries.
The [independent reviewer](review.py) pins the compiler markers,
five assumption reports and the 3,502-input kernel manifest. Use the
exact Python path and arguments in that file via `driver_exit.py`.
Run the reviewer with `--start` after kernel admission, and `--finish`
after the driver exits. The Main profile uses recursive `-silent -o`.
Its log records the context summary without a per-library trace.

The forecast and tests have no kernel credit. `full_port_complete=false`.

## Reviewed recursive result

The [monitor](verify-driver.log) and [terminal return](terminal-tool-return.json)
recorded exit 0. The [start](inspect-start.log) and [finish](inspect-finish.log)
reviews rechecked 1,747 compiler receipts, 22 proof blocks, the five
closed queries and all 3,502 kernel inputs for 28 ordered targets.
The graph has 20,237 direct imports. The [kernel receipt](kernel-receipt.json)
records 547.385 seconds, a sampled peak of 10,286,989,312 bytes and
minimum headroom of 16,821,051,392 bytes. The [original context
summary](kernel-summary.txt) has all four categories empty.

The [archive comparison](verify-archive.log) checked all 3,551
members and separately compared the 1,747 omitted objects with the
[compiler origin](../main-stop-contention-v1/README.md). Keep the
origin and reconstruct those objects from it before a full archive
inspection. The original kernel summary retains its whitespace.

In the modeled shutdown suffix under Valid and SetBegin, reaching
Next is equivalent to NoPopOwner. The sufficient direction supplies
a schedule of at most 26 steps. This leaves the actual runtime,
fairness and complete installation obligations open.

`recursive_kernel_checked=true`, `proof_acceptance=false`,
`full_port_complete=false`.
